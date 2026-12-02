/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    qi_queue.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2008-06-15.

Revision History:

--*/
#include "util/warning.h"
#include "util/stats.h"
#include "ast/ast_pp.h"
#include "ast/ast_ll_pp.h"
#include "ast/rewriter/var_subst.h"
#include "smt/smt_context.h"
#include "smt/qi_queue.h"
#include <iostream>

namespace smt {

    qi_queue::qi_queue(quantifier_manager & qm, context & ctx, qi_params & params):
        m_qm(qm),
        m_context(ctx),
        m(m_context.get_manager()),
        m_params(params),
        m_checker(m_context),
        m_cost_function(m),
        m_new_gen_function(m),
        m_parser(m),
        m_evaluator(m),
        m_subst(m),
        m_instances(m) {
        init_parser_vars();
        m_vals.resize(15, 0.0f);
    }

    void qi_queue::setup() {
        TRACE(qi_cost, tout << "qi_cost: " << m_params.m_qi_cost << "\n";);
        if (!m_parser.parse_string(m_params.m_qi_cost.c_str(), m_cost_function)) {
            // it is not reasonable to abort here during the creation of smt::context just because an invalid option was provided.
            // throw default_exception("invalid cost function %s", m_params.m_qi_cost.c_str());

            // using warning message instead
            warning_msg("invalid cost function '%s', switching to default one", m_params.m_qi_cost.c_str());
            // Trying again with default function
            VERIFY(m_parser.parse_string("(+ weight generation)", m_cost_function));
        }
        if (!m_parser.parse_string(m_params.m_qi_new_gen.c_str(), m_new_gen_function)) {
            // See comment above
            // throw default_exception("invalid new-gen function %s", m_params.m_qi_new_gen.c_str());
            warning_msg("invalid new_gen function '%s', switching to default one", m_params.m_qi_new_gen.c_str());
            VERIFY(m_parser.parse_string("cost", m_new_gen_function));
        }
        m_eager_cost_threshold = m_params.m_qi_eager_threshold;
    }

    void qi_queue::init_parser_vars() {
#define COST 14
        m_parser.add_var("cost");
#define MIN_TOP_GENERATION 13
        m_parser.add_var("min_top_generation");
#define MAX_TOP_GENERATION 12
        m_parser.add_var("max_top_generation");
#define INSTANCES 11
        m_parser.add_var("instances");
#define SIZE 10
        m_parser.add_var("size");
#define DEPTH 9
        m_parser.add_var("depth");
#define GENERATION 8
        m_parser.add_var("generation");
#define QUANT_GENERATION 7
        m_parser.add_var("quant_generation");
#define WEIGHT 6
        m_parser.add_var("weight");
#define VARS 5
        m_parser.add_var("vars");
#define PATTERN_WIDTH 4
        m_parser.add_var("pattern_width");
#define TOTAL_INSTANCES 3
        m_parser.add_var("total_instances");
#define SCOPE 2
        m_parser.add_var("scope");
#define NESTED_QUANTIFIERS 1
        m_parser.add_var("nested_quantifiers");
#define CS_FACTOR 0
        m_parser.add_var("cs_factor");
    }

    q::quantifier_stat * qi_queue::set_values(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation, float cost) {
        q::quantifier_stat * stat     = m_qm.get_stat(q);
        m_vals[COST]               = cost;
        m_vals[MIN_TOP_GENERATION] = static_cast<float>(min_top_generation);
        m_vals[MAX_TOP_GENERATION] = static_cast<float>(max_top_generation);
        m_vals[INSTANCES]          = static_cast<float>(stat->get_num_instances_curr_branch());
        m_vals[SIZE]               = static_cast<float>(stat->get_size());
        m_vals[DEPTH]              = static_cast<float>(stat->get_depth());
        m_vals[GENERATION]         = static_cast<float>(generation);
        m_vals[QUANT_GENERATION]   = static_cast<float>(stat->get_generation());
        m_vals[WEIGHT]             = static_cast<float>(q->get_weight());
        m_vals[VARS]               = static_cast<float>(q->get_num_decls());
        m_vals[PATTERN_WIDTH]      = pat ? static_cast<float>(pat->get_num_args()) : 1.0f;
        m_vals[TOTAL_INSTANCES]    = static_cast<float>(stat->get_num_instances_curr_search());
        m_vals[SCOPE]              = static_cast<float>(m_context.get_scope_level());
        m_vals[NESTED_QUANTIFIERS] = static_cast<float>(stat->get_num_nested_quantifiers());
        m_vals[CS_FACTOR]          = static_cast<float>(stat->get_case_split_factor());
        TRACE(qi_queue_detail, for (unsigned i = 0; i < m_vals.size(); ++i) { tout << m_vals[i] << " "; } tout << "\n";);
        return stat;
    }

    float qi_queue::get_cost(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation) {
        q::quantifier_stat * stat = set_values(q, pat, generation, min_top_generation, max_top_generation, 0);
        float r = m_evaluator(m_cost_function, m_vals.size(), m_vals.data());
        stat->update_max_cost(r);
        return r;
    }

    unsigned qi_queue::get_new_gen(quantifier * q, unsigned generation, float cost) {
        // max_top_generation and min_top_generation are not available for computing inc_gen
        set_values(q, nullptr, generation, 0, 0, cost);
        float r = m_evaluator(m_new_gen_function, m_vals.size(), m_vals.data());
        if (q->get_weight() > 0 || r > 0)
            return static_cast<unsigned>(r);
        return std::max(generation + 1, static_cast<unsigned>(r));
    }

    void qi_queue::insert(fingerprint * f, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation,
                          ptr_vector<enode> const * gen_enodes) {
        quantifier * q         = static_cast<quantifier*>(f->get_data());
        cost_args cargs        = { pat, min_top_generation, max_top_generation };
        float cost             = get_cost(q, generation, cargs);
        TRACE(qi_queue_detail,
              tout << "new instance of " << q->get_qid() << ", weight " << q->get_weight()
              << ", generation: " << generation << ", scope_level: " << m_context.get_scope_level() << ", cost: " << cost << "\n";
              for (unsigned i = 0; i < f->get_num_args(); ++i) {
                  tout << "#" << f->get_arg(i)->get_expr_id() << " d:" << get_depth(f->get_arg(i)->get_expr()) << " ";
              }
              tout << "\n";);
        TRACE(new_entries_bug, tout << "[qi:insert]\n";);
        m_new_entries.push_back(entry(f, cost, generation));
        if (gen_enodes)
            add_record(m_new_entries.back(), cargs, *gen_enodes);
    }

    /**
       \brief Record the generation provenance of a match found by the MAM: the matched enodes
       the match generation was computed from, and the bindings (the fingerprint's arguments).
    */
    void qi_queue::add_record(entry & ent, cost_args const & cargs, ptr_vector<enode> const & gen_enodes) {
        quantifier * q = static_cast<quantifier*>(ent.m_qb->get_data());
        unsigned generation = ent.m_generation;
        // The quantifier's own generation is a floor that no enode can lower.
        unsigned floor = m_qm.get_generation(q);
        if (generation <= floor)
            return;
        unsigned begin = m_record_enodes.size();
        auto add = [&](enode * n) {
            if (m_context.get_generation(n) <= floor)
                return;
            for (unsigned i = begin; i < m_record_enodes.size(); ++i)
                if (m_record_enodes[i] == n)
                    return;
            m_record_enodes.push_back(n);
        };
        for (enode * n : gen_enodes)
            add(n);
        for (unsigned i = 0; i < ent.m_qb->get_num_args(); ++i)
            add(ent.m_qb->get_arg(i));
        if (m_record_enodes.size() == begin)
            return;
        unsigned rid = m_records.size();
        match_record r;
        r.m_qb                 = ent.m_qb;
        r.m_cost_args          = cargs;
        r.m_generation         = generation;
        r.m_floor              = floor;
        r.m_enodes_begin       = begin;
        r.m_num_enodes         = m_record_enodes.size() - begin;
        r.m_num_indexed        = 0;
        r.m_entry_idx          = m_new_entries.size() - 1;
        m_records.push_back(r);
        ent.m_record = rid;
        index_dominators(rid);
    }

    /**
       \brief Add the enodes of the record that have the match generation to the index, and
       move them to the indexed prefix of the record's enodes.
    */
    void qi_queue::index_dominators(unsigned rid) {
        match_record & r = m_records[rid];
        enode ** ns = m_record_enodes.data() + r.m_enodes_begin;
        for (unsigned i = r.m_num_indexed; i < r.m_num_enodes; ++i) {
            enode * n = ns[i];
            if (m_context.get_generation(n) != r.m_generation)
                continue;
            std::swap(ns[i], ns[r.m_num_indexed++]);
            index_record(n, rid);
        }
    }

    void qi_queue::index_record(enode * n, unsigned rid) {
        n->get_dominated_records().push_back(rid);
        m_index_trail.push_back({n, rid});
    }

    /**
       \brief Remove the index entries of the records at or above records_lim, which are popped.
       All of them were added after index_trail_lim. Entries of the remaining records that were
       added since then stay in the index and on the trail, because the records keep their
       lowered generations and indexed enodes.
       The enodes of the popped records are still alive: the context pops the quantifier
       manager before it deletes the enodes of the popped scopes.
    */
    void qi_queue::pop_index(unsigned index_trail_lim, unsigned records_lim) {
        unsigned j = index_trail_lim;
        for (unsigned i = m_index_trail.size(); i-- > index_trail_lim; ) {
            auto [n, rid] = m_index_trail[i];
            if (rid < records_lim)
                continue;
            // Entries are appended, so the popped ones are near the end of the list.
            unsigned_vector & recs = n->get_dominated_records();
            unsigned k = recs.size();
            while (recs[--k] != rid)
                ;
            recs[k] = recs.back();
            recs.pop_back();
        }
        for (unsigned i = index_trail_lim; i < m_index_trail.size(); ++i)
            if (m_index_trail[i].second < records_lim)
                m_index_trail[j++] = m_index_trail[i];
        m_index_trail.shrink(j);
    }

    /**
       \brief The generation of the given enodes dropped. Lower the generation of the matches
       they dominate.
    */
    void qi_queue::generations_lowered_eh(ptr_vector<enode> const & lowered) {
        for (enode * n : lowered)
            lower_records_of(n);
    }

    void qi_queue::lower_records_of(enode * n) {
        // Lowering may add index entries, also to this enode's list, so the records are
        // collected first.
        m_to_lower.reset();
        m_to_lower.append(n->get_dominated_records());
        for (unsigned rid : m_to_lower)
            lower_record(rid);
    }

    void qi_queue::lower_record(unsigned rid) {
        match_record & r = m_records[rid];
        if (r.m_state == DROPPED || r.m_generation <= r.m_floor)
            return;
        enode * const * ns = m_record_enodes.data() + r.m_enodes_begin;
        // Only an indexed enode can have dropped below the match generation, so a quick check
        // on them avoids the full scan when nothing changed.
        bool dropped = false;
        for (unsigned i = 0; i < r.m_num_indexed && !dropped; ++i)
            dropped = m_context.get_generation(ns[i]) < r.m_generation;
        if (!dropped)
            return;
        unsigned generation = r.m_floor;
        for (unsigned i = 0; i < r.m_num_enodes; ++i)
            generation = std::max(generation, m_context.get_generation(ns[i]));
        if (generation >= r.m_generation)
            return;
        r.m_generation = generation;
        m_stats.m_num_lowered_matches++;
        index_dominators(rid);

        quantifier * q = static_cast<quantifier*>(r.m_qb->get_data());
        // !TODO: the top generations in m_cost_args are stale, see qi_queue::cost_args.
        float cost = get_cost(q, generation, r.m_cost_args);
        TRACE(qi_queue, tout << "lowered match of " << q->get_qid() << " to generation " << generation << ", cost " << cost << "\n";);
        switch (r.m_state) {
        case NEW_ENTRY: {
            entry & e = m_new_entries[r.m_entry_idx];
            e.m_cost = cost;
            e.m_generation = generation;
            break;
        }
        case DELAYED_ENTRY: {
            entry & e = m_delayed_entries[r.m_entry_idx];
            e.m_cost = cost;
            e.m_generation = generation;
            if (e.m_instantiated)
                lower_instance(r, q, cost);
            else if (cost <= m_eager_cost_threshold)
                m_promoted.push_back(r.m_entry_idx);
            break;
        }
        case INSTANTIATED:
            lower_instance(r, q, cost);
            break;
        case DROPPED:
            break;
        }
    }

    /**
       \brief The match of an instance that was already internalized got a lower generation.
       Lower the generation of the instance's terms instead of adding it again.
    */
    void qi_queue::lower_instance(match_record & r, quantifier * q, float cost) {
        if (!r.m_instance)
            return;
        unsigned gen = get_new_gen(q, r.m_generation, cost);
        if (gen >= r.m_instance_generation)
            return;
        r.m_instance_generation = gen;
        m_stats.m_num_lowered_instances++;
        m_context.lower_instance_generation(r.m_instance, gen);
    }

    void qi_queue::drop_new_entries() {
        for (entry const & e : m_new_entries)
            if (e.m_record < m_records.size() && m_records[e.m_record].m_state == NEW_ENTRY)
                m_records[e.m_record].m_state = DROPPED;
    }

    /**
       \brief Put the delayed entries whose cost dropped to the eager threshold, because their
       match generation was lowered, back in the queue of new entries. The delayed entry is
       marked as instantiated, so that final_check_eh does not instantiate it again; popping
       the scope unmarks it, like the new entries are dropped.
    */
    void qi_queue::requeue_promoted() {
        for (unsigned i : m_promoted) {
            if (i >= m_delayed_entries.size())
                continue;
            entry & e = m_delayed_entries[i];
            if (e.m_instantiated || e.m_cost > m_eager_cost_threshold)
                continue;
            m_new_entries.push_back(e);
            e.m_instantiated = true;
            m_instantiated_trail.push_back(i);
            if (e.m_record != UINT_MAX) {
                m_records[e.m_record].m_state = NEW_ENTRY;
                m_records[e.m_record].m_entry_idx = m_new_entries.size() - 1;
            }
            m_stats.m_num_promoted_instances++;
        }
        m_promoted.reset();
    }

    void qi_queue::instantiate() {
        // Promotions found while instantiating are requeued by the next call (see has_work):
        // m_new_entries cannot grow while it is traversed.
        requeue_promoted();
        unsigned since_last_check = 0;
        for (entry & curr : m_new_entries) {
            if (m_context.get_cancel_flag()) {
                break;
            }
            if (m_stats.m_num_instances > m_params.m_qi_max_instances) {
                m_context.set_reason_unknown("maximum number of quantifier instances was reached");
                m_context.set_internal_completed();
                break;
            }
            fingerprint * f    = curr.m_qb;
            quantifier * qa    = static_cast<quantifier*>(f->get_data());

            if (curr.m_cost <= m_eager_cost_threshold) {
                if (curr.m_record != UINT_MAX)
                    m_records[curr.m_record].m_state = INSTANTIATED;
                instantiate(curr);
            }
            else if (m_params.m_qi_promote_unsat && m_checker.is_unsat(qa->get_expr(), f->get_num_args(), f->get_args())) {
                // do not delay instances that produce a conflict.
                TRACE(qi_unsat, tout << "promoting instance that produces a conflict\n" << mk_pp(qa, m) << "\n";);
                if (curr.m_record != UINT_MAX)
                    m_records[curr.m_record].m_state = INSTANTIATED;
                instantiate(curr);
            }
            else {
                TRACE(qi_queue, tout << "delaying quantifier instantiation... " << f << "\n" << mk_pp(qa, m) << "\ncost: " << curr.m_cost << "\n";);
                if (curr.m_record != UINT_MAX) {
                    m_records[curr.m_record].m_state = DELAYED_ENTRY;
                    m_records[curr.m_record].m_entry_idx = m_delayed_entries.size();
                }
                m_delayed_entries.push_back(curr);
            }

            // Periodically check if we didn't run out of time/memory.
            if (since_last_check++ > 100) {
                if (m_context.resource_limits_exceeded()) {
                    break;
                }
                since_last_check = 0;
            }
        }
        drop_new_entries();
        m_new_entries.reset();
        TRACE(new_entries_bug, tout << "[qi:instantiate]\n";);
    }

    void qi_queue::display_instance_profile(fingerprint * f, quantifier * q, unsigned num_bindings, enode * const * bindings, unsigned proof_id, unsigned generation) {
        if (m.has_trace_stream()) {
            m.trace_stream() << "[instance] " << f->get_data_hash();
            if (m.proofs_enabled())
                m.trace_stream() << " #" << proof_id;
            m.trace_stream() << " ; " << generation;
            m.trace_stream() << "\n";
        }
    }

    void qi_queue::instantiate(entry & ent) {
        // set temporary flag to enable quantifier-specific tracing in within smt_internalizer.
        flet<bool> _coming_from_quant(m_context.m_coming_from_quant, true);

        fingerprint * f          = ent.m_qb;
        quantifier * q           = static_cast<quantifier*>(f->get_data());
        unsigned generation      = ent.m_generation;
        unsigned num_bindings    = f->get_num_args();
        enode * const * bindings = f->get_args();

        ent.m_instantiated = true;
        match_record * rec = ent.m_record < m_records.size() ? &m_records[ent.m_record] : nullptr;
        if (rec)
            rec->m_instance = nullptr;
                
        TRACE(qi_queue_profile, tout << q->get_qid() << ", gen: " << generation << " " << *f << " cost: " << ent.m_cost << "\n";);

        q::quantifier_stat * stat = m_qm.get_stat(q);

        if (m_checker.is_sat(q->get_expr(), num_bindings, bindings)) {
            TRACE(checker, tout << "instance already satisfied\n";);
            // we log the "dummy" instantiations separately from "instance"
            STRACE(dummy, tout << "### " << static_cast<void*>(f) <<", " << q->get_qid() << "\n";);
            STRACE(dummy, tout << "Instance already satisfied (dummy)\n";);
            // a dummy instantiation is still an instantiation.
            // in this way smt.qi.profile=true coincides with the axiom profiler
            stat->inc_num_instances_checker_sat();
            return;
        }

        STRACE(instance, tout << "### " << static_cast<void*>(f) <<", " << q->get_qid()  << "\n";);

        auto* ebindings = m_subst(q, num_bindings);
        for (unsigned i = 0; i < num_bindings; ++i)
            ebindings[i] = bindings[i]->get_expr();
        expr_ref instance = m_subst();


        TRACE(qi_queue, tout << "new instance:\n" << mk_pp(instance, m) << "\n";);
        expr_ref  s_instance(m);
        proof_ref pr(m);
        m_context.get_rewriter()(instance, s_instance, pr);

        TRACE(qi_queue_bug, tout << "new instance after simplification:\n" << s_instance << "\n";);
        if (m.is_true(s_instance)) {
            STRACE(instance, tout <<  "Instance reduced to true\n";);
            stat -> inc_num_instances_simplify_true();
            if (m.has_trace_stream()) {
                display_instance_profile(f, q, num_bindings, bindings, pr ? pr->get_id() : 0, generation);
                m.trace_stream() << "[end-of-instance]\n";
            }

            return;
        }
#if 0
        std::cout << "instantiate\n";
        enode_vector _bindings(num_bindings, bindings);
        for (auto * b : _bindings)
            std::cout << mk_pp(b->get_expr(), m) << " ";
        std::cout << "\n";
        std::cout << mk_pp(q, m) << "\n";
        std::cout << "instance\n";
        std::cout << instance << "\n";
#endif
   
        TRACE(qi_queue, tout << "simplified instance:\n" << s_instance << "\n";);
        stat->inc_num_instances();
        if (stat->get_num_instances() % m_params.m_qi_profile_freq == 0) {
            m_qm.display_stats(verbose_stream(), q);
        }

        if (m_on_binding && !m_on_binding(q, instance)) {
            verbose_stream() << "qi_queue: on_binding returned false, skipping instance.\n";
            return;
        }
        expr_ref lemma(m);
        if (m.is_or(s_instance)) {
            ptr_vector<expr> args;
            args.push_back(m.mk_not(q));
            args.append(to_app(s_instance)->get_num_args(), to_app(s_instance)->get_args());
            lemma = m.mk_or(args);
        }
        else if (m.is_false(s_instance)) {
            lemma = m.mk_not(q);
        }
        else if (m.is_true(s_instance)) {
            lemma = s_instance;
        }
        else {
            lemma = m.mk_or(m.mk_not(q), s_instance);
        }
        m_instances.push_back(lemma);
        proof_ref pr1(m);
        unsigned proof_id = 0;
        if (m.proofs_enabled()) {
            expr_ref_vector bindings_e(m);
            for (unsigned i = 0; i < num_bindings; ++i) {
                bindings_e.push_back(bindings[i]->get_expr());
            }
            app * bare_lemma    = m.mk_or(m.mk_not(q), instance);
            proof * qi_pr       = m.mk_quant_inst(bare_lemma, num_bindings, bindings_e.data());
            proof_id            = qi_pr->get_id();
            if (bare_lemma == lemma) {
                pr1             = qi_pr;
            }
            else if (instance == s_instance) {
                proof * rw      = m.mk_rewrite(bare_lemma, lemma);
                pr1             = m.mk_modus_ponens(qi_pr, rw);
            }
            else {
                app * bare_s_lemma  = m.mk_or(m.mk_not(q), s_instance);
                proof * prs[1]      = { pr.get() };
                proof * cg          = m.mk_congruence(bare_lemma, bare_s_lemma, 1, prs);
                proof * rw          = m.mk_rewrite(bare_s_lemma, lemma);
                proof * tr          = m.mk_transitivity(cg, rw);
                pr1                 = m.mk_modus_ponens(qi_pr, tr);
            }
            m_instances.push_back(pr1);
        }
        else if (m_context.clause_proof_active()) {
            expr_ref_vector bindings_e(m), args(m);
            arith_util a(m);
            expr_ref gen(a.mk_int(generation), m);
            expr* gens[1] = { gen.get() };
            for (unsigned i = 0; i < num_bindings; ++i) 
                bindings_e.push_back(bindings[i]->get_expr());
            args.push_back(q);
            args.push_back(mk_not(m, instance));
            args.push_back(m.mk_app(symbol("bind"), num_bindings, bindings_e.data(), m.mk_proof_sort()));
            args.push_back(m.mk_app(symbol("gen"), 1, gens, m.mk_proof_sort()));
            pr1 = m.mk_app(symbol("inst"), args.size(), args.data(), m.mk_proof_sort());
            m_instances.push_back(pr1);            
        }
        TRACE(qi_queue, tout << mk_pp(lemma, m) << "\n#" << lemma->get_id() << ":=\n" << mk_ll_pp(lemma, m););
        m_stats.m_num_instances++;
        unsigned gen = get_new_gen(q, generation, ent.m_cost);
        display_instance_profile(f, q, num_bindings, bindings, proof_id, gen);
        if (rec) {
            // Set before internalizing: internalizing may lower this match's own generation.
            rec->m_instance = lemma;
            rec->m_instance_generation = gen;
        }
        m_context.internalize_instance(lemma, pr1, gen);
        TRACE_CODE({
            static unsigned num_useless = 0;
            if (m.is_or(lemma)) {
                app * n = to_app(lemma);
                bool has_unassigned = false;
                expr * true_child = 0;
                for (unsigned i = 0; i < n->get_num_args(); ++i) {
                    expr * arg = n->get_arg(i);
                    switch(m_context.get_assignment(arg)) {
                    case l_undef: has_unassigned = true; break;
                    case l_true:  true_child = arg; break;
                    default:
                        break;
                    }
                }
                if (true_child && has_unassigned) {
                    TRACE(qi_queue_profile_detail, tout << "missed:\n" << mk_ll_pp(s_instance, m) << "\n#" << true_child->get_id() << "\n";);
                    num_useless++;
                    if (num_useless % 10 == 0) {
                        TRACE(qi_queue_profile, tout << "num useless: " << num_useless << "\n";);
                    }
                }
            }
        });

        if (m.has_trace_stream())
            m.trace_stream() << "[end-of-instance]\n";

    }

    void qi_queue::push_scope() {
        TRACE(new_entries_bug, tout << "[qi:push-scope]\n";);
        m_scopes.push_back(scope());
        SASSERT(m_context.inconsistent() || m_new_entries.empty());
        scope & s = m_scopes.back();
        s.m_delayed_entries_lim    = m_delayed_entries.size();
        s.m_instances_lim          = m_instances.size();
        s.m_instantiated_trail_lim = m_instantiated_trail.size();
        s.m_records_lim            = m_records.size();
        s.m_record_enodes_lim      = m_record_enodes.size();
        s.m_index_trail_lim        = m_index_trail.size();
    }

    void qi_queue::pop_scope(unsigned num_scopes) {
        unsigned new_lvl    = m_scopes.size() - num_scopes;
        scope & s           = m_scopes[new_lvl];
        unsigned old_sz     = s.m_instantiated_trail_lim;
        unsigned sz         = m_instantiated_trail.size();
        for (unsigned i = old_sz; i < sz; ++i)
            m_delayed_entries[m_instantiated_trail[i]].m_instantiated = false;
        m_instantiated_trail.shrink(old_sz);
        m_delayed_entries.shrink(s.m_delayed_entries_lim);
        m_instances.shrink(s.m_instances_lim);
        drop_new_entries();
        m_new_entries.reset();
        m_promoted.reset();
        pop_index(s.m_index_trail_lim, s.m_records_lim);
        m_records.shrink(s.m_records_lim);
        m_record_enodes.shrink(s.m_record_enodes_lim);
        m_scopes.shrink(new_lvl);
        TRACE(new_entries_bug, tout << "[qi:pop-scope]\n";);
    }

    void qi_queue::reset() {
        m_new_entries.reset();
        m_promoted.reset();
        m_records.reset();
        m_record_enodes.reset();
        for (auto const & [n, rid] : m_index_trail)
            n->get_dominated_records().reset();
        m_index_trail.reset();
        m_delayed_entries.reset();
        m_instances.reset();
        m_scopes.reset();
    }

    void qi_queue::init_search_eh() {
        m_subst.reset();
        drop_new_entries();
        m_new_entries.reset();
    }

    bool qi_queue::final_check_eh() {
        TRACE(qi_queue, display_delayed_instances_stats(tout); tout << "lazy threshold: " << m_params.m_qi_lazy_threshold
              << ", scope_level: " << m_context.get_scope_level() << "\n";);

        if (m_params.m_qi_conservative_final_check) {
            bool  init = false;
            float min_cost = 0.0;
            unsigned sz = m_delayed_entries.size();
            for (unsigned i = 0; i < sz; ++i) {
                entry & e       = m_delayed_entries[i];
                TRACE(qi_queue, tout << e.m_qb << ", cost: " << e.m_cost << ", instantiated: " << e.m_instantiated << "\n";);
                if (!e.m_instantiated && e.m_cost <= m_params.m_qi_lazy_threshold && (!init || e.m_cost < min_cost)) {
                    init = true;
                    min_cost = e.m_cost;
                }
            }
            TRACE(qi_queue_min_cost, tout << "min_cost: " << min_cost << ", scope_level: " << m_context.get_scope_level() << "\n";);
            bool result = true;
            for (unsigned i = 0; i < sz; ++i) {
                entry & e       = m_delayed_entries[i];
                TRACE(qi_queue, tout << e.m_qb << ", cost: " << e.m_cost << " min-cost: " << min_cost << ", instantiated: " << e.m_instantiated << "\n";);
                if (!e.m_instantiated && e.m_cost <= min_cost) {
                    TRACE(qi_queue,
                          tout << "lazy quantifier instantiation...\n" << mk_pp(static_cast<quantifier*>(e.m_qb->get_data()), m) << "\ncost: " << e.m_cost << "\n";);
                    result             = false;
                    m_instantiated_trail.push_back(i);
                    m_stats.m_num_lazy_instances++;
                    instantiate(e);
                }
            }
            return result;
        }

        bool result = true;
        for (unsigned i = 0; i < m_delayed_entries.size(); ++i) {
            entry & e       = m_delayed_entries[i];
            TRACE(qi_queue, tout << e.m_qb << ", cost: " << e.m_cost << ", instantiated: " << e.m_instantiated << "\n";);
            if (!e.m_instantiated && e.m_cost <= m_params.m_qi_lazy_threshold)  {
                TRACE(qi_queue,
                      tout << "lazy quantifier instantiation...\n" << mk_pp(static_cast<quantifier*>(e.m_qb->get_data()), m) << "\ncost: " << e.m_cost << "\n";);
                result             = false;
                m_instantiated_trail.push_back(i);
                m_stats.m_num_lazy_instances++;
                instantiate(e);
            }
        }
        return result;
    }

    struct delayed_qa_info {
        unsigned m_num;
        float    m_min_cost;
        float    m_max_cost;
        delayed_qa_info():m_num(0), m_min_cost(0.0f), m_max_cost(0.0f) {}
    };

    void qi_queue::display_delayed_instances_stats(std::ostream & out) const {
        obj_map<quantifier, delayed_qa_info> qa2info;
        ptr_vector<quantifier> qas;
        for (entry const & e : m_delayed_entries) {
            if (e.m_instantiated)
                continue;
            quantifier * qa = static_cast<quantifier*>(e.m_qb->get_data());
            delayed_qa_info info;
            if (qa2info.find(qa, info)) {
                info.m_num++;
                info.m_min_cost = std::min(info.m_min_cost, e.m_cost);
                info.m_max_cost = std::min(info.m_max_cost, e.m_cost);
            }
            else {
                qas.push_back(qa);
                info.m_num      = 1;
                info.m_min_cost = e.m_cost;
                info.m_max_cost = e.m_cost;
            }
            qa2info.insert(qa, info);
        }
        for (quantifier * qa : qas) {
            delayed_qa_info info;
            qa2info.find(qa, info);
            out << qa->get_qid() << ": " << info.m_num << " [" << info.m_min_cost << ", " << info.m_max_cost << "]\n";
        }
    }

    void qi_queue::get_min_max_costs(float & min, float & max) const {
        min = 0.0f;
        max = 0.0f;
        bool found = false;
        for (unsigned i = 0; i < m_delayed_entries.size(); ++i) {
            if (!m_delayed_entries[i].m_instantiated) {
                float c = m_delayed_entries[i].m_cost;
                if (found) {
                    min = std::min(min, c);
                    max = std::max(max, c);
                }
                else {
                    found = true;
                    min = c;
                    max = c;
                }
            }
        }
    }

    void qi_queue::collect_statistics(::statistics & st) const {
        st.update("quant instantiations", m_stats.m_num_instances);
        st.update("lazy quant instantiations", m_stats.m_num_lazy_instances);
        st.update("lowered matches", m_stats.m_num_lowered_matches);
        st.update("match records", m_records.size());
        st.update("lowered instances", m_stats.m_num_lowered_instances);
        st.update("promoted quant instantiations", m_stats.m_num_promoted_instances);
        st.update("missed quant instantiations", m_delayed_entries.size());
        float min, max;
        get_min_max_costs(min, max);
        st.update("min missed qa cost", min);
        st.update("max missed qa cost", max);
#if 0
        if (m_params.m_qi_profile) {
            out << "missed/delayed quantifier instances:\n";
            display_delayed_instances_stats(out);
        }
#endif
    }

};

