/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    qi_queue.h

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2008-06-15.

Revision History:

--*/
#pragma once

#include "ast/ast.h"
#include "ast/quantifier_stat.h"
#include "ast/rewriter/cached_var_subst.h"
#include "parsers/util/cost_parser.h"
#include "smt/smt_checker.h"
#include "smt/smt_quantifier.h"
#include "smt/fingerprints.h"
#include "params/qi_params.h"
#include "ast/cost_evaluator.h"
#include "util/statistics.h"
#include "tactic/user_propagator_base.h"

namespace smt {
    class context;

    struct qi_queue_stats {
        unsigned m_num_instances, m_num_lazy_instances;
        unsigned m_num_lowered_matches, m_num_lowered_instances, m_num_promoted_instances;
        void reset() { memset(this, 0, sizeof(qi_queue_stats)); }
        qi_queue_stats() { reset(); }
    };

    class qi_queue {
        quantifier_manager &          m_qm;
        context &                     m_context;
        ast_manager &                 m;
        qi_params &                   m_params;
        qi_queue_stats                m_stats;
        checker                       m_checker;
        expr_ref                      m_cost_function;
        expr_ref                      m_new_gen_function;
        cost_parser                   m_parser;
        cost_evaluator                m_evaluator;
        cached_var_subst              m_subst;
        svector<float>                m_vals;
        double                        m_eager_cost_threshold = 0;
        std::function<bool(quantifier*,expr*)> m_on_binding;
        struct entry {
            fingerprint * m_qb;
            float         m_cost;
            unsigned      m_generation:31;
            unsigned      m_instantiated:1;
            unsigned      m_record = UINT_MAX; // index in m_records, or UINT_MAX
            entry(fingerprint * f, float c, unsigned g):m_qb(f), m_cost(c), m_generation(g), m_instantiated(false) {}
        };

        /**
           \brief The generation provenance of a match found by the MAM.

           The match generation is the largest generation among the match's enodes, and at least
           the generation of the quantifier (the floor). The record stores the enodes whose
           generation is above the floor; the others can never matter. Only the dominators, the
           enodes whose generation equals the match generation, are in the index. When one of
           them drops, the match generation is recomputed from all stored enodes, and the enodes
           that now dominate are added to the index.

           Records follow the scopes of the queue. Generations are not restored on backtracking,
           so a lowered record keeps its lower generation.
        */
        enum record_state { NEW_ENTRY, DELAYED_ENTRY, INSTANTIATED, DROPPED };
        /**
           \brief The inputs of the cost function of a match other than its generation and the
           quantifier, as the MAM reported them. A record keeps them to recompute the cost when
           the match generation is lowered; they are not updated themselves.
        */
        struct cost_args {
            app *         m_pat;
            // !TODO: the top generations are the generations of the pattern instances at match
            // time and are not recomputed when the match is lowered. They can only be too high,
            // so a cost function that reads min_top_generation or max_top_generation gets an
            // upper bound of the cost after lowering. Recomputing them needs the pattern
            // instances (mam.cpp, m_pattern_instances) to be stored in the record.
            unsigned      m_min_top_generation;
            unsigned      m_max_top_generation;
        };
        struct match_record {
            fingerprint * m_qb;
            cost_args     m_cost_args;
            unsigned      m_generation;
            unsigned      m_floor;
            unsigned      m_enodes_begin;         // in m_record_enodes
            unsigned      m_num_enodes;
            unsigned      m_num_indexed;          // the first m_num_indexed enodes are in the index
            record_state  m_state = NEW_ENTRY;
            unsigned      m_entry_idx;            // in m_new_entries or m_delayed_entries, depending on m_state
            expr *        m_instance = nullptr;   // the lemma, if it was instantiated and internalized
            unsigned      m_instance_generation = 0;
        };
        svector<match_record>         m_records;
        ptr_vector<enode>             m_record_enodes;
        // (enode, record) of every entry added to the enodes' lists of dominated records
        // (enode::get_dominated_records), in order. Popping a scope removes the entries of the
        // popped records.
        svector<std::pair<enode *, unsigned>> m_index_trail;
        unsigned_vector               m_to_lower;  // temporary, used in lower_records_of
        unsigned_vector               m_promoted;  // delayed entries whose cost dropped to the eager threshold, to requeue
        svector<entry>                m_new_entries;
        svector<entry>                m_delayed_entries;
        expr_ref_vector               m_instances;
        unsigned_vector               m_instantiated_trail;
        struct scope {
            unsigned   m_delayed_entries_lim;
            unsigned   m_instances_lim;
            unsigned   m_instantiated_trail_lim;
            unsigned   m_records_lim;
            unsigned   m_record_enodes_lim;
            unsigned   m_index_trail_lim;
        };
        svector<scope>                m_scopes;

        void init_parser_vars();
        q::quantifier_stat * set_values(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation, float cost);
        float get_cost(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation);
        float get_cost(quantifier * q, unsigned generation, cost_args const & cargs) {
            return get_cost(q, cargs.m_pat, generation, cargs.m_min_top_generation, cargs.m_max_top_generation);
        }
        unsigned get_new_gen(quantifier * q, unsigned generation, float cost);
        void instantiate(entry & ent);
        void add_record(entry & ent, cost_args const & cargs, ptr_vector<enode> const & gen_enodes);
        void index_record(enode * n, unsigned rid);
        void pop_index(unsigned index_trail_lim, unsigned records_lim);
        void index_dominators(unsigned rid);
        void lower_records_of(enode * n);
        void lower_record(unsigned rid);
        void lower_instance(match_record & r, quantifier * q, float cost);
        void drop_new_entries();
        void requeue_promoted();
        void get_min_max_costs(float & min, float & max) const;
        void display_instance_profile(fingerprint * f, quantifier * q, unsigned num_bindings, enode * const * bindings, unsigned proof_id, unsigned generation);

    public:
        qi_queue(quantifier_manager & qm, context & ctx, qi_params & params);
        void setup();
        /**
           \brief Insert a new quantifier in the queue, f contains the quantifier and bindings.
           f->get_data() is the quantifier.
        */
        void insert(fingerprint * f, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation,
                    ptr_vector<enode> const * gen_enodes = nullptr);
        void instantiate();
        bool has_work() const { return !m_new_entries.empty() || !m_promoted.empty(); }
        void generations_lowered_eh(ptr_vector<enode> const & lowered);
        void init_search_eh();
        bool final_check_eh();
        void push_scope();
        void pop_scope(unsigned num_scopes);
        void reset();
        void display_delayed_instances_stats(std::ostream & out) const;
        void collect_statistics(::statistics & st) const;
        void register_on_binding(std::function<bool(quantifier* q, expr* e)> & on_binding) {
            m_on_binding = on_binding;
        }
    };
};


