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
        struct match_record {
            fingerprint * m_qb;
            app *         m_pat;
            unsigned      m_stamp;
            unsigned      m_generation;
            unsigned      m_floor;
            unsigned      m_min_top_generation;
            unsigned      m_max_top_generation;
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
        unsigned                      m_max_record_enodes = 0;
        // owner id of an enode -> (record, stamp) of the records it dominates. Entries whose
        // record was popped are recognized by the stamp and removed lazily.
        vector<svector<std::pair<unsigned, unsigned>>> m_dominated_records;
        unsigned                      m_record_stamp = 0;
        unsigned_vector               m_to_lower;  // temporary, used in lower_records_of
        unsigned_vector               m_promoted;  // delayed entries whose cost dropped to the eager threshold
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
        };
        svector<scope>                m_scopes;

        void init_parser_vars();
        q::quantifier_stat * set_values(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation, float cost);
        float get_cost(quantifier * q, app * pat, unsigned generation, unsigned min_top_generation, unsigned max_top_generation);
        unsigned get_new_gen(quantifier * q, unsigned generation, float cost);
        void instantiate(entry & ent);
        void add_record(entry & ent, app * pat, unsigned min_top_generation, unsigned max_top_generation,
                        ptr_vector<enode> const & gen_enodes);
        void index_record(enode * n, unsigned rid);
        void index_dominators(unsigned rid);
        void lower_records_of(unsigned owner_id);
        void lower_record(unsigned rid);
        void lower_instance(match_record & r, quantifier * q, float cost);
        void drop_new_entries();
        void instantiate_promoted();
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


