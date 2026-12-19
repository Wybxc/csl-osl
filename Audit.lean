import CSL
import Lean

/-! Audit all declarations from the actual imported project modules, including
private helpers. The build script separately checks that no source module is
missing from the import closure. -/
open Lean in
run_cmd do
  let h := (← getEnv).header
  let mut total := 0
  for mod in h.moduleNames, data in h.moduleData do
    if (`CSL).isPrefixOf mod then
      IO.println s!"checked-module {mod}"
      for c in data.constants do
        total := total + 1
        let axs ← collectAxioms c.name
        for a in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "unexpected axiom {a} in {c.name}"
  if total == 0 then throwError "no project declarations found"
  IO.println s!"Axiom audit passed on {total} project declarations."

#print axioms CSL.Prog.simulates
#print axioms CSL.Triple.bind
#print axioms CSL.Triple.bounds
#print axioms CSL.Triple.frame

#print axioms CSL.Triple.fiberwise
#print axioms CSL.Triple.readFiber
#print axioms CSL.Triple.common
#print axioms CSL.Triple.independent
#print axioms CSL.Receipt.Service.batch_isolated
#print axioms CSL.Receipt.four_results
#print axioms CSL.Pointer.alloc_no_common
#print axioms CSL.Pointer.dangling_no_common
#print axioms CSL.Pointer.mixed_not_independent
#print axioms CSL.Receipt.always_loses_decision

#print axioms CSL.cut_iff
#print axioms CSL.Requery.same_theory
#print axioms CSL.Requery.client
#print axioms CSL.Requery.switched_fails
#print axioms CSL.Requery.no_public_cut
#print axioms CSL.Requery.total_both
#print axioms CSL.Requery.can_mismatch
#print axioms CSL.replace_before_blind
#print axioms CSL.Triple.independent_of_blind

#print axioms CSL.Triple.branch
#print axioms CSL.coverage_iff
#print axioms CSL.triple_atom_iff
#print axioms CSL.triple_upper_atom_iff
#print axioms CSL.atom_curry
#print axioms CSL.atom_has
#print axioms CSL.upper_atom
#print axioms CSL.lower_atom
#print axioms CSL.lower_upper_atom
#print axioms CSL.plus_iff
#print axioms CSL.fusion_iff_tests
#print axioms CSL.Triple.focusLower
#print axioms CSL.resource_sumOf
#print axioms CSL.resource_fusion
#print axioms CSL.resource_upper_atom
#print axioms CSL.resource_bounds
#print axioms CSL.Receipt.resource_replies
#print axioms CSL.Requery.shared_policy_false_positive
#print axioms CSL.Counterexample.value_frame_fails
#print axioms CSL.Counterexample.unrestricted_frame_fails
#print axioms CSL.Counterexample.mixed_fault
#print axioms CSL.Counterexample.upper_alone_fails
#print axioms CSL.Prog.loop
#print axioms CSL.turn_union
#print axioms CSL.loop_eq
#print axioms CSL.loop_least
#print axioms CSL.loop_progress_iff
#print axioms CSL.Queue.Planner.isolated
#print axioms CSL.Queue.delay_fuel
#print axioms CSL.Queue.no_uniform_fuel
#print axioms CSL.Queue.no_start
#print axioms CSL.Queue.no_schedule
#print axioms CSL.Queue.collective_not_pointwise

#print axioms CSL.Triple.selectRows
#print axioms CSL.Gate.spin_ok
#print axioms CSL.Gate.check_ok
#print axioms CSL.Relay.client
#print axioms CSL.Relay.client_iff
#print axioms CSL.Relay.live_destinations
#print axioms CSL.Relay.first_stack
#print axioms CSL.Relay.replacement_stack
#print axioms CSL.Relay.wrong_split
#print axioms CSL.Relay.premature_read

#print axioms CSL.Counterexample.different_splits
#print axioms CSL.upper_atRow
#print axioms CSL.lower_atRow
#print axioms CSL.resource_plus
#print axioms CSL.resource_empty_post
#print axioms CSL.Triple.rows

#print axioms CSL.Triple.independent_with
#print axioms CSL.Triple.joint_iff_reach
#print axioms CSL.Triple.independent_of_cover
#print axioms CSL.Triple.atom_post_iff
#print axioms CSL.atom_post_iff_tests
#print axioms CSL.atom_post_bind
#print axioms CSL.atom_post_choice
#print axioms CSL.atom_post_sum
#print axioms CSL.sep_sumOf
#print axioms CSL.Triple.independent_sum
#print axioms CSL.Triple.independent_fusion
#print axioms CSL.fusion_by_key
#print axioms CSL.Numbering.joint
#print axioms CSL.Numbering.neither_tight
#print axioms CSL.Numbering.isolated
#print axioms CSL.Numbering.batch
#print axioms CSL.Numbering.two_requests
#print axioms CSL.Numbering.assign_specs
#print axioms CSL.Numbering.no_fixed_aux
#print axioms CSL.Numbering.fuse_numbers
#print axioms CSL.Numbering.separate_fusions_fail
#print axioms CSL.Numbering.copy_post
#print axioms CSL.Numbering.copy_independent
#print axioms CSL.Numbering.copy_not_shared
#print axioms CSL.Triple.alloc_avoids
#print axioms CSL.Scratch.owned
#print axioms CSL.Scratch.compare_owned

#print axioms CSL.pt_address
#print axioms CSL.pt_loc
#print axioms CSL.access_loc
#print axioms CSL.access_invalid
#print axioms CSL.access_missing
#print axioms CSL.Triple.read
#print axioms CSL.Triple.write
#print axioms CSL.Triple.free
#print axioms CSL.Triple.alloc
#print axioms CSL.Triple.readInput
#print axioms CSL.Counterexample.invalid_access
#print axioms CSL.Counterexample.missing_access
#print axioms CSL.Counterexample.read_after_free
#print axioms CSL.Counterexample.invalid_choice
#print axioms CSL.Scratch.compare_invalid
#print axioms CSL.Scratch.fill_cell
#print axioms CSL.Relay.remove_signal
#print axioms CSL.Triple.frame_row

#print axioms CSL.Triple.either_iff_bound
#print axioms CSL.boundedBy_iff_returns
#print axioms CSL.preserves_iff_skip
#print axioms CSL.Triple.while_descent
#print axioms CSL.Queue.Poller.wait
#print axioms CSL.Queue.Poller.replace_parked
#print axioms CSL.Queue.Planner.poller
#print axioms CSL.Queue.Poller.isolated
#print axioms CSL.Queue.blocking_no_step
#print axioms CSL.Queue.blocking_client
#print axioms CSL.Queue.parked_fault
#print axioms CSL.Queue.stalled_timer

#print axioms CSL.HeapLang.Expr.program
#print axioms CSL.HeapLang.Expr.closed
#print axioms CSL.HeapLang.invoke_run
#print axioms CSL.HeapLang.Raw.whileStep_union
#print axioms CSL.HeapLang.Raw.while_least
#print axioms CSL.HeapLang.Raw.while_approximants
#print axioms CSL.HeapLang.while_eq
#print axioms CSL.HeapLang.Generated.rename
#print axioms CSL.HeapLang.Expr.rename
#print axioms CSL.HeapLang.fromInput_rename
#print axioms CSL.HeapLang.withParam_rename
#print axioms CSL.HeapLang.first_offer
#print axioms CSL.HeapLang.no_number
#print axioms CSL.HeapLang.no_bit
#print axioms CSL.HeapLang.no_receipt_number
#print axioms CSL.HeapLang.input_number
#print axioms CSL.HeapLang.Tests.lexical
#print axioms CSL.HeapLang.Tests.store_order
#print axioms CSL.HeapLang.Tests.pair_order
#print axioms CSL.HeapLang.Tests.arithmetic_order
#print axioms CSL.HeapLang.Tests.invalid_if
#print axioms CSL.HeapLang.Tests.invalid_while
#print axioms CSL.HeapLang.Tests.invalid_arith
#print axioms CSL.HeapLang.Tests.later_fault
#print axioms CSL.HeapLang.Tests.mixed_condition
#print axioms CSL.HeapLang.Tests.skip_fault
#print axioms CSL.Drain.eval
#print axioms CSL.Drain.contract
#print axioms CSL.Drain.isolated
#print axioms CSL.Gate.check_core
#print axioms CSL.Receipt.client_eq
#print axioms CSL.Receipt.issue_run
#print axioms CSL.Receipt.buffered_code
#print axioms CSL.Receipt.buffered_independent
#print axioms CSL.Requery.realize
#print axioms CSL.Requery.client_code
#print axioms CSL.Requery.probe_eval
#print axioms CSL.Pointer.scratch_eq
#print axioms CSL.Pointer.owned
#print axioms CSL.Pointer.mixed_common
#print axioms CSL.Queue.scheduled_wait
#print axioms CSL.fusion_by_partial_key
#print axioms CSL.Numbering.unnumbered

#print axioms CSL.loop_pair
#print axioms CSL.Triple.while_two
#print axioms CSL.HeapLang.Raw.while_restored
#print axioms CSL.HeapLang.Raw.while_skip
#print axioms CSL.HeapLang.Tests.mixed_while
#print axioms CSL.Queue.retry_iff
#print axioms CSL.Queue.retry_same
#print axioms CSL.Queue.await_iff
#print axioms CSL.Queue.await_batch
#print axioms CSL.Queue.retry_pair_ready
#print axioms CSL.Queue.retry_can_miss
#print axioms CSL.Queue.retry_stalls
#print axioms CSL.Queue.no_one_call_test
#print axioms CSL.Queue.enroll_isolated
#print axioms CSL.Queue.enroll_buffered

#print axioms CSL.HeapLang.FiniteCover.limit_of_misses
#print axioms CSL.HeapLang.Generated.tracks
#print axioms CSL.HeapLang.finite_cover
#print axioms CSL.HeapLang.finite_answers
#print axioms CSL.HeapLang.finite_progress
#print axioms CSL.HeapLang.uniform_while
#print axioms CSL.HeapLang.finite_choice
#print axioms CSL.HeapLang.chain_atom
#print axioms CSL.HeapLang.chain_hits
#print axioms CSL.HeapLang.chain_exact
#print axioms CSL.Counter.all_timers
#print axioms CSL.Counter.one_test
#print axioms CSL.Counter.no_depth_for_all
#print axioms CSL.Counter.all_balances
#print axioms CSL.Counter.no_depth_for_balances
#print axioms CSL.Counter.no_common_support

#print axioms CSL.select_iff
#print axioms CSL.bind_select_iff
#print axioms CSL.Receipt.client_at
#print axioms CSL.Receipt.pace_full
#print axioms CSL.Receipt.pace_finite
#print axioms CSL.Receipt.Service.delayed_iff
#print axioms CSL.Receipt.Service.finite_numbers
#print axioms CSL.Receipt.Service.finite_slice
#print axioms CSL.Receipt.Service.paced_client
#print axioms CSL.Receipt.Service.full_client
#print axioms CSL.Receipt.lagged_service
#print axioms CSL.Receipt.lagged_only_yes
#print axioms CSL.Receipt.lagged_deadline
#print axioms CSL.Receipt.no_uniform_depth
#print axioms CSL.Receipt.buffered_one
#print axioms CSL.Receipt.buffered_one_client

#print axioms CSL.Triple.atom_post_of_markers
#print axioms CSL.Triple.independent_iff_atom_post
#print axioms CSL.Triple.independent_iff_markers
#print axioms CSL.Triple.independent_iff_cover
#print axioms CSL.Triple.independent_iff_sources
#print axioms CSL.Triple.independent_iff_rows
#print axioms CSL.MarkerCases.functional
#print axioms CSL.MarkerCases.one_content
#print axioms CSL.MarkerCases.other_content
#print axioms CSL.MarkerCases.no_shared_vacancy
#print axioms CSL.MarkerCases.vacuous_framing

#print axioms CSL.Below.seq
#print axioms CSL.Triple.bounds_of_below
#print axioms CSL.Triple.between
#print axioms CSL.alloc_free_eval
#print axioms CSL.Prog.lift_result
#print axioms CSL.Prog.lift_cell
#print axioms CSL.Prog.allFree
#print axioms CSL.Prog.bound_at
#print axioms CSL.HeapLang.lift_at_cell
#print axioms CSL.HeapLang.bound_cell_iff
#print axioms CSL.HeapLang.explicit_pointer
#print axioms CSL.HeapLang.named_reply
#print axioms CSL.HeapLang.maximal_misses_blocking
#print axioms CSL.Cache.guard_code
#print axioms CSL.Cache.client_code
#print axioms CSL.Cache.safe
#print axioms CSL.Cache.both
#print axioms CSL.Cache.isolated
#print axioms CSL.Cache.supplier_iff
#print axioms CSL.Cache.contract_iff
#print axioms CSL.Cache.one_bit_iff
#print axioms CSL.Cache.stalled
#print axioms CSL.Cache.fault_fails
#print axioms CSL.Cache.leak_fails
#print axioms CSL.Cache.probe_product
#print axioms CSL.Cache.probe_sensitive
#print axioms CSL.Cache.probe_subset

#print axioms CSL.Triple.fixed_arg
#print axioms CSL.Triple.heap_input
#print axioms CSL.Triple.bind_values
#print axioms CSL.Triple.bind_fixed
#print axioms CSL.sumOf_reach
#print axioms CSL.sumOf_iff
#print axioms CSL.common_post_iff
#print axioms CSL.atom_fibers
#print axioms CSL.fixed_fibers_iff
#print axioms CSL.fixed_cut_iff
#print axioms CSL.Bind.fallback_code
#print axioms CSL.Bind.fallback_prog
#print axioms CSL.Bind.unpack_prog
#print axioms CSL.Bind.unpack_blind
#print axioms CSL.Bind.restore
#print axioms CSL.Bind.fibers_iff
#print axioms CSL.Bind.cut_iff_fixed
#print axioms CSL.Bind.transfer
#print axioms CSL.Bind.via_fallback
#print axioms CSL.HeapLang.let_right_unit
#print axioms CSL.HeapLang.BindCases.coin_both
#print axioms CSL.HeapLang.BindCases.identity_by_sum
#print axioms CSL.HeapLang.BindCases.no_common_cut
#print axioms CSL.HeapLang.BindCases.no_heap_cut
#print axioms CSL.HeapLang.BindCases.common_not_sound
#print axioms CSL.HeapLang.BindCases.checkZero_code
#print axioms CSL.HeapLang.BindCases.same_fixed_theory
#print axioms CSL.HeapLang.BindCases.after_coin_differs
#print axioms CSL.HeapLang.BindCases.blind_checkZero
#print axioms CSL.HeapLang.BindCases.group_cut_exists
#print axioms CSL.HeapLang.BindCases.missing_fiber
#print axioms CSL.HeapLang.BindCases.fallback_one
#print axioms CSL.HeapLang.BindCases.recovered

#print axioms CSL.Triple.bind_atom
#print axioms CSL.to_recombine
#print axioms CSL.recombine_mono
#print axioms CSL.recombine_twice
#print axioms CSL.factor_by_value_iff
#print axioms CSL.Triple.bind_cases
#print axioms CSL.factor_cut_iff
#print axioms CSL.diagonal_cover
#print axioms CSL.Cache.readback_code
#print axioms CSL.Cache.offer_spec
#print axioms CSL.Cache.offer_read
#print axioms CSL.Cache.must_keep_bit
#print axioms CSL.Cache.contract_needs_correlation
#print axioms CSL.HeapLang.BindCases.absent_arguments

#print axioms CSL.HeapLang.fromInput_invoke
#print axioms CSL.HeapLang.fromInput_var
#print axioms CSL.HeapLang.fromInput_choices
#print axioms CSL.HeapLang.fromInput_pair
#print axioms CSL.HeapLang.compare_pair
#print axioms CSL.HeapLang.permute_flags
#print axioms CSL.HeapLang.paired_flags
#print axioms CSL.HeapLang.compare_flags
#print axioms CSL.HeapLang.release_pair
#print axioms CSL.HeapLang.load_pair
#print axioms CSL.HeapLang.release_saved
#print axioms CSL.HeapLang.load_release
#print axioms CSL.HeapLang.buffer
#print axioms CSL.HeapLang.buffer_frame
#print axioms CSL.HeapLang.clear_branch
#print axioms CSL.HeapLang.load_input
#print axioms CSL.HeapLang.allocation_needs_pairing

#print axioms CSL.HeapLang.rebind_generated
#print axioms CSL.HeapLang.let_pair
#print axioms CSL.HeapLang.unpack_nonpair
#print axioms CSL.HeapLang.return_pair
#print axioms CSL.HeapLang.lexical_replacement
#print axioms CSL.HeapLang.keep_input
#print axioms CSL.HeapLang.generated_unary_iff
#print axioms CSL.Peers.same_heap
#print axioms CSL.Peers.drop_handle
#print axioms CSL.Peers.drop_peer
#print axioms CSL.Peers.same_residue
#print axioms CSL.Peers.same_contracts
#print axioms CSL.Peers.release_empty_iff
#print axioms CSL.Peers.cleanup_iff
#print axioms CSL.Peers.retained
#print axioms CSL.Peers.double_free
#print axioms CSL.Peers.clients_differ
#print axioms CSL.Peers.scrubbed
#print axioms CSL.Peers.cleanup_framed

#print axioms CSL.HeapLang.reserve_cell
#print axioms CSL.HeapLang.pair_contract
#print axioms CSL.HeapLang.project_blind
#print axioms CSL.HeapLang.project_after_pair
#print axioms CSL.HeapLang.pair_theory
#print axioms CSL.HeapLang.all_lexical_iff
#print axioms CSL.Peers.retain_separates
#print axioms CSL.Peers.marked_handles
#print axioms CSL.Requery.paired_same_theory
#print axioms CSL.Requery.no_paired_cut

#print axioms CSL.fusion_iff_implications
#print axioms CSL.transfer_iff_fusion
#print axioms CSL.reach_fusion
#print axioms CSL.transfer_iff_implications
#print axioms CSL.transfer_of_unions
#print axioms CSL.HeapLang.theory_iff_unions
#print axioms CSL.HeapLang.theory_iff_two_inputs
#print axioms CSL.HeapLang.BindCases.singletons_miss
#print axioms CSL.HeapLang.BindCases.alternatives_lose
#print axioms CSL.Requery.twice_values
#print axioms CSL.Requery.once_values
#print axioms CSL.Requery.default_values
#print axioms CSL.Requery.cache_preserves
#print axioms CSL.Requery.cache_requires_union
#print axioms CSL.Requery.default_bounds
#print axioms CSL.Requery.default_misses
