import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.RealBound

/- Adapted from @zhengjieji, Seven, Parts 025–027 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 20, degree eight and four positions. -/

namespace Twenty.Window
export Seven.Window (
  prob prob_mono prob_union expect_prod resample expect_indep signed_prob free_prob prob_indep
  prob_many sparseBlock Batch blockBad fails fails_bound failures_union norm_pow_expect
  two_pow_sum blockValue blockCost block_bound batchValue batchCost block_le_one batch_bound
  batch_decay SampleIndex batchAt sampled_moment path_product path phaseWalk phase_fourier Travels
  large general_cap uniform_cap Box step locate core locate_add locate_travels beyond zmod_tail
  core_compl matrix_point walkTerm walkTerm_le walk_trace trace_compare dualIndex analyse synth
  analyse_sum mask_energy synth_adj synth_energy matrix_norm_sq synth_contract synth_class clip
  synth_apply clip_cost synth_loss empirical expect_equiv empirical_batch plus_multiplier offset
  offset_fourier offset_cost sample plane plane_abs empirical_offset plane_spectrum plane_energy
  plane_cost leakage boundary_cost leakage_cost leakage_mean Stage project move leakage_sample
  Alone Regular repeat_count Paths path_count single_prob irregular_prob orthogonal_pairs
  repeatCost regular_moment rare reject collisionCost regular_bound regular_sampled many_rare
  reject_prob project_good count_budget collision_budget choose_small choose_batch avoid_uniform
  transferCost avoid_error selAvoid survive localWeight survive_bounds targets target_card
  avoid_one expand_local local_error part part_mem parts_disjoint parts_univ part_prod pull
  part_weight crt_pull pull_error pull_trace)
end Twenty.Window

namespace Twenty.Screen
export Seven.Screen (
  tr tr_nonneg tr_square tr_cross tr_split tr_edge tr_cross_bound tr_diff sqcol sqrow tr_col
  tr_row tr_energy tr_contract weight block weight_h block_h block_sub tr_weight charge
  charge_nonneg charge_le block_square exchange_bound pair pair_formula pair_sub flip swap pay
  exchange hit live gap toll live_stable live_insert live_binary live_mono hit_mean place stepCost
  cost_increment local_update pair_increment pay_increment pay_step_bound pay_bound_nn pair_bound
  pay_trace trace_step ideal_trace actual_trace bad_bound bad_mass block_form window_good
  window_bad leakage bad translates window_row windows global)
end Twenty.Screen
