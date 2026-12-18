import Conjectures.Goldbach.BuchstabD1aMultibandL1.RateU
import Conjectures.Goldbach.BuchstabD1aMultibandL1.RateC
import Conjectures.Goldbach.BuchstabD1aMultibandL1.RateD
import Conjectures.Goldbach.BuchstabD1aMultibandL1.Conditions
open Filter Finset ChenMass ChenMass.Grid
namespace Wedge717.Adaptive

namespace URows
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem price (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ range 790, Grid.charge N (markRow i)) ≤ 9.703573 * WangSieve.H N := by
  refine widesum_of_estimates valid ((widetotal_bound valid).trans_lt ?_) ?_
  · rw [total_marks]; norm_num
  exact fun i hi => estimate hc (valid i hi)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem cap (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N → weigh N (fun n m => (U n m).card) ≤ 9.703573 := by
  filter_upwards [price hc,eventually_gt_atTop 1] with N hu hn he
  unfold weigh
  rw [div_le_iff₀ (scale_pos hn), ← sum_filter]
  have hb := paid_last hn
  rw [show unit 27000 = 9/100 by norm_num [unit]] at hb
  refine le_trans ?_ (hb.trans (hu he))
  have hl : (N:ℝ)^(25/128:ℝ) ≤ (N:ℝ)^unit 58594 :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by norm_num [unit])
  refine le_trans (sum_le_sum (s:=inputs N) (g:=fun p => ((interval N (N-p) (9/100) (unit 58594)).card:ℝ))
    fun p _ => Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro q hq
    obtain ⟨hm, hx,hy⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm,hx,hy.trans_le hl⟩
  · exact sum_le_sum_of_subset_of_nonneg (s:=inputs N) (t:=picked N (9/100)) (f:=fun p => ((interval N (N-p) (9/100) (unit 58594)).card:ℝ)) (fun _ h => mem_picked he h) (fun _ _ _ => Nat.cast_nonneg _)

end URows

namespace CRows
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem price (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ range 276, Grid.charge N (markRow i)) ≤ 2.197713 * WangSieve.H N := by
  refine widesum_of_estimates valid ((widetotal_bound valid).trans_lt ?_) ?_
  · rw [total_marks]; norm_num
  exact fun i hi => estimate hc (valid i hi)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem cap (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N → weigh N (fun n m => (C n m).card) ≤ 2.197713 := by
  filter_upwards [price hc,eventually_gt_atTop 1] with N hu hn he
  unfold weigh
  rw [div_le_iff₀ (scale_pos hn), ← sum_filter]
  have hb := paid_last hn
  refine le_trans ?_ (hb.trans (hu he))
  have hl : (N:ℝ)^unit 58593 ≤ (N:ℝ)^(25/128:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by norm_num [unit])
  refine le_trans (sum_le_sum (s:=inputs N) (g:=fun p => ((interval N (N-p) (unit 58593) (unit 69600)).card:ℝ))
    fun p _ => Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro q hq
    obtain ⟨hm, hx,hy⟩ := mem_filter.mp hq
    rw [show unit 69600 = 29/125 by norm_num [unit]]
    exact mem_filter.mpr ⟨hm,hl.trans hx,hy⟩
  · exact sum_le_sum_of_subset_of_nonneg (s:=inputs N) (t:=picked N (9/100)) (f:=fun p => ((interval N (N-p) (unit 58593) (unit 69600)).card:ℝ)) (fun _ h => mem_picked he h) (fun _ _ _ => Nat.cast_nonneg _)

end CRows

namespace DRows
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem price (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ i ∈ range 760, Grid.charge N (markRow i)) ≤ 5.098561 * WangSieve.H N := by
  refine widesum_of_estimates valid ((widetotal_bound valid).trans_lt ?_) ?_
  · rw [total_marks]; norm_num
  exact fun i hi => estimate hc (valid i hi)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 18000 in
theorem cap (hc : Coverage) :
    ∀ᶠ N : ℕ in atTop, Even N → weigh N (fun n m => (D n m).card) ≤ 5.098561 := by
  filter_upwards [price hc,eventually_gt_atTop 1] with N hu hn he
  unfold weigh
  rw [div_le_iff₀ (scale_pos hn), ← sum_filter]
  have hb := paid_last hn
  rw [show unit 69600 = 29/125 by norm_num [unit],show unit 100000 = 1/3 by norm_num [unit]] at hb
  refine le_trans ?_ (hb.trans (hu he))
  exact sum_le_sum_of_subset_of_nonneg (s:=inputs N) (t:=picked N (9/100)) (f:=fun p => ((D N (N-p)).card:ℝ))
    (fun _ h => mem_picked he h) (fun _ _ _ => Nat.cast_nonneg _)


end DRows
end Wedge717.Adaptive
