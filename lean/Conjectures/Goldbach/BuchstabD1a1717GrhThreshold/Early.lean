import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Score
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBands
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRounded

/- Adapted from Tazocin and contributors, Goldbach-Proofs,
WeakChenUnrestrictedComplementMass/ChenBands.lean and ChenGrid.lean,
Apache-2.0. Here the sieve stops at 9/100 throughout the last band. -/
open Finset ChenMass ChenMass.Grid

namespace Wedge717.Early

def tick (i : ℕ) := min (27000+100*i) 58594

def markRow (i : ℕ) : Row :=
  ⟨26999,tick i,tick (i+1),min 134995 (169482 - tick (i+1))⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem valid : ∀ i < 316, test (markRow i) = true := by
  apply tests
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem total_marks : Grid.total markRow 316 = 9714546578 := by decide +kernel

theorem paid_last {N : ℕ} (hN : 1 < N) :
    bill N (9/100) (9/100) (unit 58594) ≤ ∑ i ∈ range 316, Grid.charge N (markRow i) := by
  have aux (m : ℕ) :
      bill N (9/100) (unit (tick 0)) (unit (tick m)) ≤
        ∑ i ∈ range m, Grid.charge N (markRow i) := by
    induction m with
    | zero =>
      have he (n : ℕ) : interval N n (unit (tick 0)) (unit (tick 0)) = ∅ := by
        ext p
        simp only [interval, mem_filter, notMem_empty, iff_false]
        exact fun h => h.2.2.not_ge h.2.1
      simp [bill,he]
    | succ m ih =>
      rw [sum_range_succ]
      exact (bill_subadd N _ _ (unit (tick m)) _).trans
        (add_le_add ih (bill_le_mark hN (show unit 26999 < 9/100 by norm_num [unit]) _ _))
  simpa only [show unit (tick 0) = 9/100 by norm_num [unit,tick],
    show unit (tick 316) = unit 58594 by norm_num [unit,tick]] using aux 316

end Wedge717.Early

open Filter
namespace Wedge717

set_option maxRecDepth 6000 in
theorem early_est :
    ∀ᶠ N : ℕ in atTop, Even N → weigh N (fun n m => (U n m).card) ≤ 9.7146 := by
  filter_upwards [Grid.sum_of_total Early.valid (show (Grid.total Early.markRow 316:ℝ) / 10^9 < 9.7146 by
    rw [Early.total_marks]; norm_num),eventually_gt_atTop 1] with N hu hn he
  unfold weigh
  rw [div_le_iff₀ (scale_pos hn), ← sum_filter]
  refine le_trans ?_ ((Early.paid_last hn).trans (hu he))
  have hl : (N:ℝ)^(25/128:ℝ) ≤ (N:ℝ)^unit 58594 :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (by norm_num [unit])
  refine le_trans (sum_le_sum (s:=inputs N) (g:=fun p => ((interval N (N-p) (9/100) (unit 58594)).card:ℝ))
    fun p _ => Nat.cast_le.mpr (card_le_card ?_)) ?_
  · intro q hq
    obtain ⟨hm, hx,hy⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hm,hx,hy.trans_le hl⟩
  · exact sum_le_sum_of_subset_of_nonneg (s:=inputs N) (t:=picked N (9/100)) (f:=fun p => ((interval N (N-p) (9/100) (unit 58594)).card:ℝ)) (fun _ h => mem_picked he h) (fun _ _ _ => Nat.cast_nonneg _)

end Wedge717
