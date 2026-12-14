import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailLimit
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailGrid
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailGridSum
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.TailGap

namespace OrdinaryTailInput
open Filter Topology

theorem lower_le (n : ℕ) (hn : 4 ≤ n) (h : ℝ) (hh : 0 < h)
    (he : n*h = 3/28) (X : ℝ) (hX : 1 < X) : lower n h X ≤ cost X := by
  unfold lower hits cost
  simp only [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have swap (I : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i), ∑ k ∈ I, f i j k) =
      ∑ k ∈ I, ∑ i ∈ Finset.Icc 1 (n-2), ∑ j ∈ Finset.Icc 1 (n-2-i), f i j k := by
    rw [Finset.sum_comm (s := I)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [swap, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hkX : ((k+1:ℕ) : ℝ) ≤ X :=
    le_trans (Nat.cast_le.mpr (show k+1 ≤ ⌊X⌋₊ by omega)) (Nat.floor_le (by linarith))
  have g := grid_le n hn h (gap X k) (gap X (k+1)) hh
    (gap_nonneg X hX k (by omega) (by push_cast at hkX; linarith))
    (gap_nonneg X hX _ (by omega) hkX)
  rw [he] at g
  exact g

theorem conclude (law : pairLaw) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 27/2458624 - ε ≤ cost X := by
  obtain ⟨n, hn, hv⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (grid_limit.eventually (eventually_gt_nhds (show (27/2458624:ℝ) - ε < 27/2458624 by linarith)))).exists
  let h : ℝ := (3/28)/n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := by unfold h; positivity
  have he : n*h = 3/28 := by unfold h; field_simp
  have hb := model_ge n h hh he
  rw [grid_sum n hn] at hb
  have hm : 27/2458624 - ε < model n h := lt_of_lt_of_le hv hb
  filter_upwards [(lower_limit law n h hh he).eventually (eventually_gt_nhds hm),
    eventually_gt_atTop (1:ℝ)] with X hx hX
  exact le_trans (le_of_lt hx) (lower_le n hn h hh he X hX)

end OrdinaryTailInput
