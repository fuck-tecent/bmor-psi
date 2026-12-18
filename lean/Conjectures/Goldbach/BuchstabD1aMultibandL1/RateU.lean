import Conjectures.Goldbach.BuchstabD1aMultibandL1.Limits
open Finset ChenMass ChenMass.Grid Wedge717.Adaptive
namespace Wedge717.Adaptive.URows

def tick (i : ℕ) := min (27000+40*i) 58594
def markRow (i : ℕ) : Row := row (tick i) (tick (i+1))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem valid : ∀ i < 790, widetest (markRow i) = true := by
  apply widetests
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem total_marks : Grid.total markRow 790 = 9703572501 := by decide +kernel

theorem paid_last {N : ℕ} (hN : 1 < N) :
    bill N (9/100) (unit 27000) (unit 58594) ≤ ∑ i ∈ range 790, Grid.charge N (markRow i) := by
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
  simpa only [show unit (tick 0) = unit 27000 by norm_num [unit,tick],
    show unit (tick 790) = unit 58594 by norm_num [unit,tick]] using aux 790

end Wedge717.Adaptive.URows
