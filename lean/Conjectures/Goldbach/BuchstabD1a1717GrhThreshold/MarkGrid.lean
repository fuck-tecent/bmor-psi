import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBands
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRounded

/- Adapted from Tazocin and contributors, Goldbach-Proofs,
WeakChenUnrestrictedComplementMass/ChenBands.lean and ChenGrid.lean,
Apache-2.0. Here the sieve stops at 9/100 throughout the last band. -/
open Finset ChenMass ChenMass.Grid

namespace Wedge717

def tick (i : ℕ) := if i < 304 then min (69600+100*i) 99840 else 100000

def markRow (i : ℕ) : Row :=
  ⟨26999,tick i,tick (i+1),(if i < 303 then 169482 else 149667) - tick (i+1)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem valid : ∀ i < 304, test (markRow i) = true := by
  apply tests
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem total_marks : total markRow 304 = 5245848258 := by decide +kernel

theorem paid_last {N : ℕ} (hN : 1 < N) :
    bill N (9/100) (29/125) (1/3) ≤ ∑ i ∈ range 304, charge N (markRow i) := by
  have aux (m : ℕ) :
      bill N (9/100) (unit (tick 0)) (unit (tick m)) ≤
        ∑ i ∈ range m, charge N (markRow i) := by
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
  simpa only [show unit (tick 0) = 29/125 by norm_num [unit,tick],
    show unit (tick 304) = 1/3 by norm_num [unit,tick]] using aux 304

end Wedge717
