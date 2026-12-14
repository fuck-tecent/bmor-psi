import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLedger
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriSafe

/- BrickAuxStarTriTotal -/
section

/-! An invalid entry would already cost the entire budget. Hence the
ledger below that budget gives both the local checks and the exact sum. -/

open Finset
namespace EXBrick.Star.Tri

theorem total {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n) (hint : ℕ → ℕ → ℕ) {b : ℕ}
    (h : tab (row lo hint) n = b) (hb : b < 10^12) : Estimate 3 ((b:ℝ)/10^12) := by
  have hv (i j : ℕ) (hi : i < n) (hj : j ≤ i) : valid lo i j (hint i j) = true := by
    have hr : row lo hint i < 10^12 :=
      lt_of_le_of_lt (tab_le hi) (h.trans_lt hb)
    have he : record lo i j (hint i j) < 10^12 :=
      lt_of_le_of_lt (tab_le (f := fun t => record lo i t (hint i t)) (Nat.lt_succ_of_le hj)) hr
    by_contra hn
    rw [record, ite_eq_right hn] at he
    exact lt_irrefl _ he
  let Y := fun i j => hint i j % 2048
  have hy (i j : ℕ) (hi : i < n) (hj : j ≤ i) : Y i j ≤ 1200 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hv i j hi hj)).1
  have he : b = ∑ i ∈ range n, ∑ j ∈ range (i+1), cell lo i j (Y i j) := by
    rw [← h, tab_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [row, tab_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [record, ite_eq_left (hv i j (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hj)))]
  rw [he]
  intro P Fs x w F hm hf
  exact estimate hg Y hy (fun i j hi hj _ _ _ => valid_sound (hv i j hi hj)) hm hf

end EXBrick.Star.Tri

end
