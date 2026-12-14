import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLedger
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveSafe
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarFiveCharge

/- BrickAuxStarFiveTotal -/
section

/-! A ledger below the penalty certifies each of the hints in the ordered grid. -/

open Finset
namespace EXBrick.Star.Five

private theorem entry_lt {f : ℕ → ℕ} {n i b : ℕ} (h : tab f n < b) (hi : i < n) :
    f i < b := (tab_le hi).trans_lt h

theorem total {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n)
    (hint : ℕ → ℕ → ℕ → ℕ → ℕ) {b : ℕ}
    (h : tab (row lo hint) n = b) (hb : b < 10^12) :
    Estimate 5 ((b:ℝ)/10^12) := by
  have hv (i j k l : ℕ) (hi : i < n) (hj : j ≤ i) (hk : k ≤ j) (hl : l ≤ k) :
      valid lo i j k l (hint i j k l) = true := by
    have hi' := entry_lt (h.trans_lt hb) hi
    unfold row at hi'
    have hj' := entry_lt hi' (Nat.lt_succ_of_le hj)
    have hk' := entry_lt hj' (Nat.lt_succ_of_le hk)
    have hl' := entry_lt hk' (Nat.lt_succ_of_le hl)
    by_contra hn
    rw [record, ite_eq_right hn] at hl'
    exact lt_irrefl _ hl'
  let Y := fun i j k l => hint i j k l % 2048
  have he : b = ∑ i ∈ range n, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), ∑ l ∈ range (k+1),
      cell lo i j k l (Y i j k l) := by
    rw [← h]
    simp only [row, tab_eq]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
    have hm := hv i j k l (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hl))
    rw [record, ite_eq_left hm]
  rw [he]
  refine @estimate lo n hg Y ?_ ?_
  · intro i j k l hi hj hk hl
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hv i j k l hi hj hk hl)).1
  · intro i j k l hi hj hk hl a b c d t ha hb hc hd hf
    exact valid_sound (hv i j k l hi hj hk hl) ha hb hc hd hf

end EXBrick.Star.Five

end
