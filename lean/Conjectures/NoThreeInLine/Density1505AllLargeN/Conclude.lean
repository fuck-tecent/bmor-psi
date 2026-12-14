import Conjectures.NoThreeInLine.Density1505AllLargeN.Bridge
import Conjectures.NoThreeInLine.Density1505AllLargeN.Extraction

namespace Radial1505.Wavefront
open BoxCover IntegerRay ProfileCap

/-- Closing one tile uses the same nonnegative weighted average of
its four corners for every direction and both reflected rays. -/
theorem closed_tile (b : BoxCover.Box) (hb : onBoard b) (_ : b.ix ≤ b.iy)
    (ht : Quick.tested b = true) (x y : ℝ) (_ : x ≤ y) (hxy : contains b x y) :
    energy x y ≤ 328014/100000 := by
  obtain ⟨hl,n,hn,hs⟩ := of_decide_eq_true ht
  rw [Quick.fast_correct] at hs
  have hh : CornerScore.score (integerBox b) n.val ≤ n.val * RegionalWideScores.peak := by
    rw [CornerScore.score_of_block (B := integerBox b) (N := n.val) rfl, Nat.mul_comm]
    exact hs
  have h := CornerProof.energy_of_corner_score
    (BoardBoxes.aligned_integerBox b hb hl)
    (integer_box_contains (le_trans hl (by decide)) hxy) hn hh
  norm_num [RegionalWideScores.peak,M,Q] at h
  linarith

theorem from_cover (hc : ∀ i j : Fin 6, check Quick.tested 5 (root i j) = true) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3 / 2 + 1 / 200 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := by
  apply all_sizes
  intro x hx y hy
  apply CornerCover.whole_square _ hx hy
  intro i j hij u v huv h
  exact check_sound (P := fun u v => energy u v ≤ 328014/100000)
    (leaf := Quick.tested) closed_tile 5 (root i j) (hc i j) huv
      ⟨i.isLt,j.isLt⟩ hij h

end Radial1505.Wavefront
