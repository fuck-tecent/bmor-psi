import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentDefs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.LevelDecay
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeLifts
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

/-!
The prime support of the truncation lies above the Selberg level.
We use GreenTao.selbergNu_of_prime on this support, retaining the
constant term of the majorant for the centering subtraction.
-/

namespace GBDiag
open Finset GreenTao Filter

theorem bal_off (w b m : ℕ) (x : ℤ) (hx : x ∉ seg (H w m)) : bal w b m x = 0 := by
  simp [bal, hx]

private theorem trunc_major {W Z m b : ℕ} {x : ℤ} {C : ℝ}
    (hx : 0 ≤ x) (hZ : Z ≤ m) (hc : 1 ≤ C)
    (hh : delta W * truncTheta m (W * x.toNat + b) ≤ C * selbergG W Z) :
    |delta W * truncTheta m (W * x.toNat + b)| ≤ C * nu W Z ((W : ℤ) * x + b) := by
  have hcast : ((W : ℤ) * x + b).natAbs = W * x.toNat + b := by
    have he : (W : ℤ) * x + b = ((W * x.toNat + b : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hx]
    rw [he, Int.natAbs_natCast]
  rw [nu, hcast]
  change _ ≤ C * selbergNu W Z b x.toNat
  by_cases hp : m < W * x.toNat + b ∧ (W * x.toNat + b).Prime
  · have hpos : 0 ≤ delta W * truncTheta m (W * x.toNat + b) := by
      rw [truncTheta, ite_eq_left hp.1, theta, ite_eq_left hp.2]
      exact mul_nonneg (by unfold delta; positivity)
        (Real.log_nonneg (Nat.one_le_cast.mpr hp.2.one_lt.le))
    rw [selbergNu_of_prime W Z b x.toNat hp.2 (hZ.trans_lt hp.1), abs_of_nonneg hpos]
    exact hh
  · have ht : truncTheta m (W * x.toNat + b) = 0 := by
      unfold truncTheta theta
      split_ifs <;> tauto
    rw [ht, mul_zero, abs_zero]
    exact mul_nonneg (zero_le_one.trans hc) (selbergNu_nonneg _ _ _ _)

theorem bal_majorX :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ b ∈ unitsOf (gtW w), ∀ x, |bal w b m x| ≤ C * majorX (gtW w) (level m) b x := by
  obtain ⟨C, hc, hm⟩ := gt_bal_le_selberg
  refine ⟨C, hc, ?_⟩
  filter_upwards [hm] with w hw
  filter_upwards [hw] with m h b hb x
  by_cases hx : x ∈ seg (H w m)
  · have hx0 : 0 ≤ x := zero_le_one.trans (mem_Icc.mp hx).1
    have ht := trunc_major hx0 (level_le m) hc (h b hb x hx)
    rw [bal, ite_eq_left hx, majorX]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith only [ht, hc]
  · rw [bal_off w b m x hx, abs_zero]
    exact mul_nonneg (zero_le_one.trans hc)
      (add_nonneg zero_le_one (mul_nonneg (selbergG_nonneg _ _) (sq_nonneg _)))

end GBDiag
