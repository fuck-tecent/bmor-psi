import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Main
import Conjectures.Goldbach.Dirichlet1837PrimesInApReciprocalDivergence

theorem Conjectures.Goldbach.Ge05SplitPrimeMass : (by
  classical
  exact
    let P := fun W : ℕ => (Finset.Icc 2 W).filter (fun p => p.Prime ∧ p % 4 = 1)
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ, 3 ≤ W →
      |(∑ p ∈ P W, 2 / (p : ℝ)) - Real.log (Real.log W)| ≤ C) := by
  obtain ⟨C, hC, h⟩ := (Conjectures.Goldbach.Dirichlet1837Aux.main
    (fun _ _ => inferInstance) 4 1 (by decide) (by decide)).2
  refine ⟨2 * C, by positivity, ?_⟩
  intro W hW
  specialize h W hW
  rw [show Nat.totient 4 = 2 by decide] at h
  push_cast at h
  have b := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_sub,
    Finset.mul_sum, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at b
  simpa only [← mul_div_assoc, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using! b
