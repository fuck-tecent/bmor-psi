import Mathlib
import Main
import Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis

/-
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
SPDX-License-Identifier: Apache-2.0
Platform adaptation: expose the indicated result through a checked entry point.
-/

namespace OAI.SevenEighths.PortedDirichlet

private theorem primitiveRightHalf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) : χ.LFunction s ≠ 0 := by
  classical
  intro hz
  have hline : s.re = (1 / 2 : ℝ) := by
    apply Conjectures.Goldbach.OaiDec12B04GeneralizedRiemannHypothesis q χ hχ s hz
    change s ∉ Int.cast '' (if q = 1 then {-2 * (n + 1) | (n : ℕ)}
      else if χ.Odd then {-2 * n - 1 | (n : ℕ)} else {-2 * n | (n : ℕ)} : Set ℤ)
    rintro ⟨m, hm, hms⟩
    apply (not_le_of_gt (by linarith : 0 < s.re))
    have hm0 : m ≤ 0 := by
      by_cases hq : q = 1
      · rw [if_pos hq] at hm
        rcases hm with ⟨n, rfl⟩
        omega
      · rw [if_neg hq] at hm
        by_cases ho : χ.Odd
        · rw [if_pos ho] at hm
          rcases hm with ⟨n, rfl⟩
          omega
        · rw [if_neg ho] at hm
          rcases hm with ⟨n, rfl⟩
          omega
    have hs0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hreal : (m : ℝ) = s.re := by simpa using congrArg Complex.re hms
    linarith
  exact (ne_of_gt hs) hline

private theorem arbitraryRightHalf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : (1 / 2 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    χ.LFunction s ≠ 0 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hexception : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    by_cases hs1 : s = 1
    · left
      intro hχ
      have hlevel := χ.changeLevel_primitiveCharacter
      rw [hχ, DirichletCharacter.changeLevel_one] at hlevel
      exact hpole ⟨hlevel.symm, hs1⟩
    · exact Or.inr hs1
  have hlevel := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (s := s) hexception
  rw [χ.changeLevel_primitiveCharacter] at hlevel
  rw [hlevel]
  refine mul_ne_zero (primitiveRightHalf _ χ.primitiveCharacter_isPrimitive hs) ?_
  have hN : ∀ p ∈ q.primeFactors, 1 < (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp hzero
  have hterm : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hN p hp] : 0 < (p : ℝ)),
      Complex.neg_re]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
      (χ.primitiveCharacter.norm_le_one p)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (hN p hp) (by linarith))
  rw [hterm, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

end OAI.SevenEighths.PortedDirichlet

theorem Conjectures.EmberEdisonNumberTheory.OaiDirichletSevenEighthsZeroFree :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0) ∧
      (∀ s : ℂ, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0) := by
  constructor
  · intro q _ χ s hs hpole
    exact OAI.SevenEighths.PortedDirichlet.arbitraryRightHalf χ (by linarith) hpole
  · intro s hs
    rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
    exact OAI.SevenEighths.PortedDirichlet.primitiveRightHalf (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one (by linarith)
