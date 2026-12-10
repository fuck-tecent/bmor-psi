import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic

section

open scoped BigOperators
open Matrix OnePoint

namespace BlomerPascadiResearch

private theorem finite_quadratic_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A B C : F) (hA : A ≠ 0) :
    (∑ x : F, if A * x ^ 2 + B * x + C = 0 then (1 : ℤ) else 0) =
      quadraticChar F (B ^ 2 - 4 * A * C) + 1 := by
  classical
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hfour : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero htwo htwo
  let e := (Equiv.mulLeft₀ (2 * A) (mul_ne_zero htwo hA)).trans (Equiv.addRight B)
  let Δ := B ^ 2 - 4 * A * C
  have hiff (x : F) : A * x ^ 2 + B * x + C = 0 ↔ (e x) ^ 2 = Δ := by
    change _ ↔ (2 * A * x + B) ^ 2 = B ^ 2 - 4 * A * C
    rw [← sub_eq_zero (a := (2 * A * x + B) ^ 2),
      show (2 * A * x + B) ^ 2 - (B ^ 2 - 4 * A * C) = (4 * A) * (A * x ^ 2 + B * x + C) by ring,
      mul_eq_zero, or_iff_right (mul_ne_zero hfour hA)]
  calc
    _ = ∑ x : F, if (e x) ^ 2 = Δ then (1 : ℤ) else 0 := by simp_rw [hiff]
    _ = ∑ y : F, if y ^ 2 = Δ then (1 : ℤ) else 0 :=
      e.sum_comp (fun y => if y ^ 2 = Δ then (1 : ℤ) else 0)
    _ = _ := by
      simpa only [Finset.sum_boole, Set.toFinset_ofPred, Δ] using quadraticChar_card_sqrts hF Δ

private theorem reduced_affine_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A B C : F) :
    (if A = 0 then (1 : ℤ) else 0) +
        (∑ x : F, if A * x ^ 2 + B * x + C = 0 then (1 : ℤ) else 0) - 1 =
      if A = 0 ∧ B = 0 ∧ C = 0 then (Fintype.card F : ℤ)
      else quadraticChar F (B ^ 2 - 4 * A * C) := by
  classical
  by_cases hA : A = 0
  · subst A
    by_cases hB : B = 0
    · subst B
      by_cases hC : C = 0 <;> simp [hC]
    · have hiff (x : F) : (0 : F) * x ^ 2 + B * x + C = 0 ↔ x = -C / B := by
        rw [eq_div_iff hB]
        constructor <;> intro h <;> linear_combination h
      simp_rw [hiff]
      simp [hB, quadraticChar_sq_one' hB]
  · simp [hA, finite_quadratic_count hF A B C hA]

/-- The character of the permutation action on the projective line after removing constants. -/
noncomputable def projectiveReducedTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : GL (Fin 2) F) : ℤ := by
  classical
  exact (∑ x : OnePoint F, if g • x = x then (1 : ℤ) else 0) - 1

/-- Blomer--Pascadi Lemma 3.3 locally. The scalar case contributes |F|;
elsewhere the answer is the quadratic character of the matrix discriminant. -/
theorem projective_reduced_trace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (g : GL (Fin 2) F) :
    projectiveReducedTrace g =
      if g 1 0 = 0 ∧ g 1 1 = g 0 0 ∧ g 0 1 = 0 then (Fintype.card F : ℤ)
      else quadraticChar F (g.val.trace ^ 2 - 4 * g.val.det) := by
  classical
  let A := g 1 0
  let B := g 1 1 - g 0 0
  let C := - g 0 1
  have ha (x : F) : g • (x : OnePoint F) = x ↔ A * x ^ 2 + B * x + C = 0 := by
    rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
    simp [A, B, C, Matrix.GeneralLinearGroup.fixpointPolynomial, sub_eq_add_neg]
  have hinf : g • (∞ : OnePoint F) = ∞ ↔ A = 0 := OnePoint.smul_infty_eq_self_iff
  have hdisc : B ^ 2 - 4 * A * C = g.val.trace ^ 2 - 4 * g.val.det := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp only [A, B, C]
    ring
  let f (x : OnePoint F) : ℤ := if g • x = x then 1 else 0
  have hsplit : (∑ x : OnePoint F, f x) = f ∞ + ∑ x : F, f (x : OnePoint F) := by
    exact Fintype.sum_option f
  change (∑ x : OnePoint F, f x) - 1 = _
  rw [hsplit]
  simp only [f, hinf, ha]
  rw [reduced_affine_count hF A B C, hdisc]
  simp [A, B, C, sub_eq_zero]

end BlomerPascadiResearch

end
