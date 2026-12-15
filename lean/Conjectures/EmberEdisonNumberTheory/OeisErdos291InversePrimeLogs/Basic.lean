import Mathlib
import Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Mark Vladimir Prizmic’s Apache-2.0 Erdős #291 formalization.
https://github.com/markprizmic1-source/openai-math-lean436/blob/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1/Erdos291OAI/Basic.lean
-/

namespace Erdos291OAI

open MvPolynomial

/-- If nonzero complex numbers are algebraically independent over `ℚ`, their reciprocals are
linearly independent over `ℚ`. A relation `∑ g k / x k = 0` multiplied by `∏ x j` is a polynomial
relation whose coefficients are the `g k`. -/
theorem linearIndependent_inv_of_algebraicIndependent {ι : Type*} {x : ι → ℂ}
    (hx : AlgebraicIndependent ℚ x) (h0 : ∀ i, x i ≠ 0) :
    LinearIndependent ℚ (fun i => (x i)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  let d : ι → ι →₀ ℕ := fun k => ∑ j ∈ s.erase k, Finsupp.single j 1
  have hd_apply : ∀ k j, d k j = if j ∈ s.erase k then 1 else 0 := by
    intro k j
    simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hd_inj : ∀ k ∈ s, d k = d i → k = i := by
    intro k hk hki
    have h1 := congrArg (fun f => f i) hki
    simp only [hd_apply, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      if_false] at h1
    by_contra hne
    rw [if_pos ⟨fun h => hne h.symm, hi⟩] at h1
    exact one_ne_zero h1
  let P : MvPolynomial ι ℚ := ∑ k ∈ s, C (g k) * monomial (d k) 1
  have hmono : ∀ k, (monomial (d k) (1 : ℚ)) = ∏ j ∈ s.erase k, X j := fun k =>
    monomial_sum_one _ _
  have hev : aeval x P = 0 := by
    have hk : ∀ k ∈ s, aeval x (C (g k) * monomial (d k) (1 : ℚ)) =
        (∏ j ∈ s, x j) * (g k • (x k)⁻¹) := by
      intro k hk
      rw [hmono, map_mul, aeval_C, map_prod]
      simp only [aeval_X]
      rw [← Finset.mul_prod_erase s x hk, Algebra.smul_def]
      field_simp [h0 k]
    simp only [P, map_sum]
    rw [Finset.sum_congr rfl hk, ← Finset.mul_sum, hg, mul_zero]
  have hP : P = 0 := (algebraicIndependent_iff.mp hx) P hev
  have hc := congrArg (fun q : MvPolynomial ι ℚ => q.coeff (d i)) hP
  simp only [P, coeff_sum, coeff_C_mul, coeff_monomial] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro k hk hki
    rw [if_neg (fun h => hki (hd_inj k hk h)), mul_zero]
  · intro h; exact absurd hi h

/-- The hypothesis `h_indep` of Formal Conjectures' `erdos_291.variants.wu_yan`, from OpenAI's
algebraic independence of π and the logarithms of the primes. -/
theorem linearIndependent_inv_log_primes :
    LinearIndependent ℚ (fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ)) := by
  have hAI := Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs
  have h1 : AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun p : Nat.Primes => ((Real.log (p.val : ℝ) : ℝ) : ℂ)) :=
    hAI.comp Option.some (Option.some_injective _)
  have h2 : AlgebraicIndependent ℚ
      (fun p : Nat.Primes => ((Real.log (p.val : ℝ) : ℝ) : ℂ)) :=
    h1.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hne : ∀ p : Nat.Primes, ((Real.log (p.val : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro p
    have : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.2.one_lt
    exact_mod_cast (Real.log_pos this).ne'
  have h3 := linearIndependent_inv_of_algebraicIndependent h2 hne
  let f : ℝ →ₗ[ℚ] ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).toLinearMap.restrictScalars ℚ
  apply LinearIndependent.of_comp f
  have e : (f ∘ fun p : {p : ℕ // p.Prime} ↦ 1 / Real.log (p : ℝ)) =
      fun p : Nat.Primes => (((Real.log (p.val : ℝ) : ℝ) : ℂ))⁻¹ := by
    funext p
    simp [f, one_div]
  rw [e]
  exact h3

end Erdos291OAI
