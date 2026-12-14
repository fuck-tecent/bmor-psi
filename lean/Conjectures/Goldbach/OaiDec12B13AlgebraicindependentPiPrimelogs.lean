import Mathlib
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
Sources: Shared/TatePeriod.lean, Shared/PrimeLogs.lean,
Shared/TatePi.lean and Exponential/Numerical/Independence.lean.
Retained the prime valuation argument, specialized the period switch to
the prime family, and used Mathlib's algebraic-independence API directly.
Adapted for version 4.36.0, Apache License 2.0.
-/

noncomputable section

namespace PrimeLogsB13

open Complex

def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp] lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

@[simp] lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

variable {ι : Type*} {ℓ : ι → ℂ}


theorem linearIndependent_tatePeriod_iff :
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) ↔
    ∀ (n : ι → ℤ) (s : Finset ι), ∏ i ∈ s, exp (ℓ i) ^ n i = 1 → ∀ i ∈ s, n i = 0 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h n s he i hi
    simp only [← exp_int_mul, ← exp_sum] at he
    obtain ⟨z,hz⟩ := exp_eq_one_iff.mp he
    exact linearIndependent_iff'.mp h (Finset.insertNone s) (fun o => o.elim (-z) n)
      (by simp [Finset.sum_insertNone, hz, tatePeriod]) (some i) (by simpa)
  intro h
  rw [linearIndependent_iff'']
  intro s n hns he
  have sub : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
    rw [Finset.insertNone_eraseNone]
    exact Finset.subset_insert ..
  rw [Finset.sum_subset sub (by intro i _ hi; rw [hns i hi, zero_smul]),
    Finset.sum_insertNone] at he
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at he
  have hz := h (fun i => n (some i)) (Finset.eraseNone s)
    (by simpa [exp_add, exp_sum, exp_int_mul] using congrArg exp he)
  rintro (_ | i)
  · rw [Finset.sum_eq_zero (by intro i hi; simp [hz i hi])] at he
    simpa using he
  by_cases hi : some i ∈ s
  · exact hz i (by simpa)
  exact hns _ hi


/-- Natural logarithm of a prime. -/
def primeLog (p : Nat.Primes) : ℂ := ↑(Real.log (p.val : ℝ))

@[simp] theorem exp_primeLog (p : Nat.Primes) : exp (primeLog p) = p.val := by
  rw [primeLog, ← ofReal_exp, Real.exp_log (by exact_mod_cast p.prop.pos)]
  norm_cast

private theorem vp_prod (p : Nat.Primes) (s : Finset ι) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (ha i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j), ih]

theorem prime_mult_independent (n : Nat.Primes → ℤ) (s : Finset Nat.Primes)
    (h : ∏ p ∈ s, (p.val : ℂ) ^ n p = 1) : ∀ p ∈ s, n p = 0 := by
  have h' : ∏ p ∈ s, (p.val : ℚ) ^ n p = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  intro p hp
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have := congrArg (padicValRat p.val) h'
  rw [vp_prod p s _ (fun q => zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)),
    padicValRat.one] at this
  simp only [padicValRat.zpow] at this

  rw [Finset.sum_eq_single_of_mem p hp, padicValRat.self p.prop.one_lt, mul_one] at this
  · exact this
  · intro q _ hq
    let : Fact (Nat.Prime q.val) := ⟨q.prop⟩
    have ne : p.val ≠ q.val := mt Subtype.ext hq.symm
    simp [multiplicity_primes ne]

theorem linearIndependent_tatePeriod_primeLog :
    LinearIndependent ℚ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) := by
  rw [linearIndependent_tatePeriod_iff]
  simp only [exp_primeLog]
  exact prime_mult_independent

set_option maxHeartbeats 350000 in
theorem fromLogs (h : ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ (algebraicClosure ℚ ℂ)) →
          LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) primeLog) := by
  classical
  have he : ∀ i : Option Nat.Primes,
      Complex.exp (i.elim tatePeriod primeLog) ∈ algebraicClosure ℚ ℂ := by
    rintro (_ | i)
    · rw [Option.elim_none, exp_tatePeriod]
      exact one_mem _
    · rw [Option.elim_some, exp_primeLog]
      exact (algebraicClosure ℚ ℂ).toSubalgebra.natCast_mem _
  have ht := h _ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog)
    he linearIndependent_tatePeriod_primeLog
  rw [AlgebraicIndependent.option_iff] at ht ⊢
  refine ⟨ht.1, ?_⟩
  let R := Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range primeLog)
  intro hp
  have hi : IsAlgebraic R Complex.I := by
    have hmem : Complex.I ∈ R := R.algebraMap_mem ⟨Complex.I, Complex.isIntegral_I ℚ⟩
    exact isAlgebraic_algebraMap (A := ℂ) (⟨Complex.I, hmem⟩ : R)
  have h₂ : IsAlgebraic R (2 : ℂ) := by exact isAlgebraic_algebraMap (A := ℂ) (⟨2, by simp⟩ : R)
  exact ht.2 ((h₂.mul hp).mul hi)

end PrimeLogsB13

end

theorem Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs : (by
  classical
  exact
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
          Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))) := by
  exact PrimeLogsB13.fromLogs Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
