import Mathlib
import Conjectures.EmberEdisonNumberTheory.AxiommathDedekindPrimeEulerRegroup.PrimeFactorization

/-
SPDX-License-Identifier: Apache-2.0
Uses the prime ideal factorization adapted from AxiomMath/DedekindZetaZeroFree.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/Arithmetic/Ideals/PrimeFactorization.lean
-/

noncomputable section

open Ideal IsDedekindDomain UniqueFactorizationMonoid
open NumberField
open scoped Classical
open DedekindZetaZeroFree.Odlyzko

namespace DedekindZetaZeroFree.AbelianQuotient

section PrimeWeights

variable {K : Type} [Field K] [NumberField K]

/-- The product of the weights of the height one primes occurring in a multiset. -/
private noncomputable def primeMultisetWeight (a : HeightOneSpectrum (𝓞 K) → ℂ)
    (m : Multiset (HeightOneSpectrum (𝓞 K))) : ℂ :=
  (m.map a).prod

/-- The multiset of height one prime factors of a nonzero ideal. -/
private noncomputable def primeFactorMultiset (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Multiset (HeightOneSpectrum (𝓞 K)) :=
  idealPrimeFactors K ⟨I, hI⟩

/-- The weight of an ideal induced by the weights `a` on the height one primes: the product of the
weights of the prime factors of a nonzero ideal, and `0` for the zero ideal. -/
noncomputable def idealPrimeWeight (a : HeightOneSpectrum (𝓞 K) → ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I = ⊥ then 0 else primeMultisetWeight a (primeFactorMultiset I h)

/-- The unit ideal of `𝓞 K` is not the zero ideal. -/
private lemma ideal_top_ne_bot : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := by
  intro h
  have h1 : (1 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by rw [← h]; exact Submodule.mem_top
  have h2 : (1 : 𝓞 K) = 0 := (Submodule.mem_bot (𝓞 K)).1 h1
  exact one_ne_zero h2

/-- A product of two nonzero ideals of `𝓞 K` is nonzero. -/
private lemma ideal_mul_ne_bot {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I * J ≠ ⊥ := by
  exact fun h => (Ideal.mul_eq_bot.mp h).elim hI hJ

/-- The weight of a multiset of height one primes respects the multiset sum. -/
private lemma primeMultisetWeight_add (a : HeightOneSpectrum (𝓞 K) → ℂ)
    (m n : Multiset (HeightOneSpectrum (𝓞 K))) :
    primeMultisetWeight a (m + n) = primeMultisetWeight a m * primeMultisetWeight a n := by
  unfold primeMultisetWeight
  rw [Multiset.map_add, Multiset.prod_add]

omit [NumberField K] in
/-- The inverse construction `idealOfPrimeFactors` turns the multiset sum of two prime factor
multisets into the product of the corresponding ideals. -/
private lemma idealOfPrimeFactors_mul_ideal (m n : Multiset (HeightOneSpectrum (𝓞 K))) :
    (idealOfPrimeFactors K (m + n) : Ideal (𝓞 K)) =
      (idealOfPrimeFactors K m : Ideal (𝓞 K)) * (idealOfPrimeFactors K n : Ideal (𝓞 K)) := by
  simp only [idealOfPrimeFactors_coe]
  rw [Multiset.map_add, Multiset.prod_add]

/-- The multiset of prime factors of a product of two nonzero ideals is the multiset sum of the
multisets of prime factors of the two factors. -/
private lemma primeFactorMultiset_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    primeFactorMultiset (I * J) (ideal_mul_ne_bot hI hJ) =
      primeFactorMultiset I hI + primeFactorMultiset J hJ := by
  have hsub : (⟨I * J, ideal_mul_ne_bot hI hJ⟩ : NonzeroIdeal K) =
      idealOfPrimeFactors K (primeFactorMultiset I hI + primeFactorMultiset J hJ) := by
    apply Subtype.ext
    calc (I * J : Ideal (𝓞 K)) =
        (idealOfPrimeFactors K (primeFactorMultiset I hI) : Ideal (𝓞 K)) *
          (idealOfPrimeFactors K (primeFactorMultiset J hJ) : Ideal (𝓞 K)) := by
          rw [show (idealOfPrimeFactors K (primeFactorMultiset I hI) : Ideal (𝓞 K)) = I from
              congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors K ⟨I, hI⟩),
            show (idealOfPrimeFactors K (primeFactorMultiset J hJ) : Ideal (𝓞 K)) = J from
              congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors K ⟨J, hJ⟩)]
      _ = (idealOfPrimeFactors K (primeFactorMultiset I hI + primeFactorMultiset J hJ) :
            Ideal (𝓞 K)) :=
            (idealOfPrimeFactors_mul_ideal _ _).symm
  calc primeFactorMultiset (I * J) (ideal_mul_ne_bot hI hJ) =
        idealPrimeFactors K ⟨I * J, ideal_mul_ne_bot hI hJ⟩ := rfl
    _ = idealPrimeFactors K
        (idealOfPrimeFactors K (primeFactorMultiset I hI + primeFactorMultiset J hJ)) :=
          congrArg (idealPrimeFactors K) hsub
    _ = primeFactorMultiset I hI + primeFactorMultiset J hJ :=
          idealPrimeFactors_idealOfPrimeFactors K _

/-- The multiset of prime factors of a prime ideal is the singleton of that prime. -/
private lemma primeFactorMultiset_singleton (P : HeightOneSpectrum (𝓞 K)) :
    primeFactorMultiset P.asIdeal P.ne_bot = {P} := by
  have h : (idealOfPrimeFactors K ({P} : Multiset (HeightOneSpectrum (𝓞 K))) : Ideal (𝓞 K)) =
      P.asIdeal := by
    rw [idealOfPrimeFactors_coe]
    simp
  have hsub : (⟨P.asIdeal, P.ne_bot⟩ : NonzeroIdeal K) = idealOfPrimeFactors K {P} := by
    apply Subtype.ext
    exact h.symm
  calc primeFactorMultiset P.asIdeal P.ne_bot = idealPrimeFactors K ⟨P.asIdeal, P.ne_bot⟩ := rfl
    _ = idealPrimeFactors K (idealOfPrimeFactors K {P}) := congrArg (idealPrimeFactors K) hsub
    _ = {P} := idealPrimeFactors_idealOfPrimeFactors K {P}

/-- The multiset of prime factors of the unit ideal is empty. -/
private lemma primeFactorMultiset_one (h : (1 : Ideal (𝓞 K)) ≠ ⊥) :
    primeFactorMultiset (1 : Ideal (𝓞 K)) h = 0 := by
  have hsub : (⟨(1 : Ideal (𝓞 K)), h⟩ : NonzeroIdeal K) = idealOfPrimeFactors K 0 := by
    apply Subtype.ext
    rw [idealOfPrimeFactors_coe]
    simp
  calc primeFactorMultiset (1 : Ideal (𝓞 K)) h = idealPrimeFactors K ⟨(1 : Ideal (𝓞 K)), h⟩ := rfl
    _ = idealPrimeFactors K (idealOfPrimeFactors K 0) := congrArg (idealPrimeFactors K) hsub
    _ = 0 := idealPrimeFactors_idealOfPrimeFactors K 0

/-- The weight of the zero ideal is zero. -/
private lemma idealPrimeWeight_bot (a : HeightOneSpectrum (𝓞 K) → ℂ) :
    idealPrimeWeight a (⊥ : Ideal (𝓞 K)) = 0 := by
  unfold idealPrimeWeight
  exact dite_eq_left rfl

/-- The weight of the unit ideal is one. -/
private lemma idealPrimeWeight_one (a : HeightOneSpectrum (𝓞 K) → ℂ) :
    idealPrimeWeight a (1 : Ideal (𝓞 K)) = 1 := by
  have hne : (1 : Ideal (𝓞 K)) ≠ ⊥ := by
    rw [Ideal.one_eq_top]
    exact ideal_top_ne_bot
  have hfac : primeFactorMultiset (1 : Ideal (𝓞 K)) hne = 0 :=
    primeFactorMultiset_one hne
  simp only [idealPrimeWeight, dite_eq_right hne, hfac, primeMultisetWeight, Multiset.map_zero,
    Multiset.prod_zero]

/-- The weight of a prime ideal is the weight of that prime. -/
lemma idealPrimeWeight_prime (a : HeightOneSpectrum (𝓞 K) → ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    idealPrimeWeight a P.asIdeal = a P := by
  have hne : P.asIdeal ≠ ⊥ := P.ne_bot
  have hfac : primeFactorMultiset P.asIdeal hne = {P} :=
    primeFactorMultiset_singleton P
  simp only [idealPrimeWeight, dite_eq_right hne, hfac, primeMultisetWeight, Multiset.map_singleton,
    Multiset.prod_singleton]

/-- The weight of a product of ideals is the product of the weights. -/
private lemma idealPrimeWeight_mul (a : HeightOneSpectrum (𝓞 K) → ℂ) (I J : Ideal (𝓞 K)) :
    idealPrimeWeight a (I * J) = idealPrimeWeight a I * idealPrimeWeight a J := by
  by_cases hI : I = ⊥
  · simp only [hI, Ideal.bot_mul, idealPrimeWeight_bot, zero_mul]
  by_cases hJ : J = ⊥
  · simp only [hJ, Ideal.mul_bot, idealPrimeWeight_bot, mul_zero]
  have hIJ : I * J ≠ ⊥ := ideal_mul_ne_bot hI hJ
  have hfac : primeFactorMultiset (I * J) hIJ =
      primeFactorMultiset I hI + primeFactorMultiset J hJ :=
    primeFactorMultiset_mul hI hJ
  simp only [idealPrimeWeight, dite_eq_right hI, dite_eq_right hJ, dite_eq_right hIJ]
  rw [hfac]
  exact primeMultisetWeight_add a _ _

omit [NumberField K] in
/-- The weight of a multiset of height one primes has norm at most one. -/
private lemma primeMultisetWeight_norm_le_one (a : HeightOneSpectrum (𝓞 K) → ℂ)
    (ha : ∀ P, ‖a P‖ ≤ 1) (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    ‖primeMultisetWeight a m‖ ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [primeMultisetWeight]
  | cons P m ih =>
      have ih' : ‖(m.map a).prod‖ ≤ 1 := ih
      rw [primeMultisetWeight, Multiset.map_cons, Multiset.prod_cons, Complex.norm_mul]
      calc ‖a P‖ * ‖(m.map a).prod‖ ≤ 1 * ‖(m.map a).prod‖ :=
            mul_le_mul_of_nonneg_right (ha P) (norm_nonneg _)
        _ = ‖(m.map a).prod‖ := by simp
        _ ≤ 1 := ih'

/-- The weight of an ideal has norm at most one. -/
private lemma idealPrimeWeight_norm_le_one (a : HeightOneSpectrum (𝓞 K) → ℂ)
    (ha : ∀ P, ‖a P‖ ≤ 1) (I : Ideal (𝓞 K)) : ‖idealPrimeWeight a I‖ ≤ 1 := by
  by_cases hI : I = ⊥
  · rw [hI, idealPrimeWeight_bot]
    simp
  · have h := primeMultisetWeight_norm_le_one a ha (primeFactorMultiset I hI)
    simpa only [idealPrimeWeight, dite_eq_right hI] using h

/-- The monoid homomorphism with zero on the ideal monoid induced by the weights `a` on the height
one primes.  This is the entry point for downstream users. -/
noncomputable def idealPrimeWeightHom (a : HeightOneSpectrum (𝓞 K) → ℂ) : Ideal (𝓞 K) →*₀ ℂ :=
  { toFun := idealPrimeWeight a
    map_zero' := idealPrimeWeight_bot a
    map_mul' := idealPrimeWeight_mul a
    map_one' := idealPrimeWeight_one a }

/-- The homomorphism `idealPrimeWeightHom` evaluates to `idealPrimeWeight`. -/
lemma idealPrimeWeightHom_apply (a : HeightOneSpectrum (𝓞 K) → ℂ) (I : Ideal (𝓞 K)) :
    idealPrimeWeightHom a I = idealPrimeWeight a I := by
  rfl

end PrimeWeights

/-- Weights on the height one primes of `𝓞 K` extend to weights on all ideals of `𝓞 K`: there is a
monoid homomorphism with zero `w : Ideal (𝓞 K) →*₀ ℂ` with `w P.asIdeal = a P` for every height
one prime `P` and `‖w I‖ ≤ 1` for every ideal `I`. -/
theorem idealPrimeWeightExtension
    (K : Type) [Field K] [NumberField K]
    (a : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ)
    (ha : ∀ P, ‖a P‖ ≤ 1) :
    ∃ w : Ideal (NumberField.RingOfIntegers K) →*₀ ℂ,
      (∀ P, w P.asIdeal = a P) ∧ (∀ I, ‖w I‖ ≤ 1) := by
  refine ⟨idealPrimeWeightHom a, ?_, ?_⟩
  · intro P
    rw [idealPrimeWeightHom_apply]
    exact idealPrimeWeight_prime a P
  · intro I
    rw [idealPrimeWeightHom_apply]
    exact idealPrimeWeight_norm_le_one a ha I

end DedekindZetaZeroFree.AbelianQuotient

end
