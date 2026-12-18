import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RepeatRemovalAsymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexPrimeWeights
import Mathlib.Topology.UniformSpace.HeineCantor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Mathlib.Analysis.Complex.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SampleEqualityPatterns
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/HarmonicPeriodicBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem harmonic_periodic_polynomial_one_sided_bound (P Q : Finset ℕ)
    (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (a M K : ℕ) (ha : 0 < a) (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (gate : Q → ZMod M → ℂ) (hgate : ∀ q z, ‖gate q z‖ ≤ 1)
    (hlow : ∀ p ∈ P, a ≤ p) (hhigh : ∀ p ∈ P, p < a + K * M)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    {n t : ℕ} (F : Q → Fin n → ClippedPolynomialFactor)
    (H : Q → Fin t → Polynomial ℝ) (keep : Q → (Fin t → Bool) → Bool)
    (B : ℝ) (R Bq : ℕ) (hB : 0 ≤ B)
    (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hcomplexity : ∀ q, polynomialWeightComplexity (F q) (H q) ≤ R)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (U : P → ℂ) (V : Q → ℂ) (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
        (χ q ((p : ℕ) : ZMod (q : ℕ)) *
          (gate q ((p : ℕ) : ZMod M) * polynomialAmplitude (F q) (H q) (keep q) (p : ℝ))))‖ ^ 2 ≤
      (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (((K * M : ℕ) : ℝ) / a * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  apply original_prior_periodic_polynomial_one_sided_bound (fun p : P => (p : ℕ)) Subtype.val_injective
    Q hprime χ hnonprincipal a M K ha hM gate hgate
    (fun p => hlow p p.property) (fun p => hhigh p p.property) F H keep B R Bq hB
    hbudget hcomplexity hBq (primeSubsetPrior P P) (primeSubsetPrior Q Q) U V
    ((∑ p ∈ P, (p : ℝ)⁻¹)⁻¹) ((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹)
    (by positivity) (by positivity) (primeSubsetPrior_nonneg P P)
  · exact (primeSubsetPrior_mass P P (Finset.Subset.refl _) hPmass.ne').le
  · exact primeSubsetPrior_atom P P
  · exact primeSubsetPrior_nonneg Q Q
  · exact (primeSubsetPrior_mass Q Q (Finset.Subset.refl _) hQmass.ne').le
  · intro q
    apply (primeSubsetPrior_atom Q Q q).trans
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hb (hbQ q q.property)) (by positivity)
  · exact hU
  · exact hV

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SupportedHistoryCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def supportedHistoryAmplitude {σ I : Type*} [Fintype I] {n : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (i : σ)
    (F : Fin n → ClippedPolynomialFactor) (x : ℤ) : ℂ :=
  (if ∀ j, smallDivisionTest
    (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i x) (N j)) (d j) (s j) then 1 else 0) *
    ((if ∀ j, (F j).polynomial.eval (x : ℝ) ∈ Set.Icc (F j).lo (F j).hi then 1 else 0) *
      ∏ j, (F j).profile ((F j).polynomial.eval (x : ℝ)))

theorem supportedHistoryAmplitude_eq {σ I : Type*} [Fintype I] {n : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (i : σ)
    (F : Fin n → ClippedPolynomialFactor) (M : ℕ) [NeZero M]
    (hd : ∀ j, d j ≠ 0) (hdiv : ∀ j, d j * s j ∣ (M : ℤ)) (x : ℤ) :
    supportedHistoryAmplitude N d s a i F x =
      clearedHistoryResidueGate N d s a i M (x : ZMod M) *
        polynomialAmplitude F (polynomialRangeBounds F) (polynomialRangeKeep n) (x : ℝ) := by
  rw [clearedHistoryResidueGate_exact N d s a i M hd hdiv x, polynomialAmplitude_range]
  rfl


theorem harmonic_supported_history_bound {σ I : Type*} [Fintype I] {n : ℕ}
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (a M K : ℕ) [NeZero M] (ha : 0 < a) (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (hlow : ∀ p ∈ P, a ≤ p) (hhigh : ∀ p ∈ P, p < a + K * M)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (N : Q → I → MvPolynomial σ ℤ) (d : Q → I → ℤ) (s : Q → I → ℕ)
    (fixed : Q → σ → ℤ) (coord : σ)
    (hd : ∀ q j, d q j ≠ 0) (hdiv : ∀ q j, d q j * s q j ∣ (M : ℤ))
    (F : Q → Fin n → ClippedPolynomialFactor) (B : ℝ) (D Bq : ℕ)
    (hB : 0 ≤ B) (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hdegree : ∀ q, (∑ j, (F q j).polynomial.natDegree) ≤ D)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (U : P → ℂ) (V : Q → ℂ) (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
        (χ q ((p : ℕ) : ZMod (q : ℕ)) *
          supportedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (p : ℕ)))‖ ^ 2 ≤
      (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (((K * M : ℕ) : ℝ) / a * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * (3 * D)) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  have he (q : Q) (p : P) : supportedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (p : ℕ) =
      clearedHistoryResidueGate (N q) (d q) (s q) (fixed q) coord M ((p : ℕ) : ZMod M) *
        polynomialAmplitude (F q) (polynomialRangeBounds (F q)) (polynomialRangeKeep n) (p : ℝ) := by
    simpa only [Int.cast_natCast] using supportedHistoryAmplitude_eq
      (N q) (d q) (s q) (fixed q) coord (F q) M (hd q) (hdiv q) (p : ℕ)
  simp_rw [he]
  apply harmonic_periodic_polynomial_one_sided_bound P Q hprime χ hnonprincipal a M K ha hM
    (fun q => clearedHistoryResidueGate (N q) (d q) (s q) (fixed q) coord M)
    (fun q => clearedHistoryResidueGate_norm (N q) (d q) (s q) (fixed q) coord M)
    hlow hhigh b hb hbQ hPmass hQmass F (fun q => polynomialRangeBounds (F q))
    (fun _ => polynomialRangeKeep n) B (3 * D) Bq hB hbudget _ hBq U V hU hV
  intro q
  exact (polynomialRange_complexity (F q)).trans (Nat.mul_le_mul_left 3 (hdegree q))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/GuardedHistoryCancellation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def guardedHistoryAmplitude {σ I : Type*} [Fintype I] {n t : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (i : σ)
    (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (x : ℤ) : ℂ :=
  (if ∀ j, smallDivisionTest
    (MvPolynomial.eval₂ (RingHom.id ℤ) (Function.update a i x) (N j)) (d j) (s j) then 1 else 0) *
    polynomialAmplitude F H keep (x : ℝ)

theorem guardedHistoryAmplitude_residue {σ I : Type*} [Fintype I] {n t : ℕ}
    (N : I → MvPolynomial σ ℤ) (d : I → ℤ) (s : I → ℕ) (a : σ → ℤ) (i : σ)
    (F : Fin n → ClippedPolynomialFactor) (H : Fin t → Polynomial ℝ)
    (keep : (Fin t → Bool) → Bool) (M : ℕ) [NeZero M]
    (hd : ∀ j, d j ≠ 0) (hdiv : ∀ j, d j * s j ∣ (M : ℤ)) (x : ℤ) :
    guardedHistoryAmplitude N d s a i F H keep x =
      clearedHistoryResidueGate N d s a i M (x : ZMod M) * polynomialAmplitude F H keep (x : ℝ) := by
  rw [clearedHistoryResidueGate_exact N d s a i M hd hdiv x]
  rfl

theorem harmonic_guarded_history_bound {σ I : Type*} [Fintype I] {n t : ℕ}
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (χ : ∀ q : Q, DirichletCharacter ℂ (q : ℕ)) (hnonprincipal : ∀ q, χ q ≠ 1)
    (a M K : ℕ) [NeZero M] (ha : 0 < a) (hM : ∀ q : Q, M.Coprime (q : ℕ))
    (hlow : ∀ p ∈ P, a ≤ p) (hhigh : ∀ p ∈ P, p < a + K * M)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (N : Q → I → MvPolynomial σ ℤ) (d : Q → I → ℤ) (s : Q → I → ℕ)
    (fixed : Q → σ → ℤ) (coord : σ)
    (hd : ∀ q j, d q j ≠ 0) (hdiv : ∀ q j, d q j * s q j ∣ (M : ℤ))
    (F : Q → Fin n → ClippedPolynomialFactor) (H : Q → Fin t → Polynomial ℝ)
    (keep : Q → (Fin t → Bool) → Bool) (B : ℝ) (R Bq : ℕ)
    (hB : 0 ≤ B) (hbudget : ∀ q, smoothPolynomialBudget (F q) ≤ B)
    (hcomplexity : ∀ q, polynomialWeightComplexity (F q) (H q) ≤ R)
    (hBq : ∀ q : Q, (q : ℕ) ≤ Bq)
    (U : P → ℂ) (V : Q → ℂ) (hU : ∀ p, ‖U p‖ ≤ 1) (hV : ∀ q, ‖V q‖ ≤ 1) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      (U p * ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) * V q *
        (χ q ((p : ℕ) : ZMod (q : ℕ)) *
          guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) (p : ℕ)))‖ ^ 2 ≤
      (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (((K * M : ℕ) : ℝ) / a * B ^ 2) +
          (M : ℝ) * ((3 ^ (2 * R) : ℕ) * (2 * (a : ℝ)⁻¹ * B ^ 2)) * (Bq : ℝ) ^ 2) := by
  have he (q : Q) (p : P) : guardedHistoryAmplitude (N q) (d q) (s q) (fixed q) coord
      (F q) (H q) (keep q) (p : ℕ) =
      clearedHistoryResidueGate (N q) (d q) (s q) (fixed q) coord M ((p : ℕ) : ZMod M) *
        polynomialAmplitude (F q) (H q) (keep q) (p : ℝ) := by
    simpa only [Int.cast_natCast] using guardedHistoryAmplitude_residue
      (N q) (d q) (s q) (fixed q) coord (F q) (H q) (keep q) M (hd q) (hdiv q) (p : ℕ)
  simp_rw [he]
  exact harmonic_periodic_polynomial_one_sided_bound P Q hprime χ hnonprincipal a M K ha hM
    (fun q => clearedHistoryResidueGate (N q) (d q) (s q) (fixed q) coord M)
    (fun q => clearedHistoryResidueGate_norm (N q) (d q) (s q) (fixed q) coord M)
    hlow hhigh b hb hbQ hPmass hQmass F H keep B R Bq hB hbudget hcomplexity hBq U V hU hV

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimePartitionVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

theorem complexPrimeInterval_partition (q a : ℕ) (s : ℕ → ℝ) (hs : Monotone s)
    (w : ℝ → ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, complexPrimeInterval q a (s j) (s (j + 1)) w) =
      complexPrimeInterval q a (s 0) (s N) w := by
  induction N with
  | zero => simp [complexPrimeInterval]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact complexPrimeInterval_add q a _ _ _ w (hs (Nat.zero_le _)) (hs (Nat.le_succ _))

theorem reciprocalPrimeInterval_partition (q a : ℕ) (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) :
    (∑ j ∈ Finset.range N, reciprocalPrimeInterval q a (Real.exp (s j)) (Real.exp (s (j + 1)))) =
      reciprocalPrimeInterval q a (Real.exp (s 0)) (Real.exp (s N)) := by
  induction N with
  | zero => simp [reciprocalPrimeInterval]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact reciprocalPrimeInterval_add q a _ _ _
        (Real.exp_le_exp.mpr (hs (Nat.zero_le _))) (Real.exp_le_exp.mpr (hs (Nat.le_succ _)))

theorem integral_Ioc_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ → ℝ) (hs : Monotone s) (N : ℕ) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc (s 0) (s N))) :
    (∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)), f y) =
      ∫ y in Set.Ioc (s 0) (s N), f y := by
  have heq (j : ℕ) : (∫ y in Set.Ioc (s j) (s (j + 1)), f y) =
      ∫ y in (s j)..(s (j + 1)), f y :=
    (intervalIntegral.integral_of_le (hs (Nat.le_succ _))).symm
  simp_rw [heq]
  rw [← intervalIntegral.integral_of_le (hs (Nat.zero_le _))]
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro j hj
  apply (hf.mono ?_).intervalIntegrable_of_Icc (hs (Nat.le_succ _))
  intro y hy
  exact ⟨(hs (Nat.zero_le _)).trans hy.1, hy.2.trans (hs (by omega))⟩


theorem PublishedProgressionInput.prime_partition_variation (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (s : ℕ → ℝ) (hs : Monotone s) (hs0 : 1 ≤ s 0) (N : ℕ) (hshort : s N ≤ s 0 + 1)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc (s 0) (s N))) (η : ℝ) (hη : 0 ≤ η)
    (hw : ∀ j < N, ∀ y ∈ Set.Ioc (s j) (s (j + 1)), ‖w y - w (s j)‖ ≤ η) :
    ‖complexPrimeInterval q a (s 0) (s N) w -
        ∫ y in Set.Ioc (s 0) (s N), w y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      discreteVariation (fun j => w (s j)) N *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s 0)) +
          Real.exp (-P.kappa * s 0 / Real.log (4 * (Q : ℝ)))) +
      η * (reciprocalPrimeInterval q a (Real.exp (s 0)) (Real.exp (s N)) +
        2 * (s N - s 0)) := by
  let A (j : ℕ) := complexPrimeInterval q a (s j) (s (j + 1)) w
  let B (j : ℕ) := w (s j) * (reciprocalPrimeInterval q a (Real.exp (s j)) (Real.exp (s (j + 1))) : ℂ)
  let C (j : ℕ) := w (s j) * (∫ y in Set.Ioc (s j) (s (j + 1)), selectedPrimeLogDensity P Q q a y : ℝ)
  let D (j : ℕ) := ∫ y in Set.Ioc (s j) (s (j + 1)), w y * (selectedPrimeLogDensity P Q q a y : ℂ)
  have hρ : ContinuousOn (selectedPrimeLogDensity P Q q a) (Set.Icc (s 0) (s N)) :=
    continuousOn_primeLogDensity _ _ _ (by linarith)
  have hA : ‖∑ j ∈ Finset.range N, (A j - B j)‖ ≤
      η * reciprocalPrimeInterval q a (Real.exp (s 0)) (Real.exp (s N)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range N, η * reciprocalPrimeInterval q a (Real.exp (s j)) (Real.exp (s (j + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact complexPrimeInterval_freeze q a _ _ w _ η (hw j (Finset.mem_range.mp hj))
      _ = _ := by rw [← Finset.mul_sum, reciprocalPrimeInterval_partition q a s hs N]
  have hD : ‖∑ j ∈ Finset.range N, (C j - D j)‖ ≤ 2 * η * (s N - s 0) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ Finset.range N, 2 * η * (s (j + 1) - s j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_sub_rev]
        apply complex_density_integral_freeze _ _ _ _ _
          (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q))
          (pageCoefficient_abs_le_one _ _) (pageBeta_le_one _)
          (hs0.trans (hs (Nat.zero_le _))) (hs (Nat.le_succ _)) w
        · apply hwc.mono
          intro y hy
          exact ⟨(hs (Nat.zero_le _)).trans hy.1,
            hy.2.trans (hs (by have := Finset.mem_range.mp hj; omega))⟩
        · exact hη
        · exact hw j (Finset.mem_range.mp hj)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub s]
  have hBC : ‖∑ j ∈ Finset.range N, (B j - C j)‖ ≤
      discreteVariation (fun j => w (s j)) N *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s 0)) +
          Real.exp (-P.kappa * s 0 / Real.log (4 * (Q : ℝ)))) := by
    simpa only [B, C, ← mul_sub, ← Complex.ofReal_sub] using
      P.weighted_prime_interval_variation hQ hq hqQ ha s hs hs0 N hshort (fun j => w (s j))
  have hid : complexPrimeInterval q a (s 0) (s N) w -
        (∫ y in Set.Ioc (s 0) (s N), w y * (selectedPrimeLogDensity P Q q a y : ℂ)) =
      (∑ j ∈ Finset.range N, (A j - B j)) +
        (∑ j ∈ Finset.range N, (B j - C j)) + (∑ j ∈ Finset.range N, (C j - D j)) := by
    have hcont : ContinuousOn (fun y => w y * (selectedPrimeLogDensity P Q q a y : ℂ))
        (Set.Icc (s 0) (s N)) := hwc.mul (Complex.continuous_ofReal.comp_continuousOn hρ)
    rw [← complexPrimeInterval_partition q a s hs w N,
      ← integral_Ioc_partition s hs N (fun y => w y * (selectedPrimeLogDensity P Q q a y : ℂ)) hcont]
    simp only [Finset.sum_sub_distrib, A, D]
    ring
  rw [hid]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith [add_le_add (add_le_add hA hBC) hD])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ContinuousIntervalMesh.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem continuous_interval_mesh (u v : ℝ) (huv : u ≤ v) (w : ℝ → ℂ)
    (hw : ContinuousOn w (Set.Icc u v)) (η : ℝ) (hη : 0 < η) :
    ∃ (s : ℕ → ℝ) (N : ℕ), 0 < N ∧ Monotone s ∧ s 0 = u ∧ s N = v ∧
      ∀ j < N, ∀ y ∈ Set.Ioc (s j) (s (j + 1)), ‖w y - w (s j)‖ ≤ η := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hw) η hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / δ)
  let N := n + 1
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hmesh : (v - u) / N < δ := by
    apply (div_lt_iff₀ hN).mpr
    have hh : (v - u) / δ < (N : ℝ) := hn.trans (by dsimp [N]; push_cast; linarith)
    have := (div_lt_iff₀ hδ).mp hh
    nlinarith
  let s : ℕ → ℝ := fun j => u + (v - u) * j / N
  have hs : Monotone s := by
    intro i j hij
    dsimp [s]
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij)
      (sub_nonneg.mpr huv)) hN.le
  have hs0 : s 0 = u := by simp [s]
  have hsN : s N = v := by dsimp [s]; field_simp; ring
  refine ⟨s, N, by dsimp [N]; omega, hs, hs0, hsN, ?_⟩
  intro j hj y hy
  have hsju : u ≤ s j := by rw [← hs0]; exact hs (Nat.zero_le _)
  have hsjv : s (j + 1) ≤ v := by rw [← hsN]; exact hs (by omega)
  have hsj : s j ∈ Set.Icc u v := ⟨hsju, (hs (Nat.le_succ _)).trans hsjv⟩
  have hyuv : y ∈ Set.Icc u v := ⟨hsju.trans hy.1.le, hy.2.trans hsjv⟩
  have hwidth : s (j + 1) - s j = (v - u) / N := by dsimp [s]; push_cast; ring
  have hdist : dist y (s j) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
    calc
      y - s j ≤ s (j + 1) - s j := sub_le_sub_right hy.2 _
      _ < δ := hwidth ▸ hmesh
  simpa only [dist_eq_norm] using (hmod y hyuv (s j) hsj hdist).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ContinuousPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory


theorem PublishedProgressionInput.continuous_prime_comparison (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    (w : ℝ → ℂ) (hwc : ContinuousOn w (Set.Icc u v)) (V : ℝ)
    (hV : ∀ (s : ℕ → ℝ), Monotone s → ∀ N, s 0 = u → s N = v →
      discreteVariation (fun j => w (s j)) N ≤ V) :
    ‖complexPrimeInterval q a u v w -
        ∫ y in Set.Ioc u v, w y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      V * (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
        Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ)))) := by
  let M := reciprocalPrimeInterval q a (Real.exp u) (Real.exp v) + 2 * (v - u)
  have hM : 0 ≤ M := add_nonneg (reciprocalPrimeInterval_nonneg q a _ _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr huv))
  have hM1 : 0 < M + 1 := by linarith
  have hE : 0 ≤ 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
      Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) := by
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.errorConstant_nonneg)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := ε / (M + 1)
  have hη : 0 < η := div_pos hε hM1
  obtain ⟨s, N, _hN, hs, hs0, hsN, hosc⟩ := continuous_interval_mesh u v huv w hwc η hη
  have hc : ContinuousOn w (Set.Icc (s 0) (s N)) := by simpa only [hs0, hsN] using hwc
  have hb := P.prime_partition_variation hQ hq hqQ ha s hs
    (by simpa only [hs0] using hu) N (by simpa only [hs0, hsN] using hshort)
    w hc η hη.le hosc
  rw [hs0, hsN] at hb
  apply hb.trans
  have hvar := mul_le_mul_of_nonneg_right (hV s hs N hs0 hsN) hE
  have hsmall : η * M ≤ ε := by
    have hid : η * (M + 1) = ε := by dsimp [η]; field_simp
    nlinarith
  exact add_le_add hvar hsmall

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SmoothPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped BigOperators

theorem ClippedPolynomialFactor.continuous_value (f : ClippedPolynomialFactor) :
    Continuous f.value := by
  have hp : LipschitzOnWith ⟨f.lip, f.lip_nonneg⟩ f.profile (Set.Icc f.lo f.hi) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (f.profile x) (f.profile y) ≤ f.lip * dist x y
    simpa only [dist_eq_norm, Real.norm_eq_abs] using f.lipschitz x hx y hy
  have hc : Continuous (fun x => clipRealInterval f.lo f.hi (f.polynomial.eval x)) :=
    continuous_const.max (continuous_const.min f.polynomial.continuous)
  apply continuousOn_univ.mp
  exact hp.continuousOn.comp hc.continuousOn
    (fun x _ => clipRealInterval_bounds f.lo f.hi _ f.lo_le_hi)

theorem continuous_smoothPolynomialWeight {n : ℕ} (F : Fin n → ClippedPolynomialFactor) :
    Continuous (smoothPolynomialWeight F) :=
  continuous_finsetProd _ (fun i _ => (F i).continuous_value)


theorem PublishedProgressionInput.smooth_prime_comparison (P : PublishedProgressionInput)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {n : ℕ} (F : Fin n → ClippedPolynomialFactor)
    (S : Finset ℝ) (hroots : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S)
    (hcode : rootCellCode S (Real.exp u) = rootCellCode S (Real.exp v)) :
    ‖complexPrimeInterval q a u v (fun y => smoothPolynomialWeight F (Real.exp y)) -
        ∫ y in Set.Ioc u v, smoothPolynomialWeight F (Real.exp y) *
          (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      smoothPolynomialBudget F *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ)))) := by
  apply P.continuous_prime_comparison hQ hq hqQ ha u v hu huv hshort _
    ((continuous_smoothPolynomialWeight F).comp Real.continuous_exp).continuousOn
  intro s hs N hs0 hsN
  apply smoothPolynomialWeight_variation F S hroots (fun j => Real.exp (s j))
    (Real.exp_monotone.comp hs) N
  have hlo : Real.exp u ≤ Real.exp (s (N - 1)) := by
    rw [← hs0]
    exact Real.exp_le_exp.mpr (hs (Nat.zero_le _))
  have hhi : Real.exp (s (N - 1)) ≤ Real.exp v := by
    rw [← hsN]
    exact Real.exp_le_exp.mpr (hs (Nat.sub_le _ _))
  rw [hs0]
  exact (rootCellCode_convex S hlo hhi hcode).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CompensatedPivotPrecision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators


def PivotDependencyScheme.compensatedEquations {N : ℕ} (D : PivotDependencyScheme N)
    (U L R p : Fin N → ℤ) : Prop :=
  ∀ j, (D.frequencies j).left * D.leftCoefficient p j * R j -
    (D.frequencies j).right * D.rightCoefficient p j * L j =
      (D.frequencies j).root * U j * p j

theorem PivotDependencyScheme.compensated_pivot_prefix_precision {N : ℕ} (D : PivotDependencyScheme N)
    (R k J : ℕ) (U : Fin N → ℤ) (hU : ∀ j, IsCoprime (U j) (R : ℤ)) (hdepth : ∀ j, D.depth j ≤ k)
    (hs : ∀ j, (D.frequencies j).root ≠ 0)
    (hsR : ∀ j, (D.frequencies j).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.compensatedEquations U L₁ R₁ p₁) (heq₂ : D.compensatedEquations U L₂ R₂ p₂)
    (hL : ∀ j, j.val < J → L₁ j ≡ L₂ j [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ j, j.val < J → R₁ j ≡ R₂ j [ZMOD (R : ℤ) ^ (k + 2)]) :
    ∀ j, j.val < J → p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k + 1 - D.depth j)] := by
  intro j hj
  have hall : ∀ a : ℕ, ∀ j : Fin N, j.val = a → j.val < J →
      p₁ j ≡ p₂ j [ZMOD (R : ℤ) ^ (k + 1 - D.depth j)] := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro j hja hj
      have hcoeff (C : ℤ) (A : Finset (Fin N))
          (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
          ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
            [ZMOD (R : ℤ) ^ (k + 2 - D.depth j)] := by
        apply ancestorCoefficient_modEq
        intro i hi
        obtain ⟨hij, hdij⟩ := hA i hi
        have hp := ih i.val (by omega) i rfl (by omega)
        exact hp.of_dvd (pow_dvd_pow (R : ℤ) (by have := hdepth i; have := hdepth j; omega))
      have hcL := hcoeff (D.fixedLeft j) (D.ancestorsLeft j) (D.earlierLeft j)
      have hcR := hcoeff (D.fixedRight j) (D.ancestorsRight j) (D.earlierRight j)
      have hlj := (hL j hj).of_dvd (pow_dvd_pow (R : ℤ) (Nat.sub_le (k + 2) (D.depth j)))
      have hrj := (hR j hj).of_dvd (pow_dvd_pow (R : ℤ) (Nat.sub_le (k + 2) (D.depth j)))
      have hnum := ((hcL.mul_left (D.frequencies j).left).mul hrj).sub
        ((hcR.mul_left (D.frequencies j).right).mul hlj)
      have hroot : (D.frequencies j).root ∣ (R : ℤ) :=
        Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (hsR j))
      have hx := reversal_residue_precision (R : ℤ) (D.frequencies j).root (U j) (U j)
        ((D.frequencies j).left * D.leftCoefficient p₁ j * R₁ j -
          (D.frequencies j).right * D.rightCoefficient p₁ j * L₁ j)
        ((D.frequencies j).left * D.leftCoefficient p₂ j * R₂ j -
          (D.frequencies j).right * D.rightCoefficient p₂ j * L₂ j)
        (p₁ j) (p₂ j) (k + 1 - D.depth j) (hs j) hroot (hU j) (heq₁ j) (heq₂ j)
        (by
          have he : k + 1 - D.depth j + 1 = k + 2 - D.depth j := by have := hdepth j; omega
          rw [he]
          exact hnum) (.refl (U j))
      exact hx
  exact hall j.val j rfl hj


theorem PivotDependencyScheme.compensated_coefficients_prefix_precision {N : ℕ}
    (D : PivotDependencyScheme N) (R k : ℕ) (U : Fin N → ℤ)
    (hU : ∀ i, IsCoprime (U i) (R : ℤ)) (j : Fin N)
    (hdepth : ∀ i, D.depth i ≤ k) (hs : ∀ i, (D.frequencies i).root ≠ 0)
    (hsR : ∀ i, (D.frequencies i).root.natAbs ∣ R)
    (L₁ R₁ p₁ L₂ R₂ p₂ : Fin N → ℤ)
    (heq₁ : D.compensatedEquations U L₁ R₁ p₁) (heq₂ : D.compensatedEquations U L₂ R₂ p₂)
    (hL : ∀ i, i.val < j.val → L₁ i ≡ L₂ i [ZMOD (R : ℤ) ^ (k + 2)])
    (hR : ∀ i, i.val < j.val → R₁ i ≡ R₂ i [ZMOD (R : ℤ) ^ (k + 2)]) :
    D.leftCoefficient p₁ j ≡ D.leftCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] ∧
      D.rightCoefficient p₁ j ≡ D.rightCoefficient p₂ j [ZMOD (D.frequencies j).root.natAbs] := by
  have hp := D.compensated_pivot_prefix_precision R k j.val U hU hdepth hs hsR L₁ R₁ p₁ L₂ R₂ p₂ heq₁ heq₂ hL hR
  have hcoeff (C : ℤ) (A : Finset (Fin N))
      (hA : ∀ i ∈ A, i.val < j.val ∧ D.depth i < D.depth j) :
      ancestorCoefficient C A p₁ ≡ ancestorCoefficient C A p₂
        [ZMOD (D.frequencies j).root.natAbs] := by
    apply ancestorCoefficient_modEq
    intro i hi
    obtain ⟨hij, _⟩ := hA i hi
    apply (hp i hij).of_dvd
    exact (Int.natCast_dvd_natCast.mpr (hsR j)).trans
      (dvd_pow_self (R : ℤ) (by have := hdepth i; omega))
  exact ⟨hcoeff _ _ (D.earlierLeft j), hcoeff _ _ (D.earlierRight j)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkDistinctnessRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem productPrior_pair_collision_le {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1) (α : ℝ) (hmax : ∀ i a, μ i a ≤ α)
    (i j : Fin n) (hij : i ≠ j) :
    (∑ x : Fin n → A, productPrior μ x * if x i = x j then (1 : ℝ) else 0) ≤ α := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [sum_productPrior_insertNth μ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have hs (x : Fin n → A) :
        (∑ a, μ i a * if a = x t then (1 : ℝ) else 0) = μ i (x t) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hs]
    calc
      _ ≤ ∑ x : Fin n → A, productPrior (fun j => μ (i.succAbove j)) x * α :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmax i (x t))
          (productPrior_nonneg _ (fun j a => hμ (i.succAbove j) a) x)
      _ = α := by rw [← Finset.sum_mul, productPrior_mass _ (fun j => hmass (i.succAbove j)), one_mul]


theorem productPrior_noninjective_le {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1) (α : ℝ) (hα : 0 ≤ α)
    (hmax : ∀ i a, μ i a ≤ α) :
    (∑ x : Fin n → A, productPrior μ x * if Function.Injective x then (0 : ℝ) else 1) ≤
      (n : ℝ) ^ 2 * α := by
  let bad := fun (x : Fin n → A) (ij : Fin n × Fin n) =>
    if ij.1 ≠ ij.2 ∧ x ij.1 = x ij.2 then (1 : ℝ) else 0
  have hpoint (x : Fin n → A) :
      (if Function.Injective x then (0 : ℝ) else 1) ≤ ∑ ij, bad x ij := by
    by_cases hx : Function.Injective x
    · rw [ite_eq_left hx]
      exact Finset.sum_nonneg fun ij _ => by dsimp [bad]; positivity
    · rw [ite_eq_right hx]
      have hw : ∃ i j, i ≠ j ∧ x i = x j := by
        by_contra! h
        exact hx (fun i j hij => by by_contra hne; exact h i j hne hij)
      obtain ⟨i, j, hij, heq⟩ := hw
      calc
        (1 : ℝ) = bad x (i, j) := by simp [bad, hij, heq]
        _ ≤ ∑ ij, bad x ij := Finset.single_le_sum
          (fun ij _ => by dsimp [bad]; positivity) (Finset.mem_univ _)
  calc
    _ ≤ ∑ x : Fin n → A, productPrior μ x * ∑ ij, bad x ij :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x)
        (productPrior_nonneg μ hμ x)
    _ = ∑ ij, ∑ x : Fin n → A, productPrior μ x * bad x ij := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ij : Fin n × Fin n, α := by
      apply Finset.sum_le_sum
      intro ij _
      by_cases hij : ij.1 = ij.2
      · simpa [bad, hij] using hα
      · simpa [bad, hij] using
          productPrior_pair_collision_le μ hμ hmass α hmax ij.1 ij.2 hij
    _ = (n : ℝ) ^ 2 * α := by simp [pow_two, mul_assoc]


theorem bulk_distinctness_removal {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1) (α : ℝ) (hα : 0 ≤ α)
    (hmax : ∀ i a, μ i a ≤ α) (F : (Fin n → A) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ x : Fin n → A, (productPrior μ x : ℂ) *
        (if Function.Injective x then F x else 0)) -
      ∑ x : Fin n → A, (productPrior μ x : ℂ) * F x‖ ≤ B * (n : ℝ) ^ 2 * α := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x : Fin n → A, B * (productPrior μ x *
        if Function.Injective x then (0 : ℝ) else 1) := by
      apply norm_sum_le_of_le
      intro x _
      by_cases hx : Function.Injective x
      · simp [hx]
      · simp only [hx, ite_false, mul_zero, zero_sub, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (productPrior_nonneg μ hμ x), mul_one]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hF x)
          (productPrior_nonneg μ hμ x)
    _ = B * ∑ x : Fin n → A, productPrior μ x *
        if Function.Injective x then (0 : ℝ) else 1 := (Finset.mul_sum _ _ _).symm
    _ ≤ B * ((n : ℝ) ^ 2 * α) := mul_le_mul_of_nonneg_left
      (productPrior_noninjective_le μ hμ hmass α hα hmax) hB
    _ = _ := by ring


theorem original_bulk_distinctness_removal {n : ℕ}
    (P : Finset ℕ) (Q : Fin n → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (H T : ℝ) (hmass : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹)⁻¹ ≤ Real.exp H)
    (hlow : ∀ i p, p ∈ Q i → Real.exp T ≤ (p : ℝ))
    (F : (Fin n → P) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖(∑ x : Fin n → P, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) *
        (if Function.Injective x then F x else 0)) -
      ∑ x : Fin n → P, (productPrior (fun i => primeSubsetPrior P (Q i)) x : ℂ) * F x‖ ≤
      B * (n : ℝ) ^ 2 * Real.exp (H - T) := by
  have hmax (i : Fin n) (p : P) : primeSubsetPrior P (Q i) p ≤ Real.exp (H - T) := by
    by_cases hp : (p : ℕ) ∈ Q i
    · exact primeSubsetPrior_le_exp P (Q i) p H T (hmass i) (hlow i p hp)
    · simpa only [primeSubsetPrior, hp, ite_false] using Real.exp_nonneg (H - T)
  have h := bulk_distinctness_removal (fun i => primeSubsetPrior P (Q i))
    (fun i p => primeSubsetPrior_nonneg P (Q i) p)
    (fun i => primeSubsetPrior_mass P (Q i) (hQP i) (hQ i))
    (Real.exp (H - T)) (Real.exp_nonneg _) hmax F B hB hF
  simp only [finite_univ_canonical] at h ⊢
  convert h using 1
  congr 2
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  split_ifs <;> rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResidueMixtures.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem bulk_residue_mixture_integral {J C R : Type*}
    [Fintype J] [Fintype C] [Fintype R]
    (Z : J → ℝ) (hZ : ∀ j, 0 ≤ Z j)
    (μ : R → J → C → Measure ℝ) [∀ z j c, IsFiniteMeasure (μ z j c)]
    (f : R → BulkIntegrand J) :
    (∑ z, ∫ y, f z y ∂Measure.pi (fun j => bulkCellMixture (Z j) (μ z j))) =
      ((∏ j, Z j : ℝ) : ℂ) * ∑ c : J → C, ∑ z,
        ∫ y, f z y ∂Measure.pi (fun j => μ z j (c j)) := by
  simp_rw [BulkIntegrand.integral_product_mixtures _ Z hZ]
  rw [← Finset.mul_sum, Finset.sum_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WholeShellGeometry.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def wholeShellLower (a b : ℝ) (c : Fin (wholePrimeGridCount b)) : ℝ :=
  Real.exp a + (c : ℝ) * ((Real.exp b - Real.exp a) / (wholePrimeGridCount b : ℝ))

noncomputable def wholeShellUpper (a b : ℝ) (c : Fin (wholePrimeGridCount b)) : ℝ :=
  Real.exp a + ((c : ℝ) + 1) * ((Real.exp b - Real.exp a) / (wholePrimeGridCount b : ℝ))

theorem whole_shell_geometry (a b : ℝ) (hab : a ≤ b) :
    (∀ c, Real.exp a ≤ wholeShellLower a b c) ∧
    (∀ c, wholeShellLower a b c ≤ wholeShellUpper a b c) ∧
    (∀ c, wholeShellUpper a b c ≤ wholeShellLower a b c + 1) ∧
    (∀ c d, c ≠ d → wholeShellUpper a b c ≤ wholeShellLower a b d ∨
      wholeShellUpper a b d ≤ wholeShellLower a b c) := by
  have hwidth : Real.exp b - Real.exp a ≤ (wholePrimeGridCount b : ℝ) := by
    have hc := Nat.le_ceil (Real.exp (b + 1))
    have he : Real.exp b ≤ Real.exp (b + 1) := Real.exp_le_exp.mpr (by linarith)
    unfold wholePrimeGridCount
    push_cast
    linarith [Real.exp_pos a]
  have hh := interval_grid_width (wholePrimeGridCount_pos b)
    (Real.exp_le_exp.mpr hab) hwidth
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    dsimp only [wholeShellLower]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hh.1)
  · intro c
    dsimp only [wholeShellLower, wholeShellUpper]
    nlinarith [hh.1]
  · intro c
    dsimp only [wholeShellLower, wholeShellUpper]
    nlinarith [hh.2.1]
  · intro c d hcd
    rcases lt_or_gt_of_ne hcd with hlt | hgt
    · left
      have h : (c : ℝ) + 1 ≤ d := by
        exact_mod_cast (show c.val + 1 ≤ d.val from hlt)
      dsimp only [wholeShellLower, wholeShellUpper]
      nlinarith [hh.1]
    · right
      have h : (d : ℝ) + 1 ≤ c := by
        exact_mod_cast (show d.val + 1 ≤ c.val from hgt)
      dsimp only [wholeShellLower, wholeShellUpper]
      nlinarith [hh.1]

theorem whole_shell_support (q : ℕ) [NeZero q] (a b : ℝ) (hab : a ≤ b)
    (hq : (q : ℝ) ≤ Real.exp (Real.exp a)) :
    primeCellSupport q (fun c : Fin (wholePrimeGridCount b) × (ZMod q)ˣ => c.2.val.val)
      (fun c => wholeShellLower a b c.1) (fun c => wholeShellUpper a b c.1) =
      primeLogCellSet 1 0 (Real.exp a) (Real.exp b) := by
  exact whole_interval_prime_grid_support q a b hab hq

end Ostmann

end OAI

end
