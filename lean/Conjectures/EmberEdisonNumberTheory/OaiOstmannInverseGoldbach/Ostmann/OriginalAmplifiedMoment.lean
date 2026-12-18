import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourZeroSet
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PopulatedKernelSelection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.JacobiPrimeSeries
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedPairIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeFamilyCard
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeReciprocalBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AveragedArithmeticTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InfiniteSplitMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def retainedSplitTerm (d : ℤ) (D Q : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n ≤ Q ∧ ¬n ∣ D ∧ jacobiSym d n = 1 then unsignedPrimeTerm s n else 0

noncomputable def divisorPrimeTerm (D : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n ∣ D then unsignedPrimeTerm s n else 0

theorem retainedSplitTerm_support (d : ℤ) (D Q : ℕ) (s : ℝ) (n : ℕ)
    (hn : n ∉ Nat.primesLE Q) : retainedSplitTerm d D Q s n = 0 := by
  by_cases hp : n.Prime
  · have hnQ : ¬n ≤ Q := fun h => hn (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    simp [retainedSplitTerm, hnQ]
  · simp [retainedSplitTerm, unsignedPrimeTerm, hp]

theorem retainedSplitTerm_summable (d : ℤ) (D Q : ℕ) (s : ℝ) :
    Summable (retainedSplitTerm d D Q s) :=
  summable_of_ne_finset_zero (s := Nat.primesLE Q) (retainedSplitTerm_support d D Q s)

theorem retainedSplitTerm_tsum (d : ℤ) (D Q : ℕ) (s : ℝ) :
    (∑' n, retainedSplitTerm d D Q s n) =
      ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
        Real.log p / (p : ℝ) ^ s := by
  rw [tsum_eq_sum (s := Nat.primesLE Q) (retainedSplitTerm_support d D Q s), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [retainedSplitTerm, unsignedPrimeTerm, (Nat.mem_primesLE.mp hp).1,
    (Nat.mem_primesLE.mp hp).2, ite_true, true_and]

theorem divisorPrimeTerm_support (D : ℕ) (hD : 0 < D) (s : ℝ) (n : ℕ)
    (hn : n ∉ D.primeFactors) : divisorPrimeTerm D s n = 0 := by
  by_cases hp : n.Prime
  · have hd : ¬n ∣ D := fun h => hn (Nat.mem_primeFactors.mpr ⟨hp, h, hD.ne'⟩)
    simp [divisorPrimeTerm, hd]
  · simp [divisorPrimeTerm, unsignedPrimeTerm, hp]

theorem divisorPrimeTerm_summable (D : ℕ) (hD : 0 < D) (s : ℝ) :
    Summable (divisorPrimeTerm D s) :=
  summable_of_ne_finset_zero (s := D.primeFactors) (divisorPrimeTerm_support D hD s)

theorem divisorPrimeTerm_mass (D Y : ℕ) (s : ℝ) (hD : 0 < D) (hY : 0 < Y) (hs : 1 ≤ s) :
    (∑' n, divisorPrimeTerm D s n) ≤ Y + Real.log D / Y := by
  have hP : ∀ p ∈ D.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hf : D.primeFactors.filter (fun p => p ∣ D) = D.primeFactors :=
    Finset.filter_true_of_mem (fun p hp => (Nat.mem_primeFactors.mp hp).2.1)
  have hb := prime_divisor_mass_bound D.primeFactors D Y s hP hD hY hs
  rw [hf] at hb
  rw [tsum_eq_sum (s := D.primeFactors) (divisorPrimeTerm_support D hD s)]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [divisorPrimeTerm, unsignedPrimeTerm, (Nat.mem_primeFactors.mp hp).1,
    (Nat.mem_primeFactors.mp hp).2.1, ite_true]


theorem split_prime_pointwise (d : ℤ) (D Q : ℕ) (s : ℝ) (hdD : d.natAbs ∣ D) (n : ℕ) :
    unsignedPrimeTerm s n + jacobiPrimeTerm d s n ≤
      2 * retainedSplitTerm d D Q s n + 2 * unsignedPrimeTail Q s n + 2 * divisorPrimeTerm D s n := by
  by_cases hp : n.Prime
  · let w := Real.log n / (n : ℝ) ^ s
    have hw : 0 ≤ w := by
      simpa only [w, unsignedPrimeTerm, ite_eq_left hp] using unsignedPrimeTerm_nonneg s n
    have hj : jacobiPrimeTerm d s n = w * (jacobiSym d n : ℝ) := by
      simp only [jacobiPrimeTerm, ite_eq_left hp, w]
      ring
    rw [hj]
    simp only [unsignedPrimeTerm, ite_eq_left hp, retainedSplitTerm, divisorPrimeTerm, unsignedPrimeTail]
    change w + w * (jacobiSym d n : ℝ) ≤
      2 * (if n ≤ Q ∧ ¬n ∣ D ∧ jacobiSym d n = 1 then w else 0) +
      2 * (if Q < n then w else 0) + 2 * (if n ∣ D then w else 0)
    rcases jacobiSym.trichotomy d n with hz | ho | hm
    · have hnD : n ∣ D := by
        by_contra hnot
        exact jacobi_ne_zero_of_prime_not_dvd d hp (fun h => hnot (h.trans hdD)) hz
      simp only [hz, Int.cast_zero, mul_zero, add_zero, hnD, ite_true]
      split_ifs <;> linarith
    · by_cases hnQ : n ≤ Q <;> by_cases hnD : n ∣ D <;>
        simp [ho, hnQ, hnD, show Q < n ↔ ¬n ≤ Q by omega] <;> linarith
    · simp only [hm, Int.cast_neg, Int.cast_one, mul_neg_one, add_neg_cancel]
      positivity
  · simp [unsignedPrimeTerm, jacobiPrimeTerm, retainedSplitTerm, unsignedPrimeTail,
      divisorPrimeTerm, hp]


theorem retained_split_mass_from_series (d : ℤ) (D Q Y : ℕ) (s L B T : ℝ)
    (hdD : d.natAbs ∣ D) (hD : 0 < D) (hY : 0 < Y) (hs : 1 ≤ s)
    (hu : Summable (unsignedPrimeTerm s)) (hj : Summable (jacobiPrimeTerm d s))
    (ht : Summable (unsignedPrimeTail Q s))
    (hL : L ≤ ∑' n, unsignedPrimeTerm s n)
    (hB : -B ≤ ∑' n, jacobiPrimeTerm d s n)
    (hT : (∑' n, unsignedPrimeTail Q s n) ≤ T) :
    (L - B) / 2 - T - (Y + Real.log D / Y) ≤
      ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
        Real.log p / (p : ℝ) ^ s := by
  have hr := retainedSplitTerm_summable d D Q s
  have hd := divisorPrimeTerm_summable D hD s
  have hineq := (hu.add hj).tsum_le_tsum (split_prime_pointwise d D Q s hdD)
    (((hr.mul_left 2).add (ht.mul_left 2)).add (hd.mul_left 2))
  rw [hu.tsum_add hj, ((hr.mul_left 2).add (ht.mul_left 2)).tsum_add (hd.mul_left 2),
    (hr.mul_left 2).tsum_add (ht.mul_left 2), hr.tsum_mul_left, ht.tsum_mul_left, hd.tsum_mul_left,
    retainedSplitTerm_tsum] at hineq
  have hdiv := divisorPrimeTerm_mass D Y s hD hY hs
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedKernelPrimeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem retained_signed_kernel_prime_lower (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧
      ∀ d : ℤ, Squarefree d.natAbs → 2 < d.natAbs →
        ∃ (χ : PrimitiveRealCharacter) (N : ℕ),
          1 < N ∧ N ∣ χ.modulus ∧ χ.modulus ≤ 8 * N ∧
          (d.natAbs = N ∨ d.natAbs = 2 * N) ∧
          χ.modulus ≤ 4 * d.natAbs ∧ d.natAbs ≤ 2 * χ.modulus ∧
          ∀ (Q : ℕ) (R s : ℝ), 2 ≤ Q → 4 * d.natAbs ≤ Q → 0 ≤ R →
            2 * (A + H.errorConstant) ≤ Real.log (4 * (Q : ℝ)) →
            1 < s → s ≤ 1 + 1 / Real.log (4 * (Q : ℝ)) →
            (∀ e : PrimitiveRealZero, selectedPageZero P Q = some e →
              samePrimitiveRealCharacter e χ → (e.modulus : ℝ) ≤ R) →
            Summable (jacobiPrimeTerm d s) ∧
            -2 * zeroComparisonConstant P * Real.log (4 * (Q : ℝ)) -
              K * R ^ ε - H.errorConstant - A - 2 ≤ ∑' n, jacobiPrimeTerm d s n := by
  obtain ⟨A, K, hA, hK, hbound⟩ := retained_character_prime_lower P H hSiegel ε hε
  obtain ⟨C, hC, hseries⟩ := exists_realPrimeSeries_error
  refine ⟨A, K, hA, hK, ?_⟩
  intro d hsf hd
  obtain ⟨χ, N, hN, hNq, hqN, hdN, hqd, hdq, hv⟩ :=
    exists_signed_kernel_character d hsf hd
  refine ⟨χ, N, hN, hNq, hqN, hdN, hqd, hdq, ?_⟩
  intro Q R s hQ hdQ hR hsize hs hss hretain
  have hχ := hbound χ Q R s hQ (hqd.trans hdQ) hR hsize hs hss hretain
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hc := jacobiPrimeSeries_comparison d χ s (by linarith) hv
    (hseries χ.modulus χ.character s hs).1
  refine ⟨hc.1, ?_⟩
  have hdiff := (abs_le.mp hc.2).1
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RetainedSplitPrimeMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem retained_split_prime_mass (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A K C : ℝ, 0 < A ∧ 0 < K ∧ 0 < C ∧
      ∀ d : ℤ, Squarefree d.natAbs → 2 < d.natAbs →
        ∃ (χ : PrimitiveRealCharacter) (N : ℕ),
          1 < N ∧ N ∣ χ.modulus ∧ χ.modulus ≤ 8 * N ∧
          (d.natAbs = N ∨ d.natAbs = 2 * N) ∧
          χ.modulus ≤ 4 * d.natAbs ∧ d.natAbs ≤ 2 * χ.modulus ∧
          ∀ (Q₀ Q D Y : ℕ) (R s : ℝ),
            2 ≤ Q₀ → 4 * d.natAbs ≤ Q₀ → 0 < Q → 0 < D → 0 < Y →
            d.natAbs ∣ D → 0 ≤ R →
            2 * (A + H.errorConstant) ≤ Real.log (4 * (Q₀ : ℝ)) →
            1 < s → s ≤ 2 → s ≤ 1 + 1 / Real.log (4 * (Q₀ : ℝ)) →
            (∀ e : PrimitiveRealZero, selectedPageZero P Q₀ = some e →
              samePrimitiveRealCharacter e χ → (e.modulus : ℝ) ≤ R) →
            (1 / (s - 1) - C -
                (2 * zeroComparisonConstant P * Real.log (4 * (Q₀ : ℝ)) +
                  K * R ^ ε + H.errorConstant + A + 2)) / 2 -
              (Q : ℝ) ^ (-(s - 1) / 2) * (2 / (s - 1) + C) -
              (Y + Real.log D / Y) ≤
              ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
                Real.log p / (p : ℝ) := by
  obtain ⟨A, K, hA, hK, hkernel⟩ := retained_signed_kernel_prime_lower P H hSiegel ε hε
  obtain ⟨Cu, hCu, hmass⟩ := exists_unsignedPrimeMass_error
  obtain ⟨Ct, hCt, htail⟩ := exists_unsignedPrimeTail_bound
  let C := Cu + Ct
  have hCuC : Cu ≤ C := by dsimp [C]; linarith
  have hCtC : Ct ≤ C := by dsimp [C]; linarith
  refine ⟨A, K, C, hA, hK, by dsimp [C]; positivity, ?_⟩
  intro d hsf hd
  obtain ⟨χ, N, hN, hNq, hqN, hdN, hqd, hdq, hk⟩ := hkernel d hsf hd
  refine ⟨χ, N, hN, hNq, hqN, hdN, hqd, hdq, ?_⟩
  intro Q₀ Q D Y R s hQ₀ hdQ₀ hQ hD hY hdD hR hsize hs hs2 hss hretain
  obtain ⟨hj, hJ⟩ := hk Q₀ R s hQ₀ hdQ₀ hR hsize hs hss hretain
  obtain ⟨hu, hU⟩ := hmass s hs hs2
  obtain ⟨ht, hT⟩ := htail Q s hQ hs hs2
  have hUl : 1 / (s - 1) - C ≤ ∑' n, unsignedPrimeTerm s n := by
    have hh := (abs_le.mp hU).1
    linarith
  have hTl : (∑' n, unsignedPrimeTail Q s n) ≤
      (Q : ℝ) ^ (-(s - 1) / 2) * (2 / (s - 1) + C) :=
    hT.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg Q) _))
  have hb : -(2 * zeroComparisonConstant P * Real.log (4 * (Q₀ : ℝ)) +
      K * R ^ ε + H.errorConstant + A + 2) ≤ ∑' n, jacobiPrimeTerm d s n := by
    linarith
  have hsplit := retained_split_mass_from_series d D Q Y s _ _ _ hdD hD hY hs.le hu hj ht hUl hb hTl
  apply hsplit.trans
  apply Finset.sum_le_sum
  intro p hp
  have hprime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  exact div_le_div_of_nonneg_left (Real.log_nonneg hp1) hp0
    (Real.self_le_rpow_of_one_le hp1 hs.le)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFinalPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
variable (e : Equiv.Perm (SurvivingConstituent role size n))
variable (hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
variable (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
variable (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)

set_option maxHeartbeats 1600000 in
include hκ hχ hreal hu in
theorem constituent_final_pair_bound
    (a b : (SurvivingConstituent role size n)) (hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (ht' : NonzeroInternalFrequencies n t') (hroot : frequencyRoot n t = frequencyRoot n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : ((expandedRootTemplate role n (primeWordEmbedding (scheduleConstituentWord role size n)) childBound pivotBound)).WordsBounded B) (hwords' : ((expandedRootTemplate role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) childBound pivotBound)).WordsBounded B)
    (hD : ((expandedRootRanges role n (primeWordEmbedding (scheduleConstituentWord role size n)) ranges)).WordsBounded B) (hD' : ((expandedRootRanges role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) ranges)).WordsBounded B)
    (hU : ((expandedRootRanges role n (primeWordEmbedding (scheduleConstituentWord role size n)) (totalAtomUnitRanges role))).WordsBounded B) (hU' : ((expandedRootRanges role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) (totalAtomUnitRanges role))).WordsBounded B) (hreverse : (graphDifference (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n)
    (transportGraph e (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n))) b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : (SurvivingConstituent role size n) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, χ (copyScheduleOrigin n a.val) q ^ (graphDifference (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n)
    (transportGraph e (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n))) a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound (expandedRootTemplate role n (primeWordEmbedding (scheduleConstituentWord role size n)) childBound pivotBound) (expandedRootTemplate role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) childBound pivotBound)
      (((expandedRootRanges role n (primeWordEmbedding (scheduleConstituentWord role size n)) ranges)).prependRoot (originalProductRange ([] : List (Option (SurvivingConstituent role size n))) n 1 0)) (expandedRootRanges role n (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) ranges) t t' ht ht' B (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2)
    (center : ∀ p : ℕ, ZMod p) :
    ‖∑ q : (SurvivingConstituent role size n) → P, ((∏ i, primeSubsetPrior P (Q i) (q i) : ℝ) : ℂ) *
      (constituentPrimeTerm role size χ κ pivot n P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t q *
      conj (constituentPrimeTerm role size χ κ pivot n P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t' (fun i => q (e i))))‖ ≤
    δ + ((SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n) *
      (SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n)) *
      (((((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl ((primeWordEmbedding (scheduleConstituentWord role size n)) i)))).count + ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl ((primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) i)))).count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
        (constituentPrimePairChecks (SurvivingConstituent role size n) ++ atomPairChecks (primeWordEmbedding (scheduleConstituentWord role size n)) ++ atomPairChecks (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v)))).length) *
      (α + Real.log R / V * α) := by
  let : Nonempty (SurvivingConstituent role size n) := ⟨a⟩
  have hself (i : (SurvivingConstituent role size n)) : (graphDifference (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n)
    (transportGraph e (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n))) i i = 0 := by
    simp only [graphDifference, transportGraph, scheduledSurvivorGraph,
      copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self, sub_self]
  have hn (i : (SurvivingConstituent role size n)) (p : ℕ) :
      ‖scheduledSurvivorUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t i p *
        conj (scheduledSurvivorUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t' (e.symm i) p)‖ ≤ 1 := by
    apply graphQuotientUnary_norm
    · intro j q
      exact copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        (initialRegularUnary_norm_le_one χ κ hκ) n t j.val q
    · intro j q
      exact copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot (initialRegularUnary χ κ)
        (initialRegularUnary_norm_le_one χ κ hκ) n t' (e.symm j).val q
  have hh := grouped_prime_original_pair_bound role n (primeWordEmbedding (scheduleConstituentWord role size n)) (primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))) childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi hu a b hab t t' ht ht'
    (primeWordEmbedding_unfixed role n _) (primeWordEmbedding_unfixed role n _)
    B hB hwords hwords' hD hD' hU hU'
    (fun i => χ (copyScheduleOrigin n i.val)) (graphDifference (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n)
    (transportGraph e (scheduledSurvivorGraph ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) pivot n)))
    (fun i p => scheduledSurvivorUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t i p *
      conj (scheduledSurvivorUnary ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) χ κ pivot n t' (e.symm i) p)) hn
    ⟨hself a, hself b⟩ hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    α V R hα hV hR hmax hlowerP hupperP
    (constituentPrimePairChecks (SurvivingConstituent role size n)) (constituentPrimePairChecks_hasVariable (SurvivingConstituent role size n))
    (atomPairChecks_bounded _ R) (primeWordEmbedding_hasVariable _) (primeWordEmbedding_hasVariable _)
    hfreq hfreq' δ hδ hnum
  dsimp only at hh
  simp_rw [constituentPrimePairChecks_iff,
    groupedFullCoprimeFourierWeight_primeWordEmbedding] at hh
  apply Eq.trans_le (congrArg norm ?_) hh
  apply Finset.sum_congr (by ext q; simp only [Finset.mem_univ])
  intro q _
  congr 1
  exact constituentPrimeTerm_pair role size χ κ pivot n P hprime childBound pivotBound ranges
    ψ X lo hi t t' hroot e hχ q center

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentFinalPairDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform


theorem eventual_constituent_final_pair_decay
    (n : ℕ) (a₀ b₀ d₀ C S H z α₀ β γ c : ℝ)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hd₀ : 0 ≤ d₀) (hC : 0 ≤ C) (hS : 1 ≤ S)
    (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα₀ : 0 < α₀) (hαβ : α₀ < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (I : Type u) [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (e : Equiv.Perm (SurvivingConstituent role size n))
      (_hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let K := SurvivingConstituent role size n
    let ρ := (fun i : Σ a, Fin (size a) => role (Sigma.fst i))
    let W := primeWordEmbedding (scheduleConstituentWord role size n)
    let W' := primeWordEmbedding (fun v => List.map e (scheduleConstituentWord role size n v))
    let G := graphDifference (scheduledSurvivorGraph ρ pivot n)
      (transportGraph e (scheduledSurvivorGraph ρ pivot n))
    let Tpl := expandedRootTemplate role n W childBound pivotBound
    let Tpl' := expandedRootTemplate role n W' childBound pivotBound
    let D := expandedRootRanges role n W ranges
    let D' := expandedRootRanges role n W' ranges
    let U := expandedRootRanges role n W (totalAtomUnitRanges role)
    let U' := expandedRootRanges role n W' (totalAtomUnitRanges role)
    let Pr := expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (W i))
    let Pr' := expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (W' i))
    let FP := WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀
    (a b : K) (_hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (_ht : NonzeroInternalFrequencies n t)
    (_ht' : NonzeroInternalFrequencies n t') (_hroot : frequencyRoot n t = frequencyRoot n t')
    (B : ℕ) (_hB : 1 ≤ B) (_hwords : (Tpl).WordsBounded B) (_hwords' : (Tpl').WordsBounded B)
    (_hD : (D).WordsBounded B) (_hD' : (D').WordsBounded B)
    (_hU : (U).WordsBounded B) (_hU' : (U').WordsBounded B) (_hreverse : G b a = 0)
    (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (_hQP : ∀ i, Q i ⊆ P)
    (_hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (_hnonprincipal : ∀ q ∈ Q a, χ (copyScheduleOrigin n a.val) q ^ G a b ≠ 1)
    (A E : ℕ) (_hA : 0 < A)
    (_hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (_hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (_hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (_hlow : ∀ p ∈ Q b, 2 * A ≤ p) (_hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (_hlower : 0 < lower) (_hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (_hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R)
    (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (_hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (_hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L)
    (Vfreq : ℕ) (_hBlinear : (B : ℝ) ≤ b₀ * (1 + M))
    (_hDcount : (((D).prependRoot (originalProductRange ([] : List (Option K)) n 1 0)).count : ℝ) ≤ d₀ * (1 + M))
    (_hD'count : ((D').count : ℝ) ≤ d₀ * (1 + M))
    (_hVfreq : (Vfreq : ℝ) ≤ Real.exp (C * (1 + M)))
    (_hfv : ∀ s ∈ allFrequencyList n t, s.natAbs ≤ Vfreq)
    (_hfv' : ∀ s ∈ allFrequencyList n t', s.natAbs ≤ Vfreq)
    (_hs₀ : SchwartzMap.seminorm ℝ 0 0 (FP).profile ≤ S)
    (_hs₁ : SchwartzMap.seminorm ℝ 0 1 (FP).profile ≤ S)
    (_hwidth : ∀ i, (FP).upper i - (FP).lower i ≤ Real.exp (C * (1 + M)))
    (_hE : ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
    (_hQinv : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
    (_hshort : Real.exp (c * Real.exp (α₀ * L)) ≤ lower)
    (_hlong : Real.exp (Real.exp (β * L)) ≤ (A : ℝ))
    (_hBqscale : (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)))
    (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α₀ * L)) ≤ (p : ℝ))
    (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
    (_hprimecount : (((Pr).count + (Pr').count : ℕ) : ℝ) ≤ a₀ * (1 + M))
    (_hcheckcount : ((constituentPrimePairChecks K ++ atomPairChecks W ++ atomPairChecks W').length : ℝ) ≤
      a₀ * (1 + M) ^ 2)
    (center : ∀ p : ℕ, ZMod p),
    ‖∑ q : K → P, ((∏ i, primeSubsetPrior P (Q i) (q i) : ℝ) : ℂ) *
      (constituentPrimeTerm role size χ κ pivot n P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t q *
      conj (constituentPrimeTerm role size χ κ pivot n P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t' (fun i => q (e i))))‖ ≤
      Real.exp (-(c / 32) * Real.exp (α₀ * L)) := by
  let K₀ := 2 * (2 ^ n : ℕ) * S + a₀ * (b₀ ^ (n + 1) + 1)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  filter_upwards [eventual_ranged_pair_decay_from_data_uniform n b₀ d₀ C S H z α₀ β γ c
      hb₀ hd₀ hC hS hH hz hα₀ hαβ hγβ hc,
    eventual_primeSubsetPrior_atom_decay H z α₀ c hH hz hα₀ hc,
    eventual_prime_prior_guard_decay H z α₀ (c / 2) hH hz hα₀ (by positivity),
    eventual_prime_support_decay K₀ z α₀ (c / 4) (n + 2) hK₀ hz hα₀ (by positivity)]
    with L hranged hatoms hguards hsupport
  intro I _ role size χ κ pivot hκ e hχ childBound pivotBound ranges ψ hreal X lo hi hlo hhi hu
    K ρ W W' G Tpl Tpl' D D' U U' Pr Pr' FP
    a b hab t t' ht ht' hroot B hB hwords hwords' hD hD' hU hU' hreverse
    P hP hprime Q hQP hQmass hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh
    lower hlower hlowerQ Bq hBq V R hV hR hlowerP hupperP hfreq hfreq'
    M hm hmL Vfreq hBlinear hDcount hD'count hVfreq hfv hfv' hs₀ hs₁ hwidth hE hQinv
    hshort hlong hBqscale hmin hratio hprimecount hcheckcount center
  let atom := Real.exp (-(c / 2) * Real.exp (α₀ * L))
  let δ := Real.exp (-(c / 4) * Real.exp (α₀ * L))
  let loss := ((SchwartzMap.seminorm ℝ 0 0 (FP).profile) ^ (2 ^ n) *
      (SchwartzMap.seminorm ℝ 0 0 (FP).profile) ^ (2 ^ n)) *
      ((((Pr).count + (Pr').count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
        (constituentPrimePairChecks K ++ atomPairChecks W ++ atomPairChecks W').length)
  have hcost : loss ≤ Real.exp (K₀ * (1 + M) ^ (n + 2)) := by
    simpa only [loss, K₀, Nat.cast_pow] using
      constituent_guard_cost_le_exp n ((Pr).count + (Pr').count)
        (constituentPrimePairChecks K ++ atomPairChecks W ++ atomPairChecks W').length B
        (SchwartzMap.seminorm ℝ 0 0 (FP).profile) S a₀ b₀ M
        (apply_nonneg _ _) hs₀ ha₀ hm hprimecount hcheckcount hBlinear
  have hmax (i : K) (p : P) : primeSubsetPrior P (Q i) p ≤ atom :=
    hatoms M P (Q i) hm hmL (hQinv i) (fun q hq => hmin q (hQP i hq)) p
  have hnum := hranged (ExpandedScheduledVariable (Option K) n) Tpl Tpl'
    ((D).prependRoot (originalProductRange ([] : List (Option K)) n 1 0)) D'
    t t' ht ht' B Vfreq A E FP FP (Q b) (Q a) lower Bq M
    hm hmL hBlinear hDcount hD'count hVfreq hfv hfv'
    hs₀ hs₁ hs₀ hs₁ hwidth hwidth hE (hQinv b) (hQinv a) hshort hlong hBqscale
  have hold := constituent_final_pair_bound role size n χ κ pivot hκ e hχ childBound pivotBound
    ranges ψ hreal X lo hi hlo hhi hu a b hab t t' ht ht' hroot B hB hwords hwords'
    hD hD' hU hU' hreverse P hP hprime Q hQP hQmass hnonprincipal A E hA hMA
    hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq atom V R (Real.exp_nonneg _)
    hV hR hmax hlowerP hupperP hfreq hfreq' δ (Real.exp_nonneg _) hnum center
  have hguard : atom + Real.log R / V * atom ≤ δ := by
    have hh := hguards M atom (Real.log R / V) hm hmL (Real.exp_nonneg _) le_rfl hratio
    convert hh using 1
    dsimp [δ]
    congr 2
    ring
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  have hδ : δ ≤ Real.exp (-(c / 4 / 4) * Real.exp (α₀ * L)) := by
    dsimp [δ]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.exp_pos (α₀ * L)]
  have hsum : δ + loss * (atom + Real.log R / V * atom) ≤ δ + loss * δ := by
    linarith only [mul_le_mul_of_nonneg_left hguard hloss]
  have hh := hsupport M δ loss δ _ hm hmL hloss hcost le_rfl hδ (hold.trans hsum)
  convert hh using 1
  congr 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedCharacterCells.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def characterAnchorCells {P : Finset ℕ} {F : ℕ → ℂ} {c δ : ℝ}
    {k : ℕ} {u : Fin k × Bool → ℝ}
    (a : ∀ j, CharacterAnchorCell P F c δ (u j)) : Fin k × Bool → Finset ℕ :=
  fun j => (a j).cell

theorem constructed_character_cells_mass {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P F c δ (u j))
    (hc : 0 < c) (hδ : 0 < δ) (β L : ℝ) (hU : U ≤ β * L)
    (hu : ∀ j, u j ≤ β * L) (hL : 5 * (k : ℝ) - Real.log (δ * c / 32) ≤ L) :
    ∀ v i, Real.exp (-(β + 1) * L) ≤
      ∑ p ∈ characterPrimeCells w (characterAnchorCells a) v i, (p : ℝ)⁻¹ := by
  rintro (j | (j | v)) i
  · exact fixedTargetCells_mass w hc hδ β L hU hL ⟨some j, i⟩
  · apply (a j).cell_mass_exponential hc hδ β L (hu j)
    have hk := Nat.cast_nonneg (α := ℝ) k
    linarith
  · exact fixedTargetCells_mass w hc hδ β L hU hL ⟨none, i⟩

theorem constructed_character_cells_probability {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P F c δ (u j))
    (hc : 0 < c) (hδ : 0 < δ) :
    ∀ v i, ∑ p : P, primeSubsetPrior P
      (characterPrimeCells w (characterAnchorCells a) v i) p = 1 := by
  intro v i
  apply primeSubsetPrior_mass
  · exact characterPrimeCells_subset w (characterAnchorCells a) (fun j => (a j).cell_subset) v i
  · rcases v with j | j | v
    · exact ((by positivity : 0 < δ * c / (32 * Real.exp (U + (w (some j)).shell))).trans_le
        ((w (some j)).cell_mass _ (List.get_mem _ _))).ne'
    · exact ((a j).cell_mass_pos hc hδ).ne'
    · exact ((by positivity : 0 < δ * c / (32 * Real.exp (U + (w none).shell))).trans_le
        ((w none).cell_mass _ (List.get_mem _ _))).ne'

theorem constructed_character_cells_endpoint_mean {P : Finset ℕ} {F G : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T S : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P F c δ (u j))
    (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (v : ∀ j, CharacterTargetWord P (fun p => ζ * G p) c δ U k (S j))
    (b : ∀ j, CharacterAnchorCell P (fun p => ζ * G p) c δ (u j))
    (hdata : ∀ j, (v j).indices = (w j).indices ∧ ∀ h, (v j).cell h = (w j).cell h)
    (hanchor : ∀ j, (b j).index = (a j).index) :
    ∀ j i, δ / 2 ≤ ‖∑ p : P,
      (primeSubsetPrior P (characterPrimeCells w (characterAnchorCells a) j i) p : ℂ) * G p‖ := by
  apply characterPrimeCells_norm_mean w (characterAnchorCells a) ζ hζ v hdata
  intro j
  have h := (b j).unrotated_mean ζ hζ
  rw [(b j).cell_eq_of_index (a j) (hanchor j)] at h
  exact h

theorem constructed_character_cells_prime_bounds {P : Finset ℕ} {F : ℕ → ℂ}
    {c δ U : ℝ} {k : ℕ} {T : Option (Fin k) → ℝ} {u : Fin k × Bool → ℝ}
    (w : ∀ j, CharacterTargetWord P F c δ U k (T j))
    (a : ∀ j, CharacterAnchorCell P F c δ (u j)) (hP : ∀ p ∈ P, p.Prime) :
    ∀ v i p, p ∈ characterPrimeCells w (characterAnchorCells a) v i →
      let h := characterCellIndex (fun j => (w (some j)).indices)
        (fun j b => (a (j, b)).index) (w none).indices v i
      primeCellLower h ≤ p ∧ p ≤ primeCellUpper h := by
  intro v i p hp
  apply primeCell_interval p _
    (hP p (characterPrimeCells_subset w (characterAnchorCells a)
      (fun j => (a j).cell_subset) v i hp))
  exact characterPrimeCells_index w (characterAnchorCells a) (fun j b => (a (j, b)).index)
    (fun _ _ _ h => (Finset.mem_filter.mp h).2) v i p hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FixedCharacterPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem eventual_fixed_character_priors (c δ β C z : ℝ) (k : ℕ)
    (hc : 0 < c) (hδ : 0 < δ) (hC : 0 ≤ C) (hz : 1 ≤ z)
    (hsize : ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤ z) :
    ∀ᶠ L : ℝ in atTop, ∀ (B : ℕ) (m X A U : ℝ),
      (B + 1 : ℕ) ≤ Real.exp (C * L) → z * L ≤ 2 * m → U ≤ β * L →
      ∀ (E : Finset ℕ), E.Nonempty → Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∀ (P : Finset ℕ) (G : ℕ → ℕ → ℂ) (ζ : ℂ), ‖ζ‖ = 1 →
      5 * k ≤ B → (∀ p ∈ P, primeLogIndex p ≤ B) →
      ∀ (u : Fin k × Bool → ℝ), (∀ j, u j ≤ β * L) →
      ∀ (a : ∀ x j, CharacterAnchorCell P (fun p => ζ * G x p) c δ (u j)),
      (∀ x ∈ E, ∀ j, (a x j).index ≤ B) →
      ∀ (T : ℕ → Option (Fin k) → ℝ)
        (w : ∀ x j, CharacterTargetWord P (fun p => ζ * G x p) c δ U k (T x j)),
      ∃ x₀ ∈ E, ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 4 * C + 4) * m) ≤ S.card ∧
        let Q := characterPrimeCells (w x₀) (characterAnchorCells (a x₀))
        (∀ v i, Q v i ⊆ P) ∧
        (∀ v i, (∑ p : P, primeSubsetPrior P (Q v i) p) = 1) ∧
        (∀ v i, Real.exp (-(β + 1) * L) ≤ ∑ p ∈ Q v i, (p : ℝ)⁻¹) ∧
        (∀ x ∈ S, ∀ v i, δ / 2 ≤
          ‖∑ p : P, (primeSubsetPrior P (Q v i) p : ℂ) * G x p‖) := by
  filter_upwards [eventual_common_character_selection k (characterTargetLabelBound c δ k)
    C z hC hz hsize,
    eventually_ge_atTop (5 * (k : ℝ) - Real.log (δ * c / 32))] with L hselect hL
  intro B m X A U hB hm hU E hE hEcard P G ζ hζ hk hP u hu a ha T w
  obtain ⟨x₀, hx₀, S, hSE, hS, hScard, hdata⟩ := hselect B m X A hB hm E hE hEcard
    P (fun x p => ζ * G x p) c δ U (fun x j => (a x j).index) T w hc hδ hk hP ha
    (fun x _ => character_target_label_bound (w x))
  refine ⟨x₀, hx₀, S, hSE, hS, hScard, ?_⟩
  dsimp only
  refine ⟨characterPrimeCells_subset (w x₀) (characterAnchorCells (a x₀))
    (fun j => (a x₀ j).cell_subset),
    constructed_character_cells_probability (w x₀) (a x₀) hc hδ,
    constructed_character_cells_mass (w x₀) (a x₀) hc hδ β L hU hu hL, ?_⟩
  intro x hx
  apply constructed_character_cells_endpoint_mean (w x₀) (a x₀) ζ hζ (w x) (a x)
    (hdata x hx).2
  intro j
  exact congrFun (hdata x hx).1 j

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedFixedCharacterPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators


theorem PublishedProgressionInput.constructed_fixed_character_priors
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (k : ℕ), 20000 ≤ k →
      C₀ ≤ Real.exp ((k : ℝ) / 10000) → ∀ (B z α β C : ℝ),
      0 ≤ B → 1 ≤ z → 0 < α → 0 ≤ C →
      ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤ z →
      ∀ᶠ L : ℝ in atTop, ∀ (U τ J : ℝ) (m D : ℕ),
      α * L ≤ U → U ≤ β * L → U ≤ Real.log τ →
      Real.log τ ≤ U + 2 * (k : ℝ) / 10000 → 0 < τ →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m → τ / 2 ≤ J → J ≤ 4 * τ →
      (D + 1 : ℕ) ≤ Real.exp (C * L) → 5 * k ≤ D →
      ∀ (P : Finset ℕ) (G : ℕ → ℕ → ℂ) (ζ : ℂ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, primeLogIndex p ≤ D) → ‖ζ‖ = 1 →
      (∀ x p, p ∈ P → ‖G x p‖ ≤ 1) →
      (∀ u v : ℝ, U ≤ u → v ≤ U + 5 * k → (k : ℝ) / 10000 ≤ v - u →
        ∃ j : ℕ, u ≤ U + j ∧ U + j + 1 ≤ v ∧
          c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) →
      (∀ (x j : ℕ), j ≤ 5 * k → c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
        (∀ p ∈ loglogShell P (U + j),
          Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
        δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
          ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ u : Fin k × Bool → ℝ,
      (∀ j, α * L ≤ u j ∧ u j ≤ β * L) →
      (∀ j : Fin k, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
      (∀ j, c ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
      (∀ x j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ E : Finset ℕ, E.Nonempty → ∀ X A : ℝ,
      Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∃ a : ∀ x j, CharacterAnchorCell P (fun p => ζ * G x p) c δ (u j),
      ∃ w : ∀ x j, CharacterTargetWord P (fun p => ζ * G x p) c δ U k
        (characterConstructedTargets k J (1000 * (4 : ℝ) ^ k * τ) B z m
          (fun j => (a x j).index) j),
      (∀ x j, 0 < (w x j).indices.length) ∧
      ∃ x₀ ∈ E, ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 4 * C + 4) * m) ≤ S.card ∧
        let Q := characterPrimeCells (w x₀) (characterAnchorCells (a x₀))
        (∀ v i, Q v i ⊆ P) ∧
        (∀ v i, (∑ p : P, primeSubsetPrior P (Q v i) p) = 1) ∧
        (∀ v i, Real.exp (-(β + 1) * L) ≤ ∑ p ∈ Q v i, (p : ℝ)⁻¹) ∧
        (∀ x ∈ S, ∀ v i, δ / 2 ≤
          ‖∑ p : P, (primeSubsetPrior P (Q v i) p : ℂ) * G x p‖) := by
  obtain ⟨C₀, hC₀, hw⟩ := P0.character_backwards_words c δ hc hδ
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp (P0.character_anchor_cell c δ hc hδ)
  refine ⟨C₀, hC₀, ?_⟩
  intro k hk hC₀k B z α β C hB hz hα hC hsize
  have hanchor : ∀ᶠ L : ℝ in atTop, u₀ ≤ α * L :=
    (tendsto_id.const_mul_atTop hα).eventually (eventually_ge_atTop u₀)
  filter_upwards [hw k hk hC₀k B z α hB hz hα, hanchor,
    eventual_fixed_character_priors c δ β C z k hc hδ hC hz hsize] with L hwords hanchor hfixed
  intro U τ J m D hUL hUβ hUτ hτU hτ hm hmlo hJlo hJhi hD hkD P G ζ
    hP hPD hζ hG hrich htest u hu hus hmass hmean E hE X A hEcard
  have hrot (x p : ℕ) (hp : p ∈ P) : ‖ζ * G x p‖ ≤ 1 := by
    rw [norm_mul, hζ, one_mul]
    exact hG x p hp
  have hac : ∀ x j, Nonempty (CharacterAnchorCell P (fun p => ζ * G x p) c δ (u j)) := by
    intro x j
    exact hu₀ (u j) (hanchor.trans (hu j).1) P (fun p => ζ * G x p) hP
      (hrot x) (hmass j) (hmean x j)
  let a : ∀ x j, CharacterAnchorCell P (fun p => ζ * G x p) c δ (u j) :=
    fun x j => Classical.choice (hac x j)
  have hapair (x : ℕ) (j : Fin k) : (a x (j, false)).index + (a x (j, true)).index ≤ (4 * τ : ℝ) :=
    by linarith [(a x (j, false)).upper, (a x (j, true)).upper, hus j]
  let T := fun x => characterConstructedTargets k J (1000 * (4 : ℝ) ^ k * τ) B z m
    (fun j => (a x j).index)
  have hwords' : ∀ x, ∃ w : ∀ j, CharacterTargetWord P (fun p => ζ * G x p) c δ U k (T x j),
      (∀ j, 0 < (w j).indices.length) ∧
      (∑ j : Option (Fin k), (w j).indices.length) ≤ characterTargetLabelBound c δ k := by
    intro x
    exact hwords U τ J m hUL hUτ hτU hτ hm hJlo hJhi
      (fun j b => (a x (j, b)).index) (hapair x) P (fun p => ζ * G x p) hP
      (hrot x) hrich (htest x)
  choose w hlength hcount using hwords'
  refine ⟨a, w, hlength, ?_⟩
  exact hfixed D m X A U hD hmlo hUβ E hE hEcard P G ζ hζ hkD hPD u
    (fun j => (hu j).2) a
    (fun x _ j => (a x j).index_le hc hδ D hPD) T w

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedEndpointCharacterPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem PublishedProgressionInput.constructed_endpoint_character_priors
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (k : ℕ), 20000 ≤ k →
      C₀ ≤ Real.exp ((k : ℝ) / 10000) → ∀ (B z α β C : ℝ),
      0 ≤ B → 1 ≤ z → 0 < α → 0 ≤ C →
      ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤ z →
      ∀ᶠ L : ℝ in atTop, ∀ (U τ J : ℝ) (m D : ℕ),
      α * L ≤ U → U ≤ β * L → U ≤ Real.log τ →
      Real.log τ ≤ U + 2 * (k : ℝ) / 10000 → 0 < τ →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m → τ / 2 ≤ J → J ≤ 4 * τ →
      (D + 1 : ℕ) ≤ Real.exp (C * L) → 5 * k ≤ D →
      ∀ (P : Finset ℕ) (G : ℕ → ℕ → ℂ) (ζ : ℂ),
      ∀ E : Finset ℕ, E.Nonempty →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, primeLogIndex p ≤ D) → ‖ζ‖ = 1 →
      (∀ x ∈ E, ∀ p ∈ P, ‖G x p‖ ≤ 1) →
      (∀ u v : ℝ, U ≤ u → v ≤ U + 5 * k → (k : ℝ) / 10000 ≤ v - u →
        ∃ j : ℕ, u ≤ U + j ∧ U + j + 1 ≤ v ∧
          c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) →
      (∀ x ∈ E, ∀ j : ℕ, j ≤ 5 * k → c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
        (∀ p ∈ loglogShell P (U + j),
          Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
        δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
          ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ u : Fin k × Bool → ℝ,
      (∀ j, α * L ≤ u j ∧ u j ≤ β * L) →
      (∀ j : Fin k, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
      (∀ j, c ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
      (∀ x ∈ E, ∀ j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ X A : ℝ,
      Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∃ x₀ ∈ E,
      ∃ a : ∀ j, CharacterAnchorCell P (fun p => ζ * G x₀ p) c δ (u j),
      ∃ w : ∀ j, CharacterTargetWord P (fun p => ζ * G x₀ p) c δ U k
        (characterConstructedTargets k J (1000 * (4 : ℝ) ^ k * τ) B z m
          (fun j => (a j).index) j),
      (∀ j, 0 < (w j).indices.length) ∧
      ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 4 * C + 4) * m) ≤ S.card ∧
        let Q := characterPrimeCells w (characterAnchorCells a)
        (∀ v i, Q v i ⊆ P) ∧
        (∀ v i, (∑ p : P, primeSubsetPrior P (Q v i) p) = 1) ∧
        (∀ v i, Real.exp (-(β + 1) * L) ≤ ∑ p ∈ Q v i, (p : ℝ)⁻¹) ∧
        (∀ x ∈ S, ∀ v i, δ / 2 ≤
          ‖∑ p : P, (primeSubsetPrior P (Q v i) p : ℂ) * G x p‖) := by
  obtain ⟨C₀, hC₀, hconstruct⟩ := P0.constructed_fixed_character_priors c δ hc hδ
  refine ⟨C₀, hC₀, ?_⟩
  intro k hk hC₀k B z α β C hB hz hα hC hsize
  filter_upwards [hconstruct k hk hC₀k B z α β C hB hz hα hC hsize] with L hL
  intro U τ J m D hUL hUβ hUτ hτU hτ hm hmlo hJlo hJhi hD hkD P G ζ E hE
    hP hPD hζ hG hrich htest u hu hus hmass hmean X A hEcard
  obtain ⟨x₁, hx₁⟩ := hE
  let G' := characterEndpointExtension E x₁ G
  have hG' : ∀ x p, p ∈ P → ‖G' x p‖ ≤ 1 := by
    intro x
    exact characterEndpointExtension_property E x₁ hx₁ G
      (fun F => ∀ p ∈ P, ‖F p‖ ≤ 1) hG x
  have ht' : ∀ x j : ℕ, j ≤ 5 * k →
      c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
      (∀ p ∈ loglogShell P (U + j),
        Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
      δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (ζ * G' x p).re := by
    intro x
    exact characterEndpointExtension_property E x₁ hx₁ G
      (fun F => ∀ j : ℕ, j ≤ 5 * k →
        c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
        (∀ p ∈ loglogShell P (U + j),
          Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
        δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
          ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (ζ * F p).re) htest x
  have hm' : ∀ x j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
      ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * G' x p).re := by
    intro x
    exact characterEndpointExtension_property E x₁ hx₁ G
      (fun F => ∀ j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * F p).re) hmean x
  obtain ⟨a, w, hlen, x₀, hx₀, S, hSE, hS, hScard, hsub, hprob, hmass', hmeans⟩ :=
    hL U τ J m D hUL hUβ hUτ hτU hτ hm hmlo hJlo hJhi hD hkD P G' ζ
      hP hPD hζ hG' hrich ht' u hu hus hmass hm' E ⟨x₁, hx₁⟩ X A hEcard
  have hG₀ : G' x₀ = G x₀ := by
    funext p
    exact characterEndpointExtension_of_mem E x₁ G hx₀ p
  have hlocal : ∃ a₀ : ∀ j, CharacterAnchorCell P (fun p => ζ * G' x₀ p) c δ (u j),
      ∃ w₀ : ∀ j, CharacterTargetWord P (fun p => ζ * G' x₀ p) c δ U k
        (characterConstructedTargets k J (1000 * (4 : ℝ) ^ k * τ) B z m
          (fun j => (a₀ j).index) j),
      (∀ j, 0 < (w₀ j).indices.length) ∧
      ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + 4 * C + 4) * m) ≤ S.card ∧
        let Q := characterPrimeCells w₀ (characterAnchorCells a₀)
        (∀ v i, Q v i ⊆ P) ∧
        (∀ v i, (∑ p : P, primeSubsetPrior P (Q v i) p) = 1) ∧
        (∀ v i, Real.exp (-(β + 1) * L) ≤ ∑ p ∈ Q v i, (p : ℝ)⁻¹) ∧
        (∀ x ∈ S, ∀ v i, δ / 2 ≤
          ‖∑ p : P, (primeSubsetPrior P (Q v i) p : ℂ) * G x p‖) := by
    refine ⟨a x₀, w x₀, hlen x₀, S, hSE, hS, hScard, hsub, hprob, hmass', ?_⟩
    intro x hx v i
    simpa only [G', characterEndpointExtension_of_mem E x₁ G (hSE hx)] using hmeans x hx v i
  have hF₀ : (fun p => ζ * G' x₀ p) = (fun p => ζ * G x₀ p) := by
    rw [hG₀]
  rw [hF₀] at hlocal
  exact ⟨x₀, hx₀, hlocal⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstructedBinnedCharacterPriors.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem PublishedProgressionInput.constructed_binned_character_priors
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (k : ℕ), 20000 ≤ k →
      C₀ ≤ Real.exp ((k : ℝ) / 10000) → ∀ (B z α β C : ℝ),
      0 ≤ B → 1 ≤ z → 0 < α → 0 ≤ β → 0 ≤ C →
      ((characterTargetLabelBound c δ k + (k + 1) + (k + 1) : ℕ) : ℝ) ≤ z →
      ∀ᶠ L : ℝ in atTop, ∀ (U τ : ℝ) (m D : ℕ),
      α * L ≤ U → U ≤ β * L → U ≤ Real.log τ →
      Real.log τ ≤ U + 2 * (k : ℝ) / 10000 → 0 < τ → 2 ≤ τ →
      (m : ℝ) ≤ z * L → z * L ≤ 2 * m → 1 ≤ m → L ≤ m →
      (D + 1 : ℕ) ≤ Real.exp (C * L) → 5 * k ≤ D →
      ∀ (P : Finset ℕ) (G : ℕ → ℕ → ℂ) (ζ : ℂ),
      ∀ E : Finset ℕ, E.Nonempty →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, primeLogIndex p ≤ D) → ‖ζ‖ = 1 →
      (∀ x ∈ E, ∀ p ∈ P, ‖G x p‖ ≤ 1) →
      (∀ u v : ℝ, U ≤ u → v ≤ U + 5 * k → (k : ℝ) / 10000 ≤ v - u →
        ∃ j : ℕ, u ≤ U + j ∧ U + j + 1 ≤ v ∧
          c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) →
      (∀ x ∈ E, ∀ j : ℕ, j ≤ 5 * k → c ≤ ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ →
        (∀ p ∈ loglogShell P (U + j),
          Real.log (p : ℝ) ≤ (1000 * (4 : ℝ) ^ k * τ) / 4) →
        δ * (∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹) ≤
          ∑ p ∈ loglogShell P (U + j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ (bmax : ℝ) (Ubulk T₀ : Finset ℕ) (Qword : Fin (m + 1) → Finset ℕ),
      Qword 0 = T₀ → (∀ i : Fin m, Qword i.succ = Ubulk) →
      (m : ℝ) * bmax ≤ τ →
      (∀ p ∈ T₀, τ ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 3 * τ) →
      (∀ p ∈ Ubulk, Real.log (p : ℝ) ≤ bmax) →
      (∀ x ∈ E, ∀ i, δ ≤
        ‖∑ p : P, (primeSubsetPrior P (Qword i) p : ℂ) * G x p‖) →
      ∀ u : Fin k × Bool → ℝ,
      (∀ j, α * L ≤ u j ∧ u j ≤ β * L) →
      (∀ j : Fin k, 3 * Real.exp (u (j, false)) + 3 * Real.exp (u (j, true)) ≤ 4 * τ) →
      (∀ j, c ≤ ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) →
      (∀ x ∈ E, ∀ j, δ * (∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹) ≤
        ∑ p ∈ loglogShell P (u j), (p : ℝ)⁻¹ * (ζ * G x p).re) →
      ∀ X A : ℝ, 0 < X →
      Real.sqrt X * Real.exp (-A * m) ≤ E.card →
      ∃ bin : Fin (⌊4 * τ⌋₊ + 1), τ / 2 ≤ (bin.val : ℝ) ∧
      (bin.val : ℝ) ≤ 4 * τ ∧ 0 < bin.val ∧
      let J : ℝ := bin.val
      ∃ x₀ ∈ E,
      ∃ a : ∀ j, CharacterAnchorCell P (fun p => ζ * G x₀ p) c δ (u j),
      ∃ w : ∀ j, CharacterTargetWord P (fun p => ζ * G x₀ p) c δ U k
        (characterConstructedTargets k J (1000 * (4 : ℝ) ^ k * τ) B z m
          (fun j => (a j).index) j),
      (∀ j, 0 < (w j).indices.length) ∧
      ∃ S : Finset ℕ, S ⊆ E ∧ S.Nonempty ∧
        Real.sqrt X * Real.exp (-(A + (β + 1) + 4 * C + 4) * m) ≤ S.card ∧
        let Q := characterPrimeCells w (characterAnchorCells a)
        (∀ v i, Q v i ⊆ P) ∧
        (∀ v i, (∑ p : P, primeSubsetPrior P (Q v i) p) = 1) ∧
        (∀ v i, Real.exp (-(β + 1) * L) ≤ ∑ p ∈ Q v i, (p : ℝ)⁻¹) ∧
        (∀ x ∈ S, ∀ v i, δ / 2 ≤
          ‖∑ p : P, (primeSubsetPrior P (Q v i) p : ℂ) * G x p‖) ∧
        (∀ x ∈ S, Real.exp (-((β + 1) - 2 * Real.log δ) * m) ≤
          ‖binnedWordAverage (fun i => primeSubsetPrior P (Qword i))
            (fun _ p => G x p)
            (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) bin‖) := by
  obtain ⟨C₀, hC₀, hconstruct⟩ := P0.constructed_endpoint_character_priors c δ hc hδ
  refine ⟨C₀, hC₀, ?_⟩
  intro k hk hC₀k B z α β C hB hz hα hβ hC hsize
  filter_upwards [hconstruct k hk hC₀k B z α β C hB hz hα hC hsize,
    eventual_character_bin_count β (2 * (k : ℝ) / 10000)] with L hL hbinCount
  intro U τ m D hUL hUβ hUτ hτU hτ hτ2 hm hmlo hm1 hLm hD hkD P G ζ E hE
    hP hPD hζ hG hrich htest bmax Ubulk T₀ Qword hzero hsucc hbulksize htoplog hbulklog
    hwordMean u hu hus hmass hmean X A hX hEcard
  have hbins := hbinCount τ (by linarith only [hτ2]) (by linarith only [hUβ, hτU])
  obtain ⟨bin, hbinlo, hbinhi, hbinpos, E₁, hE₁E, hE₁, hE₁card, hword⟩ :=
    character_select_supported_bin m L X A (β + 1) δ bmax τ hm1 hLm hX
      (by linarith) hδ hδ1 hτ2 P Ubulk T₀ Qword hP hzero hsucc hbulksize htoplog hbulklog
      E hEcard (fun x _ p => G x p) hbins hwordMean
  obtain ⟨x₀, hx₀, ac, w, hlen, S, hSE₁, hS, hScard, hsub, hprob, hmass', hmeans⟩ :=
    hL U τ bin.val m D hUL hUβ hUτ hτU hτ hm hmlo hbinlo hbinhi hD hkD P G ζ E₁ hE₁
      hP hPD hζ (fun x hx => hG x (hE₁E hx)) hrich
      (fun x hx => htest x (hE₁E hx)) u hu hus hmass
      (fun x hx => hmean x (hE₁E hx)) X (A + (β + 1)) hE₁card
  refine ⟨bin, hbinlo, hbinhi, hbinpos, x₀, hE₁E hx₀, ac, w, hlen,
    S, hSE₁.trans hE₁E, hS, ?_, hsub, hprob, hmass', hmeans, ?_⟩
  · simpa only [add_assoc] using hScard
  · intro x hx
    exact hword x (hSE₁ hx)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicPrimeSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def dyadicPrimeBlock (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter fun p => Nat.log 2 p = j

theorem exists_dyadic_prime_block (P : Finset ℕ) (M : ℕ)
    (hM : ∀ p ∈ P, p ≤ M) (w : ℕ → ℝ) :
    ∃ j ≤ Nat.log 2 M, (∑ p ∈ P, w p) / (Nat.log 2 M + 1 : ℝ) ≤
      ∑ p ∈ dyadicPrimeBlock P j, w p := by
  let J := Finset.range (Nat.log 2 M + 1)
  have hJ : J.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum : (∑ j ∈ J, ∑ p ∈ dyadicPrimeBlock P j, w p) = ∑ p ∈ P, w p := by
    exact Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hM p hp)))) w
  have hconst : (∑ _j ∈ J, (∑ p ∈ P, w p) / (Nat.log 2 M + 1 : ℝ)) = ∑ p ∈ P, w p := by
    simp only [J, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  obtain ⟨j, hj, hlarge⟩ := Finset.exists_le_of_sum_le hJ (hconst.trans hsum.symm).le
  exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hlarge⟩

theorem dyadicPrimeBlock_bounds (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ dyadicPrimeBlock P j) :
    2 ^ j ≤ p ∧ p < 2 * 2 ^ j := by
  obtain ⟨hpP, he⟩ := Finset.mem_filter.mp hp
  have hlo := Nat.pow_log_le_self 2 (hP p hpP).ne_zero
  have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  rw [he] at hlo hhi
  rw [pow_succ] at hhi
  exact ⟨hlo, by omega⟩

theorem dyadicPrimeBlock_weight_le (P : Finset ℕ) (j : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ dyadicPrimeBlock P j, Real.log (p : ℝ) / p) ≤
      (dyadicPrimeBlock P j).card * (Real.log (2 * (2 : ℝ) ^ j) / (2 : ℝ) ^ j) := by
  calc
    _ ≤ ∑ _p ∈ dyadicPrimeBlock P j, Real.log (2 * (2 : ℝ) ^ j) / (2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro p hp
      have hb := dyadicPrimeBlock_bounds P j hP hp
      have hpp := hP p (Finset.mem_filter.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlo : (2 : ℝ) ^ j ≤ p := by exact_mod_cast hb.1
      have hhi : (p : ℝ) ≤ 2 * (2 : ℝ) ^ j := by exact_mod_cast hb.2.le
      calc
        Real.log (p : ℝ) / p ≤ Real.log (p : ℝ) / (2 : ℝ) ^ j :=
          div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by positivity) hlo
        _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log hp0 hhi) (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem exists_weighted_dyadic_prime_block (P : Finset ℕ) (M : ℕ) (W : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hM : ∀ p ∈ P, p ≤ M)
    (hW : 0 < W) (hmass : W ≤ ∑ p ∈ P, Real.log (p : ℝ) / p) :
    ∃ (Z : ℕ) (R : Finset ℕ), 1 ≤ Z ∧ R ⊆ P ∧ R.Nonempty ∧
      (∀ p ∈ R, Z ≤ p ∧ p < 2 * Z) ∧
      W * Z ≤ (Nat.log 2 M + 1 : ℝ) * Real.log (2 * (Z : ℝ)) * R.card := by
  obtain ⟨j, hj, hweight⟩ := exists_dyadic_prime_block P M hM (fun p => Real.log (p : ℝ) / p)
  let Z := 2 ^ j
  let R := dyadicPrimeBlock P j
  have hJ : (0 : ℝ) < Nat.log 2 M + 1 := by positivity
  have hweight' : W / (Nat.log 2 M + 1 : ℝ) ≤ ∑ p ∈ R, Real.log (p : ℝ) / p :=
    (div_le_div_of_nonneg_right hmass hJ.le).trans hweight
  have hR : R.Nonempty := by
    by_contra hn
    have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [he, Finset.sum_empty] at hweight'
    exact (div_pos hW hJ).not_ge hweight'
  refine ⟨Z, R, one_le_pow₀ (by norm_num), Finset.filter_subset _ _, hR,
    fun p hp => dyadicPrimeBlock_bounds P j hP hp, ?_⟩
  have hb := hweight'.trans (dyadicPrimeBlock_weight_le P j hP)
  have hZ : (0 : ℝ) < Z := by dsimp [Z]; positivity
  have hZcast : (Z : ℝ) = (2 : ℝ) ^ j := by simp [Z]
  rw [← hZcast] at hb
  have hb' := (div_le_iff₀ hJ).mp hb
  have hb'' := mul_le_mul_of_nonneg_right hb' hZ.le
  convert hb'' using 1
  field_simp
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DyadicPrimePopulation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem exists_populated_prime_block (P : Finset ℕ) (M : ℕ) (T d : ℝ)
    (hT : 1 ≤ T) (hd : 0 < d) (hP : ∀ p ∈ P, p.Prime)
    (hM : ∀ p ∈ P, p ≤ M) (hMexp : (M : ℝ) ≤ Real.exp (2 * T))
    (hmass : d * T ≤ ∑ p ∈ P, Real.log (p : ℝ) / p) :
    ∃ (Z : ℕ) (R : Finset ℕ), 2 ≤ Z ∧ R ⊆ P ∧ R.Nonempty ∧
      (∀ p ∈ R, Z ≤ p ∧ p < 2 * Z) ∧
      (Z : ℝ) ≤ ((4 + 4 / Real.log 2) / d) * Real.log Z * R.card := by
  have hTp : 0 < T := by linarith
  obtain ⟨Z, R, hZ, hRP, hR, hrange, hb⟩ := exists_weighted_dyadic_prime_block P M (d * T)
    hP hM (mul_pos hd hTp) hmass
  have hZ2 : 2 ≤ Z := by
    obtain ⟨p, hp⟩ := hR
    have := (hP p (hRP hp)).two_le
    have := (hrange p hp).2
    omega
  have hZR : (0 : ℝ) < Z := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hZ2)
  have hlogZ : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
  have hlog2 : Real.log 2 ≤ Real.log (Z : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hZ2)
  have hlog : Real.log (2 * (Z : ℝ)) ≤ 2 * Real.log Z := by
    rw [Real.log_mul (by norm_num) hZR.ne']
    linarith
  have hK := dyadic_shell_count_bound 2 T (by norm_num) hT M hMexp
  have hD : 0 ≤ 2 + 2 / Real.log 2 := by positivity
  have hupper : (Nat.log 2 M + 1 : ℝ) * Real.log (2 * (Z : ℝ)) * R.card ≤
      ((2 + 2 / Real.log 2) * T) * (2 * Real.log Z) * R.card := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    exact mul_le_mul hK hlog (Real.log_nonneg (by linarith)) (mul_nonneg hD hTp.le)
  have hcancel : d * (Z : ℝ) ≤ (4 + 4 / Real.log 2) * Real.log Z * R.card := by
    apply (mul_le_mul_iff_right₀ hTp).mp
    convert hb.trans hupper using 1 <;> ring
  refine ⟨Z, R, hZ2, hRP, hR, hrange, ?_⟩
  have hh : (Z : ℝ) ≤ ((4 + 4 / Real.log 2) * Real.log Z * R.card) / d :=
    (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hcancel)
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalAmplifiedMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform

theorem eventual_physical_amplification_lower (cψ a c : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      0 < P.card → ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X : ℝ),
      0 < X → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k : ℕ, Even k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) ≤
        ∑' n : ℤ, physicalWeight Q D ψ X n *
          ternaryMean (fun p : P => orientedQuadraticValue ε t n p) ^ k := by
  filter_upwards [eventual_physical_amplification_factor (cψ * a) c (mul_pos hcψ ha) hc,
    eventually_ge_atTop (1 : ℝ)] with T hf hT
  intro Q P hQ hP D ψ X hX hψ0 hψ1 S hS hcard hD hSD ε t hε hbias k heven hk hK
  have hm := physical_moment_from_tail_bias Q P hQ hP D ψ X cψ c hX hcψ.le hc.le
    hψ0 hψ1 S hS hD hSD ε t hε hbias k heven
  have hnum := mul_le_mul_of_nonneg_left (hf k Q.card hk hK) (Real.sqrt_nonneg X)
  calc
    _ ≤ Real.sqrt X * ((cψ * a) * Real.exp ((Q.card : ℝ) / 50) * c ^ k / T ^ 6) := hnum
    _ = (cψ * Real.exp ((Q.card : ℝ) / 50)) * (a * Real.sqrt X / T ^ 6) * c ^ k := by ring
    _ ≤ (cψ * Real.exp ((Q.card : ℝ) / 50)) * S.card * c ^ k := by gcongr
    _ ≤ _ := hm


theorem eventual_original_distinct_moment (cψ a c C : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime)
      (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ),
      0 < X → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      H < X / Q.toList.prod → (∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) →
      (𝓕 ψ 0).re ≤ C →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k : ℕ, 0 < k → Even k → k ≤ P.card →
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) / 2 ≤
        ∑' n : ℤ, physicalWeight Q D ψ X n *
          ternaryDistinctMean (fun p : P => orientedQuadraticValue ε t n p) k := by
  filter_upwards [eventual_physical_amplification_lower cψ a c hcψ ha hc,
    eventual_amplified_repeat_removal C hC] with T hamp hrep
  intro Q P hQ D ψ X H hX hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
    ε t hε hbias k hk heven hkP hkU hK hpop hXk
  have hP : 0 < P.card := lt_of_lt_of_le hk hkP
  have hm := hamp Q P hQ hP D ψ X hX hψ0 hψ1 S hS hcard hD hSD ε t hε hbias k heven hkU hK
  have hweight : (∑' n, physicalWeight Q D ψ X n) ≤ C * X := by
    rw [amplification_total_weight Q hQ D ψ X H hX hH hsupp]
    nlinarith only [mul_le_mul_of_nonneg_left hCψ hX.le]
  have hd := hrep (physicalWeight Q D ψ X)
    (fun n (p : P) => orientedQuadraticValue ε t n p) k Q.card X
    (physicalWeight_nonneg Q hQ D ψ hψ0 X)
    (fun n p => orientedQuadraticValue_ternary ε t n p (hε p p.property))
    (physicalWeight_summable Q hQ D ψ X hX) hk heven (by simpa using hkP)
    hkU hK hX (by simpa using hpop) hXk hweight hm
  exact (div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2)).trans hd

end Ostmann

end OAI

end
