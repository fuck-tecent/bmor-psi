import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentUniqueRootEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialGapRate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorFrequencyExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticPrimitivePoisson
import Mathlib.Data.List.OfFn
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparsePrimeIdentity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeRestorationDifference

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCoreEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem retainedGraphRow_norm_le_one {I : Type*} [Fintype I] {p : ℕ}
    (χ : DirichletCharacter ℂ p) (b : Option I → Option I → ℤ)
    (i : I) (M : ZMod p) (x : I → ZMod p) :
    ‖retainedGraphRow χ b i M x‖ ≤ 1 := by
  unfold retainedGraphRow
  rw [norm_mul, norm_prod]
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul (character_zpow_norm_le_one _ _ _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => character_zpow_norm_le_one _ _ _))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

theorem retainedCharacterBranch_norm_le_one {H Y : Type*} [Fintype H] [Fintype Y]
    (L : H → ℕ) (U : Y → ℕ) [∀ h, Fact (L h).Prime] [∀ y, Fact (U y).Prime]
    (χH : H → ∀ p : ℕ, DirichletCharacter ℂ p)
    (χY : Y → ∀ p : ℕ, DirichletCharacter ℂ p)
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ)
    (νH : H → ℂ) (νY : Y → ℂ) (M : ℕ)
    (hH : ∀ h, ‖νH h‖ ≤ 1) (hY : ∀ y, ‖νY y‖ ≤ 1) :
    ‖retainedCharacterBranch L U χH χY b νH νY M‖ ≤ 1 := by
  unfold retainedCharacterBranch
  rw [norm_mul, norm_prod, norm_prod]
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul ?_ ?_
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := one_mul 1
  · apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro h _
    rw [norm_mul]
    exact (mul_le_mul (hH h) (retainedGraphRow_norm_le_one _ _ _ _ _)
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  · apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro y _
    rw [norm_mul]
    exact (mul_le_mul (hY y) (retainedGraphRow_norm_le_one _ _ _ _ _)
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le

section
variable {I D R : Type*} [Fintype I] [Fintype D] [Fintype R]
variable (role : I → CopyScheduleRole) (size : I → ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (leaf : ScheduleAtomState role → ℤ → ℂ) (hist : D → FrequencyTree ℤ n)
variable (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)

omit [Fintype D] in
include hP in
theorem constituentCharacterCore_norm_le_full (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D) :
    ‖constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M (l, d)‖ ≤
      ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ := by
  let : ∀ h, Fact (l h : ℕ).Prime := fun h => ⟨hP _ (l h).property⟩
  let : ∀ y, Fact (u y : ℕ).Prime := fun y => ⟨hP _ (u y).property⟩
  unfold constituentCharacterCore
  rw [norm_mul]
  have hb := retainedCharacterBranch_norm_le_one (fun h => (l h : ℕ)) (fun y => (u y : ℕ))
    (fun h => χ (copyScheduleOrigin n h.val)) (fun y => χ (copyScheduleOrigin n y.val))
    (scheduledRetainedGraph (fun i : Σ a, Fin (size a) => role i.1) initialCompleteGraph pivot n)
    _ _ M
    (fun h => copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot _
      (initialRegularUnary_norm_le_one χ κ hκ) n (hist d) h.val (l h))
    (fun y => copyScheduleUnary_norm_le_one χ initialCompleteGraph pivot _
      (initialRegularUnary_norm_le_one χ κ hκ) n (hist d) y.val (u y))
  apply (mul_le_of_le_one_right (norm_nonneg _) hb).trans
  unfold constituentUnweightedTransferWeight
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg _

omit [Fintype D] in
include hP in
theorem constituentCharacterCore_nonzero_valid
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D)
    (h : constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M (l, d) ≠ 0) :
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, scheduledInsertedAtoms role n M
        (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
        (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))⟩ (hist d) := by
  unfold constituentCharacterCore at h
  have hw := (mul_ne_zero_iff.mp h).1
  unfold constituentUnweightedTransferWeight at hw
  split_ifs at hw
  · exact (fullAtomTransferWeight_support role childBound pivotBound ranges leaf n _ _ hw).2
  · exact False.elim (hw rfl)

include hP in
theorem constituentCharacterCore_root_energy (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (hhist : Function.Injective hist) (root : D → R)
    (hroot : ∀ d e, root d = root e → frequencyRoot n (hist d) = frequencyRoot n (hist e))
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) :
    (∑ s, ‖rootFibreSum root s (fun d =>
      constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M (l, d))‖ ^ 2) ≤
      ∑ d, ‖fullAtomTransferWeight role childBound pivotBound ranges leaf n
        (scheduledInsertedAtoms role n M
          (fun h => ∏ k, (l (constituentH role size n h k) : ℕ))
          (fun y => ∏ k, (u (constituentY role size n y k) : ℕ))) (hist d)‖ ^ 2 := by
  rw [rootFibreSum_energy_of_unique root _ (fun d e hd he hr => ?_)]
  · exact Finset.sum_le_sum fun d _ => pow_le_pow_left₀ (norm_nonneg _)
      (constituentCharacterCore_norm_le_full role size χ κ pivot n P hP
        childBound pivotBound ranges leaf hist u M hκ l d) 2
  · apply hhist
    exact validTransferHistory_unique (scheduleAtomSystem role childBound pivotBound) n _ _ _
      (constituentCharacterCore_nonzero_valid role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M l d hd)
      (constituentCharacterCore_nonzero_valid role size χ κ pivot n P hP childBound pivotBound ranges leaf hist u M l e he)
      (hroot d e hr)

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSignedSupportedPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators ComplexConjugate Classical SchwartzMap FourierTransform

section
variable {I : Type*} [Fintype I]
variable (role : I → CopyScheduleRole) (size : I → ℕ) (n : ℕ)
variable (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
variable (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
variable (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
variable (e : Equiv.Perm (CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))
variable (hχ : ∀ h, χ (copyScheduleOrigin n (e h).val) = χ (copyScheduleOrigin n h.val))
variable (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
variable (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
variable (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
variable (hu : ∀ j ≤ n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)

include hreal hu hκ hχ in
theorem constituent_signed_supported_pair_bound
    (a b : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n))) (hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : ((expandedRootTemplate role n (insertedConstituentWord role size n) childBound pivotBound)).WordsBounded B) (hwordsR : ((expandedRootTemplate role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound)).WordsBounded B)
    (hD : ((expandedRootRanges role n (insertedConstituentWord role size n) ranges)).WordsBounded B) (hD' : ((expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) ranges)).WordsBounded B)
    (hU : ((expandedRootRanges role n (insertedConstituentWord role size n) (totalAtomUnitRanges role))).WordsBounded B) (hU' : ((expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) (totalAtomUnitRanges role))).WordsBounded B)
    (hself : ((constituentMatchedGraph role size pivot n e)) a a = 0 ∧ ((constituentMatchedGraph role size pivot n e)) b b = 0) (hreverse : ((constituentMatchedGraph role size pivot n e)) b a = 0)
    (P : Finset ℕ) (hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hnonprincipal : ∀ q ∈ Q a, ((scheduledRetainedCharacters (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) χ n) a q) ^ ((constituentMatchedGraph role size pivot n e)) a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (α V R : ℝ) (hα : 0 ≤ α) (hV : 0 < V) (hR : 3 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ R)
    (hmax : ∀ i p, primeSubsetPrior P (Q i) p ≤ α)
    (hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (hword : Fintype.card (CopyScheduleH (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n) + 1 ≤ B)
    (Z : ℝ) (hZ : 0 < Z)
    (hproduct : ConstituentHProductLower role size n childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) Z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound (expandedRootTemplate role n (insertedConstituentWord role size n) childBound pivotBound) (expandedRootTemplate role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) childBound pivotBound) (((expandedRootRanges role n (insertedConstituentWord role size n) ranges)).prependRoot (originalProductRange ((retainedHWord (CopyScheduleH (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n) (CopyScheduleY (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n)).map some) n Z 0)) (expandedRootRanges role n ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) ranges) t t' ht ht' B (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi) (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)
      A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    let leaf := fun τ (v : ℤ) => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X)
    let core := fun x : ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) → P => constituentCharacterCore role size χ κ pivot n P hprime
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) M
    ‖∑ x : (CopyScheduleH (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n) ⊕ (CopyScheduleY (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n) → P,
      ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) *
      (core x ((fun h => x (.inl h)), t) * conj (core x ((fun h => x (.inl (e h))), t')))‖ ≤
      (∏ h : (CopyScheduleH (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n), (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ *
      (δ + ((SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n) *
        (SchwartzMap.seminorm ℝ 0 0 ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi)).profile) ^ (2 ^ n)) *
        (((((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl ((insertedConstituentWord role size n) i)))).count + ((expandedSchedulePrimes role n n [] (fun i => List.map Sum.inl (((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i))) i)))).count : ℕ) : ℝ) * (B ^ (n + 1) : ℕ) +
          (constituentPrimePairChecks ((CopyScheduleH ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n) ⊕ (CopyScheduleY ((fun i : Σ a, Fin (size a) => role (Sigma.fst i))) n)) ++ atomPairChecks (insertedConstituentWord role size n) ++ atomPairChecks ((fun i => List.map (insertedConstituentPerm role size n e) ((insertedConstituentWord role size n) i)))).length) *
        (α + Real.log R / V * α)) := by
  extract_lets leaf core
  refine Eq.trans_le (congrArg norm (finite_enumeration_sum _ _ _))
    (finite_matched_supported_window_bound P Q e
    (fun x => core x ((fun h => x (.inl h)), t) *
      conj (core x ((fun h => x (.inl (e h))), t'))) Z hZ (by
      intro x hx
      have hc := (mul_ne_zero_iff.mp hx).1
      have hf := (norm_pos_iff.mpr hc).trans_le
        (constituentCharacterCore_norm_le_full role size χ κ pivot n P hprime
          childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z)
          (fun y => x (.inr y)) M hκ (fun h => x (.inl h)) t)
      exact hproduct M t (fun h => (x (.inl h) : ℕ))
        (fun y => (x (.inr y) : ℕ)) (norm_pos_iff.mp hf)) _ ?_)
  have hh := constituent_signed_pair_ratio_bound role size n χ κ pivot hκ e hχ
    childBound pivotBound ranges ψ hreal X lo hi hlo hhi hu
    a b hab t t' ht ht' B hB hwords hwordsR hD hD' hU hU' hself hreverse
    P hP hprime Q hQP hQmass hnonprincipal A E hA hMA hsmall hsmall'
    hlow hhigh lower hlower hlowerQ Bq hBq α V R hα hV hR M hM hmax hlowerP hupperP
    hfreq hfreq' (retainedHWord (CopyScheduleH (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n) (CopyScheduleY (fun i : Σ a, Fin (size a) => role (Sigma.fst i)) n)) (by simpa only [retainedHWord_length] using hword) Z hZ δ hδ hnum
  dsimp only at hh
  simp only [retainedHWord_prod, Nat.cast_prod] at hh
  exact Eq.trans_le (congrArg norm (finite_enumeration_sum _ _ _)) hh

end
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedPairDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform


theorem eventual_constituent_supported_pair_decay
    (n : ℕ) (a₀ b₀ d₀ C S H z α₀ β γ c : ℝ)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hd₀ : 0 ≤ d₀) (hC : 0 ≤ C) (hS : 1 ≤ S)
    (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα₀ : 0 < α₀) (hαβ : α₀ < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (I : Type u) [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
      (_hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hu : ∀ j ≤ n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let K := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n
    let ρ := (fun i : Σ a, Fin (size a) => role (Sigma.fst i))
    let W := insertedConstituentWord role size n
    let W' := fun v => List.map (insertedConstituentPerm role size n e) (W v)
    let G := constituentMatchedGraph role size pivot n e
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
    (_ht' : NonzeroInternalFrequencies n t')
    (B : ℕ) (_hB : 1 ≤ B) (_hwords : (Tpl).WordsBounded B) (_hwords' : (Tpl').WordsBounded B)
    (_hD : (D).WordsBounded B) (_hD' : (D').WordsBounded B)
    (_hU : (U).WordsBounded B) (_hU' : (U').WordsBounded B)
    (_hself : G a a = 0 ∧ G b b = 0) (_hreverse : G b a = 0)
    (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (_hQP : ∀ i, Q i ⊆ P)
    (_hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (_hnonprincipal : ∀ q ∈ Q a, (scheduledRetainedCharacters ρ χ n) a q ^ G a b ≠ 1)
    (A E : ℕ) (_hA : 0 < A)
    (_hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (_hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (_hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (_hlow : ∀ p ∈ Q b, 2 * A ≤ p) (_hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (_hlower : 0 < lower) (_hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (_hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R) (N : ℕ) (_hN : (N : ℝ) ≤ R)
    (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (_hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (_hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (_hword : Fintype.card (CopyScheduleH ρ n) + 1 ≤ B)
    (Z : ℝ) (_hZ : 0 < Z) (_hproduct : ConstituentHProductLower role size n childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) Z)
    (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L)
    (Vfreq : ℕ) (_hBlinear : (B : ℝ) ≤ b₀ * (1 + M))
    (_hDcount : (((D).prependRoot (originalProductRange ((retainedHWord (CopyScheduleH ρ n) (CopyScheduleY ρ n)).map some) n Z 0)).count : ℝ) ≤ d₀ * (1 + M))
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
      a₀ * (1 + M) ^ 2),
    let leaf := scheduleFourierLeaf role ψ X lo hi
    let core := fun x : K → P => constituentCharacterCore role size χ κ pivot n P hprime
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) N
    ‖∑ x : K → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) *
      (core x ((fun h => x (.inl h)), t) * conj (core x ((fun h => x (.inl (e h))), t')))‖ ≤
      (∏ h : CopyScheduleH ρ n, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ *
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
    a b hab t t' ht ht' B hB hwords hwords' hD hD' hU hU' hself hreverse
    P hP hprime Q hQP hQmass hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh
    lower hlower hlowerQ Bq hBq V R hV hR N hN hlowerP hupperP hfreq hfreq'
    hword Z hZ hproduct M hm hmL Vfreq hBlinear hDcount hD'count hVfreq hfv hfv' hs₀ hs₁ hwidth hE hQinv
    hshort hlong hBqscale hmin hratio hprimecount hcheckcount leaf core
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
    ((D).prependRoot (originalProductRange ((retainedHWord (CopyScheduleH ρ n) (CopyScheduleY ρ n)).map some) n Z 0)) D'
    t t' ht ht' B Vfreq A E FP FP (Q b) (Q a) lower Bq M
    hm hmL hBlinear hDcount hD'count hVfreq hfv hfv'
    hs₀ hs₁ hs₀ hs₁ hwidth hwidth hE (hQinv b) (hQinv a) hshort hlong hBqscale
  have hold := constituent_signed_supported_pair_bound role size n χ κ pivot hκ e hχ
    childBound pivotBound ranges ψ hreal X lo hi hlo hhi hu a b hab t t' ht ht'
    B hB hwords hwords' hD hD' hU hU' hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq atom V R
    (Real.exp_nonneg _) hV hR N hN hmax hlowerP hupperP hfreq hfreq'
    hword Z hZ hproduct δ (Real.exp_nonneg _) hnum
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
  have hh := hsupport M δ loss δ (δ + loss * δ) hm hmL hloss hcost le_rfl hδ le_rfl
  have hbound : δ + loss * (atom + Real.log R / V * atom) ≤
      Real.exp (-(c / 32) * Real.exp (α₀ * L)) := by
    apply hsum.trans
    convert hh using 1
    congr 1
    ring
  exact hold.trans (mul_le_mul_of_nonneg_left hbound (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSupportedSizeDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem eventual_constituent_supported_pair_from_sizes {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Aw Kr : ℕ) (s C S H z α₀ β γ c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα₀ : 0 < α₀) (hαβ : α₀ < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (size : I → ℕ) (Smax : ℕ)
      (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M))
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
      (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (e : Equiv.Perm (CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n))
      (_hχ : ∀ i, χ (copyScheduleOrigin n (e i).val) = χ (copyScheduleOrigin n i.val))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n, ∀ r ∈ ranges j, r.atoms.length ≤ Aw)
      (_hcount : ∀ j ≤ n, (ranges j).length ≤ Kr)
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hu : ∀ j ≤ n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let K := CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n ⊕
      CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n
    let ρ := (fun i : Σ a, Fin (size a) => role (Sigma.fst i))
    let G := constituentMatchedGraph role size pivot n e
    let FP := WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀
    (a b : K) (_hab : a ≠ b)
    (t t' : FrequencyTree ℤ n) (_ht : NonzeroInternalFrequencies n t)
    (_ht' : NonzeroInternalFrequencies n t')
    (_hself : G a a = 0 ∧ G b b = 0) (_hreverse : G b a = 0)
    (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
    (Q : K → Finset ℕ) (_hQP : ∀ i, Q i ⊆ P)
    (_hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (_hnonprincipal : ∀ q ∈ Q a, (scheduledRetainedCharacters ρ χ n) a q ^ G a b ≠ 1)
    (A E : ℕ) (_hA : 0 < A)
    (_hsmall : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t, 0 < s.natAbs ∧ s.natAbs < p)
    (_hsmall' : ∀ p ∈ P, ∀ s ∈ allFrequencyList n t', 0 < s.natAbs ∧ s.natAbs < p)
    (_hlow : ∀ p ∈ Q b, 2 * A ≤ p) (_hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (_hlower : 0 < lower) (_hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (_hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (V R : ℝ) (_hV : 0 < V) (_hR : 3 ≤ R) (N : ℕ) (_hN : (N : ℝ) ≤ R)
    (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
    (_hfreq : ∀ s ∈ allFrequencyList n t, |(s : ℝ)| ≤ R)
    (_hfreq' : ∀ s ∈ allFrequencyList n t', |(s : ℝ)| ≤ R)
    (Z : ℝ) (_hZ : 0 < Z) (_hproduct : ConstituentHProductLower role size n childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) Z)
    (Vfreq : ℕ)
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
    (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M))),
    let leaf := scheduleFourierLeaf role ψ X lo hi
    let core := fun x : K → P => constituentCharacterCore role size χ κ pivot n P hprime
      childBound pivotBound ranges leaf (fun z : FrequencyTree ℤ n => z) (fun y => x (.inr y)) N
    ‖∑ x : K → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      ((∏ h, primeSubsetPrior P (Q (.inl h)) (x (.inl (e h))) : ℝ) : ℂ) *
      (core x ((fun h => x (.inl h)), t) * conj (core x ((fun h => x (.inl (e h))), t')))‖ ≤
      (∏ h : CopyScheduleH ρ n, (∑ p ∈ Q (.inl h), (p : ℝ)⁻¹)⁻¹) * Z⁻¹ *
        Real.exp (-(c / 32) * Real.exp (α₀ * L)) := by
  let a₀ := constituentFinalCountRate (Fintype.card I) n s
  let b₀ := (((2 * 3 ^ n * Fintype.card I + Aw : ℕ) : ℝ) * s + 4)
  let d₀ : ℝ := (Kr * (2 ^ (n + 1) - 1) + 1 : ℕ)
  have ha₀ : 0 ≤ a₀ := constituentFinalCountRate_nonneg _ _ _ hs
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀]; positivity
  filter_upwards [eventual_constituent_supported_pair_decay n a₀ b₀ d₀ C S H z α₀ β γ c
      ha₀ hb₀ hd₀ hC hS hH hz hα₀ hαβ hγβ hc,
    eventual_final_pair_period_scale n b₀ C z β hb₀ hC hz (hα₀.trans hαβ)]
    with L hdec hperiod
  intro size Smax hSmax hsize M hm hmL hSm χ κ pivot hκ e hχ childBound pivotBound ranges
    hrange hcount ψ hreal X lo hi hlo hhi hu K ρ G FP
    a b hab t t' ht ht' hself hreverse P hP hprime Q hQP hQmass hnonprincipal
    A E hA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq
    V R hV hR N hN hlowerP hupperP hfreq hfreq' Z hZ hproduct
    Vfreq hVfreq hfv hfv' hs₀ hs₁ hwidth hE hQinv hshort hlong hBqscale hmin hratio leaf core
  let W := insertedConstituentWord role size n
  let W' := fun v => List.map (insertedConstituentPerm role size n e) (W v)
  let B := 2 * 3 ^ n * Fintype.card I * Smax + Aw * Smax + 4
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBlinear : (B : ℝ) ≤ b₀ * (1 + M) :=
    constituent_word_budget_linear n Aw Smax s M hSm hm
  obtain ⟨hw, hw', hD, hD', hU, hU'⟩ :=
    constituent_pair_word_bounds role size n e childBound pivotBound ranges
      Smax Aw hSmax hsize hrange
  have hcounts := constituent_matched_linear_counts role size n e Smax s M
    hSmax hsize hs hm hSm
  have hranges := expandedRootRanges_pair_linear_count role n Kr W W' ranges hcount
    (originalProductRange ((retainedHWord (CopyScheduleH ρ n) (CopyScheduleY ρ n)).map some) n Z 0) M hm
  have hMA := hperiod M B Vfreq A t t' hm hmL hBlinear hVfreq hfv hfv' hlong
  have hword := constituent_retained_word_bound role size n Smax Aw hsize
  exact hdec I role size χ κ pivot hκ e hχ childBound pivotBound ranges ψ hreal X lo hi hlo hhi hu
    a b hab t t' ht ht' B hB hw hw' hD hD' hU hU' hself hreverse P hP hprime Q hQP hQmass
    hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ Bq hBq V R hV hR
    N hN hlowerP hupperP hfreq hfreq' hword Z hZ hproduct
    M hm hmL Vfreq hBlinear hranges.1 hranges.2 hVfreq hfv hfv' hs₀ hs₁ hwidth hE hQinv
    hshort hlong hBqscale hmin hratio hcounts.1 hcounts.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalFourierCoefficients.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

noncomputable def originalPositiveFourier (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  ∑ U ∈ Q.powerset, quadraticSymbolCoefficient M U *
    primeDivisorFrequency Q hQ D U M N h₀ θ R Φ

theorem quadraticArrayStatistic_finset (S : Finset ℕ) (M : ℕ) (F : ℕ → ℂ) :
    quadraticArrayStatistic S M F =
      ∑ s ∈ S, (Real.sqrt (s : ℝ) : ℂ)⁻¹ * F s * (realJacobi s M : ℂ) := by
  unfold quadraticArrayStatistic
  rw [show (∑ s : S, rootNormalizedCoefficient F s * (realJacobi s.val M : ℂ)) =
    ∑ s ∈ S, rootNormalizedCoefficient F s * (realJacobi s M : ℂ) from
      Finset.sum_coe_sort S (fun s : ℕ => rootNormalizedCoefficient F s * (realJacobi s M : ℂ))]
  simp only [rootNormalizedCoefficient]


theorem originalPositiveFourier_expansion (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) [NeZero M]
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hR : 0 < R) (hH : 0 ≤ H) (hN : 1 ≤ N)
    (hcut : H * R * Q.toList.prod ≤ N) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    originalPositiveFourier Q hQ D M N h₀ θ R Φ =
      ∑ P ∈ M.divisors, (ArithmeticFunction.moebius P : ℂ) *
        quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) M
          (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ) := by
  classical
  unfold originalPositiveFourier
  have he (U : Finset ℕ) (hU : U ∈ Q.powerset) :=
    primeDivisorFrequency_expansion Q hQ D U (Finset.mem_powerset.mp hU)
      M N h₀ θ R H Φ hR hH hN hcut hΦ

  have hexpand :
      (∑ U ∈ Q.powerset, quadraticSymbolCoefficient M U * primeDivisorFrequency Q hQ D U M N h₀ θ R Φ) =
      ∑ U ∈ Q.powerset, quadraticSymbolCoefficient M U *
        (∑ P ∈ M.divisors, (ArithmeticFunction.moebius P : ℂ) *
          ∑ s ∈ squarefreeKernelSupport Q.toList.prod N,
            ((realJacobi s M : ℂ) * (Real.sqrt (s : ℝ) : ℂ)⁻¹) *
            ∑ V ∈ Q.powerset,
              ((realJacobi V.toList.prod M : ℂ) * (Real.sqrt (V.toList.prod : ℝ) : ℂ)⁻¹) *
              primeDivisorMultiples Q hQ D (divisorQuadraticScalar (quadraticInverseResidue M) V)
                (fun _ => (h₀ : ℝ) + θ) Φ R V.toList.prod P U s) := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [he U hU]
  rw [hexpand]
  simp only [quadraticArrayStatistic_finset, arithmeticQuadraticCoefficient,
    fullQuadraticCoefficient, divisorWeightedCoefficient, quadraticDivisorSymbol,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro V hV
  apply Finset.sum_congr rfl
  intro U hU
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalKernelDecomposition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap Classical

noncomputable def smallSquarefreeKernels (L N : ℕ) : Finset ℕ :=
  (squarefreeKernelSupport L N).filter (fun s => s ≤ L ^ 4)

noncomputable def largeSquarefreeKernels (L N : ℕ) : Finset ℕ :=
  (squarefreeKernelSupport L N).filter (fun s => L ^ 4 < s)

theorem quadraticArrayStatistic_split (S : Finset ℕ) (M A : ℕ) (F : ℕ → ℂ) :
    quadraticArrayStatistic S M F =
      quadraticArrayStatistic (S.filter (fun s => s ≤ A)) M F +
      quadraticArrayStatistic (S.filter (fun s => A < s)) M F := by
  simp only [quadraticArrayStatistic_finset]
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not S (fun s => s ≤ A)
      (fun s => (Real.sqrt (s : ℝ) : ℂ)⁻¹ * F s * (realJacobi s M : ℂ))).symm

noncomputable def principalSmallFourier (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  quadraticArrayStatistic (smallSquarefreeKernels Q.toList.prod N) M
    (arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ)

noncomputable def principalLargeFourier (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  quadraticArrayStatistic (largeSquarefreeKernels Q.toList.prod N) M
    (arithmeticQuadraticCoefficient Q hQ D Φ R 1 M h₀ θ)

noncomputable def outerFourierRemainder (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  ∑ P ∈ M.divisors.erase 1, (ArithmeticFunction.moebius P : ℂ) *
    quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) M
      (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ)

theorem originalPositiveFourier_kernel_decomposition (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) [NeZero M]
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hR : 0 < R) (hH : 0 ≤ H) (hN : 1 ≤ N)
    (hcut : H * R * Q.toList.prod ≤ N) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    originalPositiveFourier Q hQ D M N h₀ θ R Φ =
      principalSmallFourier Q hQ D M N h₀ θ R Φ +
      principalLargeFourier Q hQ D M N h₀ θ R Φ +
      outerFourierRemainder Q hQ D M N h₀ θ R Φ := by
  rw [originalPositiveFourier_expansion Q hQ D M N h₀ θ R H Φ hR hH hN hcut hΦ]
  have hone : 1 ∈ M.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, NeZero.ne M⟩
  rw [← Finset.add_sum_erase _ _ hone]
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
  rw [quadraticArrayStatistic_split (squarefreeKernelSupport Q.toList.prod N) M
    (Q.toList.prod ^ 4)]
  rfl

theorem outerFourierRemainder_norm_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ)
    (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) :
    ‖outerFourierRemainder Q hQ D M N h₀ θ R Φ‖ ≤
      ∑ P ∈ M.divisors.erase 1,
        ‖quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) M
          (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ)‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro P _
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have hh := ArithmeticFunction.abs_moebius_le_one (n := P)
  rw [Complex.norm_intCast]
  exact_mod_cast hh

theorem originalPositiveFourier_norm_le_kernels (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ) [NeZero M]
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hR : 0 < R) (hH : 0 ≤ H) (hN : 1 ≤ N)
    (hcut : H * R * Q.toList.prod ≤ N) (hΦ : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖originalPositiveFourier Q hQ D M N h₀ θ R Φ‖ ≤
      ‖principalSmallFourier Q hQ D M N h₀ θ R Φ‖ +
      ‖principalLargeFourier Q hQ D M N h₀ θ R Φ‖ +
      ∑ P ∈ M.divisors.erase 1,
        ‖quadraticArrayStatistic (squarefreeKernelSupport Q.toList.prod N) M
          (arithmeticQuadraticCoefficient Q hQ D Φ R P M h₀ θ)‖ := by
  rw [originalPositiveFourier_kernel_decomposition Q hQ D M N h₀ θ R H Φ hR hH hN hcut hΦ]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_add_le _ _) (outerFourierRemainder_norm_le Q hQ D M N h₀ θ R Φ))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeCellProductIntervals.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeCellLower (h : ℕ) : ℕ := ⌈Real.exp (h : ℝ)⌉₊
noncomputable def primeCellUpper (h : ℕ) : ℕ := ⌊Real.exp ((h : ℝ) + 1)⌋₊

theorem primeCell_interval (p h : ℕ) (hp : p.Prime) (hi : primeLogIndex p = h) :
    primeCellLower h ≤ p ∧ p ≤ primeCellUpper h := by
  have hh := (primeLogIndex_eq_iff p h hp).mp hi
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · apply Nat.ceil_le.mpr
    exact (Real.exp_lt_exp.mpr hh.1).le.trans_eq (Real.exp_log hp0)
  · apply Nat.le_floor
    exact (Real.exp_log hp0).symm.le.trans (Real.exp_le_exp.mpr hh.2)

theorem primeCell_products {n : ℕ} (h : Fin n → ℕ) :
    Real.exp (∑ i, (h i : ℝ)) ≤ (∏ i, primeCellLower (h i) : ℕ) ∧
      (∏ i, primeCellUpper (h i) : ℕ) ≤ Real.exp ((∑ i, (h i : ℝ)) + n) := by
  constructor
  · rw [Nat.cast_prod, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun i _ => Nat.le_ceil _)
  · rw [Nat.cast_prod]
    calc
      _ ≤ ∏ i : Fin n, Real.exp ((h i : ℝ) + 1) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
          (fun i _ => Nat.floor_le (Real.exp_pos _).le)
      _ = _ := by rw [← Real.exp_sum, Finset.sum_add_distrib]; simp

theorem primeCell_target_products {n : ℕ} (h : Fin n → ℕ) (T E c : ℝ)
    (htarget : |(∑ i, (h i : ℝ)) - T| ≤ E) (hc : E + n ≤ c) :
    Real.exp (T - c) ≤ (∏ i, primeCellLower (h i) : ℕ) ∧
      (∏ i, primeCellUpper (h i) : ℕ) ≤ Real.exp (T + c) := by
  obtain ⟨htlo, hthi⟩ := abs_le.mp htarget
  obtain ⟨hl, hu⟩ := primeCell_products h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hl
  · exact hu.trans (Real.exp_le_exp.mpr (by linarith))

theorem list_primeCell_target_products (w : List ℕ) (T E c : ℝ)
    (htarget : |(w.sum : ℝ) - T| ≤ E) (hc : E + w.length ≤ c) :
    Real.exp (T - c) ≤ (∏ i : Fin w.length, primeCellLower (w.get i) : ℕ) ∧
      (∏ i : Fin w.length, primeCellUpper (w.get i) : ℕ) ≤ Real.exp (T + c) := by
  apply primeCell_target_products (fun i => w.get i) T E c _ hc
  have he : (∑ i : Fin w.length, w.get i) = w.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  simpa only [← Nat.cast_sum, he] using htarget

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentPrimeFrequencySupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem constituentPrimeTerm_nonzero_frequencies {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X) (hXlo : 1 < X * lo)
    (center : ∀ p : ℕ, ZMod p) (t : FrequencyTree ℤ n)
    (q : SurvivingConstituent role size n → P)
    (hq : constituentPrimeTerm role size χ κ pivot n P hP childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) center t q ≠ 0) :
    NonzeroInternalFrequencies n t ∧ ∀ a ∈ allFrequencyList n t, a ≠ 0 := by
  have hv := constituentPrimeTerm_nonzero_valid role size χ κ pivot n P hP childBound
    pivotBound ranges (scheduleFourierLeaf role ψ X lo hi) center t q hq
  refine ⟨hv.nonzero_internal _ _ _ _, ?_⟩
  have hw := (mul_ne_zero_iff.mp hq).1
  exact fullAtomFourierWeight_all_frequencies_ne_zero role childBound pivotBound ranges
    ψ X lo hi hX hXlo n _ t hw

theorem finite_frequency_range_data (P : Finset ℕ) (hP : P.Nonempty) (R : ℝ) (V : ℕ)
    (hlarge : ∀ p ∈ P, V < p) (hupper : ∀ p ∈ P, (p : ℝ) ≤ R)
    (n : ℕ) (t : FrequencyTree ℤ n)
    (hz : ∀ a ∈ allFrequencyList n t, a ≠ 0)
    (hfreq : ∀ a ∈ allFrequencyList n t, a.natAbs ≤ V) :
    (∀ p ∈ P, ∀ a ∈ allFrequencyList n t, 0 < a.natAbs ∧ a.natAbs < p) ∧
      ∀ a ∈ allFrequencyList n t, |(a : ℝ)| ≤ R := by
  constructor
  · intro p hp a ha
    exact ⟨Int.natAbs_pos.mpr (hz a ha), (hfreq a ha).trans_lt (hlarge p hp)⟩
  · intro a ha
    obtain ⟨p, hp⟩ := hP
    have hh : (a.natAbs : ℝ) ≤ R :=
      (Nat.cast_le.mpr (hfreq a ha)).trans ((Nat.cast_le.mpr (hlarge p hp).le).trans (hupper p hp))
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentCoreFrequencySupport.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem constituentCharacterCore_nonzero_frequencies {I D : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (pivot : ℕ → (Σ i, Fin (size i)))
    (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hX : 0 < X) (hXlo : 1 < X * lo)
    (hist : D → FrequencyTree ℤ n)
    (u : CopyScheduleY (fun i : Σ a, Fin (size a) => role i.1) n → P) (M : ℕ)
    (l : CopyScheduleH (fun i : Σ a, Fin (size a) => role i.1) n → P) (d : D)
    (hq : constituentCharacterCore role size χ κ pivot n P hP childBound pivotBound ranges
      (scheduleFourierLeaf role ψ X lo hi) hist u M (l, d) ≠ 0) :
    NonzeroInternalFrequencies n (hist d) ∧ ∀ a ∈ allFrequencyList n (hist d), a ≠ 0 := by
  have hv := constituentCharacterCore_nonzero_valid role size χ κ pivot n P hP childBound
    pivotBound ranges (scheduleFourierLeaf role ψ X lo hi) hist u M l d hq
  refine ⟨hv.nonzero_internal _ _ _ _, ?_⟩
  unfold constituentCharacterCore at hq
  have hw := (mul_ne_zero_iff.mp hq).1
  unfold constituentUnweightedTransferWeight at hw
  split_ifs at hw
  · exact fullAtomFourierWeight_all_frequencies_ne_zero role childBound pivotBound ranges
      ψ X lo hi hX hXlo n _ (hist d) hw
  · exact False.elim (hw rfl)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalSignedFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate SchwartzMap

noncomputable def primeDivisorSignedFrequency (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (M h₀ : ℕ)
    (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  if hU : U ⊆ Q then
    let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
      (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
    (Real.sqrt (R * U.toList.prod) : ℂ)⁻¹ * ∑' u : ℤ,
      integerQuadraticFrequency (densityFourier (primeDivisorDensity Q hQ D U))
        (quadraticInverseResidue M U) ((h₀ : ℝ) + θ) Φ R M u
  else 0

noncomputable def originalSignedFourier (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M h₀ : ℕ) (θ R : ℝ) (Φ : 𝓢(ℝ, ℂ)) : ℂ :=
  ∑ U ∈ Q.powerset, quadraticSymbolCoefficient M U *
    primeDivisorSignedFrequency Q hQ D U M h₀ θ R Φ

theorem primeDivisorSignedFrequency_split (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (U : Finset ℕ) (hU : U ⊆ Q)
    (M N h₀ : ℕ) (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hM : 1 < M) (hR : 0 < R) (hcut : H * R * U.toList.prod ≤ N)
    (hΦ : ∀ x, Φ (-x) = conj (Φ x)) (hsupp : ∀ x : ℝ, H < x → Φ x = 0) :
    primeDivisorSignedFrequency Q hQ D U M h₀ θ R Φ =
      primeDivisorFrequency Q hQ D U M N h₀ θ R Φ +
      (jacobiSym (-1) M : ℂ) * conj (primeDivisorFrequency Q hQ D U M N h₀ θ R Φ) := by
  let : NeZero U.toList.prod := ⟨(prime_list_prod_pos _
    (primeSet_list_prime U (fun p hp => hQ p (hU hp)))).ne'⟩
  have he := integerQuadraticFrequency_split
    (densityFourier (primeDivisorDensity Q hQ D U)) (quadraticInverseResidue M U)
    ((h₀ : ℝ) + θ) Φ R H M N hM hR
    (densityFourier_conj _ (primeDivisorDensity_conj Q hQ D U hU)) hΦ hcut hsupp
  simp only [primeDivisorSignedFrequency, primeDivisorFrequency, dite_eq_left hU]
  rw [he]
  simp only [primeDivisorDensity, dite_eq_left hU, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

theorem quadraticSymbolCoefficient_conj (M : ℕ) (U : Finset ℕ) :
    conj (quadraticSymbolCoefficient M U) = quadraticSymbolCoefficient M U := by
  simp only [quadraticSymbolCoefficient, map_mul, map_pow, Complex.conj_ofReal]


theorem originalSignedFourier_split (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ)
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hM : 1 < M) (hR : 0 < R) (hH : 0 ≤ H)
    (hcut : H * R * Q.toList.prod ≤ N)
    (hΦ : ∀ x, Φ (-x) = conj (Φ x)) (hsupp : ∀ x : ℝ, H < x → Φ x = 0) :
    originalSignedFourier Q hQ D M h₀ θ R Φ =
      originalPositiveFourier Q hQ D M N h₀ θ R Φ +
      (jacobiSym (-1) M : ℂ) * conj (originalPositiveFourier Q hQ D M N h₀ θ R Φ) := by
  unfold originalSignedFourier originalPositiveFourier
  simp only [map_sum, map_mul, quadraticSymbolCoefficient_conj]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub := Finset.mem_powerset.mp hU
  have hcutU := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (primeSet_prod_le_of_subset Q U hQ hsub)) (mul_nonneg hH hR.le)).trans hcut
  rw [primeDivisorSignedFrequency_split Q hQ D U hsub M N h₀ θ R H Φ
    hM hR hcutU hΦ hsupp]
  ring

theorem originalSignedFourier_norm_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (M N h₀ : ℕ)
    (θ R H : ℝ) (Φ : 𝓢(ℝ, ℂ)) (hM : 1 < M) (hR : 0 < R) (hH : 0 ≤ H)
    (hcut : H * R * Q.toList.prod ≤ N)
    (hΦ : ∀ x, Φ (-x) = conj (Φ x)) (hsupp : ∀ x : ℝ, H < x → Φ x = 0) :
    ‖originalSignedFourier Q hQ D M h₀ θ R Φ‖ ≤
      2 * ‖originalPositiveFourier Q hQ D M N h₀ θ R Φ‖ := by
  rw [originalSignedFourier_split Q hQ D M N h₀ θ R H Φ hM hR hH hcut hΦ hsupp]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_conj]
  have hc : ‖(jacobiSym (-1) M : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (-1) M with h | h | h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg (originalPositiveFourier Q hQ D M N h₀ θ R Φ)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFinalInteraction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical

noncomputable def selectedPairMatching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e f : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleH role (n + 1)) :=
  (selectedFinalPerm role n m bulk hbulk f).symm.trans (selectedFinalPerm role n m bulk hbulk e)

theorem selected_final_pair_interaction {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (h : CopyScheduleH role (n + 1)) (j : Fin (n + 1)) (b : Bool) (i : Fin m),
      let a := scheduledPastAnchor role n (anchor j) j (ha j) b
      let G := scheduledMatchedGraph role pivot (n + 1) (selectedPairMatching role n m bulk hbulk e f)
      copyScheduleOrigin (n + 1) h.val = bulk i ∧
      (G (.inr a) (.inl h) = 2 ∨ G (.inr a) (.inl h) = -2) ∧
        G (.inl h) (.inr a) = 0 := by
  obtain ⟨x, hx⟩ := distinct_reassignments_change_code (fun _ => 1)
    (fun _ => Or.inl rfl) e f hef
  let h := selectedParityH role n m bulk hbulk (paritySlotPerm e x)
  have he : selectedFinalPerm role n m bulk hbulk e (selectedParityH role n m bulk hbulk x) = h :=
    selectedFinalPerm_bulk role n m bulk hbulk e x
  have hf : (selectedPairMatching role n m bulk hbulk e f).symm h =
      selectedParityH role n m bulk hbulk (paritySlotPerm f x) := by
    change selectedFinalPerm role n m bulk hbulk f ((selectedFinalPerm role n m bulk hbulk e).symm h) = _
    rw [← he, Equiv.symm_apply_apply]
    exact selectedFinalPerm_bulk role n m bulk hbulk f x
  have hpath : ((selectedPairMatching role n m bulk hbulk e f).symm h).val =
      copySchedulePath (n + 1) (parityPathValue (paritySlotPerm f x).1)
        (bulk (paritySlotPerm f x).2) := by
    rw [hf]
    rfl
  have hparity := (paritySlotPerm_preserves_parity e x).trans
    (paritySlotPerm_preserves_parity f x).symm
  obtain ⟨j, b, hj⟩ := scheduledMatchedGraph_changed_code role pivot n
    (selectedPairMatching role n m bulk hbulk e f) anchor ha hp
    (bulk (paritySlotPerm e x).2) (bulk (paritySlotPerm f x).2)
    (hbulk (paritySlotPerm e x).2) (hbulk (paritySlotPerm f x).2)
    (parityPathValue (paritySlotPerm e x).1) (parityPathValue (paritySlotPerm f x).1)
    h rfl hpath hparity hx
  refine ⟨h, j, b, (paritySlotPerm e x).2, ?_, hj⟩
  exact copyScheduleOrigin_path (n + 1) _ _

theorem selectedFinalPerm_inv {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e : FinalParityReassignments n m) :
    selectedFinalPerm role n m bulk hbulk (e⁻¹) = (selectedFinalPerm role n m bulk hbulk e).symm := by
  unfold selectedFinalPerm
  rw [paritySlotPerm_inv]
  rfl

noncomputable def selectedFinalRelativePerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e f : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleAtoms role (n + 1)) :=
  (selectedFullFinalPerm role n m bulk hbulk f).trans (selectedFullFinalPerm role n m bulk hbulk e).symm

theorem selectedFinalRelativePerm_matching {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (e f : FinalParityReassignments n m) :
    selectedFinalRelativePerm role n m bulk hbulk e f =
      scheduledHMatching role (n + 1) (selectedPairMatching role n m bulk hbulk (e⁻¹) (f⁻¹)) := by
  change (scheduledHMatching role (n + 1) (selectedFinalPerm role n m bulk hbulk f)).trans
    (scheduledHMatching role (n + 1) (selectedFinalPerm role n m bulk hbulk e)).symm = _
  rw [scheduledHMatching_symm, scheduledHMatching_trans]
  unfold selectedPairMatching
  rw [selectedFinalPerm_inv, selectedFinalPerm_inv, Equiv.symm_symm]


theorem selected_final_relative_prime_ranges {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n m : ℕ) (bulk : Fin m ↪ I) (hbulk : ∀ i, role (bulk i) = .word)
    (anchor : Fin (n + 1) → I) (ha : ∀ j, role (anchor j) = .anchor j)
    (hp : ∀ k < n + 1, role (pivot k) = .pivot k)
    (Q : I → Finset ℕ) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (lower : ℝ) (Bq A E : ℕ)
    (hsquare : ∀ j q, q ∈ Q (anchor j) → χ (anchor j) q ^ 2 ≠ 1)
    (hanchor : ∀ j q, q ∈ Q (anchor j) → lower ≤ (q : ℝ) ∧ q ≤ Bq)
    (hword : ∀ i p, p ∈ Q (bulk i) → 2 * A ≤ p ∧ p ≤ E)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ a b : CopyScheduleAtoms role (n + 1), a ≠ b ∧
      (∀ q ∈ Q (copyScheduleOrigin (n + 1) a.val), lower ≤ (q : ℝ) ∧ q ≤ Bq) ∧
      (∀ p ∈ Q (copyScheduleOrigin (n + 1) b.val), 2 * A ≤ p ∧ p ≤ E) ∧
      (let G := graphDifference (scheduledSurvivorGraph role pivot (n + 1))
        (transportGraph (selectedFinalRelativePerm role n m bulk hbulk e f)
          (scheduledSurvivorGraph role pivot (n + 1)))
       (∀ q ∈ Q (copyScheduleOrigin (n + 1) a.val),
         χ (copyScheduleOrigin (n + 1) a.val) q ^ G a b ≠ 1) ∧ G b a = 0) := by
  have hinv : e⁻¹ ≠ f⁻¹ := fun h => hef (inv_injective h)
  obtain ⟨h, j, sign, i, horig, hfwd, hrev⟩ :=
    selected_final_pair_interaction role pivot n m bulk hbulk anchor ha hp (e⁻¹) (f⁻¹) hinv
  let a := scheduledRetainedEmbedding role (n + 1)
    (.inr (scheduledPastAnchor role n (anchor j) j (ha j) sign))
  let b := scheduledRetainedEmbedding role (n + 1) (.inl h)
  have haorig : copyScheduleOrigin (n + 1) a.val = anchor j :=
    copyScheduleOrigin_anchor (n + 1) j sign (anchor j)
  have hborig : copyScheduleOrigin (n + 1) b.val = bulk i := horig
  refine ⟨a, b, (scheduledRetainedEmbedding role (n + 1)).injective.ne (by simp), ?_, ?_, ?_, ?_⟩
  · rw [haorig]
    exact hanchor j
  · rw [hborig]
    exact hword i
  · intro q hq
    rw [selectedFinalRelativePerm_matching, scheduledHMatching_graph]
    apply signed_square_nonprincipal _ _ _ hfwd
    rw [haorig] at hq ⊢
    exact hsquare j q hq
  · rw [selectedFinalRelativePerm_matching, scheduledHMatching_graph]
    exact hrev

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SignedBulkGain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def signedBulkGainTarget (n : ℕ) (C D : ℝ) : ℝ :=
  Real.exp (-(C + D + (2 ^ n : ℕ) * Real.log 4))

theorem signedBulkGainTarget_pos (n : ℕ) (C D : ℝ) : 0 < signedBulkGainTarget n C D :=
  Real.exp_pos _

theorem signedBulkGainTarget_absorbs (n m : ℕ) (C D : ℝ) :
    Real.exp (C * m) * 4 ^ (2 ^ n * m) * (signedBulkGainTarget n C D) ^ m =
      Real.exp (-D * m) := by
  have hfour : (4 : ℝ) ^ (2 ^ n * m) = Real.exp ((2 ^ n * m : ℕ) * Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  rw [hfour, signedBulkGainTarget, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring


theorem signedBulkGainTarget_bound (n m : ℕ) (C D W A δ : ℝ)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hamp : A ≤ Real.exp (C * m)) (hgain : δ ≤ signedBulkGainTarget n C D) :
    (W * A) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) * δ ^ m ≤
      W * Real.exp (-D * m) := by
  rw [Fintype.card_prod, card_treeLeafIndex, Fintype.card_fin]
  calc
    _ ≤ (W * A) * 4 ^ (2 ^ n * m) * (signedBulkGainTarget n C D) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hgain m)
        (mul_nonneg (mul_nonneg hW hA) (by positivity))
    _ ≤ (W * Real.exp (C * m)) * 4 ^ (2 ^ n * m) * (signedBulkGainTarget n C D) ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hamp hW) (by positivity))
        (pow_nonneg (signedBulkGainTarget_pos n C D).le m)
    _ = _ := by rw [mul_assoc W, mul_assoc W, signedBulkGainTarget_absorbs]


theorem exists_signedBulkGain_parameters (n : ℕ) (C D : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ p : ℕ, N ≤ p →
        3 / Real.sqrt (p : ℝ) ≤ ε ∧
        quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) ≤
          (signedBulkGainTarget (n + 2) C D) ^ 2 := by
  obtain ⟨ε, hε, hε1, N, hN, hnum⟩ := exists_quartet_small_parameters
    (quartetTreeConstant n) (signedBulkGainTarget (n + 2) C D)
    (quartetTreeConstant_pos n) (signedBulkGainTarget_pos _ _ _)
  refine ⟨ε, hε, hε1, max N ⌈(3 / ε) ^ 2⌉₊, hN.trans (le_max_left _ _), ?_⟩
  intro p hp
  have hpN : N ≤ p := (le_max_left _ _).trans hp
  refine ⟨?_, hnum p hpN⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < N) hpN)
  have hbound : (3 / ε) ^ 2 ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hp))
  have hsqrt : 3 / ε ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hbound
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hp0)).mpr
  have h := (div_le_iff₀ hε).mp hsqrt
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalSeparatedBulkBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators


theorem original_separated_bulk_bound {I J C : Type*}
    [Fintype I] [Fintype J] [Fintype C]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (primes : Finset ℕ) (u v : J → C → ℝ) (hu : ∀ j c, 0 < u j c)
    (c₀ : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ)
    (hP : ∀ j, primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ), c ≠ d →
      ¬Nat.ModEq (∏ i, bulkResidueModuli r p i) c.2.val.val d.2.val.val ∨
        v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (D : J → Finset ℕ)
    (hD : ∀ j, (∑ q ∈ primeCellSupport (∏ i, bulkResidueModuli r p i)
      (fun c : C × (ZMod (∏ i, bulkResidueModuli r p i))ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ D j, (q : ℝ)⁻¹) ≠ 0)
    (K : BulkIntegrand J) (F : (J → (ZMod r)ˣ) → ℂ)
    (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (W A δ : ℝ) (hW : 0 ≤ W) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hK : ∀ y, ‖K y‖ ≤ W) (hF : ∀ a, ‖F a‖ ≤ A)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ)
    (input : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero input Q) =
      pageAtModulus r (selectedPageZero input Q))
    (err : (J → C) → (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) → ℝ)
    (herror : ∀ c z,
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure (∏ i, bulkResidueModuli r p i)
        (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure input Q (∏ i, bulkResidueModuli r p i)
          (z j).val.val (u j (c j)) (v j (c j)))‖ ≤ err c z)
    (H T B : ℝ) (hB : 0 ≤ B) :
    let M := ∏ i, bulkResidueModuli r p i
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ D j, (q : ℝ)⁻¹)⁻¹
    let label := fun (x : J → primes) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    let a := fun z => F (bulkResidueEquiv r p hc z).1 * ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ D j → Real.exp T ≤ (q : ℝ)) →
    (∀ x : J → primes, ‖a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ))‖ ≤ B) →
    ‖∑ x : J → primes,
      ((∏ j, primeSubsetPrior primes (S j \ D j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0)‖ ≤
      (W * A) * 4 ^ Fintype.card J * δ ^ Fintype.card I +
        (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * err c z +
        B * (Fintype.card J : ℝ) ^ 2 * Real.exp (H - T) +
        B * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ D j, (q : ℝ)⁻¹)) - 1) := by
  dsimp only
  intro hmass hZ hlow hnorm
  have hb := bulk_separated_prime_bound r p hc primes u v hu c₀ hP hsep D hD K F G
    W A δ hW hA hδ hK hF hlocal input Q hpage err herror
  dsimp only at hb
  exact original_bulk_collision_restoration_bound primes _ D hP hD H T hZ hlow
    _ B hB hnorm _ (hb hmass)


theorem original_bulk_main_gain {n m : ℕ} (C D W A δ E : ℝ)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hAexp : A ≤ Real.exp (C * m)) (hδgain : δ ≤ signedBulkGainTarget n C D)
    (z : ℂ)
    (hz : ‖z‖ ≤ (W * A) * 4 ^ Fintype.card (TreeLeafIndex n × Fin m) *
      δ ^ Fintype.card (Fin m) + E) :
    ‖z‖ ≤ W * Real.exp (-D * m) + E := by
  apply hz.trans
  apply add_le_add _ le_rfl
  simpa only [Fintype.card_fin] using signedBulkGainTarget_bound n m C D W A δ hW hA hδ hAexp hδgain

end Ostmann

end OAI

end
