import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentUniqueRootEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedFinalPairReindex
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialSampledProductWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Mathlib.Data.List.GetD
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedNonanchorProductDecay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialMovingSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularTemplate
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveCharacterLifts
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAmplifiedMoment
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedPairIntegral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SummandSizeFiniteInequality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterResidueComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternNormKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeRestorationDifference
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCorrectionCutoffGeometry
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MixedExternalSupportedEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRegularOffDiagonal
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.InitialWordPriorIntervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalSeparatedBulkBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentSelectedFinalSymmetrization.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem constituent_selected_final_unique_comparison {I D R : Type*}
    [Fintype I] [Fintype D] [Fintype R]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (pivot : ℕ → (Σ i, Fin (size i))) (n m : ℕ)
    (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, role (bulk i).1 = .word)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : (Σ i, Fin (size i)) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (leaf : ScheduleAtomState role → ℤ → ℂ)
    (hist : D → FrequencyTree ℤ (n + 1)) (hhist : Function.Injective hist)
    (root : D → R)
    (hroot : ∀ d d', root d = root d' →
      frequencyRoot (n + 1) (hist d) = frequencyRoot (n + 1) (hist d'))
    (center : ∀ p : ℕ, ZMod p) (E : ℝ) (hE : 0 ≤ E)
    (hpair : ∀ e f : FinalParityReassignments n m, e ≠ f → ∀ d d', root d = root d' →
      ‖∑ q : SurvivingConstituent role size (n + 1) → P,
        ((∏ i, primeSubsetPrior P (Q (copyScheduleOrigin (n + 1) i.val)) (q i) : ℝ) : ℂ) *
        (constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound ranges
          leaf center (hist d) q *
        conj (constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound ranges
          leaf center (hist d') (fun i => q (selectedFinalRelativePerm
            (fun i : Σ a, Fin (size a) => role i.1) n m bulk hbulk e f i))))‖ ≤ E) :
    ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P hP Q
      childBound pivotBound ranges leaf hist center‖ ^ 2 ≤
      (Fintype.card R : ℝ) *
        ((∑ d, ∑ q : SurvivingConstituent role size (n + 1) → P,
          (∏ i, primeSubsetPrior P (Q (copyScheduleOrigin (n + 1) i.val)) (q i)) *
          ‖fullAtomTransferWeight role childBound pivotBound ranges leaf (n + 1)
            (fun v => ((scheduleConstituentWord role size (n + 1) v).map
              (fun i => (q i : ℕ))).prod) (hist d)‖ ^ 2) /
            (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + (Fintype.card D : ℝ) ^ 2 * E) := by
  let ρ := fun i : Σ a, Fin (size a) => role i.1
  let μ := fun i : Σ a, Fin (size a) => primeSubsetPrior P (Q i)
  let F := constituentPrimeRootCoefficient role size χ κ pivot (n + 1) P hP childBound
    pivotBound ranges leaf center hist root
  have hm (i) : ∑ p : P, μ i p = 1 := primeSubsetPrior_mass P (Q i) (hQP i) (hQ i)
  have hp (e f : FinalParityReassignments n m) (hef : e ≠ f) (d d')
      (hr : root d = root d') :
      ‖∑ q, (scheduledPrimePrior ρ (n + 1) μ q : ℂ) *
        (constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound ranges
          leaf center (hist d) (selectedFullSamplePerm ρ n m bulk hbulk e q) *
        conj (constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound ranges
          leaf center (hist d') (selectedFullSamplePerm ρ n m bulk hbulk f q)))‖ ≤ E := by
    rw [selected_final_pair_reindex]
    exact hpair e f hef d d' hr
  have hc := selected_root_final_comparison ρ n m bulk hbulk μ
    (fun i p => primeSubsetPrior_nonneg P (Q i) p) hm F _
    ((Fintype.card D : ℝ) ^ 2 * E) (mul_nonneg (sq_nonneg _) hE)
    (constituentPrimeRootCoefficient_mean_energy_unique role size χ κ pivot (n + 1) P hP
      childBound pivotBound ranges leaf center Q hκ hist hhist root hroot)
    (fun e f hef => ?_)
  · have he := constituentPrimeRootCoefficient_mean role size χ κ pivot (n + 1) P hP
      childBound pivotBound ranges leaf center Q hist root
    change ‖∑ s, ∑ q, (scheduledPrimePrior ρ (n + 1) μ q : ℂ) * F s q‖ ^ 2 ≤ _ at hc
    change (∑ s, ∑ q, (scheduledPrimePrior ρ (n + 1) μ q : ℂ) * F s q) = _ at he
    rw [he] at hc
    exact hc
  · have hh := rootFibreSum_pair_bound root root (scheduledPrimePrior ρ (n + 1) μ)
      (fun d q => constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound
        ranges leaf center (hist d) (selectedFullSamplePerm ρ n m bulk hbulk e q))
      (fun d q => constituentPrimeTerm role size χ κ pivot (n + 1) P hP childBound pivotBound
        ranges leaf center (hist d) (selectedFullSamplePerm ρ n m bulk hbulk f q))
      E hE (hp e f hef)
    simpa only [F, constituentPrimeRootCoefficient, Complex.star_def, pow_two, mul_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFinalNaturalEnergy.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform

theorem eventual_selected_final_natural_energy_comparison (n : ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (C₀ K d ε : ℝ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K) :
    ∀ᶠ M : ℝ in atTop,
    let V := naturalTransferCutoff (d * M) M
    ∀ {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (size : I → ℕ)
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (pivot : ℕ → (Σ i, Fin (size i)))
      (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (i : Σ a, Fin (size a)) (_hi : role i.1 = .word)
      (_hu : ∀ j < n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)
      (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, role (bulk i).1 = .word)
      (X lo upper : ℝ)
      (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ V (n + 1) < p)
      (cells : (Σ a, Fin (size a)) → Finset ℕ)
      (_hX : 0 < X) (_hXlo : 1 < X * lo) (_hlo : Real.exp (d * M - C₀) ≤ lo)
      (_hsub : ∀ j, cells j ⊆ P) (_hmass : ∀ j, (∑ p ∈ cells j, (p : ℝ)⁻¹) ≠ 0)
      (h J : ℕ)
      (_hsmall : V (n + 1) ^ ((2 ^ (n + 2) - 1) * (n + 3)) ≤ 2 ^ h)
      (_hrange : ∀ p ∈ cells i, 2 ^ h ≤ p ∧ p < 2 ^ (h + J))
      (a C₁ L : ℝ) (_ha : 0 < a) (_hL : 1 ≤ L)
      (_hcell : a ≤ ∑ p ∈ cells i, (p : ℝ)⁻¹) (_hJ : (J : ℝ) ≤ Real.exp (C₁ * L))
      (center : ∀ p : ℕ, ZMod p) (E : ℝ) (_hE : 0 ≤ E)
      (_hpair : ∀ e f : FinalParityReassignments n m, e ≠ f →
        ∀ d d' : ScheduledFrequencyIndex V (n + 1), scheduledRootIndex V (n + 1) d = scheduledRootIndex V (n + 1) d' →
        ‖∑ q : SurvivingConstituent role size (n + 1) → P,
          ((∏ i, primeSubsetPrior P (cells (copyScheduleOrigin (n + 1) i.val)) (q i) : ℝ) : ℂ) *
          (constituentPrimeTerm role size χ κ pivot (n + 1) P (fun p hp => (hP p hp).1)
            childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo upper) center
            (scheduledFrequencyHistory V (n + 1) d) q *
          conj (constituentPrimeTerm role size χ κ pivot (n + 1) P (fun p hp => (hP p hp).1)
            childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo upper) center
            (scheduledFrequencyHistory V (n + 1) d')
            (fun i => q (selectedFinalRelativePerm (fun i : Σ a, Fin (size a) => role i.1) n m bulk hbulk e f i))))‖ ≤ E),
      ‖constituentPrimeGuardedAmplitude role size χ κ pivot (n + 1) P
        (fun p hp => (hP p hp).1) cells childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo upper) (scheduledFrequencyHistory V (n + 1)) center‖ ^ 2 ≤
      ((transferFrequencyRange (V (n + 1))).card : ℝ) *
        (Real.exp ((C₁ + max (Real.log (3 / a)) 0) * (2 ^ (n + 1) : ℕ) * L + ε * M) /
          (Fintype.card (FinalParityReassignments n m) : ℝ) +
        (Fintype.card (ScheduledFrequencyIndex V (n + 1)) : ℝ) ^ 2 * E) := by
  filter_upwards [uniform_constituent_natural_square_rate (n + 1) ψ C₀ K d ε hd hε hψ]
    with M hM
  intro V I instI role size χ κ hκ pivot childBound pivotBound ranges i hi hu m bulk hbulk
    X lo upper P hP cells hX hXlo hlo hsub hmass h J hsmall hrange
    a C₁ L ha hL hcell hJ center E hE hpair
  have henergy := hM role size childBound pivotBound ranges i hi hu X lo upper P cells
    hP hX hXlo hlo hsub hmass h J hsmall hrange a C₁ L ha hL hcell hJ
  have hcomp := constituent_selected_final_unique_comparison role size χ κ hκ pivot n m bulk hbulk P
    (fun p hp => (hP p hp).1) cells hsub hmass childBound pivotBound ranges
    (scheduleFourierLeaf role ψ X lo upper) (scheduledFrequencyHistory V (n + 1))
    (scheduledFrequencyHistory_injective V (n + 1)) (scheduledRootIndex V (n + 1))
    (fun d d' hd => (scheduledRootIndex_eq_iff V (n + 1) d d').mp hd) center E hE hpair
  have hcard : (Fintype.card (FinalParityReassignments n m) : ℝ) =
      (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) := by
    rw [card_finalParityReassignments]
  rw [← hcard] at hcomp
  simp only [Fintype.card_coe] at hcomp
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (div_le_div_of_nonneg_right henergy (Nat.cast_nonneg _)) le_rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialMovingData.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

noncomputable def initialRegularFromList {P : Type*} (b r : ℕ) (fallback : P)
    (L : List P) : MovingRegularSlot 0 (r + r) (b + b) → P :=
  fun i => L.getD ((movingTemplateListEquiv 0 (r + r) (b + b)).symm i).val fallback

theorem initialRegularFromList_mapped {P : Type*} (b r : ℕ) (fallback : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) :
    initialRegularFromList b r fallback ((movingTemplateSlotList 0 (r + r) (b + b)).map y) = y := by
  funext i
  unfold initialRegularFromList
  rw [List.getD_eq_getElem _ _ (by
    simpa only [List.length_map] using ((movingTemplateListEquiv 0 (r + r) (b + b)).symm i).isLt)]
  rw [List.getElem_map]
  change y ((movingTemplateSlotList 0 (r + r) (b + b)).get
    ((movingTemplateListEquiv 0 (r + r) (b + b)).symm i)) = y i
  rw [← movingTemplateListEquiv_apply, Equiv.apply_symm_apply]


noncomputable def initialMovingDataCutoff {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P) :
    {n : ℕ} → MovingSlotData P n → ℤ → ℂ :=
  fun {_n} T s => if s = 0 then 0 else
    initialMovingCutoffWeight value b d r cb cd sl sr
      (initialRegularFromList b r fallback T.regularSlots)

theorem initialMovingDataCutoff_zero {P : Type*} (value : P → ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl sr : Fin d → P) (fallback : P) {n : ℕ} (T : MovingSlotData P n) :
    initialMovingDataCutoff value b d r cb cd sl sr fallback T 0 = 0 := by
  simp only [initialMovingDataCutoff, ↓reduceIte]

theorem initialMovingDataCutoff_leaf (P : Finset ℕ) (b d r : ℕ)
    (cb cd : ℝ) (sl sr : Fin d → P) (fallback XL XR : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) (s v : ℤ) :
    initialMovingDataCutoff (fun p : P => (p : ℕ)) b d r cb cd sl sr fallback
      (initialMovingState P b r XL XR y s).data v =
      if v = 0 then 0 else initialMovingCutoffWeight (fun p : P => (p : ℕ))
        b d r cb cd sl sr y := by
  simp only [initialMovingDataCutoff, initialMovingState, MovingSlotData.regularSlots,
    initialRegularFromList_mapped]

theorem initialMovingState_modulus (P : Finset ℕ) (b r : ℕ)
    (XL XR : P) (y : MovingRegularSlot 0 (r + r) (b + b) → P) (s : ℤ) :
    movingSlotModulus (fun p : P => (p : ℕ)) (initialMovingState P b r XL XR y s) =
      (XL : ℕ) * (XR : ℕ) * ∏ i, (y i : ℕ) := by
  have ht := movingTemplate_product (fun p : P => (p : ℕ)) 0 (r + r) (b + b) y
  have h : MovingSlotReversal.naturalProduct (fun p : P => (p : ℕ))
      ((movingTemplateSlotList 0 (r + r) (b + b)).map y) = ∏ i, (y i : ℕ) := by
    simpa only [MovingSlotReversal.naturalProduct, movingTemplateSlotList, List.map_append,
      List.map_map, Function.comp_def] using ht
  change (XL : ℕ) * (XR : ℕ) * _ = _
  rw [h]

theorem initialMovingLeaf_value {I : Type*} [Fintype I]
    (P : Finset ℕ) (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → P) (fallback XL XR : P)
    (y : MovingRegularSlot 0 (r + r) (b + b) → P) (s : ℤ) (hs : s ≠ 0)
    (q : I → ℕ) [∀ i, Fact (q i).Prime] (g : ∀ i, ZMod (q i) → ℂ)
    (Dq : ∀ i, (ZMod (q i))ˣ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hw : initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y ≠ 0 →
      (((XL : ℕ) * (XR : ℕ) * ∏ i, (y i : ℕ) : ℕ) : ℝ) / X ∈ Set.Icc lo hi) :
    movingOriginalLeaf (fun p : P => (p : ℕ)) q
      (initialMovingDataCutoff (fun p : P => (p : ℕ)) b d r cb cd sl sr fallback)
      g Dq Finset.univ (𝓕 ψ) X lo hi (initialMovingState P b r XL XR y s) s =
    initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y *
      normalizedFourierProfile (fun t => 𝓕 ψ t) s
        ((((XL : ℕ) * (XR : ℕ) * ∏ i, (y i : ℕ) : ℕ) : ℝ) / X) *
      ∏ i, spectatorHistoryLeaf (fun _ : Unit => (XL : ℕ) * (XR : ℕ) * ∏ j, (y j : ℕ))
        (g i) (Dq i) () s := by
  unfold movingOriginalLeaf movingWindowLeaf movingDataLeaf
  dsimp only
  rw [initialMovingDataCutoff_leaf]
  simp only [hs, ite_false]
  unfold movingFourierLeaf
  simp only [initialMovingState_modulus]
  by_cases hz : initialMovingCutoffWeight (fun p : P => (p : ℕ)) b d r cb cd sl sr y = 0
  · simp only [hz, ite_self, zero_mul]
  · rw [ite_eq_left (hw hz)]
    simp only [spectatorHistoryLeaf, initialMovingState_modulus]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialAlphabetCutoff.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem initialRegularFromList_map {A B : Type*} (e : B → A) (b r : ℕ)
    (fallback : B) (L : List B) :
    initialRegularFromList b r (e fallback) (L.map e) =
      e ∘ initialRegularFromList b r fallback L := by
  funext i
  simp only [initialRegularFromList, List.getD_map, Function.comp_apply]

theorem initialMovingCutoffWeight_map {A B : Type*} (e : B → A) (value : A → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → B)
    (y : MovingRegularSlot 0 (r + r) (b + b) → B) :
    initialMovingCutoffWeight value b d r cb cd (e ∘ sl) (e ∘ sr) (e ∘ y) =
      initialMovingCutoffWeight (value ∘ e) b d r cb cd sl sr y := rfl

theorem initialMovingDataCutoff_map {A B : Type*} (e : B → A) (value : A → ℕ)
    (b d r : ℕ) (cb cd : ℝ) (sl sr : Fin d → B) (fallback : B)
    {n : ℕ} (T : MovingSlotData B n) (s : ℤ) :
    initialMovingDataCutoff value b d r cb cd (e ∘ sl) (e ∘ sr) (e fallback) (T.map e) s =
      initialMovingDataCutoff (value ∘ e) b d r cb cd sl sr fallback T s := by
  simp only [initialMovingDataCutoff, MovingSlotData.regularSlots_map,
    initialRegularFromList_map, initialMovingCutoffWeight_map]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalPositiveFirstMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate
open Filter

noncomputable def originalPrimeProductStatistic (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (D : ∀ p : ℕ, Finset (ZMod p)) (N : ℕ) (τ : ℕ → ℤ) (h₀ : ℕ → ℕ)
    (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) (M : ℕ) : ℝ :=
  ‖originalPositiveFourier Q hQ D M N (h₀ M) ((τ M : ℝ) / M) ((M : ℝ) / X) (𝓕 ψ)‖

theorem physical_positive_first_mean (Q P : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (X H : ℝ) (hX : 0 < X) (hH : 0 ≤ H)
    (ε : ℕ → ℝ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) (t : ℕ → ℤ)
    (k N : ℕ) (hk : 0 < k) (hkP : k ≤ P.card) (hK : 3000 ≤ (Q.card : ℝ))
    (τ : ℕ → ℤ) (h₀ : ℕ → ℕ)
    (hdata : ∀ e : Fin k ↪ P,
      Q.toList.prod.Coprime (primeTupleProduct P e) ∧
      H * ((primeTupleProduct P e : ℝ) / X) * Q.toList.prod ≤ N ∧
      0 ≤ τ (primeTupleProduct P e) ∧ τ (primeTupleProduct P e) < primeTupleProduct P e ∧
      (∀ i, (τ (primeTupleProduct P e) : ZMod (e i).val) = (t (e i).val : ZMod (e i).val)) ∧
      (Q.toList.prod : ℤ) ∣ τ (primeTupleProduct P e) +
        (primeTupleProduct P e : ℤ) * h₀ (primeTupleProduct P e))
    (hsupp : ∀ x : ℝ, H < x → 𝓕 ψ x = 0)
    (hlower : Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) / 2 ≤
      ∑' n : ℤ, physicalWeight Q D ψ X n *
        ternaryDistinctMean (fun p : P => orientedQuadraticValue ε t n p) k) :
    Real.exp ((3 / 200 : ℝ) * Q.card) ≤
      (P.card.choose k : ℝ)⁻¹ * ∑ m ∈ primeSubsetProducts P k,
        originalPrimeProductStatistic Q hQ D N τ h₀ ψ X m := by
  have hb (e : Fin k ↪ P) :
      |∑' n : ℤ, physicalWeight Q D ψ X n * ∏ i, orientedQuadraticValue ε t n (e i).val| ≤
      2 * Real.sqrt X * originalPrimeProductStatistic Q hQ D N τ h₀ ψ X (primeTupleProduct P e) := by
    obtain ⟨hc, hcut, ht0, htlt, ht, hl⟩ := hdata e
    exact physical_tuple_positive_bound Q P hQ hP hodd D ψ hreal X H hX hH ε hε t hk e hc
      N (h₀ (primeTupleProduct P e)) hcut hsupp (τ (primeTupleProduct P e)) ht0 htlt ht hl
  have hm := amplified_distinct_first_mean (physicalWeight Q D ψ X)
    (fun n (p : P) => orientedQuadraticValue ε t n p)
    (physicalWeight_nonneg Q hQ D ψ hψ0 X)
    (fun n p => by
      rcases orientedQuadraticValue_ternary ε t n p (hε p p.property) with h | h | h <;>
        rw [h] <;> norm_num)
    (physicalWeight_summable Q hQ D ψ X hX) k
    (fun e : Fin k ↪ P => originalPrimeProductStatistic Q hQ D N τ h₀ ψ X (primeTupleProduct P e))
    X Q.card hX hK (fun _ => norm_nonneg _) (by simpa using hkP) hb hlower
  rwa [primeTuple_uniform_mean P hP k] at hm


theorem exists_positive_first_mean (Q P : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, Odd p)
    (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (X H : ℝ) (hX : 0 < X) (hH : 0 ≤ H)
    (ε : ℕ → ℝ) (hε : ∀ p ∈ P, ε p = 1 ∨ ε p = -1) (t : ℕ → ℤ)
    (k N : ℕ) (hk : 0 < k) (hkP : k ≤ P.card) (hK : 3000 ≤ (Q.card : ℝ))
    (hcop : ∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M)
    (hcut : ∀ M ∈ primeSubsetProducts P k, H * ((M : ℝ) / X) * Q.toList.prod ≤ N)
    (hsupp : ∀ x : ℝ, H < x → 𝓕 ψ x = 0)
    (hlower : Real.sqrt X * Real.exp ((2 / 125 : ℝ) * Q.card) / 2 ≤
      ∑' n : ℤ, physicalWeight Q D ψ X n *
        ternaryDistinctMean (fun p : P => orientedQuadraticValue ε t n p) k) :
    ∃ τ : ℕ → ℤ, ∃ h₀ : ℕ → ℕ,
      (∀ M ∈ primeSubsetProducts P k,
        0 ≤ τ M ∧ τ M < M ∧ h₀ M < Q.toList.prod ∧
        (Q.toList.prod : ℤ) ∣ τ M + (M : ℤ) * h₀ M ∧
        ∀ p ∈ M.primeFactors, (τ M : ZMod p) = (t p : ZMod p)) ∧
      Real.exp ((3 / 200 : ℝ) * Q.card) ≤
        (P.card.choose k : ℝ)⁻¹ * ∑ m ∈ primeSubsetProducts P k,
          originalPrimeProductStatistic Q hQ D N τ h₀ ψ X m := by
  let : NeZero Q.toList.prod := ⟨(prime_list_prod_pos _ (primeSet_list_prime Q hQ)).ne'⟩
  obtain ⟨τ, h₀, hτ⟩ := exists_primeProduct_translations P hP k Q.toList.prod t hcop
  refine ⟨fun M => (τ M : ℤ), h₀, ?_, ?_⟩
  · intro M hM
    obtain ⟨ha, hb, hd, hc⟩ := hτ M hM
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ha, hb, hd, by simpa using hc⟩
  · apply physical_positive_first_mean Q P hQ hP hodd D ψ hreal hψ0 X H hX hH ε hε t
      k N hk hkP hK (fun M => (τ M : ℤ)) h₀ _ hsupp hlower
    intro e
    have he := primeTupleProduct_mem P e
    obtain ⟨ha, hb, hd, hc⟩ := hτ (primeTupleProduct P e) he
    refine ⟨hcop _ he, hcut _ he, Int.natCast_nonneg _, Int.ofNat_lt.mpr ha, ?_, hd⟩
    intro i
    simpa only [Int.cast_natCast] using hc (e i).val (primeTuple_member_primeFactors P hP e i)


theorem eventual_original_positive_mean (cψ a c C : ℝ)
    (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c) (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
      (_hP : ∀ p ∈ P, p.Prime) (_hodd : ∀ p ∈ P, Odd p)
      (D : ∀ p : ℕ, Finset (ZMod p)) (ψ : 𝓢(ℝ, ℂ)) (X H : ℝ),
      0 < X → 0 ≤ H → (∀ x, conj (ψ x) = ψ x) → (∀ x, 0 ≤ (ψ x).re) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re) →
      H < X / Q.toList.prod → (∀ x : ℝ, H < |x| → 𝓕 ψ x = 0) →
      (𝓕 ψ 0).re ≤ C → ∀ (S : Finset ℤ),
      (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k N : ℕ, 0 < k → Even k → k ≤ P.card →
      (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ (Q.card : ℝ) → Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ M ∈ primeSubsetProducts P k, H * ((M : ℝ) / X) * Q.toList.prod ≤ N) →
      ∃ τ : ℕ → ℤ, ∃ h₀ : ℕ → ℕ,
        (∀ M ∈ primeSubsetProducts P k,
          0 ≤ τ M ∧ τ M < M ∧ h₀ M < Q.toList.prod ∧
          (Q.toList.prod : ℤ) ∣ τ M + (M : ℤ) * h₀ M ∧
          ∀ p ∈ M.primeFactors, (τ M : ZMod p) = (t p : ZMod p)) ∧
        Real.exp ((3 / 200 : ℝ) * Q.card) ≤
          (P.card.choose k : ℝ)⁻¹ * ∑ m ∈ primeSubsetProducts P k,
            originalPrimeProductStatistic Q hQ D N τ h₀ ψ X m := by
  filter_upwards [eventual_original_distinct_moment cψ a c C hcψ ha hc hC] with T hm
  intro Q P hQ hP hodd D ψ X H hX hH0 hreal hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
    ε t hε hbias k N hk heven hkP hkU hK hK3000 hpop hXk hcop hcut
  apply exists_positive_first_mean Q P hQ hP hodd D ψ hreal hψ0 X H hX hH0 ε hε t
    k N hk hkP hK3000 hcop hcut
  · intro x hx
    exact hsupp x (by rwa [abs_of_nonneg (hH0.trans hx.le)])
  · exact hm Q P hQ D ψ X H hX hψ0 hψ1 hH hsupp hCψ S hS hcard hD hSD
      ε t hε hbias k hk heven hkP hkU hK hpop hXk

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalLiftProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical


theorem eventual_original_lift_probability (hBonami : PublishedBonamiBound)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (X : ℝ),
      0 < X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 1 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → X ≤ Real.exp ((k : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      Real.exp (-(Q.card : ℝ) / 5) ≤ (Fintype.card (Fin k ↪ P) : ℝ)⁻¹ *
        (tupleLiftFamily P k ⌈Real.exp (13 * T / 100)⌉₊
          ⌈X * Real.exp (13 * T / 100)⌉₊ t).card := by
  have hsupport (x : ℝ) (hx : B ^ 2 < x) : 𝓕 ψ x = 0 := hsupp x (hx.trans_le (le_abs_self x))
  filter_upwards [eventual_original_positive_mean cψ a c C hcψ ha hc (by linarith),
    eventual_original_witness_probability hBonami C hC (B ^ 2) (𝓕 ψ) (sq_nonneg _) hsupport,
    eventual_original_tuple_witness_lift B (𝓕 ψ) hB hsupport,
    eventually_ge_atTop (1 : ℝ)] with T hfirst hprob hlift hT
  intro Q P hQ hP hodd D X hX hBX S hS hsize hD hSD ε t hε hbias k l N Z
    hk heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hXk hcop hPZ hmin
    hZ hZU hl hlL hlU hN1 hN hscale
  have hkP : k ≤ P.card := by nlinarith
  have hpopC : Real.exp T ≤ C * T * P.card := hpop.trans (by
    gcongr)
  obtain ⟨τ, h₀, hphase, hmean⟩ := hfirst Q P hQ hP hodd D ψ X (B ^ 2)
    hX (sq_nonneg _) hreal hψ0 hψ1 hBX hsupp hCψ S hS hsize hD hSD ε t hε hbias
    k N hk heven hkP hkU hK (by exact_mod_cast hK3) hpopC hXk hcop
    (fun m hm => (hscale m hm).1)
  have hphaseRange (m : ℕ) (hm : m ∈ primeSubsetProducts P k) :
      h₀ m < Q.toList.prod ∧ 0 ≤ (τ m : ℝ) / m ∧ (τ m : ℝ) / m ≤ 1 ∧
      1 ≤ (m : ℝ) / X ∧ (m : ℝ) / X ≤ Real.exp (14 * T) ∧
      (Q.toList.prod : ℝ) ^ 6 + Real.exp (-200 * T) ≤ (m : ℝ) / X := by
    obtain ⟨ht0, htM, hh, _, _⟩ := hphase m hm
    have hm0 : (0 : ℝ) < m := by
      have hm' : (0 : ℤ) < m := ht0.trans_lt htM
      exact_mod_cast hm'
    refine ⟨hh, div_nonneg (by exact_mod_cast ht0) hm0.le,
      (div_le_one hm0).mpr (by exact_mod_cast htM.le), ?_, (hscale m hm).2.2, ?_⟩
    · exact (Real.one_le_exp (by linarith : 0 ≤ 10 * T)).trans (hscale m hm).2.1
    · exact fourier_grid_margin_of_prime_scale T _ _ hT hL (hscale m hm).2.1
  have hp := hprob Q hQ D P N Z k l hK hK3 hKU hlarge
    (hL.trans (Real.exp_le_exp.mpr (by linarith))) hL2 hP hodd hPZ hmin hZ hpop hZU
    hk hksize hkL hkU hl hlL hlU hN1 hN h₀ (fun m => (τ m : ℝ) / m)
    (fun m => (m : ℝ) / X) hphaseRange (fun m hm => (hscale m hm).1) hmean
  apply hp.trans
  apply tupleLiftFamily_probability P hP k _ _ t
    (fun m => principalSmallWitness Q hQ D m N (h₀ m) ((τ m : ℝ) / m) ((m : ℝ) / X) (𝓕 ψ))
  apply hlift Q hQ D P hP k N t τ h₀ X hX hL hKU
  intro m hm
  refine ⟨(hscale m hm).2.1, (hscale m hm).2.2, ?_⟩
  intro p hp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub (t p) (τ m) p).mp ((hphase m hm).2.2.2.2 p hp).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailBudgetNegligible.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_affine_log_le_rpow (A B d κ : ℝ) (hA : 0 ≤ A) (hd : 0 < d) (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, A * Real.log T + B ≤ d * T ^ κ := by
  have hl := ((isLittleO_log_rpow_atTop hκ).const_mul_left A).bound (show 0 < d / 2 by positivity)
  have hp := (tendsto_rpow_atTop hκ).eventually_ge_atTop (2 * max B 0 / d)
  filter_upwards [hl, hp, eventually_ge_atTop (1 : ℝ)] with T hl hp hT
  have hlog : A * Real.log T ≤ d / 2 * T ^ κ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (Real.log_nonneg hT)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ T) κ)] using hl
  have hb : B ≤ d / 2 * T ^ κ := by
    have hh := (div_le_iff₀ hd).mp hp
    linarith [le_max_left B 0]
  linarith

theorem eventual_tailDefectBudget_negligible (a C δ d κ : ℝ)
    (hδ : 0 < δ) (hd : 0 < d) (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, 1 ≤ L → L ≤ 2 * T ^ 2 →
      64 * tailDefectBudget a C L / δ ^ 2 ≤ d * T ^ κ := by
  let B := 24 * Real.log 2 + 4 * C + 2 * Real.log 4 / a
  have hh := eventual_affine_log_le_rpow (2560 / δ ^ 2) (64 * B / δ ^ 2) d κ
    (by positivity) hd hκ
  filter_upwards [hh, eventually_ge_atTop (1 : ℝ)] with T hh hT L hL hLT
  have hLp : 0 < L := by linarith
  have hTp : 0 < T := by linarith
  have hlog : Real.log L ≤ Real.log 2 + 2 * Real.log T := by
    have h := Real.log_le_log hLp hLT
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hTp.ne'), Real.log_pow] at h
    exact h
  have hE : tailDefectBudget a C L ≤ 40 * Real.log T + B := by
    dsimp [tailDefectBudget, B]
    linarith
  calc
    64 * tailDefectBudget a C L / δ ^ 2 ≤ 64 * (40 * Real.log T + B) / δ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) (sq_nonneg _)
    _ = (2560 / δ ^ 2) * Real.log T + 64 * B / δ ^ 2 := by ring
    _ ≤ _ := hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TailPrimeRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem exp_prime_band_le_tail_cutoff (T L : ℝ) (hT : 4096 ≤ T)
    (hTL : T ^ (3 / 2 : ℝ) ≤ L) (hLU : L ≤ 2 * T ^ 2) :
    Real.exp (2 * T) ≤ Real.exp (L / 2) / L ^ 5 := by
  have hT1 : 1 ≤ T := by linarith
  have hTp : 0 < T := by linarith
  have hsqrt : (64 : ℝ) ≤ Real.sqrt T := by
    have hh := Real.sqrt_le_sqrt hT
    have he : Real.sqrt (4096 : ℝ) = 64 := by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [he] using hh
  have hpow : 64 * T ≤ T ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    nlinarith
  have hLp : 0 < L := by linarith
  have hlog : Real.log L ≤ 2 + 2 * T := by
    have hh := Real.log_le_log hLp hLU
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hTp.ne'), Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have htlog := Real.log_le_self hTp.le
    have h2log : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    linarith
  apply (Real.le_log_iff_exp_le (show 0 < Real.exp (L / 2) / L ^ 5 by positivity)).mp
  rw [Real.log_div (Real.exp_ne_zero _) (pow_ne_zero 5 hLp.ne'), Real.log_exp, Real.log_pow]
  linarith

theorem logPrimeBand_subset_tailCollisionCutoff (T L U : ℝ) (hT : 4096 ≤ T)
    (hTL : T ^ (3 / 2 : ℝ) ≤ L) (hLU : L ≤ 2 * T ^ 2) (hU : U ≤ T) :
    logPrimeBand U ⊆ Nat.primesLE (tailCollisionCutoff L) := by
  intro p hp
  have hpp := (logPrimeBand_mem hp).1
  apply Nat.mem_primesLE.mpr
  refine ⟨?_, hpp⟩
  have hpbound := Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  apply hpbound.trans
  apply Nat.floor_mono
  exact (Real.exp_le_exp.mpr (by linarith : 2 * U ≤ 2 * T)).trans
    (exp_prime_band_le_tail_cutoff T L hT hTL hLU)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BiasedPrimeBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem exists_eventual_biased_prime_block (hsize : PublishedSummandSizeBound)
    {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : EventuallyPrimeSumset A B)
    (N : ℕ) (hN : ∀ p, p.Prime → Disjoint (tailResidues A N p) (negTailResidues B N p))
    (C : ℝ) (hM : MertensEstimate C) (δ : ℝ) (hδ : 0 < δ) (hδU : δ ≤ 1) :
    ∃ a Cpop L₀ : ℝ, 0 < a ∧ 500 ≤ Cpop ∧
      ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, L₀ ≤ L → L ≤ 2 * T ^ 2 →
      T ^ (3 / 2 : ℝ) ≤ L → ∀ hi : ℕ, (hi : ℝ) = Real.exp L →
      ∀ t : ℕ → ℤ,
      δ * T ≤ (∑ p ∈ logPrimeBand T, (Real.log (p : ℝ) / p) *
        |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))|) →
      ∃ (Z : ℕ) (P : Finset ℕ) (ε : ℕ → ℝ),
        2 ≤ Z ∧ P.Nonempty ∧ P ⊆ logPrimeBand T ∧
        (∀ p ∈ P, Z ≤ p ∧ p < 2 * Z) ∧
        (Z : ℝ) ≤ Cpop * Real.log Z * P.card ∧
        a * Real.exp (L / 2) / L ^ 3 ≤ (positiveSummandTail A (summandTailCutoff L) hi).card ∧
        a * Real.exp (L / 2) / L ^ 3 ≤ (negativeSummandTail B (summandTailCutoff L) hi).card ∧
        (∀ p ∈ P, (ε p = 1 ∨ ε p = -1) ∧
          (p : ℝ) / 3 ≤ (tailSupport A N p).card ∧
          ((tailSupport A N p).card : ℝ) ≤ 2 * p / 3 ∧
          (positiveSummandTail A (summandTailCutoff L) hi).card * (δ / 16) ≤
            ∑ n ∈ positiveSummandTail A (summandTailCutoff L) hi, orientedQuadraticValue ε t n p ∧
          (negativeSummandTail B (summandTailCutoff L) hi).card * (δ / 16) ≤
            ∑ n ∈ negativeSummandTail B (summandTailCutoff L) hi, orientedQuadraticValue (fun p => -ε p) t n p) := by
  obtain ⟨a, ha, hstable⟩ := exists_eventual_stable_summand_tails_at hsize hA hB h N hN C hM.lower
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hstable
  let Cpop := max 500 ((4 + 4 / Real.log 2) / (δ / 4))
  let L₀ := max 1 L₁
  refine ⟨a, Cpop, L₀, ha, le_max_left _ _, ?_⟩
  filter_upwards [eventual_tailDefectBudget_negligible a C (δ / 4) (δ / 4) 1
      (by positivity) (by positivity) (by norm_num),
    eventually_ge_atTop (max 4096 (Real.log 2 + 2 * C))] with T hloss hT
  intro L hL hLU hTL hi hhi t hbias
  have hTbig : 4096 ≤ T := (le_max_left _ _).trans hT
  have hband := logPrimeBand_subset_tailCollisionCutoff T L T hTbig hTL hLU le_rfl
  have hT2 : 2 ≤ T := by linarith
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hdata := hL₁ L ((le_max_right _ _).trans hL) hi hhi
  obtain ⟨hsa, hsb, hselect⟩ := hdata
  let Q := biasedPrimeBand A N T (δ / 4) t
  have hQband : Q ⊆ logPrimeBand T := Finset.filter_subset _ _
  have hQcut : Q ⊆ Nat.primesLE (tailCollisionCutoff L) := hQband.trans hband
  have hodd : ∀ p ∈ Q, p ≠ 2 := by
    intro p hp he
    have hlog := (logPrimeBand_mem (hQband hp)).2.1
    rw [he] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    have hlog2 : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    linarith
  have hQbias : ∀ p ∈ Q, δ / 4 ≤ |residueTestMean (tailSupport A N p) (quadraticResidueTest p (t p))| :=
    fun p hp => (Finset.mem_filter.mp hp).2
  obtain ⟨ε, hweight, hpoint⟩ := hselect Q hQcut hodd (δ / 4) (by positivity) (by linarith) t hQbias
  let R := stableTailPrimes A B N (summandTailCutoff L) hi Q (δ / 4)
  have hRQ : R ⊆ Q := Finset.filter_subset _ _
  have hRband : R ⊆ logPrimeBand T := hRQ.trans hQband
  have hmassQ := biasedPrimeBand_weight A N T δ C t (by linarith)
    ((le_max_right _ _).trans hT) hM hδ.le hbias
  have hlossL := hloss L hL1 hLU
  rw [Real.rpow_one] at hlossL
  have hmassR : (δ / 4) * T ≤ ∑ p ∈ R, Real.log (p : ℝ) / p := by
    linarith only [hweight, hmassQ, hlossL]
  obtain ⟨Z, P, hZ, hP, hPne, hrange, hpop⟩ := exists_populated_prime_block R
    ⌊Real.exp (2 * T)⌋₊ T (δ / 4) (by linarith) (by positivity)
    (fun p hp => (logPrimeBand_mem (hRband hp)).1)
    (fun p hp => Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp (hRband hp)).1)
    (Nat.floor_le (Real.exp_nonneg _)) hmassR
  refine ⟨Z, P, ε, hZ, hPne, hP.trans hRband, hrange, ?_, hsa, hsb, ?_⟩
  · apply hpop.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z)))
  · intro p hp
    have hh := hpoint p (hP hp)
    simpa only [div_div, show (4 : ℝ) * 4 = 16 by norm_num] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalAbsoluteBulkBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators

theorem original_absolute_bulk_bound {J C : Type*} [Fintype J] [Fintype C]
    (primes : Finset ℕ) (M : ℕ) [NeZero M] (u v : J → C → ℝ)
    (hu : ∀ j c, 0 < u j c) (c₀ : C × (ZMod M)ˣ)
    (hP : ∀ j, primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) ⊆ primes)
    (hsep : ∀ j (c d : C × (ZMod M)ˣ), c ≠ d →
      ¬Nat.ModEq M c.2.val.val d.2.val.val ∨ v j c.1 ≤ u j d.1 ∨ v j d.1 ≤ u j c.1)
    (deleted : J → Finset ℕ)
    (hdeleted : ∀ j, (∑ q ∈ primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1) \ deleted j, (q : ℝ)⁻¹) ≠ 0)
    (K : BulkIntegrand J) (a : (J → (ZMod M)ˣ) → ℂ)
    (P : PublishedProgressionInput) (Q : ℕ) (W A : ℝ) (hW : 0 ≤ W) (hA0 : 0 ≤ A)
    (hK : ∀ y, ‖K y‖ ≤ W)
    (hA : ∀ y : J → ℝ, (∀ j, 0 ≤ y j) →
      (Fintype.card (J → (ZMod M)ˣ) : ℝ)⁻¹ *
        ∑ z, ‖a z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)‖ ≤ A)
    (err : (J → C) → (J → (ZMod M)ˣ) → ℝ)
    (herror : ∀ c z,
      ‖(∫ y, K y ∂Measure.pi (fun j => primeLogCellMeasure M (z j).val.val (u j (c j)) (v j (c j)))) -
        ∫ y, K y ∂Measure.pi (fun j => primeGiantMeasure P Q M
          (z j).val.val (u j (c j)) (v j (c j)))‖ ≤ err c z)
    (H T B : ℝ) (hB : 0 ≤ B) :
    let S := fun j => primeCellSupport M (fun c : C × (ZMod M)ˣ => c.2.val.val)
      (fun c => u j c.1) (fun c => v j c.1)
    let Z := fun j => (∑ q ∈ S j \ deleted j, (q : ℝ)⁻¹)⁻¹
    let label := fun (x : J → primes) j => primeCellLabel M
      (fun c : C × (ZMod M)ˣ => c.2.val.val) (fun c => u j c.1) (fun c => v j c.1) c₀ (x j)
    (∀ j, Z j * ∑ c, ∫ x in Set.Ioc (u j c) (v j c), (x : ℝ)⁻¹ ≤ 2) →
    (∀ j, Z j ≤ Real.exp H) →
    (∀ j q, q ∈ S j \ deleted j → Real.exp T ≤ (q : ℝ)) →
    (∀ x : J → primes, ‖a (fun j => (label x j).2) * K (fun j => Real.log (x j : ℕ))‖ ≤ B) →
    ‖∑ x : J → primes,
      ((∏ j, primeSubsetPrior primes (S j \ deleted j) (x j) : ℝ) : ℂ) *
        (if Function.Injective x then a (fun j => (label x j).2) *
          K (fun j => Real.log (x j : ℕ)) else 0)‖ ≤
      (W * A) * 2 ^ Fintype.card J +
        (∏ j, Z j) * ∑ c : J → C, ∑ z, ‖a z‖ * err c z +
        B * (Fintype.card J : ℝ) ^ 2 * Real.exp (H - T) +
        B * ((∏ j, (1 + Z j * ∑ q ∈ S j ∩ deleted j, (q : ℝ)⁻¹)) - 1) := by
  dsimp only
  intro hmass hZ hlow hnorm
  have hmain := restored_bulk_prime_bound primes M u v hu c₀ hP hsep deleted hdeleted
    K a P Q err herror ((W * A) * 2 ^ Fintype.card J)
    (bulk_absolute_mixture_bound P Q M u v hu _ (fun j => by positivity) hmass K a W A hW hA0 hK hA)
  exact original_bulk_collision_restoration_bound primes _ deleted hP hdeleted H T hZ hlow
    _ B hB hnorm _ hmain

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalCommonCenter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical


theorem eventual_original_commonCenter (Cpop : ℝ) (hCpop : 500 ≤ Cpop) :
    ∀ᶠ T : ℝ in atTop, ∀ (P : Finset ℕ) (t : ℕ → ℤ) (k : ℕ) (K X : ℝ),
      ∀ hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      Real.exp T ≤ Cpop * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      10 ≤ k + 1 → 2 * (k + 1) ^ 2 ≤ P.card →
      ((k + 1 : ℕ) : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ K → K ≤ T →
      1 ≤ X → X ≤ Real.exp (((k + 1 - 10 : ℕ) : ℝ) * T) →
      Real.exp (-K / 5) ≤ (Fintype.card (Fin (k + 1) ↪ P) : ℝ)⁻¹ *
        (tupleLiftFamily P (k + 1) ⌈Real.exp (13 * T / 100)⌉₊
          ⌈X * Real.exp (13 * T / 100)⌉₊ t).card →
      ∃ a ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊,
        ∃ n ∈ Finset.Ico (-(⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ))
          (⌈X * Real.exp (13 * T / 100)⌉₊ + 1), ∃ h : ℤ, ∃ m : ℕ,
          0 < m ∧ m ≤ ⌈Real.exp (13 * T / 100)⌉₊ ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
          Real.exp (3 * T / 5) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          (P.card : ℝ) * Real.exp (-T / k) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
            let _ : Fact p.Prime := ⟨hP p (Finset.mem_filter.mp hp).1⟩
            (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  filter_upwards [eventual_commonCenter_discard_budget Cpop hCpop, eventual_commonCenter_small_budget,
    eventual_two_pow_moment_budget, eventually_ge_atTop (30 : ℝ)] with T hd hs hp hT
  intro P t k K X hP hmin hpop hPU hk hsize hkU hK hKT hX hXU hprob
  let Amax := ⌈Real.exp (13 * T / 100)⌉₊
  let H := ⌈X * Real.exp (13 * T / 100)⌉₊
  let Z := ⌊Real.exp T⌋₊
  obtain ⟨hApos, hAU, hHU, hZpos, hZlo⟩ := commonCenter_original_cutoffs T X (k + 1)
    (by linarith) hX hXU
  have hpow : (2 : ℝ) ^ (k + 1) ≤ Real.exp (T / 10) :=
    (hp (k + 1) K (by omega) hkU hK).trans (Real.exp_le_exp.mpr (by linarith))
  have hdiscard := hd P.card (k + 1) H Z Amax K hk hKT hApos hpop hpow hZlo hHU hAU
  have hlog (p : ℕ) (hpp : p ∈ P) : T ≤ Real.log (p : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (hP p hpp).pos)).mpr (hmin p hpp)
  have hfloor (p : ℕ) (hpp : p ∈ P) : Z ≤ p := by
    have hh : (Z : ℝ) ≤ p := (Nat.floor_le (Real.exp_nonneg T)).trans (hmin p hpp)
    exact_mod_cast hh
  obtain ⟨a, ha, n, hn, h, m, hm, hma, hcop, hbound, hlarge, hmoment, hcenters⟩ :=
    exists_commonCenter_of_lift_probability P t k 10 (k + 1) H Z Amax hk
      (Real.exp (3 * T / 5)) T (Real.exp (-K / 5)) (Real.exp_pos _) (by linarith)
      (Real.exp_pos _) hZpos hApos hP
      (fun p hpp => commonCenter_denominator_lt_primes T Amax p (by linarith) hAU (hmin p hpp))
      hfloor hlog (commonCenter_log_budget T (k + 1) H (by linarith) hk hHU)
      (hs P.card (k + 1) hkU hPU) hsize hprob hdiscard
  have hJ : (0 : ℝ) < P.card := by
    have hh : 0 < P.card := by nlinarith
    exact_mod_cast hh
  refine ⟨a, ha, n, hn, h, m, hm, hma, hcop, hbound, hlarge, ?_, hcenters⟩
  exact commonCenter_relative_size T K P.card (matchingPrimes P a t n).card Amax k
    hT hKT hJ (Nat.cast_nonneg _) (by exact_mod_cast hApos) hAU (by omega) hmoment

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/OriginalTailCenter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators SchwartzMap FourierTransform ComplexConjugate Classical

theorem eventual_original_tail_commonCenter (hBonami : PublishedBonamiBound)
    (cψ a c C B : ℝ) (hcψ : 0 < cψ) (ha : 0 < a) (hc : 0 < c)
    (hC : 500 ≤ C) (hB : 3 ≤ B) (ψ : 𝓢(ℝ, ℂ))
    (hreal : ∀ x, conj (ψ x) = ψ x) (hψ0 : ∀ x, 0 ≤ (ψ x).re)
    (hψ1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, cψ ≤ (ψ x).re)
    (hsupp : ∀ x : ℝ, B ^ 2 < |x| → 𝓕 ψ x = 0) (hCψ : (𝓕 ψ 0).re ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ (Q P : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
      ∀ hP : ∀ p ∈ P, p.Prime, (∀ p ∈ P, Odd p) →
      ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (X : ℝ),
      1 ≤ X → B ^ 2 < X / Q.toList.prod →
      ∀ (S : Finset ℤ), (∀ n ∈ S, 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ X) →
      a * Real.sqrt X / T ^ 6 ≤ (S.card : ℝ) →
      (∀ p ∈ Q, (D p).card / (p : ℝ) ≤ 2 / 3) →
      (∀ n ∈ S, ∀ p ∈ Q, (n : ZMod p) ∈ D p) →
      ∀ (ε : ℕ → ℝ) (t : ℕ → ℤ), (∀ p ∈ P, ε p = 1 ∨ ε p = -1) →
      (∀ p ∈ P, (S.card : ℝ) * c ≤ ∑ n ∈ S, orientedQuadraticValue ε t n p) →
      ∀ k l N Z : ℕ, 10 ≤ k → Even k → 2 * k ^ 2 ≤ P.card →
      T ^ (3 / 5 : ℝ) / 2 ≤ k → (k : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ (Q.card : ℝ) →
      3000 ≤ Q.card → (Q.card : ℝ) ≤ T ^ (9999999 / 10000000 : ℝ) →
      (∀ p ∈ Q, 1000000 ≤ p) → (Q.toList.prod : ℝ) ≤ Real.exp (T / 50) →
      2 ≤ Q.toList.prod →
      Real.exp T ≤ C * T * P.card → (P.card : ℝ) ≤ Real.exp (T + 1) →
      X ≤ Real.exp (((k - 10 : ℕ) : ℝ) * T) →
      (∀ M ∈ primeSubsetProducts P k, Q.toList.prod.Coprime M) →
      (∀ p ∈ P, p ≤ Z) → (∀ p ∈ P, Real.exp T ≤ (p : ℝ)) →
      1 ≤ Z → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ l → T ^ (1 / 1000000 : ℝ) / 2 ≤ l → (l : ℝ) ≤ T ^ (1 / 1000000 : ℝ) →
      1 ≤ N → (N : ℝ) ≤ Real.exp (14 * T) →
      (∀ M ∈ primeSubsetProducts P k,
        B ^ 2 * ((M : ℝ) / X) * Q.toList.prod ≤ N ∧
        Real.exp (10 * T) ≤ (M : ℝ) / X ∧ (M : ℝ) / X ≤ Real.exp (14 * T)) →
      ∃ a ∈ Finset.Icc 1 ⌈Real.exp (13 * T / 100)⌉₊,
        ∃ n ∈ Finset.Ico (-(⌈X * Real.exp (13 * T / 100)⌉₊ : ℤ))
          (⌈X * Real.exp (13 * T / 100)⌉₊ + 1), ∃ h : ℤ, ∃ m : ℕ,
          0 < m ∧ m ≤ ⌈Real.exp (13 * T / 100)⌉₊ ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
          Real.exp (3 * T / 5) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          (P.card : ℝ) * Real.exp (-T / (k - 1 : ℕ)) ≤ ((matchingPrimes P a t n).card : ℝ) ∧
          ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
            let _ : Fact p.Prime := ⟨hP p (Finset.mem_filter.mp hp).1⟩
            (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  filter_upwards [eventual_original_lift_probability hBonami cψ a c C B hcψ ha hc hC hB ψ
    hreal hψ0 hψ1 hsupp hCψ, eventual_original_commonCenter C hC,
    eventually_ge_atTop (1 : ℝ)] with T hlift hcenter hT
  intro Q P hQ hP hodd D X hX hBX S hS hsize hD hSD ε t hε hbias k l N Z
    hk heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hPU hXU hcop hPZ hmin
    hZ hZU hll hlL hlU hN1 hN hscale
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hXk : X ≤ Real.exp (((j + 1 : ℕ) : ℝ) * T) := hXU.trans (Real.exp_le_exp.mpr (by
    have hh : ((j + 1 - 10 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (j + 1) 10
    exact mul_le_mul_of_nonneg_right hh (by linarith)))
  have hp := hlift Q P hQ hP hodd D X (by linarith) hBX S hS hsize hD hSD ε t hε hbias
    (j + 1) l N Z (by omega) heven hksize hkL hkU hK hK3 hKU hlarge hL hL2 hpop hXk hcop
    hPZ hmin hZ hZU hll hlL hlU hN1 hN hscale
  have hKT : (Q.card : ℝ) ≤ T := hKU.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
      (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num))
  have hc := hcenter P t j Q.card X hP hmin hpop hPU hk hksize hkU hK hKT hX hXU hp
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalContradiction.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open Filter

theorem eventual_scheduled_final_contradiction (n : ℕ) (B₁ D C δ z α c : ℝ)
    (hB₁ : 0 ≤ B₁) (hD : 0 ≤ D) (hδ : 0 < δ) (hz : 0 ≤ z)
    (hα : 0 < α) (hc : 0 < c)
    (hentropy : C + D + 2 * B₁ + δ ≤ (n : ℝ) * Real.log 2 - 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ) (V : ℕ → ℕ) (η : ℂ),
      Monotone V → (m : ℝ) ≤ z * L →
      ((transferFrequencyRange (V (n + 1))).card : ℝ) ≤
        Real.exp (D * (2 ^ (n + 1) : ℝ) * m) →
      Real.log 2 < δ * (2 ^ (n + 1) : ℝ) * m →
      Real.exp (-B₁ * (2 ^ (n + 1) : ℝ) * m) ≤ ‖η‖ →
      ‖η‖ ^ 2 ≤ ((transferFrequencyRange (V (n + 1))).card : ℝ) *
        (Real.exp (C * (2 ^ (n + 1) : ℝ) * m) /
          (Fintype.card (FinalParityReassignments n m) : ℝ) +
        (Fintype.card (ScheduledFrequencyIndex V (n + 1)) : ℝ) ^ 2 *
          Real.exp (-c * Real.exp (α * L))) → False := by
  have hroot : 0 ≤ D * (2 ^ (n + 1) : ℝ) := by positivity
  have herror : 0 ≤ D + 2 * B₁ + δ := by positivity
  filter_upwards [eventual_scheduled_history_error (n + 1)
    (D * (2 ^ (n + 1) : ℝ)) (D + 2 * B₁ + δ) z α c hroot herror hz hα hc]
    with L hL m V η hV hm hcard hmargin hlower hcompare
  have herr := hL (m : ℝ) V hV (Nat.cast_nonneg m) hm (by simpa only [mul_assoc] using hcard)
  exact final_exponential_contradiction n m B₁ D C δ
    ((transferFrequencyRange (V (n + 1))).card : ℝ)
    (Real.exp (C * (2 ^ (n + 1) : ℝ) * m))
    ((Fintype.card (ScheduledFrequencyIndex V (n + 1)) : ℝ) ^ 2 *
      Real.exp (-c * Real.exp (α * L))) η hcard (Real.exp_nonneg _)
    (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) le_rfl (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using herr) hentropy hmargin hlower hcompare

theorem selected_prime_energy_exponent_le (n m : ℕ) (L A ε : ℝ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hL : L ≤ (m : ℝ)) :
    A * (2 ^ (n + 1) : ℝ) * L + ε * m ≤
      (A + ε) * (2 ^ (n + 1) : ℝ) * m := by
  have hr : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hmain := mul_le_mul_of_nonneg_left hL (mul_nonneg hA (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)))
  have hsmall := mul_le_mul_of_nonneg_left hr (mul_nonneg hε (Nat.cast_nonneg m))
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedBulkSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem mixedBulkSymmetrize_ne_zero {B A : Type*} (n m : ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (F : ℤ → (B → A) → ℝ → ℝ → ℂ) (s : ℤ) (y : B → A) (x z : ℝ)
    (h : mixedBulkSymmetrize n m slot F s y x z ≠ 0) :
    ∃ e : Equiv.Perm (TreeLeafIndex n × Fin m), F s (selectedBulkSample slot e y) x z ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  simp only [mixedBulkSymmetrize, finiteFamilyAverage, hn, Finset.sum_const_zero, mul_zero]

theorem selectedBulkSample_injective_iff {B J A C : Type*} (slot : J ↪ B)
    (e : Equiv.Perm J) (value : A → C) (y : B → A) :
    Function.Injective (value ∘ selectedBulkSample slot e y) ↔ Function.Injective (value ∘ y) := by
  let E := selectedBulkPerm slot e
  constructor
  · intro h i j hij
    apply E.injective
    apply h
    simpa only [Function.comp_apply, selectedBulkSample, E, Equiv.symm_apply_apply] using hij
  · intro h i j hij
    exact E.symm.injective (h hij)

theorem selectedBulkSample_template_small {A : Type*} (n r m : ℕ)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (y : MovingRegularSlot n r m → A)
    (j : TreeLeafIndex n × Fin r) :
    selectedBulkSample (movingTemplateBulk n r m) e y (j.1, .inl j.2) = y (j.1, .inl j.2) := by
  apply selectedBulkSample_nonbulk
  rintro ⟨i, hi⟩
  have he := congrArg (fun a : MovingRegularSlot n r m => a.2) hi
  cases he

theorem movingRestoreSample_bulk_action {A : Type*} (n r m : ℕ)
    (e : Equiv.Perm (TreeLeafIndex n × Fin m))
    (u : TreeLeafIndex n × Fin 4 → A) (y : MovingRegularSlot n r m → A) :
    selectedBulkSample (movingTemplateBulk n (4 + r) m) e (movingRestoreSample n r m u y) =
      movingRestoreSample n r m u (selectedBulkSample (movingTemplateBulk n r m) e y) := by
  funext i
  obtain ⟨j, a⟩ := i
  cases a with
  | inl a =>
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · calc
        _ = movingRestoreSample n r m u y (j, .inl (a.castAdd r)) :=
          selectedBulkSample_template_small n (4 + r) m e _ (j, a.castAdd r)
        _ = u (j, a) := movingRestoreSample_compensation n r m u y (j, a)
        _ = _ := (movingRestoreSample_compensation n r m u
          (selectedBulkSample (movingTemplateBulk n r m) e y) (j, a)).symm
    · calc
        _ = movingRestoreSample n r m u y (j, .inl (a.natAdd 4)) :=
          selectedBulkSample_template_small n (4 + r) m e _ (j, a.natAdd 4)
        _ = y (j, .inl a) := movingRestoreSample_small n r m u y j a
        _ = selectedBulkSample (movingTemplateBulk n r m) e y (j, .inl a) :=
          (selectedBulkSample_template_small n r m e y (j, a)).symm
        _ = _ := (movingRestoreSample_small n r m u
          (selectedBulkSample (movingTemplateBulk n r m) e y) j a).symm
  | inr a =>
    change selectedBulkSample (movingTemplateBulk n (4 + r) m) e (movingRestoreSample n r m u y)
      (movingTemplateBulk n (4 + r) m (j, a)) =
      movingRestoreSample n r m u (selectedBulkSample (movingTemplateBulk n r m) e y)
        (movingTemplateBulk n (4 + r) m (j, a))
    rw [selectedBulkSample_bulk, movingRestoreSample_bulk, movingRestoreSample_bulk,
      selectedBulkSample_bulk]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedFinalPairDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
universe u
open Filter
open scoped BigOperators Classical ComplexConjugate SchwartzMap FourierTransform


theorem eventual_selected_final_pair_decay {I : Type u} [Fintype I]
    (role : I → CopyScheduleRole) (n Aw Kr : ℕ) (s C S H z α β γ c : ℝ)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hS : 1 ≤ S) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hα : 0 < α) (hαβ : α < β) (hγβ : γ < β) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (size : I → ℕ) (Smax : ℕ) (_hSmax : 1 ≤ Smax) (_hsize : ∀ i, size i ≤ Smax)
      (M : ℝ) (_hm : 0 ≤ M) (_hmL : M ≤ z * L) (_hSm : (Smax : ℝ) ≤ s * (1 + M))
      (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
      (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (_hκ : ∀ i p, ‖κ i p‖ ≤ 1)
      (pivot : ℕ → (Σ i, Fin (size i)))
      (childBound pivotBound : ℕ → ℕ)
      (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
      (_hrange : ∀ j ≤ n + 1, ∀ r ∈ ranges j, r.atoms.length ≤ Aw)
      (_hcount : ∀ j ≤ n + 1, (ranges j).length ≤ Kr)
      (ψ : 𝓢(ℝ, ℂ)) (_hreal : ∀ y, conj (ψ y) = ψ y)
      (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
      (_hX : 0 < X) (_hXlo : 1 < X * lo)
      (_hu : ∀ j < n + 1, ∀ a b, role a = .pivot j → role b = .pivot j → a = b),
    let ρ := fun i : Σ a, Fin (size a) => role i.1
    let FP := WordFourierParameters.uniform (n + 1) (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
    ∀ (m : ℕ) (bulk : Fin m ↪ (Σ a, Fin (size a))) (hbulk : ∀ i, ρ (bulk i) = .word)
      (anchor : Fin (n + 1) → (Σ a, Fin (size a)))
      (_ha : ∀ j, ρ (anchor j) = .anchor j) (_hp : ∀ j < n + 1, ρ (pivot j) = .pivot j)
      (P : Finset ℕ) (_hP : P.Nonempty) (hprime : ∀ p ∈ P, p.Prime)
      (Q : (Σ i, Fin (size i)) → Finset ℕ) (_hQP : ∀ i, Q i ⊆ P)
      (_hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
      (A E Bq : ℕ) (_hA : 0 < A) (lower V R : ℝ)
      (_hlower : 0 < lower) (_hV : 0 < V) (_hR : 3 ≤ R)
      (_hsquare : ∀ j q, q ∈ Q (anchor j) → χ (anchor j) q ^ 2 ≠ 1)
      (_hanchor : ∀ j q, q ∈ Q (anchor j) → lower ≤ (q : ℝ) ∧ q ≤ Bq)
      (_hword : ∀ i p, p ∈ Q (bulk i) → 2 * A ≤ p ∧ p ≤ E)
      (_hlowerP : ∀ p ∈ P, V ≤ Real.log (p : ℝ)) (_hupperP : ∀ p ∈ P, (p : ℝ) ≤ R)
      (cutoff : ℕ → ℕ) (_hcutoff : Monotone cutoff)
      (_hVfreq : (cutoff (n + 1) : ℝ) ≤ Real.exp (C * (1 + M)))
      (_hs₀ : SchwartzMap.seminorm ℝ 0 0 FP.profile ≤ S)
      (_hs₁ : SchwartzMap.seminorm ℝ 0 1 FP.profile ≤ S)
      (_hwidth : ∀ i, FP.upper i - FP.lower i ≤ Real.exp (C * (1 + M)))
      (_hE : ((Nat.log 2 E + 1 : ℕ) : ℝ) ≤ Real.exp (H * (1 + M)))
      (_hQinv : ∀ i, (∑ q ∈ Q i, (q : ℝ)⁻¹)⁻¹ ≤ Real.exp (H * (1 + M)))
      (_hshort : Real.exp (c * Real.exp (α * L)) ≤ lower)
      (_hlong : Real.exp (Real.exp (β * L)) ≤ (A : ℝ))
      (_hBqscale : (Bq : ℝ) ≤ Real.exp (Real.exp (γ * L)))
      (_hmin : ∀ p ∈ P, Real.exp (c * Real.exp (α * L)) ≤ (p : ℝ))
      (_hratio : Real.log R / V ≤ Real.exp (H * (1 + M)))
      (e f : FinalParityReassignments n m) (_hef : e ≠ f)
      (d d' : ScheduledFrequencyIndex cutoff (n + 1))
      (_hroot : scheduledRootIndex cutoff (n + 1) d = scheduledRootIndex cutoff (n + 1) d')
      (_hlarge : ∀ p ∈ P, cutoff (n + 1) < p)
      (center : ∀ p : ℕ, ZMod p),
    ‖∑ q : SurvivingConstituent role size (n + 1) → P,
      ((∏ i, primeSubsetPrior P (Q (copyScheduleOrigin (n + 1) i.val)) (q i) : ℝ) : ℂ) *
      (constituentPrimeTerm role size χ κ pivot (n + 1) P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center (scheduledFrequencyHistory cutoff (n + 1) d) q *
      conj (constituentPrimeTerm role size χ κ pivot (n + 1) P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center (scheduledFrequencyHistory cutoff (n + 1) d')
          (fun i => q (selectedFinalRelativePerm ρ n m bulk hbulk e f i))))‖ ≤
        Real.exp (-(c / 32) * Real.exp (α * L)) := by
  let a₀ := constituentFinalCountRate (Fintype.card I) (n + 1) s
  let b₀ := (((2 * 3 ^ (n + 1) * Fintype.card I + Aw : ℕ) : ℝ) * s + 4)
  let d₀ : ℝ := (Kr * (2 ^ (n + 1 + 1) - 1) + 1 : ℕ)
  have ha₀ : 0 ≤ a₀ := constituentFinalCountRate_nonneg _ _ _ hs
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hd₀ : 0 ≤ d₀ := by dsimp [d₀]; positivity
  filter_upwards [eventual_constituent_final_pair_decay (n + 1) a₀ b₀ d₀ C S H z α β γ c
      ha₀ hb₀ hd₀ hC hS hH hz hα hαβ hγβ hc,
    eventual_final_pair_period_scale (n + 1) b₀ C z β hb₀ hC hz (hα.trans hαβ)]
    with L hdec hperiod
  intro size Smax hSmax hsize M hm hmL hSm χ κ hκ pivot childBound pivotBound ranges hrange
    hcount ψ hreal X lo hi hlo hhi hX hXlo hu ρ FP m bulk hbulk anchor ha hp P hP hprime Q hQP hQmass
    A E Bq hA lower V R hlower hV hR hsquare hanchor hword hlowerP hupperP cutoff hcutoff hVfreq
    hs₀ hs₁ hwidth hE hQinv hshort hlong hBqscale hmin hratio e f hef d d' hroot hlarge center
  let Vfreq := cutoff (n + 1)
  let t := scheduledFrequencyHistory cutoff (n + 1) d
  let t' := scheduledFrequencyHistory cutoff (n + 1) d'
  have hfv := scheduledFrequencyHistory_all_bound cutoff hcutoff (n + 1) d
  have hfv' := scheduledFrequencyHistory_all_bound cutoff hcutoff (n + 1) d'
  have hroot' := (scheduledRootIndex_eq_iff cutoff (n + 1) d d').mp hroot
  by_cases htzero : ∀ q : SurvivingConstituent role size (n + 1) → P,
      constituentPrimeTerm role size χ κ pivot (n + 1) P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t q = 0
  · dsimp only [t] at htzero
    simp only [htzero, zero_mul, mul_zero, Finset.sum_const_zero, norm_zero]
    exact Real.exp_nonneg _
  by_cases htzero' : ∀ q : SurvivingConstituent role size (n + 1) → P,
      constituentPrimeTerm role size χ κ pivot (n + 1) P hprime childBound pivotBound ranges
        (scheduleFourierLeaf role ψ X lo hi) center t' q = 0
  · dsimp only [t'] at htzero'
    simp only [htzero', map_zero, mul_zero, Finset.sum_const_zero, norm_zero]
    exact Real.exp_nonneg _
  push Not at htzero htzero'
  obtain ⟨q, hq⟩ := htzero
  obtain ⟨q', hq'⟩ := htzero'
  obtain ⟨ht, hn⟩ := constituentPrimeTerm_nonzero_frequencies role size χ κ pivot (n + 1)
    P hprime childBound pivotBound ranges ψ X lo hi hX hXlo center t q hq
  obtain ⟨ht', hn'⟩ := constituentPrimeTerm_nonzero_frequencies role size χ κ pivot (n + 1)
    P hprime childBound pivotBound ranges ψ X lo hi hX hXlo center t' q' hq'
  obtain ⟨hsmall, hfreq⟩ := finite_frequency_range_data P hP R Vfreq hlarge hupperP
    (n + 1) t hn hfv
  obtain ⟨hsmall', hfreq'⟩ := finite_frequency_range_data P hP R Vfreq hlarge hupperP
    (n + 1) t' hn' hfv'
  let perm := selectedFinalRelativePerm ρ n m bulk hbulk e f
  let W := primeWordEmbedding (scheduleConstituentWord role size (n + 1))
  let W' := primeWordEmbedding (fun v => List.map perm (scheduleConstituentWord role size (n + 1) v))
  let B := 2 * 3 ^ (n + 1) * Fintype.card I * Smax + Aw * Smax + 4
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBlinear : (B : ℝ) ≤ b₀ * (1 + M) :=
    constituent_word_budget_linear (n + 1) Aw Smax s M hSm hm
  obtain ⟨hw, hw', hD, hD', hU, hU'⟩ :=
    constituent_final_word_bounds role size (n + 1) perm childBound pivotBound ranges
      Smax Aw hSmax hsize hrange
  have hcounts := constituent_final_linear_counts role size (n + 1) perm Smax s M
    hSmax hsize hs hm hSm
  have hranges := expandedRootRanges_pair_linear_count role (n + 1) Kr W W' ranges hcount
    (originalProductRange ([] : List (Option (SurvivingConstituent role size (n + 1)))) (n + 1) 1 0) M hm
  obtain ⟨a, b, hab, haQ, hbQ, hnonprincipal, hreverse⟩ :=
    selected_final_relative_prime_ranges ρ pivot n m bulk hbulk anchor ha hp Q χ lower Bq A E
      hsquare hanchor hword e f hef
  have hχ : ∀ i, χ (copyScheduleOrigin (n + 1) (perm i).val) =
      χ (copyScheduleOrigin (n + 1) i.val) := by
    intro i
    rw [selectedFinalRelativePerm_origin]
  have hMA := hperiod M B Vfreq A t t' hm hmL hBlinear hVfreq hfv hfv' hlong
  exact hdec I role size χ κ pivot hκ perm hχ childBound pivotBound ranges ψ hreal X lo hi
    hlo hhi hu a b hab t t' ht ht' hroot' B hB hw hw' hD hD' hU hU' hreverse
    P hP hprime (fun i => Q (copyScheduleOrigin (n + 1) i.val))
    (fun i => hQP _) (fun i => hQmass _) hnonprincipal A E hA hMA hsmall hsmall'
    (fun p hp => (hbQ p hp).1) (fun p hp => (hbQ p hp).2) lower hlower
    (fun q hq => (haQ q hq).1) Bq (fun q => (haQ q.val q.property).2)
    V R hV hR hlowerP hupperP hfreq hfreq' M hm hmL Vfreq hBlinear
    hranges.1 hranges.2 hVfreq hfv hfv' hs₀ hs₁ hwidth hE (fun i => hQinv _)
    hshort hlong hBqscale hmin hratio hcounts.1 hcounts.2 center

end Ostmann

end OAI

end
