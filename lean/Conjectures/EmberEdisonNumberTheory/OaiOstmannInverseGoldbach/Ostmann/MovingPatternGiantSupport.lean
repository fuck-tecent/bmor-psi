import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentInvariantCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkFrequencyRepresentative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem movingFrequencyCore_bulk_residues {σ J : Type*}
    (value : σ → ℕ) (e : J ↪ σ) (r : ℕ) [NeZero r]
    (a : J → (ZMod r)ˣ) (ha : ∀ j, (value (e j) : ZMod r) = (a j : ZMod r))
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (R : ℤ)
    (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hT : ∀ b j, (T b).CompensationAbsent (e j))
    (hR : ∀ b, (T b).frequencyProduct ∣ R) (hr : R ^ (n + 1) ∣ (r : ℤ))
    (XL XR : ℤ) :
    movingFrequencyCore value F E T R XL XR =
      movingFrequencyCore (Function.extend e (fun j => (a j).val.val) value) F E T R XL XR := by
  let w := Function.extend e (fun j => (a j).val.val) value
  have hcomp (b : Bool) : (T b).CompensationAgreement value w := by
    apply (T b).compensationAgreement_of_eq_off value w (Set.range e)
    · rintro i ⟨j, rfl⟩
      exact hT b j
    · intro i hi
      exact (Function.extend_apply' _ value i hi).symm
  have hv (i : σ) : (value i : ℤ) ≡ (w i : ℤ) [ZMOD R ^ (n + 1)] := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      have he : (value (e j) : ℤ) ≡ ((a j).val.val : ℤ) [ZMOD (r : ℤ)] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ r).mp
        simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using ha j
      simpa only [w, e.injective.extend_apply] using he.of_dvd hr
    · rw [show w i = value i from Function.extend_apply' _ value i hi]
  exact movingFrequencyCore_values_modEq value w F E T R hf hcomp hR hv
    XL XR XL XR (Int.ModEq.refl _) (Int.ModEq.refl _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingBulkPageBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem bulk_prime_density_norm {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (y : J → ℝ) (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (δ : ℝ)
    (hlocal : ∀ i, ‖(Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ z, G i z‖ ≤ δ) :
    ‖∑ z, (F (bulkResidueEquiv r p hc z).1 *
        ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)) *
      ∏ j, (selectedPrimeLogDensity P Q (∏ i, bulkResidueModuli r p i)
        (z j).val.val (y j) : ℂ)‖ ≤
      ‖bulkFrequencyPageMean P Q r y F‖ * δ ^ Fintype.card I * ∏ j, ‖(y j : ℂ)⁻¹‖ := by
  have he := bulk_prime_density_crt r p hc P Q hpage y F G
  refine (congrArg norm he).trans_le ?_
  rw [norm_mul, norm_mul]
  simp only [norm_prod]
  change (‖bulkFrequencyPageMean P Q r y F‖ * _) * _ ≤ _
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _i : I, δ := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hlocal i)
    _ = δ ^ Fintype.card I := by simp only [Finset.prod_const, Finset.card_univ]


theorem normalized_transfer_bulk_mean {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (n m : ℕ) (hm : 0 < m)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (hS : S.Nonempty) (hSp : S.card < p)
    (β ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprincipal : 3 / Real.sqrt (p : ℝ) ≤ ε) (hβ : 2 * β ≤ ε)
    (hbias : ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ a : ZMod p,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β)
    (d₁ d₂ : SpectatorDiagram p (n + 2))
    (hd : d₁.conjugations = transferConjugations (n + 2) false)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) ≤ δ ^ 2) :
    ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ) : ℂ)⁻¹ *
      ∑ z, d₁.bulkValue (normalizedResidueTransform S) z *
        conj (d₂.bulkValue (normalizedResidueTransform S) (z ∘ e.symm))‖ ≤ δ := by
  let c := treeLeafTupleEquiv Bool n (transferConjugations n false)
  have hconj (j : TreeLeafIndex n) :
      quartetBlockEquiv Bool n d₁.conjugations j =
        ((c j, !(c j)), ((!(c j)), !(!(c j)))) := by
    rw [hd]
    simpa only [Bool.not_not] using transferConjugations_quartet n false j
  exact normalized_bulk_spectator_mean_le hp n m hm e hgood S hlo hhi hS hSp
    β ε hε hε1 hprincipal hβ hbias d₁ d₂ c (fun j => !(c j)) hconj δ hδ hnum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSquareError.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingRepresentativeProduct_error {σ C : Type*} [Fintype C]
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hlevels : ∀ b, (T b).Levels tier)
    (rep : C → σ) (base : ∀ c, MovingPairRepresentativeOccurrences T (rep c))
    (hf : ∀ c b, (T b).Frequencies (fun s => (s : ZMod (value (rep c))) ≠ 0))
    (V : ℝ) (hsize : ∀ c, Real.exp V ≤ value (rep c)) :
    letI : ∀ c, Fact (value (rep c)).Prime := fun _ => ⟨hprime _⟩
    ‖(∏ c, movingInternalHaarAverage value T (value (rep c))) -
      ∏ c, (movingInternalLineProbability value T (value (rep c)) : ℂ)‖ ≤
        ((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) *
          ∏ c, (value (rep c) : ℝ)⁻¹ := by
  let _ : ∀ c, Fact (value (rep c)).Prime := fun _ => ⟨hprime _⟩
  have hprob (c) : 0 ≤ movingInternalLineProbability value T (value (rep c)) :=
    movingInternalLineProbability_nonneg value T _
  have hline (c) : movingInternalLineProbability value T (value (rep c)) ≤
      (value (rep c) : ℝ)⁻¹ := by
    let j : MovingPrimeOccurrences value T (value (rep c)) :=
      ⟨(base c).1, ⟨(base c).2.val, ⟨rep c, (base c).2.property, rfl⟩⟩⟩
    exact movingInternalLineProbability_le_inv tier value hprime hdisjoint T hlevels _ (hf c) j
  have hs : (∑ c, (value (rep c) : ℝ)⁻¹) ≤ (Fintype.card C : ℝ) * Real.exp (-V) := by
    calc
      _ ≤ ∑ _c : C, Real.exp (-V) := by
        apply Finset.sum_le_sum
        intro c _
        simpa only [Real.exp_neg] using inv_anti₀ (Real.exp_pos V) (hsize c)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := finite_relative_product_error (Finset.univ : Finset C)
    (fun c => movingInternalHaarAverage value T (value (rep c)))
    (fun c => (movingInternalLineProbability value T (value (rep c)) : ℂ))
    (fun c => movingInternalLineProbability value T (value (rep c)))
    (fun c => 2 * (2 ^ n - 1 : ℕ) / (value (rep c) : ℝ))
    (fun c _ => hprob c) (fun c _ => by positivity)
    (fun c _ => movingInternalPairFactor_probability_norm_le value T _)
    (fun c _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hprob c)])
    (fun c _ => movingInternalPairFactor_probability_error tier value hprime hdisjoint T hlevels _ (hf c))
  have hp : (∏ c, movingInternalLineProbability value T (value (rep c))) ≤
      ∏ c, (value (rep c) : ℝ)⁻¹ :=
    Finset.prod_le_prod₀ (fun c _ => hprob c) (fun c _ => hline c)
  have hk : (∑ c, 2 * (2 ^ n - 1 : ℕ) / (value (rep c) : ℝ)) ≤
      (2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V) := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  exact h.trans (mul_le_mul hk hp (Finset.prod_nonneg (fun c _ => hprob c)) (by positivity))


theorem productPrior_relative_error {A : Type*} [Fintype A] {N : ℕ}
    (μ : Fin N → A → ℝ) (hmass : ∀ i, ∑ a, μ i a = 1)
    (weight err : (Fin N → A) → ℂ) (scale : (Fin N → A) → ℝ)
    (B K : ℝ) (hK : 0 ≤ K)
    (hweight : ∀ x, ‖weight x‖ * scale x ≤ B * productPrior μ x)
    (herr : ∀ x, weight x ≠ 0 → ‖err x‖ ≤ K * scale x) :
    ‖∑ x, weight x * err x‖ ≤ B * K := by
  calc
    _ ≤ ∑ x, ‖weight x * err x‖ := norm_sum_le _ _
    _ ≤ ∑ x, K * (B * productPrior μ x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hz : weight x = 0
      · have hb := hweight x
        rw [hz, norm_zero, zero_mul] at hb
        simpa only [hz, zero_mul, norm_zero] using mul_nonneg hK hb
      · rw [norm_mul]
        calc
          _ ≤ ‖weight x‖ * (K * scale x) :=
            mul_le_mul_of_nonneg_left (herr x hz) (norm_nonneg _)
          _ = K * (‖weight x‖ * scale x) := by ring
          _ ≤ K * (B * productPrior μ x) := mul_le_mul_of_nonneg_left (hweight x) hK
    _ = B * K := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, productPrior_mass μ hmass]
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternAveragedSquare.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPatternSquareDifference {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) : ℂ :=
  let T := movingPatternFinData e n t small bulk pattern
  letI : ∀ c : C, Fact (prime (x (e.symm (.inr c)))).Prime := fun _ => ⟨hprime _⟩
  (∏ c, movingInternalHaarAverage (fun i => prime (x i)) T (prime (x (e.symm (.inr c))))) -
    ∏ c, (movingSampledInternalProbability prime hprime T x (e.symm (.inr c)) : ℂ)


theorem movingPattern_averaged_square_error {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (tierB : B → ℕ) (tierC : C → ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (E V : ℝ) (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hprimeSize : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≠ 0 →
      Real.exp V ≤ prime a)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (hdisjoint : ∀ x, G x ≠ 0 → ∀ i j,
      (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → prime (x i) ≠ prime (x j))
    (hfmod : ∀ x, G x ≠ 0 → ∀ c b,
      (movingPatternFinData e n t small bulk pattern b).Frequencies
        (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0)) :
    let W := fun x : Fin (N + 1) → A =>
      ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
        (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
          (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * G x
    ‖∑ x, W x * movingPatternSquareDifference e prime hprime n t small bulk pattern x‖ ≤
      (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        ((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) := by
  dsimp only
  let T := movingPatternFinData e n t small bulk pattern
  let prior := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  let W := fun x : Fin (N + 1) → A =>
    ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
      (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
        (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * G x
  have hm (i) : ∑ a, prior i a = 1 := by
    dsimp only [prior]
    cases e i with
    | inl b => exact hnmass b
    | inr c => exact hmass _
  have hdom (x) : ‖W x‖ *
      (∏ c, internalLineScalar true (prime (x (e.symm (.inr c))))) ≤
      (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        productPrior prior x :=
    movingPattern_fin_prior_bound e μ ν prime n pattern rep E hprime hμ hν hbound G D hD hG x
  apply productPrior_relative_error prior hm W
    (movingPatternSquareDifference e prime hprime n t small bulk pattern)
    (fun x => ∏ c, internalLineScalar true (prime (x (e.symm (.inr c)))))
    (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)))
    ((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) (by positivity)
    hdom
  intro x hx
  have hg : G x ≠ 0 := by
    intro hz
    exact hx (by simp only [W, hz, mul_zero])
  have hscalar : 0 < ∏ c, internalLineScalar true (prime (x (e.symm (.inr c)))) := by
    apply Finset.prod_pos
    intro c _
    simp only [internalLineScalar, ite_true]
    exact inv_pos.mpr (Nat.cast_pos.mpr (hprime _).pos)
  have hprior : productPrior prior x ≠ 0 := by
    intro hz
    have hh := hdom x
    rw [hz, mul_zero] at hh
    exact (not_le_of_gt (mul_pos (norm_pos_iff.mpr hx) hscalar)) hh
  have hsample (c) : μ (movingSampleTier (rep c).val.2) (x (e.symm (.inr c))) ≠ 0 := by
    have hh := (Finset.prod_ne_zero_iff.mp hprior) (e.symm (.inr c)) (Finset.mem_univ _)
    simpa only [prior, Equiv.apply_symm_apply, Sum.elim_inr] using hh
  have h := movingRepresentativeProduct_error ((Sum.elim tierB tierC) ∘ e)
    (fun i => prime (x i)) (fun i => hprime _) (hdisjoint x hg) T
    (movingPatternFinData_levels e tierB tierC n t small bulk pattern hsmall hbulk htier)
    (fun c => e.symm (.inr c)) (movingPatternFinRepresentative e n t small bulk pattern rep)
    (hfmod x hg) V (fun c => hprimeSize c _ (hsample c))
  simpa only [movingPatternSquareDifference, movingInternalLineProbability,
    movingSampledInternalProbability, internalLineScalar, ite_true] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternSumCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem sum_injective_assignments {A C M : Type*} [Fintype A] [Fintype C]
    [AddCommMonoid M] (F : (C → A) → M) :
    (∑ z : {z : C → A // Function.Injective z}, F z.val) =
      ∑ z : C → A, if Function.Injective z then F z else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun z : C → A => Function.Injective z))
    (by simp) F, Finset.sum_filter]

theorem sum_external_injective_pattern {A B C M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (F : (B → A) → (C → A) → M) :
    (∑ y : B → A, ∑ z : {z : C → A // Function.Injective z}, F y z.val) =
      ∑ x : B ⊕ C → A,
        if Function.Injective (fun c => x (.inr c)) then
          F (fun b => x (.inl b)) (fun c => x (.inr c)) else 0 := by
  simp_rw [sum_injective_assignments]
  have hp := Fintype.sum_prod_type (fun yz : (B → A) × (C → A) =>
    if Function.Injective yz.2 then F yz.1 yz.2 else 0)
  have he := (Equiv.sumArrowEquivProdArrow B C A).sum_comp
    (fun yz : (B → A) × (C → A) => if Function.Injective yz.2 then F yz.1 yz.2 else 0)
  simp only [finite_univ_canonical] at hp he ⊢
  exact hp.symm.trans he.symm


theorem sum_external_injective_pattern_fin {A B C M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (F : (B → A) → (C → A) → M) :
    (∑ y : B → A, ∑ z : {z : C → A // Function.Injective z}, F y z.val) =
      ∑ x : Fin (N + 1) → A,
        if Function.Injective (fun c => x (e.symm (.inr c))) then
          F (fun b => x (e.symm (.inl b))) (fun c => x (e.symm (.inr c))) else 0 := by
  rw [sum_external_injective_pattern]
  have he := (Equiv.arrowCongr e (Equiv.refl A)).sum_comp
    (fun x : B ⊕ C → A => if Function.Injective (fun c => x (.inr c)) then
      F (fun b => x (.inl b)) (fun c => x (.inr c)) else 0)
  simp only [finite_univ_canonical] at he ⊢
  exact he.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingOriginalPatternSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPatternInjectionGuard {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (G : (Fin (N + 1) → A) → ℂ)
    (x : Fin (N + 1) → A) : ℂ :=
  if Function.Injective (fun c => x (e.symm (.inr c))) then G x else 0

theorem movingPatternInjectionGuard_norm {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (G : (Fin (N + 1) → A) → ℂ)
    (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D) (x : Fin (N + 1) → A) :
    ‖movingPatternInjectionGuard e G x‖ ≤ D := by
  unfold movingPatternInjectionGuard
  split_ifs
  · exact hG x
  · simpa only [norm_zero] using hD

theorem movingPatternInjectionGuard_nonzero {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (G : (Fin (N + 1) → A) → ℂ)
    (x : Fin (N + 1) → A) (hx : movingPatternInjectionGuard e G x ≠ 0) :
    Function.Injective (fun c => x (e.symm (.inr c))) ∧ G x ≠ 0 := by
  unfold movingPatternInjectionGuard at hx
  split_ifs at hx with h
  · exact ⟨h, hx⟩
  · exact False.elim (hx rfl)


theorem movingOriginalPattern_sum_fin {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℂ) :
    (∑ y : B → A, ∑ z : {z : C → A // Function.Injective z},
      ((∏ b, ν b (y b) : ℝ) : ℂ) *
        (internalPatternWeight pattern (fun i => μ (movingSampleTier i.2)) prime z.val : ℂ) *
        G (fun i => Sum.elim y z.val (e i))) =
    ∑ x : Fin (N + 1) → A, ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
      (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
        (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * movingPatternInjectionGuard e G x := by
  rw [sum_external_injective_pattern_fin e (fun y z =>
    ((∏ b, ν b (y b) : ℝ) : ℂ) *
      (internalPatternWeight pattern (fun i => μ (movingSampleTier i.2)) prime z : ℂ) *
      G (fun i => Sum.elim y z (e i)))]
  apply Finset.sum_congr rfl
  intro x _
  have heval : (fun i => Sum.elim (fun b => x (e.symm (.inl b)))
      (fun c => x (e.symm (.inr c))) (e i)) = x := by
    have h (j : B ⊕ C) : Sum.elim (fun b => x (e.symm (.inl b)))
        (fun c => x (e.symm (.inr c))) j = x (e.symm j) := by cases j <;> rfl
    funext i
    rw [h, Equiv.symm_apply_apply]
  rw [heval]
  have hp := movingPairCompensatedMass_pattern μ prime n pattern
    (fun c => x (e.symm (.inr c)))
  simp only [Function.comp_def] at hp
  rw [hp]
  unfold movingPatternInjectionGuard
  split_ifs <;> simp only [mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResidueCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem bulkResidueModuli_pairwise {I : Type*} (r : ℕ) (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hcop : ∀ i, r.Coprime (p i)) :
    Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)) := by
  intro i j hij
  rcases i with u | i <;> rcases j with v | j
  · cases u
    cases v
    exact False.elim (hij rfl)
  · exact hcop j
  · exact (hcop i).symm
  · apply (Nat.coprime_primes (hp i) (hp j)).mpr
    exact fun he => hij (congrArg Sum.inr (hinj he))

theorem bulkResidueModuli_pairwise_of_lt {I : Type*} (r : ℕ) (hr : 0 < r)
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hrp : ∀ i, r < p i) :
    Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)) := by
  apply bulkResidueModuli_pairwise r p hp hinj
  intro i
  exact ((hp i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr (hrp i))).symm

theorem bulkResidueModulus_positive {I : Type*} [Fintype I] (r : ℕ) (hr : 0 < r)
    (p : I → ℕ) (hp : ∀ i, 0 < p i) : 0 < ∏ i, bulkResidueModuli r p i := by
  apply Finset.prod_pos
  intro i _
  rcases i with u | i
  · exact hr
  · exact hp i


theorem frequency_modulus_lt_spectators (F K a : ℝ)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ (m r : ℕ) (p : Fin m → ℕ),
      (m : ℝ) ≤ K * L → (r : ℝ) ≤ Real.exp (F * m) →
      (∀ i, Real.exp (Real.exp (a * L)) ≤ (p i : ℝ)) → ∀ i, r < p i := by
  filter_upwards [arithmetic_exponent_absorption 0 a 0 (F * K + 1) 1 1 ha ha ha (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with L hrate hL
  intro m r p hm hr hp i
  have hL0 : 0 ≤ L := by linarith
  have hexp : F * K * L < Real.exp (a * L) := by
    simp only [zero_mul, Real.exp_zero, mul_one, pow_one] at hrate
    nlinarith [mul_nonneg (mul_nonneg hF hK) hL0]
  have hri : (r : ℝ) < p i :=
    (hr.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hm hF]))).trans_lt
      ((Real.exp_lt_exp.mpr hexp).trans_le (hp i))
  exact_mod_cast hri

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFrequencyModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def movingPairFrequencyBase {σ : Type*} {n : ℕ} (T : Bool → MovingSlotData σ n) : ℤ :=
  (T false).frequencyProduct * (T true).frequencyProduct

def movingPairFrequencyModulus {σ : Type*} {n : ℕ} (T : Bool → MovingSlotData σ n) : ℕ :=
  (movingPairFrequencyBase T).natAbs ^ (n + 1)

theorem movingPairFrequencyBase_dvd {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (b : Bool) :
    (T b).frequencyProduct ∣ movingPairFrequencyBase T := by
  cases b
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

theorem movingPairFrequencyModulus_precision {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) :
    movingPairFrequencyBase T ^ (n + 1) ∣ (movingPairFrequencyModulus T : ℤ) := by
  apply Int.dvd_natCast.mpr
  simp only [Int.natAbs_pow, movingPairFrequencyModulus]
  exact dvd_rfl

theorem movingPairFrequencyModulus_pos {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0)) :
    0 < movingPairFrequencyModulus T := by
  apply pow_pos
  exact Int.natAbs_pos.mpr (mul_ne_zero
    ((T false).frequencyProduct_ne_zero (hf false))
    ((T true).frequencyProduct_ne_zero (hf true)))

theorem movingPairFrequencyModulus_bound {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (B : ℕ)
    (hf : ∀ b, (T b).Frequencies (fun s => s.natAbs ≤ B)) :
    movingPairFrequencyModulus T ≤ B ^ (2 * (2 ^ (n + 1) - 1) * (n + 1)) := by
  have h := Nat.mul_le_mul ((T false).frequencyProduct_bound B (hf false))
    ((T true).frequencyProduct_bound B (hf true))
  have hp := Nat.pow_le_pow_left h (n + 1)
  simpa only [movingPairFrequencyModulus, movingPairFrequencyBase, Int.natAbs_mul,
    ← pow_add, ← pow_mul, ← two_mul] using hp

theorem movingPairFrequencyModulus_exp {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (B : ℕ) (A m : ℝ)
    (hf : ∀ b, (T b).Frequencies (fun s => s.natAbs ≤ B))
    (hB : (B : ℝ) ≤ Real.exp (A * m)) :
    (movingPairFrequencyModulus T : ℝ) ≤
      Real.exp ((2 * (2 ^ (n + 1) - 1) * (n + 1) : ℕ) * (A * m)) := by
  calc
    _ ≤ (B : ℝ) ^ (2 * (2 ^ (n + 1) - 1) * (n + 1)) := by
      exact_mod_cast movingPairFrequencyModulus_bound T B hf
    _ ≤ Real.exp (A * m) ^ (2 * (2 ^ (n + 1) - 1) * (n + 1)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB _
    _ = _ := (Real.exp_nat_mul _ _).symm


theorem movingPattern_frequency_modulus {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hf : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    0 < movingPairFrequencyModulus T ∧
      (∀ b, (T b).frequencyProduct ∣ movingPairFrequencyBase T) ∧
      movingPairFrequencyBase T ^ (n + 1) ∣ (movingPairFrequencyModulus T : ℤ) := by
  dsimp only
  exact ⟨movingPairFrequencyModulus_pos _
    (movingPatternFinBulkData_frequencies e t small slot perm pattern _ hf),
    movingPairFrequencyBase_dvd _, movingPairFrequencyModulus_precision _⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def frequencyModelBase (S : Finset ℤ) (n : ℕ) (t : FrequencyTree (S × S) n) : ℕ :=
  historyFrequencyProduct S n (frequencyPairProjection S n false t) *
    historyFrequencyProduct S n (frequencyPairProjection S n true t)

theorem frequencyModelBase_pos (S : Finset ℤ) (n : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) : 0 < frequencyModelBase S n t :=
  Nat.mul_pos (historyFrequencyProduct_pos S hS n _) (historyFrequencyProduct_pos S hS n _)

theorem frequencyModelBase_roots (S : Finset ℤ) (n : ℕ) (t : FrequencyTree (S × S) n)
    (b : Bool) (j : Fin (2 ^ n - 1)) :
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣
      frequencyModelBase S n t := by
  have hj : j.val < (singleFrequencySplitList S n (frequencyPairProjection S n b t)).length := by
    simpa only [singleFrequencySplitList_length] using j.isLt
  have hmem : singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val ∈
      singleFrequencySplitList S n (frequencyPairProjection S n b t) := by
    rw [singleTreeNodeFrequencies, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  have hd := history_node_dvd_frequencyProduct S n (frequencyPairProjection S n b t) _ hmem
  cases b
  · exact dvd_mul_of_dvd_left hd _
  · exact dvd_mul_of_dvd_right hd _

theorem frequencyModelBase_le (S : Finset ℤ) (n N : ℕ) (t : FrequencyTree (S × S) n)
    (hN : ∀ s ∈ S, s.natAbs ≤ N) :
    frequencyModelBase S n t ≤ N ^ (2 * (2 ^ (n + 1) - 1)) := by
  calc
    _ ≤ N ^ (2 ^ (n + 1) - 1) * N ^ (2 ^ (n + 1) - 1) :=
      Nat.mul_le_mul (historyFrequencyProduct_le S N hN n _) (historyFrequencyProduct_le S N hN n _)
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem buildMovingSlotData_frequencyProduct_abs {σ : Type*}
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) :
    (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a).frequencyProduct.natAbs =
      historyFrequencyProduct S n t := by
  induction a with
  | leaf => rfl
  | @node n u l r ihL ihR =>
    simp only [buildMovingSlotData, frequencyTreeMap, MovingSlotData.frequencyProduct,
      Int.natAbs_mul, historyFrequencyProduct, ihL, ihR]

theorem frequencyModelBase_actual {σ : Type*}
    (S : Finset ℤ) (n m : ℕ) (t : FrequencyTree (S × S) n)
    (small : Bool → TreeLeafTuple (List σ) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ) (a : Bool → MovingSampleSlots σ n) :
    (movingPairFrequencyBase (fun b => buildMovingSlotData n
      (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b))).natAbs = frequencyModelBase S n t := by
  simp only [movingPairFrequencyBase, Int.natAbs_mul, buildMovingSlotData_frequencyProduct_abs,
    frequencyModelBase]

theorem frequencyModelBase_actual_dvd {σ : Type*}
    (S : Finset ℤ) (n m : ℕ) (t : FrequencyTree (S × S) n)
    (small : Bool → TreeLeafTuple (List σ) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ σ) (a : Bool → MovingSampleSlots σ n) (b : Bool) :
    (buildMovingSlotData n (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
      (small b) (bulkSlotLeaves n m slot) (a b)).frequencyProduct ∣ (frequencyModelBase S n t : ℤ) := by
  let T := fun b => buildMovingSlotData n
    (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
    (small b) (bulkSlotLeaves n m slot) (a b)
  have h := Int.natAbs_dvd_natAbs.mpr (movingPairFrequencyBase_dvd T b)
  rw [frequencyModelBase_actual S n m t small slot a] at h
  exact Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr h)

theorem frequencyModelModulus_precision (R n : ℕ) :
    (R : ℤ) ^ (n + 1) ∣ ((R ^ (n - 1 + 2) : ℕ) : ℤ) := by
  rw [Nat.cast_pow]
  exact pow_dvd_pow (R : ℤ) (by omega)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternFrequencyModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingPattern_frequencyProduct_dvd {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (S : Finset ℤ) (t : FrequencyTree (S × S) n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (pattern : Bool × MovingSampleIndex n → C)
    (b : Bool) :
    (movingPatternFinBulkData e n m
      (fun side => frequencyTreeMap Subtype.val n (frequencyPairProjection S n side t))
      small slot perm pattern b).frequencyProduct ∣ (frequencyModelBase S n t : ℤ) := by
  apply Int.natAbs_dvd.mp
  apply Int.natCast_dvd_natCast.mpr
  rw [movingPatternFinBulkData_build, buildMovingSlotData_frequencyProduct_abs]
  cases b
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

theorem prime_coprime_frequencyModelBase (S : Finset ℤ) (N p n : ℕ)
    (hp : p.Prime) (hpN : N < p) (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ N)
    (t : FrequencyTree (S × S) n) : p.Coprime (frequencyModelBase S n t) := by
  have h (b : Bool) : p.Coprime (historyFrequencyProduct S n (frequencyPairProjection S n b t)) := by
    have hb := prime_coprime_historyFrequencyModulus S N p hp hpN hS n 0
      (frequencyPairProjection S n b t)
    exact Nat.Coprime.of_dvd_right (dvd_pow_self _ (by decide : (0 + 2 : ℕ) ≠ 0)) hb
  exact (h false).mul_right (h true)

theorem frequencyModelModulus_bound (S : Finset ℤ) (N n : ℕ)
    (hN : ∀ s ∈ S, s.natAbs ≤ N) (t : FrequencyTree (S × S) n) :
    frequencyModelBase S n t ^ (n - 1 + 2) ≤
      N ^ (2 * (2 ^ (n + 1) - 1) * (n - 1 + 2)) := by
  exact (Nat.pow_le_pow_left (frequencyModelBase_le S n N t hN) _).trans_eq (pow_mul _ _ _).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternLineComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPattern_line_comparison {A B C : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (tierB : B → ℕ) (tierC : C → ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ b, (movingPatternFinData e n t small bulk pattern b).SizeLE d)
    (hfreq : ∀ b, (movingPatternFinData e n t small bulk pattern b).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (E α β V : ℝ) (hE : 0 ≤ E) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hmax : ∀ j a, μ j a ≤ α) (hnmax : ∀ j a, ν j a ≤ α)
    (hpmax : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≤ β)
    (hprimeSize : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≠ 0 →
      V ≤ Real.log (prime a : ℝ))
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (hdisjoint : ∀ x, G x ≠ 0 → ∀ i j,
      (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → prime (x i) ≠ prime (x j))
    (hclasses : ∀ x, G x ≠ 0 → Function.Injective (fun c => x (e.symm (.inr c))))
    (hcross : ∀ x, G x ≠ 0 → ∀ b c,
      prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (hfmod : ∀ x, G x ≠ 0 → ∀ c b,
      (movingPatternFinData e n t small bulk pattern b).Frequencies
        (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0)) :
    let T := movingPatternFinData e n t small bulk pattern
    let base := movingPatternFinRepresentative e n t small bulk pattern rep
    let W := fun x : Fin (N + 1) → A =>
      ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
        (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
          (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * G x
    ‖∑ x, W x *
      ((∏ c, (movingSampledInternalProbability prime hprime T x (e.symm (.inr c)) : ℂ)) -
        ∏ c, (internalLineFlagWeight true (prime (x (e.symm (.inr c))))
          (fun s => arithmeticTestFlag (lineTestPolynomials
            (movingIndexedLine T (e.symm (.inr c)) (base c))
            ⟨(base c).1, (base c).2.val⟩ s = 0)) : ℂ))‖ ≤
      2 * (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))) *
        ((Fintype.card C * (2 + 2 * (2 ^ n - 1)) : ℕ) : ℝ) *
        ((2 * ((n + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β) := by
  dsimp only
  let T := movingPatternFinData e n t small bulk pattern
  let prior := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  let W := fun x : Fin (N + 1) → A =>
    ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
      (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
        (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * G x
  have hnz (x) (hx : W x ≠ 0) : G x ≠ 0 := by
    intro hz
    exact hx (by simp only [W, hz, mul_zero])
  have hprior (i a) : 0 ≤ prior i a := by
    dsimp only [prior]
    cases e i with
    | inl b => exact hν b a
    | inr c => exact hμ _ a
  have hmass' (i) : ∑ a, prior i a = 1 := by
    dsimp only [prior]
    cases e i with
    | inl b => exact hnmass b
    | inr c => exact hmass _
  have hmax' (i a) : prior i a ≤ α := by
    dsimp only [prior]
    cases e i with
    | inl b => exact hnmax b a
    | inr c => exact hmax _ a
  have hpmax' (c a) : prior (e.symm (.inr c)) a ≤ β := by
    simpa only [prior, Equiv.apply_symm_apply, Sum.elim_inr] using hpmax c a
  have h := moving_dominated_line_product_comparison prime hpInj hprime T
    ((Sum.elim tierB tierC) ∘ e)
    (movingPatternFinData_levels e tierB tierC n t small bulk pattern hsmall hbulk htier)
    (fun c => e.symm (.inr c)) (movingPatternFinRepresentative e n t small bulk pattern rep)
    d F U hF hU hsize hfreq hvalues prior hprior hmass' α β V hα hβ hV hmax' hpmax'
    (fun c a ha => hprimeSize c a (by
      simpa only [prior, Equiv.apply_symm_apply, Sum.elim_inr] using ha)) W (D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C)))
    (by positivity)
    (fun x => movingPattern_fin_prior_bound e μ ν prime n pattern rep E hprime hμ hν hbound G D hD hG x)
    (fun x hx => hdisjoint x (hnz x hx))
    (fun x hx c i hi => movingPatternFin_unique e prime hpInj x
      (hclasses x (hnz x hx)) (hcross x (hnz x hx)) c i hi)
    (fun x hx c b => hfmod x (hnz x hx) c b)
  simpa only [movingPairOccurrenceIndex_card, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternArithmeticComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingPatternLineProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) : ℂ :=
  ∏ c, (movingSampledInternalProbability prime hprime
    (movingPatternFinData e n t small bulk pattern) x (e.symm (.inr c)) : ℂ)

noncomputable def movingPatternHaarProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) : ℂ :=
  let T := movingPatternFinData e n t small bulk pattern
  letI : ∀ c : C, Fact (prime (x (e.symm (.inr c)))).Prime := fun _ => ⟨hprime _⟩
  ∏ c, movingInternalHaarAverage (fun i => prime (x i)) T (prime (x (e.symm (.inr c))))

noncomputable def movingPatternFlagProduct {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (x : Fin (N + 1) → A) : ℂ :=
  let T := movingPatternFinData e n t small bulk pattern
  let base := movingPatternFinRepresentative e n t small bulk pattern rep
  ∏ c, (internalLineFlagWeight true (prime (x (e.symm (.inr c))))
    (fun s => arithmeticTestFlag (lineTestPolynomials
      (movingIndexedLine T (e.symm (.inr c)) (base c))
      ⟨(base c).1, (base c).2.val⟩ s = 0)) : ℂ)

noncomputable def movingOriginalPatternWeight {A B C : Type*} [Fintype B] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A) : ℂ :=
  ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
    (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
      (fun i => x (e.symm (.inr (pattern i))))) : ℂ) * movingPatternInjectionGuard e G x


theorem movingPattern_arithmetic_comparison {A B C : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (tierB : B → ℕ) (tierC : C → ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ b, (movingPatternFinData e n t small bulk pattern b).SizeLE d)
    (hfreq : ∀ b, (movingPatternFinData e n t small bulk pattern b).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (E α β V : ℝ) (hE : 0 ≤ E) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hmax : ∀ j a, μ j a ≤ α) (hnmax : ∀ j a, ν j a ≤ α)
    (hpmax : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≤ β)
    (hprimeSize : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≠ 0 →
      Real.exp V ≤ prime a)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (hdisjoint : ∀ x, G x ≠ 0 → ∀ i j,
      (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → prime (x i) ≠ prime (x j))
    (hcross : ∀ x, G x ≠ 0 → ∀ b c,
      prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (hfmod : ∀ x, G x ≠ 0 → ∀ c b,
      (movingPatternFinData e n t small bulk pattern b).Frequencies
        (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0)) :
    let κ := D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      (movingPatternHaarProduct e prime hprime n t small bulk pattern x -
        movingPatternFlagProduct e prime n t small bulk pattern rep x)‖ ≤
      κ * (((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) +
        2 * ((Fintype.card C * (2 + 2 * (2 ^ n - 1)) : ℕ) : ℝ) *
          ((2 * ((n + 1) * d) : ℕ) * α +
            (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β)) := by
  let H := movingPatternInjectionGuard e G
  have hH : ∀ x, ‖H x‖ ≤ D := movingPatternInjectionGuard_norm e G D hD hG
  have hsupp (x) (hx : H x ≠ 0) : G x ≠ 0 :=
    (movingPatternInjectionGuard_nonzero e G x hx).2
  have hsq := movingPattern_averaged_square_error e prime hprime tierB tierC t small bulk pattern rep
    hsmall hbulk htier μ ν hμ hν hmass hnmass E V hbound hprimeSize H D hD hH
    (fun x hx => hdisjoint x (hsupp x hx)) (fun x hx => hfmod x (hsupp x hx))
  have hline := movingPattern_line_comparison e prime hpInj hprime tierB tierC t small bulk pattern rep
    hsmall hbulk htier d F U hF hU hsize hfreq hvalues μ ν hμ hν hmass hnmass E α β V
    hE hα hβ hV hbound hmax hnmax hpmax
    (fun c a ha => (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (hprime a).pos)).mpr
      (hprimeSize c a ha))
    H D hD hH (fun x hx => hdisjoint x (hsupp x hx))
    (fun x hx => (movingPatternInjectionGuard_nonzero e G x hx).1)
    (fun x hx => hcross x (hsupp x hx)) (fun x hx => hfmod x (hsupp x hx))
  dsimp only at hsq hline ⊢
  have heq : (∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      (movingPatternHaarProduct e prime hprime n t small bulk pattern x -
        movingPatternFlagProduct e prime n t small bulk pattern rep x)) =
    (∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      movingPatternSquareDifference e prime hprime n t small bulk pattern x) +
    ∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      (movingPatternLineProduct e prime hprime n t small bulk pattern x -
        movingPatternFlagProduct e prime n t small bulk pattern rep x) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold movingPatternHaarProduct movingPatternSquareDifference movingPatternLineProduct
    ring
  rw [heq]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ _ + _ := add_le_add hsq hline
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPriorSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPattern_coefficient_zero_of_prior {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x = 0) :
    ((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
      (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
        (fun i => x (e.symm (.inr (pattern i))))) : ℂ) = 0 := by
  have hd := movingPattern_fin_prior_bound e μ ν prime n pattern rep E hprime hμ hν hbound
    (fun _ => 1) 1 (by norm_num) (fun _ => by norm_num) x
  rw [hx, mul_zero] at hd
  simp only [mul_one] at hd
  have hscalar : 0 < ∏ c, internalLineScalar true (prime (x (e.symm (.inr c)))) := by
    apply Finset.prod_pos
    intro c _
    simp only [internalLineScalar, ite_true]
    exact inv_pos.mpr (Nat.cast_pos.mpr (hprime _).pos)
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (((∏ b, ν b (x (e.symm (.inl b))) : ℝ) : ℂ) *
    (movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
      (fun i => x (e.symm (.inr (pattern i))))) : ℂ))]


theorem movingOriginalPatternWeight_support_restrict {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A) :
    movingOriginalPatternWeight e μ ν prime n pattern
      (fun x => if productPrior (fun i => Sum.elim ν
        (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x = 0 then 0 else G x) x =
      movingOriginalPatternWeight e μ ν prime n pattern G x := by
  by_cases hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x = 0
  · have hz := movingPattern_coefficient_zero_of_prior e μ ν prime pattern rep E
      hprime hμ hν hbound x hx
    simp only [movingOriginalPatternWeight, hz, zero_mul]
  · unfold movingOriginalPatternWeight movingPatternInjectionGuard
    split_ifs <;> simp only [hx, ite_false]

theorem movingPattern_arithmetic_comparison_on_support {A B C : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ)
    (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (tierB : B → ℕ) (tierC : C → ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ b, (movingPatternFinData e n t small bulk pattern b).SizeLE d)
    (hfreq : ∀ b, (movingPatternFinData e n t small bulk pattern b).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hmass : ∀ j, ∑ a, μ j a = 1) (hnmass : ∀ j, ∑ a, ν j a = 1)
    (E α β V : ℝ) (hE : 0 ≤ E) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (hmax : ∀ j a, μ j a ≤ α) (hnmax : ∀ j a, ν j a ≤ α)
    (hpmax : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≤ β)
    (hprimeSize : ∀ c a, μ (movingSampleTier (rep c).val.2) a ≠ 0 →
      Real.exp V ≤ prime a)
    (G : (Fin (N + 1) → A) → ℂ) (D : ℝ) (hD : 0 ≤ D) (hG : ∀ x, ‖G x‖ ≤ D)
    (hdisjoint : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ i j,
      (Sum.elim tierB tierC) (e i) ≠ (Sum.elim tierB tierC) (e j) → prime (x i) ≠ prime (x j))
    (hcross : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ b c,
      prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (hfmod : ∀ x, productPrior
      (fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 →
      G x ≠ 0 → ∀ c b,
      (movingPatternFinData e n t small bulk pattern b).Frequencies
        (fun s => (s : ZMod (prime (x (e.symm (.inr c))))) ≠ 0)) :
    let κ := D * ((2 : ℝ) ^ Fintype.card C * E ^ (4 * n * 2 ^ n - Fintype.card C))
    ‖∑ x, movingOriginalPatternWeight e μ ν prime n pattern G x *
      (movingPatternHaarProduct e prime hprime n t small bulk pattern x -
        movingPatternFlagProduct e prime n t small bulk pattern rep x)‖ ≤
      κ * (((2 * (2 ^ n - 1 : ℕ)) * Fintype.card C * Real.exp (-V)) +
        2 * ((Fintype.card C * (2 + 2 * (2 ^ n - 1)) : ℕ) : ℝ) *
          ((2 * ((n + 1) * d) : ℕ) * α +
            (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β)) := by
  let law := fun i => Sum.elim ν (fun c => μ (movingSampleTier (rep c).val.2)) (e i)
  let H := fun x => if productPrior law x = 0 then 0 else G x
  have hsupp (x) (hx : H x ≠ 0) : productPrior law x ≠ 0 ∧ G x ≠ 0 := by
    dsimp only [H] at hx
    split_ifs at hx with hz
    · exact False.elim (hx rfl)
    · exact ⟨hz, hx⟩
  have hH (x) : ‖H x‖ ≤ D := by
    dsimp only [H]
    split_ifs
    · simpa only [norm_zero] using hD
    · exact hG x
  have hh := movingPattern_arithmetic_comparison e prime hpInj hprime tierB tierC t small bulk
    pattern rep hsmall hbulk htier d F U hF hU hsize hfreq hvalues μ ν hμ hν hmass hnmass
    E α β V hE hα hβ hV hbound hmax hnmax hpmax hprimeSize H D hD hH
    (fun x hx => hdisjoint x (hsupp x hx).1 (hsupp x hx).2)
    (fun x hx => hcross x (hsupp x hx).1 (hsupp x hx).2)
    (fun x hx => hfmod x (hsupp x hx).1 (hsupp x hx).2)
  have heq (x) : movingOriginalPatternWeight e μ ν prime n pattern H x =
      movingOriginalPatternWeight e μ ν prime n pattern G x :=
    movingOriginalPatternWeight_support_restrict e μ ν prime pattern rep E hprime hμ hν hbound G x
  simp_rw [heq] at hh
  exact hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPriorRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_internal_prior_nonzero {A B C : Type*} [Fintype B] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A)
    (hx : movingOriginalPatternWeight e μ ν prime n pattern G x ≠ 0) :
    ∀ i, μ (movingSampleTier i.2) (x (e.symm (.inr (pattern i)))) ≠ 0 := by
  have hm : movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
      (fun i => x (e.symm (.inr (pattern i))))) ≠ 0 := by
    intro hz
    apply hx
    simp only [movingOriginalPatternWeight, hz, Complex.ofReal_zero, mul_zero, zero_mul]
  have hp := movingPairCompensatedMass_pattern μ prime n pattern
    (fun c => x (e.symm (.inr c)))
  change movingPairCompensatedMass μ prime ((movingSamplePairCoordinates A n).symm
    (fun i => x (e.symm (.inr (pattern i))))) = _ at hp
  rw [hp] at hm
  intro i
  exact (mul_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp hm i (Finset.mem_univ _))).2


theorem movingPattern_tier_consistent_of_nonzero {A B C : Type*} [Fintype B] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (hμ : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A)
    (hx : movingOriginalPatternWeight e μ ν prime n pattern G x ≠ 0) :
    ∀ i, movingSampleTier (rep (pattern i)).val.2 = movingSampleTier i.2 := by
  have hp := movingPattern_internal_prior_nonzero e μ ν prime pattern G x hx
  intro i
  have hi := hμ _ (movingSampleTier_lt i.2) _ (hp i)
  have hr := hμ _ (movingSampleTier_lt (rep (pattern i)).val.2) _ (hp (rep (pattern i)).val)
  rw [(rep (pattern i)).property] at hr
  exact hr.symm.trans hi

theorem movingPattern_zero_of_inconsistent_tiers {A B C : Type*} [Fintype B] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (hμ : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (hbad : ¬ ∀ i, movingSampleTier (rep (pattern i)).val.2 = movingSampleTier i.2)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A) :
    movingOriginalPatternWeight e μ ν prime n pattern G x = 0 := by
  by_contra hx
  exact hbad (movingPattern_tier_consistent_of_nonzero e μ ν prime pattern rep tier hμ G x hx)

theorem movingPattern_prior_tiers {A B C : Type*} {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (tierB : B → ℕ)
    (hμ : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (hν : ∀ j a, ν j a ≠ 0 → tier a = tierB j)
    (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
    ∀ i, tier (x i) = (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) := by
  intro i
  have hi := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)
  cases he : e i with
  | inl b => exact hν b (x i) (by simpa only [he, Sum.elim_inl] using hi)
  | inr c => exact hμ _ (movingSampleTier_lt (rep c).val.2) (x i) (by simpa only [he, Sum.elim_inr] using hi)

theorem movingPattern_prior_prime_separation {A B C : Type*} {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (tierB : B → ℕ) (prime : A → ℕ) (hinj : Function.Injective prime)
    (hμ : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (hν : ∀ j a, ν j a ≠ 0 → tier a = tierB j)
    (hB : ∀ b, n ≤ tierB b) (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
    (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
      (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
        prime (x i) ≠ prime (x j)) ∧
    (∀ b c, prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c)))) := by
  have ht := movingPattern_prior_tiers e μ ν pattern rep tier tierB hμ hν x hx
  have hd (i j) (hij : (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
      (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j)) :
      prime (x i) ≠ prime (x j) := by
    intro hp
    apply hij
    rw [← ht i, ← ht j, hinj hp]
  refine ⟨hd, ?_⟩
  intro b c
  apply hd
  simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have hc := movingSampleTier_lt (rep c).val.2
  have hb := hB b
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternPrimeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem movingPattern_nonzero_prior {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (E : ℝ)
    (hprime : ∀ a, (prime a).Prime) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A)
    (hx : movingOriginalPatternWeight e μ ν prime n pattern G x ≠ 0) :
    productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0 := by
  intro hz
  have h := movingPattern_coefficient_zero_of_prior e μ ν prime pattern rep E
    hprime hμ hν hbound x hz
  apply hx
  change _ * movingPatternInjectionGuard e G x = 0
  rw [h, zero_mul]

theorem movingPattern_nonzero_internal_injective {A B C : Type*} [Fintype B] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (hinj : Function.Injective prime)
    (pattern : Bool × MovingSampleIndex n → C)
    (G : (Fin (N + 1) → A) → ℂ) (x : Fin (N + 1) → A)
    (hx : movingOriginalPatternWeight e μ ν prime n pattern G x ≠ 0) :
    Function.Injective (fun c => prime (x (e.symm (.inr c)))) := by
  have hg : movingPatternInjectionGuard e G x ≠ 0 := (mul_ne_zero_iff.mp hx).2
  exact hinj.comp (movingPatternInjectionGuard_nonzero e G x hg).1


theorem movingPattern_prior_frequency_coprime {A B C : Type*}
    {N n : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (μ : ℕ → A → ℝ) (ν : B → A → ℝ) (prime : A → ℕ)
    (hprime : ∀ a, (prime a).Prime)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (S : Finset ℤ) (V : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V)
    (hμ : ∀ j a, μ j a ≠ 0 → V < prime a)
    (hν : ∀ j a, ν j a ≠ 0 → V < prime a)
    (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
    ∀ i, (prime (x i)).Coprime (frequencyModelBase S n t) := by
  intro i
  have hi := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)
  apply prime_coprime_frequencyModelBase S V (prime (x i)) n (hprime _)
  · cases he : e i with
    | inl b => exact hν b (x i) (by simpa only [he, Sum.elim_inl] using hi)
    | inr c => exact hμ _ (x i) (by simpa only [he, Sum.elim_inr] using hi)
  · exact hS

noncomputable def movingPatternInternalPrimes {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (x : Fin (N + 1) → A) : Finset ℕ :=
  Finset.univ.image (fun c : C => prime (x (e.symm (.inr c))))

theorem movingPatternInternalPrimes_prime {A B C : Type*} [Fintype C] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (x : Fin (N + 1) → A) :
    ∀ p ∈ movingPatternInternalPrimes e prime x, p.Prime := by
  intro p hp
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hp
  exact hprime _


theorem movingPattern_prime_moduli_coprime {A B C I : Type*} [Fintype C] [Fintype I] {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (x : Fin (N + 1) → A) (r : ℕ) (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hr : ∀ i, r.Coprime (prime (x i))) (hrp : ∀ i, r.Coprime (p i))
    (hsep : ∀ i j, prime (x j) ≠ p i) :
    Pairwise (fun a b =>
      (movingArithmeticModuli r p (movingPatternInternalPrimes e prime x) Finset.univ a).Coprime
      (movingArithmeticModuli r p (movingPatternInternalPrimes e prime x) Finset.univ b)) := by
  apply movingArithmeticModuli_coprime r p (movingPatternInternalPrimes e prime x) Finset.univ
    (movingPatternInternalPrimes_prime e prime hprime x) (fun i _ => hp i)
    (fun _ _ _ _ h => hinj h)
  · intro q hq
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact hr _
  · exact fun i _ => hrp i
  · intro q hq i _
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact hsep i _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternGiantSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPattern_prior_lower {A B C : Type*} {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (lo : ℕ)
    (hμ : ∀ j a, μ j a ≠ 0 → lo < prime a)
    (hν : ∀ j a, ν j a ≠ 0 → lo < prime a)
    (x : Fin (N + 1) → A)
    (hx : productPrior (fun i => Sum.elim ν
      (fun c => μ (movingSampleTier (rep c).val.2)) (e i)) x ≠ 0) :
    ∀ i, lo < prime (x i) := by
  intro i
  have hi := Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _)
  cases he : e i with
  | inl b => exact hν b (x i) (by simpa only [he, Sum.elim_inl] using hi)
  | inr c => exact hμ _ (x i) (by simpa only [he, Sum.elim_inr] using hi)


theorem movingPattern_prior_giant_support {A B C I : Type*}
    [Fintype A] [Fintype B] [Fintype C] {N n : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (μ : ℕ → A → ℝ) (ν : B → A → ℝ)
    (prime : A → ℕ) (hinj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c})
    (tier : A → ℕ) (tierB : B → ℕ)
    (hμtier : ∀ j, j < n → ∀ a, μ j a ≠ 0 → tier a = j)
    (hνtier : ∀ j a, ν j a ≠ 0 → tier a = tierB j) (hB : ∀ b, n ≤ tierB b)
    (S : Finset ℤ) (V lo : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hVlo : V ≤ lo)
    (hμlo : ∀ j a, μ j a ≠ 0 → lo < prime a)
    (hνlo : ∀ j a, ν j a ≠ 0 → lo < prime a)
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (hplo : ∀ i, p i ≤ lo)
    (E : ℝ) (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hbound : ∀ j a, (prime a : ℝ) * μ j a ≤ E)
    (x : Fin (N + 1) → A)
    (hx : movingOriginalPatternWeight e μ ν prime n pattern (fun _ => 1) x ≠ 0) :
    let R := frequencyModelBase S n t
    (∀ i j, (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e i) ≠
      (Sum.elim tierB (fun c => movingSampleTier (rep c).val.2)) (e j) →
        prime (x i) ≠ prime (x j)) ∧
    (∀ i, V < prime (x i)) ∧
    (∀ i, IsCoprime (prime (x i) : ℤ) (R : ℤ)) ∧
    (∀ i, (R ^ (n - 1 + 2)).Coprime (prime (x i))) ∧
    (∀ i j, (prime (x j) : ZMod (p i)) ≠ 0) := by
  intro R
  have hprior := movingPattern_nonzero_prior e μ ν prime pattern rep E hprime hμ hν hbound
    (fun _ => 1) x hx
  have hlarge := movingPattern_prior_lower e μ ν prime pattern rep lo hμlo hνlo x hprior
  have hlargeV (i) : V < prime (x i) := hVlo.trans_lt (hlarge i)
  have hcop := movingPattern_prior_frequency_coprime e μ ν prime hprime pattern rep S V t hS
    (fun j a ha => hVlo.trans_lt (hμlo j a ha))
    (fun j a ha => hVlo.trans_lt (hνlo j a ha)) x hprior
  refine ⟨(movingPattern_prior_prime_separation e μ ν pattern rep tier tierB prime hinj
    hμtier hνtier hB x hprior).1, hlargeV, ?_, ?_, ?_⟩
  · intro i
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop i
  · intro i
    exact ((hcop i).pow_right _).symm
  · intro i j hz
    have hd := (ZMod.natCast_eq_zero_iff (prime (x j)) (p i)).mp hz
    have heq := (Nat.prime_dvd_prime_iff_eq (hp i) (hprime _)).mp hd
    have hlt := (hplo i).trans_lt (hlarge j)
    omega


theorem frequencyModel_page_projection {I : Type*} [Fintype I]
    (S : Finset ℤ) (n V cutoff : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0 ∧ s.natAbs ≤ V) (hcut : V < cutoff)
    (P : Finset ℕ) (p : I → ℕ) (z : Option PrimitiveRealZero)
    (hP : ∀ q ∈ P, q.Prime ∧ cutoff ≤ q) (hp : ∀ i, (p i).Prime ∧ cutoff ≤ p i)
    (hdeleteP : ∀ e, z = some e → ∀ q, deletedConductorPrime e.modulus cutoff = some q → q ∉ P)
    (hdeletep : ∀ e, z = some e → ∀ q, deletedConductorPrime e.modulus cutoff = some q → ∀ i, q ≠ p i) :
    pageAtModulus (∏ b, movingArithmeticModuli (frequencyModelBase S n t ^ (n - 1 + 2))
      p P Finset.univ b) z = pageAtModulus (frequencyModelBase S n t ^ (n - 1 + 2)) z := by
  let R := frequencyModelBase S n t ^ (n - 1 + 2)
  let C := (∏ q ∈ P, q) ^ 2 * ∏ i, p i
  have heq : (∏ b, movingArithmeticModuli R p P Finset.univ b) = R * C :=
    movingArithmeticModuli_product R p P Finset.univ
  change pageAtModulus (∏ b, movingArithmeticModuli R p P Finset.univ b) z = _
  rw [heq]
  apply pageAtModulus_mul_eq z R C cutoff
  · intro q hq hd
    by_contra hh
    have hVq : V < q := hcut.trans_le (Nat.le_of_not_lt hh)
    have hc := (prime_coprime_frequencyModelBase S V q n hq hVq hS t).pow_right (n - 1 + 2)
    exact (hq.coprime_iff_not_dvd.mp hc) hd
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with hleft | hright
    · obtain ⟨a, ha, hqa⟩ := (hq.prime.dvd_finsetProd_iff (fun a : ℕ => a)).mp
        (hq.dvd_of_dvd_pow hleft)
      have he := (Nat.prime_dvd_prime_iff_eq hq (hP a ha).1).mp hqa
      simpa only [he] using (hP a ha).2
    · obtain ⟨i, _, hqi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hright
      have he := (Nat.prime_dvd_prime_iff_eq hq (hp i).1).mp hqi
      simpa only [he] using (hp i).2
  · intro e he q hq hd
    have hprime := (deletedConductorPrime_spec hq).1
    rcases hprime.dvd_mul.mp hd with hleft | hright
    · obtain ⟨a, ha, hqa⟩ := (hprime.prime.dvd_finsetProd_iff (fun a : ℕ => a)).mp
        (hprime.dvd_of_dvd_pow hleft)
      have heq := (Nat.prime_dvd_prime_iff_eq hprime (hP a ha).1).mp hqa
      exact hdeleteP e he q hq (heq.symm ▸ ha)
    · obtain ⟨i, _, hqi⟩ := (hprime.prime.dvd_finsetProd_iff p).mp hright
      exact hdeletep e he q hq i ((Nat.prime_dvd_prime_iff_eq hprime (hp i).1).mp hqi)

end Ostmann

end OAI

end
