import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAuxiliaryCoprime
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingRecursiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetCutConjugations
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseConductorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticCRTSeparation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def crtSplitExternalEquiv (c r : ℕ) (hc : c.Coprime r) :
    (ZMod (c * r) × (ZMod (c * r))ˣ) ≃
      (ZMod c × (ZMod c)ˣ) × (ZMod r × (ZMod r)ˣ) :=
  ((ZMod.chineseRemainder hc).toEquiv.prodCongr (crtSplitUnitEquiv c r hc)).trans
    (Equiv.prodProdProdComm _ _ _ _)


theorem crt_external_regular_with_remainder {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, p i) * r)]
    (hcop : (∏ i, p i).Coprime r)
    (active : I → Bool) (a : ∀ i, (ZMod (p i))ˣ) (g : ∀ i, ZMod (p i) → ℂ)
    (hg : ∀ i, g i 0 = 0) (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i)
    (F : ZMod r × (ZMod r)ˣ → ℂ) :
    (Fintype.card (ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ) : ℂ)⁻¹ *
      (∑ z,
        ((∏ i, externalRegularLocal (active i) (a i) (g i)
          (crtExternalPairEquiv p hc (crtSplitExternalEquiv (∏ i, p i) r hcop z).1 i) : ℝ) : ℂ) *
        F (crtSplitExternalEquiv (∏ i, p i) r hcop z).2) =
      ((∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ * ∑ z, F z) := by
  have hreg := crt_external_regular_cancellation p hc active a g hg henergy
  have hregC : (Fintype.card (ZMod (∏ i, p i) × (ZMod (∏ i, p i))ˣ) : ℂ)⁻¹ *
      (∑ z, ((∏ i, externalRegularLocal (active i) (a i) (g i)
        (crtExternalPairEquiv p hc z i) : ℝ) : ℂ)) =
      ((∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹ : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum] using congrArg (fun t : ℝ => (t : ℂ)) hreg
  rw [uniform_equiv_product_average (crtSplitExternalEquiv (∏ i, p i) r hcop)
    (fun z => ((∏ i, externalRegularLocal (active i) (a i) (g i)
      (crtExternalPairEquiv p hc z i) : ℝ) : ℂ)) F, hregC]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingReducedResidueSupport {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) : Prop :=
  movingRegularOutsidePairwise value outside T ∧ movingSquareLineSupport value T XL XR ∧
    movingSignedAuxiliaryUnits value outside T XL XR

theorem movingReducedResidueSupport_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR M : ℤ)
    (hunit : movingAuxiliaryUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    movingReducedResidueSupport value outside T XL XR ↔
      movingReducedResidueSupport value outside T YL YR := by
  unfold movingReducedResidueSupport
  rw [movingSquareLineSupport_modEq value T XL XR YL YR M hsquare hL hR,
    movingSignedAuxiliaryUnits_modEq value hvalue outside T hf XL XR YL YR
      (hL.of_dvd hunit) (hR.of_dvd hunit)]

theorem movingFullSupport_reduced_iff {σ : Type*} (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR : ℕ) (hI : T.Integral value XL XR) :
    movingFullSupport value outside T XL XR ↔
      XL.Coprime XR ∧
      XL.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) ∧
      XR.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) ∧
      movingReducedResidueSupport value outside T XL XR := by
  rw [movingFullSupport_auxiliary_square_iff value outside T hcoh hc hsmall XL XR hI,
    T.currentPairwise_iff value XL XR,
    T.squareTests_iff_lines tier value hprime hdisjoint hlevels hfmod XL XR hI,
    ← movingSignedAuxiliaryUnits_nat value (fun i => (hprime i).ne_zero) outside T hf XL XR hI]
  have hstatic : movingRegularOutsidePairwise value outside T →
      (T.regularSlots.map value).Pairwise Nat.Coprime := by
    intro h
    have hr : (T.regularSlots.map value ++ outside).Pairwise Nat.Coprime := by
      cases T with
      | leaf => exact h
      | node => exact h.1
    exact (List.pairwise_append.mp hr).1
  simp only [movingReducedResidueSupport, movingSquareLineSupport, Int.cast_natCast]
  tauto

noncomputable def movingReducedResidueWeight {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (a b : ℤ) (z : ℂ) : ℂ :=
  if movingReducedResidueSupport value outside T a b then z else 0

theorem movingSupportedWeight_reduced_residue {σ : Type*} (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR a b : ℕ) (M : ℤ) (z : ℂ) (hI : z ≠ 0 → T.Integral value XL XR)
    (hunit : movingAuxiliaryUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    movingSupportedWeight value outside T XL XR z =
      if XL.Coprime XR ∧
          XL.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) ∧
          XR.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) then
        movingReducedResidueWeight value outside T a b z else 0 := by
  by_cases hz : z = 0
  · simp [movingSupportedWeight, movingReducedResidueWeight, hz]
  · have hs := movingFullSupport_reduced_iff tier value hprime hdisjoint outside T hlevels hcoh hc
      hf hsmall hfmod XL XR (hI hz)
    rw [movingReducedResidueSupport_modEq value (fun i => (hprime i).ne_zero) outside T hf
      XL XR a b M hunit hsquare hL hR] at hs
    unfold movingSupportedWeight movingReducedResidueWeight
    rw [hs]
    split_ifs <;> simp_all

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap

theorem movingOriginalGiantWeight_reduced_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR a b M : ℕ)
    (hM : movingTopPeriod value (fun i => (hprime i).ne_zero) childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hunit : movingAuxiliaryUnitPeriod value outside T ∣ (M : ℤ))
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound hf (.prime false) (.prime true)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F E g Dq S ψ X lo hi φ G T t XL XR) =
      if XL.Coprime XR ∧
          XL.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) ∧
          XR.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) then
        movingReducedResidueWeight value outside T a b
          (movingResidueCoefficient q value F E g Dq S T nodes a b) *
            movingRealKernel value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  dsimp only
  have hvalue : ∀ i, value i ≠ 0 := fun i => (hprime i).ne_zero
  rw [movingSupportedWeight_reduced_residue tier value hprime hdisjoint outside T hlevels hcoh hc hf
    hsmall hfmod XL XR a b M _
    (movingOriginalGiantWeight_integral q value hvalue childBound pivotBound F E g Dq S
      ψ X lo hi φ G T t hT hf XL XR) hunit hsquare hL hR,
    movingOriginalGiantWeight_factor q value hvalue childBound pivotBound F E g hg Dq S
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf XL XR a b M hM hMq hL hR]
  split_ifs
  · unfold movingReducedResidueWeight
    split_ifs <;> simp
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingResidueGate_modEq (nodes : List MovingFormulaNode) (x y : Bool → ℤ) (M : ℕ)
    (hM : movingArithmeticPeriod nodes ∣ M) (hxy : ∀ i, x i ≡ y i [ZMOD M]) :
    movingResidueGate nodes x ↔ movingResidueGate nodes y := by
  apply forall₂_congr
  intro f hf
  apply and_congr_left
  intro _
  exact f.residueTests_modEq x y (fun i => (hxy i).of_dvd
    (by exact_mod_cast (movingArithmeticPeriod_dvd nodes f hf).trans hM))

theorem movingResidueCoefficient_modEq {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (a b c d M : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hMq : ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (a : ℤ) ≡ (c : ℤ) [ZMOD M]) (hR : (b : ℤ) ≡ (d : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
    movingResidueCoefficient q value F E g D S T nodes a b =
      movingResidueCoefficient q value F E g D S T nodes c d := by
  dsimp only
  have hgates := movingResidueGate_modEq _ (topGiantInput a b) (topGiantInput c d) M hM
    (by intro i; cases i; exact hL; exact hR)
  have hs : movingSpectatorResidue q value g D S T a b = movingSpectatorResidue q value g D S T c d := by
    apply Finset.prod_congr rfl
    intro i hi
    exact movingSignedSpectator_modEq value hvalue (g i) (D i) T hf a b c d
      (hL.of_dvd (hMq i hi)) (hR.of_dvd (hMq i hi))
  simp only [movingResidueCoefficient, movingResidueFlag, hgates, hs]

theorem movingReducedResidueWeight_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (a b c d : ℤ) (M : ℤ) (z w : ℂ)
    (hunit : movingAuxiliaryUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : a ≡ c [ZMOD M]) (hR : b ≡ d [ZMOD M]) (hz : z = w) :
    movingReducedResidueWeight value outside T a b z = movingReducedResidueWeight value outside T c d w := by
  simp only [movingReducedResidueWeight, hz,
    movingReducedResidueSupport_modEq value hvalue outside T hf a b c d M hunit hsquare hL hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap

theorem movingOriginalGiantWeight_reduced_pair_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ b, (T b).Follows (t b)) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hlevels : ∀ b, (T b).Levels tier) (hcoh : ∀ b, (T b).RegularCoherent)
    (hc : ∀ b, (T b).CompensationPrimeData value)
    (hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (R : ℕ) (hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = R)
    (XL XR a b M : ℕ)
    (hM : ∀ b, movingTopPeriod value (fun i => (hprime i).ne_zero) childBound pivotBound (T b) (hf b) ∣ M)
    (hMq : ∀ b, ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value (T b) ∣ (M : ℤ))
    (hunit : ∀ b, movingAuxiliaryUnitPeriod value outside (T b) ∣ (M : ℤ))
    (hsquare : ∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
    let c := fun side => movingReducedResidueWeight value outside (T side) a b
      (movingResidueCoefficient q value (F side) (E side) g (Dq side) S (T side) (nodes side) a b)
    movingSupportedWeight value outside (T false) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F false) (E false) g (Dq false) S
        ψ X lo hi φ G (T false) (t false) XL XR) *
      conj (movingSupportedWeight value outside (T true) XL XR
        (movingOriginalGiantWeight q value childBound pivotBound (F true) (E true) g (Dq true) S
          ψ X lo hi φ G (T true) (t true) XL XR)) =
      if XL.Coprime XR ∧ XL.Coprime R ∧ XR.Coprime R then (c false * conj (c true)) *
        movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  dsimp only
  rw [movingOriginalGiantWeight_reduced_factor q tier value hprime hdisjoint outside childBound pivotBound
    (F false) (E false) g hg (Dq false) S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    (T false) (t false) (hT false) (hlevels false) (hcoh false) (hc false) (hf false)
    (hsmall false) (hfmod false) XL XR a b M (hM false) (hMq false) (hunit false) (hsquare false) hL hR,
    movingOriginalGiantWeight_reduced_factor q tier value hprime hdisjoint outside childBound pivotBound
    (F true) (E true) g hg (Dq true) S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    (T true) (t true) (hT true) (hlevels true) (hcoh true) (hc true) (hf true)
    (hsmall true) (hfmod true) XL XR a b M (hM true) (hMq true) (hunit true) (hsquare true) hL hR]
  simp only [hregular]
  by_cases hp : XL.Coprime XR ∧ XL.Coprime R ∧ XR.Coprime R
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, map_mul, movingRealKernelPair]
    ring
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, map_zero, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ResidueIntervals.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

def reducedResidues (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun a => a.Coprime q)

theorem reducedResidues_card_le (q : ℕ) : (reducedResidues q).card ≤ q := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)

theorem prime_mod_mem_reducedResidues (q p : ℕ) (hq : 0 < q) (hp : p.Prime) (hqp : q < p) :
    p % q ∈ reducedResidues q := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hqp)
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact hc.symm

theorem sum_residue_indicator (q : ℕ) (S : Finset ℕ) (hS : ∀ a ∈ S, a < q)
    (p : ℕ) (hp : p % q ∈ S) (z : ℂ) :
    (∑ a ∈ S, if Nat.ModEq q p a then z else 0) = z := by
  rw [Finset.sum_eq_single (p % q)]
  · simp only [Nat.ModEq, Nat.mod_mod, ite_true]
  · intro a ha hne
    have hnot : ¬ Nat.ModEq q p a := by
      intro h
      have he : p % q = a := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hS a ha)] using h
      exact hne he.symm
    simp only [hnot, ite_false]
  · exact fun hn => (hn hp).elim

theorem complexPrimeInterval_residues (q : ℕ) (hq : 0 < q) (u v : ℝ)
    (hlarge : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, p.Prime → q < p)
    (f : ℝ → ℂ) :
    complexPrimeInterval 1 0 u v f =
      ∑ a ∈ reducedResidues q, complexPrimeInterval q a u v f := by
  unfold complexPrimeInterval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · simp only [hprime, true_and, Nat.modEq_one, ite_true]
    exact (sum_residue_indicator q (reducedResidues q)
      (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1) p
      (prime_mod_mem_reducedResidues q p hq hprime (hlarge p hp hprime)) _).symm
  · simp only [hprime, false_and, ite_false, Finset.sum_const_zero]

theorem complexIntegerInterval_residues (q : ℕ) (hq : 0 < q) (u v J : ℝ) (f : ℝ → ℂ) :
    complexIntegerInterval 1 0 u v J f =
      ∑ a ∈ Finset.range q, complexIntegerInterval q a u v J f := by
  unfold complexIntegerInterval integerResidueAtom
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Nat.modEq_one, ite_true, apply_ite, Complex.ofReal_zero, mul_zero]
  exact (sum_residue_indicator q (Finset.range q) (fun a ha => Finset.mem_range.mp ha) p
    (Finset.mem_range.mpr (Nat.mod_lt _ hq)) _).symm

theorem complexPrimeInterval_finset_sum {A : Type*} (S : Finset A)
    (q a : ℕ) (u v : ℝ) (f : A → ℝ → ℂ) :
    complexPrimeInterval q a u v (fun y => ∑ i ∈ S, f i y) =
      ∑ i ∈ S, complexPrimeInterval q a u v (f i) := by
  unfold complexPrimeInterval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp only [Finset.sum_mul, Finset.sum_const_zero]

theorem reciprocalPrimeInterval_le_exp (q a : ℕ) (u v : ℝ) :
    reciprocalPrimeInterval q a (Real.exp u) (Real.exp v) ≤ Real.exp (v - u) := by
  calc
    _ ≤ ∑ _p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, Real.exp (-u) := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs
      · have hp0 : (0 : ℝ) < p := (Real.exp_pos u).trans (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp).1)
        have hlog : Real.exp (-Real.log (p : ℝ)) = (p : ℝ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hp0]
        rw [← hlog]
        exact Real.exp_le_exp.mpr (neg_le_neg (log_mem_of_mem_exp_interval hp).1.le)
      · exact (Real.exp_pos _).le
    _ = ((⌊Real.exp v⌋₊ - ⌊Real.exp u⌋₊ : ℕ) : ℝ) * Real.exp (-u) := by simp
    _ ≤ Real.exp v * Real.exp (-u) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add, sub_eq_add_neg]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/PrimePairResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem finite_pair_comparison {A B : Type*} (S : Finset A) (T : Finset B)
    (F G : A → B → ℂ) (δ : ℝ) (h : ∀ a ∈ S, ∀ b ∈ T, ‖F a b - G a b‖ ≤ δ) :
    ‖(∑ a ∈ S, ∑ b ∈ T, F a b) - (∑ a ∈ S, ∑ b ∈ T, G a b)‖ ≤
      (S.card : ℝ) * T.card * δ := by
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ S, ‖∑ b ∈ T, (F a b - G a b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, δ := by
      apply Finset.sum_le_sum
      intro a ha
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => h a ha b hb)
    _ = _ := by simp; ring

theorem prime_pair_residue_factorization (q : ℕ) (hq : 0 < q) (u v r s : ℝ)
    (hu : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, p.Prime → q < p)
    (hr : ∀ p ∈ Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊, p.Prime → q < p)
    (F : ℕ → ℕ → ℂ) (c : ℕ → ℕ → ℂ) (H : ℝ → ℝ → ℂ)
    (hfactor : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊, p.Prime →
      ∀ t ∈ Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊, t.Prime →
      ∀ a ∈ reducedResidues q, ∀ b ∈ reducedResidues q,
      Nat.ModEq q p a → Nat.ModEq q t b →
      F p t = c a b * H (Real.log p) (Real.log t)) :
    complexPrimeInterval 1 0 r s (fun y => complexPrimeInterval 1 0 u v
      (fun x => F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) =
      ∑ b ∈ reducedResidues q, ∑ a ∈ reducedResidues q,
        complexPrimeInterval q b r s (fun y => complexPrimeInterval q a u v
          (fun x => c a b * H x y)) := by
  rw [complexPrimeInterval_residues q hq r s hr]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← complexPrimeInterval_finset_sum]
  apply complexPrimeInterval_congr
  intro t ht hprime htb
  have ht0 : (0 : ℝ) < t := by exact_mod_cast hprime.pos
  rw [Real.exp_log ht0, Nat.floor_natCast, complexPrimeInterval_residues q hq u v hu]
  apply Finset.sum_congr rfl
  intro a ha
  apply complexPrimeInterval_congr
  intro p hp hpp hpa
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  rw [Real.exp_log hp0, Nat.floor_natCast]
  exact hfactor p hp hpp t ht hprime a ha b hb hpa htb

theorem mixed_pair_residue_factorization (q : ℕ) (hq : 0 < q) (u v r s J : ℝ)
    (hr : ∀ p ∈ Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊, p.Prime → q < p)
    (F : ℕ → ℕ → ℂ) (c : ℕ → ℕ → ℂ) (H : ℝ → ℝ → ℂ)
    (hfactor : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      ∀ t ∈ Finset.Ioc ⌊Real.exp r⌋₊ ⌊Real.exp s⌋₊, t.Prime →
      ∀ a ∈ Finset.range q, ∀ b ∈ reducedResidues q,
      Nat.ModEq q p a → Nat.ModEq q t b →
      F p t = c a b * H (Real.log p) (Real.log t)) :
    complexPrimeInterval 1 0 r s (fun y => complexIntegerInterval 1 0 u v J
      (fun x => F ⌊Real.exp x⌋₊ ⌊Real.exp y⌋₊)) =
      ∑ b ∈ reducedResidues q, ∑ a ∈ Finset.range q,
        complexPrimeInterval q b r s (fun y => complexIntegerInterval q a u v J
          (fun x => c a b * H x y)) := by
  rw [complexPrimeInterval_residues q hq r s hr]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← complexPrimeInterval_finset_sum]
  apply complexPrimeInterval_congr
  intro t ht hprime htb
  have ht0 : (0 : ℝ) < t := by exact_mod_cast hprime.pos
  rw [Real.exp_log ht0, Nat.floor_natCast, complexIntegerInterval_residues q hq u v J]
  apply Finset.sum_congr rfl
  intro a ha
  apply complexIntegerInterval_congr
  intro p hp hpa
  have hp0 : (0 : ℝ) < p :=
    (Real.exp_pos u).trans (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp).1)
  rw [Real.exp_log hp0, Nat.floor_natCast]
  exact hfactor p hp t ht hprime a ha b hb hpa htb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingSeparatedSupport {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode)
    (R : ℤ) (x y : ℤ) : Prop :=
  movingRegularOutsidePairwise value outside T ∧ movingSquareLineSupport value T x y ∧
    (∀ f ∈ nodes, f.guard.frequencyBounds) ∧
      movingFrequencyGate value R T x y ∧ movingPrimeLineSupport value T x y

noncomputable def movingSeparatedResidueCoefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode) (R : ℤ) (x y : ℤ) : ℂ :=
  if movingSeparatedSupport value outside T nodes R x y then
    (∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T x y) * movingDataWeight F E T
  else 0

theorem movingSpectatorResidue_eq_modularProduct {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (hden : ∀ i ∈ S, T.ModularDenominators value (q i))
    (x y : ℤ) (hI : T.SignedIntegral value x y) :
    movingSpectatorResidue q value g D S T x y =
      ∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T x y := by
  apply Finset.prod_congr rfl
  intro i hi
  exact movingSignedSpectator_eq_modular value (q i) (g i) (D i) T (hden i hi) x y hI


theorem movingReducedResidueCoefficient_eq_separated {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p)
    (hg0 : ∀ i ∈ S, g i 0 = 0)
    {n : ℕ} (T : MovingSlotData σ n) (hlevels : T.Levels tier)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun f => IsCoprime f (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun f => (f : ZMod (value i)) ≠ 0))
    (R₀ : ℤ) (hR₀ : T.frequencyProduct ∣ R₀)
    (hsmallR : ∀ i, IsCoprime (value i : ℤ) R₀) (hdistinct : T.CompensationDistinct value)
    (hden : ∀ i ∈ S, T.ModularDenominators value (q i)) (a b : ℕ) :
    let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound hf (.prime false) (.prime true)
    movingReducedResidueWeight value outside T a b
        (movingResidueCoefficient q value F E g D S T nodes a b) =
      movingSeparatedResidueCoefficient q value outside F E g D S T nodes R₀ a b := by
  let hvalue := fun i => (hprime i).ne_zero
  let nodes := T.formulaNodes value hvalue childBound pivotBound hf (.prime false) (.prime true)
  let input := topGiantInput a b
  let z := ∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T (a : ℤ) (b : ℤ)
  have hL : (HistoryFormula.prime false).value (fun j => (input j : ℚ)) = (a : ℚ) := by
    simp [input, topGiantInput]
  have hR : (HistoryFormula.prime true).value (fun j => (input j : ℚ)) = (b : ℚ) := by
    simp [input, topGiantInput]
  have hbridge := moving_formula_residue_frequency_internal_iff tier value hprime hdisjoint
    R₀ hsmallR childBound pivotBound T hlevels hf hsmall hfmod hR₀ hdistinct
    (.prime false) (.prime true) input a b hL hR
  have hint := T.formulaNodes_signed_integral_iff value hvalue childBound pivotBound hf
    (.prime false) (.prime true) input a b hL hR
  have hspec (hI : T.SignedIntegral value a b) : movingSpectatorResidue q value g D S T a b = z :=
    movingSpectatorResidue_eq_modularProduct q value g D S T hden a b hI
  have hmask : movingReducedResidueWeight value outside T a b
        (movingResidueCoefficient q value F E g D S T nodes a b) =
      if movingReducedResidueSupport value outside T a b ∧ movingResidueGate nodes input then
        movingSpectatorResidue q value g D S T a b * movingDataWeight F E T else 0 := by
    change (if movingReducedResidueSupport value outside T a b then
      ((if movingResidueGate nodes input then 1 else 0) *
        movingSpectatorResidue q value g D S T a b) * movingDataWeight F E T else 0) = _
    by_cases ha : movingReducedResidueSupport value outside T a b <;>
      by_cases hb : movingResidueGate nodes input <;> simp [ha, hb]
  change movingReducedResidueWeight value outside T a b
      (movingResidueCoefficient q value F E g D S T nodes a b) = _
  rw [hmask]
  by_cases hold : movingReducedResidueSupport value outside T a b ∧ movingResidueGate nodes input
  · have haux := (movingSignedAuxiliaryUnits_split value outside T a b).mp hold.1.2.2
    have hs := hbridge.mp ⟨hold.2, haux.1⟩
    have hnew : movingSeparatedSupport value outside T nodes R₀ a b :=
      ⟨hold.1.1, hold.1.2.1, hs⟩
    have hI : T.SignedIntegral value a b := hint.mp (fun f hf =>
      (f.residueTests_iff input).mp (hold.2 f hf).1 |>.2)
    rw [ite_eq_left hold]
    change _ = if movingSeparatedSupport value outside T nodes R₀ a b then _ else 0
    rw [ite_eq_left hnew, hspec hI]
  · rw [ite_eq_right hold]
    unfold movingSeparatedResidueCoefficient
    by_cases hnew : movingSeparatedSupport value outside T nodes R₀ a b
    · rw [ite_eq_left hnew]
      have hs := (moving_frequency_internal_split tier value hprime hdisjoint R₀ hsmallR
        T hlevels hf hfmod hR₀ hdistinct a b).mp hnew.2.2.2
      have hres := (hbridge.mpr ⟨hnew.2.2.1, hnew.2.2.2⟩).1
      have hz : z = 0 := by
        by_contra hz
        have hout := movingModularSpectatorProduct_outside_units value q g D S hg0 outside hcover
          T hden a b hs.1 hz
        have haux := (movingSignedAuxiliaryUnits_split value outside T a b).mpr ⟨hs.2, hout⟩
        exact hold ⟨⟨hnew.1, hnew.2.1, haux⟩, hres⟩
      exact (show z * movingDataWeight F E T = 0 by rw [hz, zero_mul]).symm
    · rw [ite_eq_right hnew]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedPeriod.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingPrimeLineSupport_modEq {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (x y a b M : ℤ)
    (hprime : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i : ℤ) ∣ M)
    (hx : x ≡ a [ZMOD M]) (hy : y ≡ b [ZMOD M]) :
    movingPrimeLineSupport value T x y ↔ movingPrimeLineSupport value T a b := by
  apply forall₂_congr
  intro o ho
  apply forall₂_congr
  intro i hi
  have hL : (x : ZMod (value i)) = (a : ZMod (value i)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx.of_dvd (by exact_mod_cast hprime o ho i hi))
  have hR : (y : ZMod (value i)) = (b : ZMod (value i)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hy.of_dvd (by exact_mod_cast hprime o ho i hi))
  dsimp only
  rw [hL, hR]

theorem movingSeparatedSupport_modEq {σ : Type*} (value : σ → ℕ)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode)
    (R : ℤ) (hf : T.Frequencies (· ≠ 0)) (hR : T.frequencyProduct ∣ R)
    (x y a b M : ℤ) (hfrequency : R ^ (n + 1) ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hx : x ≡ a [ZMOD M]) (hy : y ≡ b [ZMOD M]) :
    movingSeparatedSupport value outside T nodes R x y ↔
      movingSeparatedSupport value outside T nodes R a b := by
  have hp : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i : ℤ) ∣ M := by
    intro o ho i hi
    exact (dvd_pow_self (value i : ℤ) (by decide : 2 ≠ 0)).trans (hsquare o ho i hi)
  unfold movingSeparatedSupport
  rw [movingSquareLineSupport_modEq value T x y a b M hsquare hx hy,
    movingFrequencyGate_modEq value R T hf hR x y a b (hx.of_dvd hfrequency) (hy.of_dvd hfrequency),
    movingPrimeLineSupport_modEq value T x y a b M hp hx hy]

theorem movingSeparatedResidueCoefficient_modEq {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : MovingSlotData σ n) (nodes : List MovingFormulaNode)
    (R : ℤ) (hf : T.Frequencies (· ≠ 0)) (hR : T.frequencyProduct ∣ R)
    (x y a b M : ℤ) (hfrequency : R ^ (n + 1) ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hspectator : ∀ i ∈ S, (q i : ℤ) ∣ M)
    (hx : x ≡ a [ZMOD M]) (hy : y ≡ b [ZMOD M]) :
    movingSeparatedResidueCoefficient q value outside F E g D S T nodes R x y =
      movingSeparatedResidueCoefficient q value outside F E g D S T nodes R a b := by
  have hs := movingSeparatedSupport_modEq value outside T nodes R hf hR x y a b M hfrequency hsquare hx hy
  have hprod : (∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T x y) =
      ∏ i ∈ S, movingModularSpectator value (q i) (g i) (D i) T a b := by
    apply Finset.prod_congr rfl
    intro i hi
    have hL : (x : ZMod (q i)) = (a : ZMod (q i)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hx.of_dvd (by exact_mod_cast hspectator i hi))
    have hR : (y : ZMod (q i)) = (b : ZMod (q i)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hy.of_dvd (by exact_mod_cast hspectator i hi))
    rw [hL, hR]
  simp only [movingSeparatedResidueCoefficient, hs, hprod]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap

theorem MovingSlotData.CompensationPrimeData.distinct {σ : Type*}
    {value : σ → ℕ} {n : ℕ} {T : MovingSlotData σ n}
    (h : T.CompensationPrimeData value) : T.CompensationDistinct value := by
  induction T with
  | leaf => trivial
  | node s CL CR U left right ihL ihR =>
    exact ⟨h.2.1, ihL h.2.2.2.1, ihR h.2.2.2.2⟩


theorem movingOriginalGiantWeight_separated_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg0 : ∀ i, g i 0 = 0)
    (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (R : ℤ) (hR : T.frequencyProduct ∣ R) (hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
    (hden : ∀ i ∈ S, T.ModularDenominators value (q i))
    (XL XR a b M : ℕ) (hfrequency : R ^ (n + 1) ∣ (M : ℤ))
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hspectator : ∀ i ∈ S, (q i : ℤ) ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hRight : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound hf (.prime false) (.prime true)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F E g Dq S ψ X lo hi φ G T t XL XR) =
      if XL.Coprime XR ∧
          XL.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) ∧
          XR.Coprime (MovingSlotReversal.naturalProduct value T.regularSlots) then
        movingSeparatedResidueCoefficient q value outside F E g Dq S T nodes R a b *
          movingRealKernel value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero)
    childBound pivotBound hf (.prime false) (.prime true)
  have he := movingOriginalGiantWeight_reduced_factor q tier value hprime hdisjoint outside
    childBound pivotBound F E g hg0 Dq S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    T t hT hlevels hcoh hc hf hsmall hfmod XL XR XL XR 0
    (dvd_zero _) (fun _ _ => dvd_zero _) (dvd_zero _) (fun _ _ _ _ => dvd_zero _)
    (Int.ModEq.refl _) (Int.ModEq.refl _)
  dsimp only at he ⊢
  have hcsep := movingReducedResidueCoefficient_eq_separated q tier value hprime hdisjoint outside
    childBound pivotBound F E g Dq S hcover (fun i _ => hg0 i) T hlevels hf hsmall hfmod
    R hR hsmallR hc.distinct hden XL XR
  have hperiod := movingSeparatedResidueCoefficient_modEq q value outside F E g Dq S T nodes R hf hR
    XL XR a b M hfrequency hsquare hspectator hL hRight
  rw [hcsep, hperiod] at he
  exact he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotRelabel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotReversal.map {σ τ : Type*} (f : σ → τ) (s : MovingSlotReversal σ) :
    MovingSlotReversal τ where
  left := s.left
  rootFrequency := s.rootFrequency
  leftFrequency := s.leftFrequency
  rightFrequency := s.rightFrequency
  leftSlots := s.leftSlots.map f
  rightSlots := s.rightSlots.map f
  compensationSlots := s.compensationSlots.map f

def MovingSlotData.map {σ τ : Type*} (f : σ → τ) :
    {n : ℕ} → MovingSlotData σ n → MovingSlotData τ n
  | _, .leaf s regular => .leaf s (regular.map f)
  | _, .node s CL CR u left right =>
      .node s (CL.map f) (CR.map f) (u.map f) (left.map f) (right.map f)

@[simp] theorem MovingSlotData.frequency_map {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (T : MovingSlotData σ n) : (T.map f).frequency = T.frequency := by
  cases T <;> rfl

theorem MovingSlotData.frequencies_map {σ τ : Type*} (f : σ → τ)
    (P : ℤ → Prop) {n : ℕ} (T : MovingSlotData σ n) :
    (T.map f).Frequencies P ↔ T.Frequencies P := by
  induction T with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.map, MovingSlotData.Frequencies, ihL, ihR]

theorem MovingSlotData.size_map {σ τ : Type*} (f : σ → τ)
    (d : ℕ) {n : ℕ} (T : MovingSlotData σ n) : (T.map f).SizeLE d ↔ T.SizeLE d := by
  induction T with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.map, MovingSlotData.SizeLE, List.length_map, ihL, ihR]

theorem MovingSlotData.levels_map {σ τ : Type*} (f : σ → τ) (tier : σ → ℕ) (tier' : τ → ℕ)
    (htier : ∀ i, tier' (f i) = tier i) {n : ℕ} (T : MovingSlotData σ n) :
    (T.map f).Levels tier' ↔ T.Levels tier := by
  induction T with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.map, MovingSlotData.Levels, List.forall_mem_map, htier, ihL, ihR]

theorem MovingSlotReversal.naturalProduct_map {σ τ : Type*}
    (f : σ → τ) (value : τ → ℕ) (slots : List σ) :
    naturalProduct value (slots.map f) = naturalProduct (value ∘ f) slots := by
  simp only [naturalProduct, List.map_map]

theorem MovingSlotReversal.modularPivot_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (q : ℕ) [Fact q.Prime] (s : MovingSlotReversal σ) (x y : ZMod q) :
    (s.map f).modularPivot value q x y = s.modularPivot (value ∘ f) q x y := by
  simp only [modularPivot, map, naturalProduct_map]

theorem MovingSlotData.step_map {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (s : ℤ) (CL CR u : List σ) (left right : MovingSlotData σ n) (b : Bool) :
    step s (CL.map f) (CR.map f) (u.map f) (left.map f) (right.map f) b =
      (step s CL CR u left right b).map f := by
  simp only [step, MovingSlotReversal.map, frequency_map]


theorem movingModularSpectator_map {σ τ : Type*} (f : σ → τ)
    (value : τ → ℕ) (q : ℕ) [Fact q.Prime] (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ZMod q) :
    movingModularSpectator value q g D (T.map f) x y =
      movingModularSpectator (value ∘ f) q g D T x y := by
  induction T generalizing x y with
  | leaf => simp only [MovingSlotData.map, movingModularSpectator, MovingSlotReversal.naturalProduct_map]
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.map, movingModularSpectator, MovingSlotData.step_map,
      MovingSlotReversal.modularPivot_map, ihL, ihR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampleMap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSampleSlots.map {A B : Type*} (f : A → B) :
    {n : ℕ} → MovingSampleSlots A n → MovingSampleSlots B n
  | _, .leaf => .leaf
  | n + 1, .node u l r =>
      .node (treeLeafMap (fun a : Fin 4 → A => f ∘ a) n u) (l.map f) (r.map f)

theorem flattenMovingSlots_map {A B : Type*} (f : A → B) (n : ℕ)
    (a : TreeLeafTuple (List A) n) :
    flattenMovingSlots n (treeLeafMap (List.map f) n a) = (flattenMovingSlots n a).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [treeLeafMap, flattenMovingSlots, List.map_append, ih]

theorem appendMovingSlotLeaves_map {A B : Type*} (f : A → B) (n : ℕ)
    (a b : TreeLeafTuple (List A) n) :
    treeLeafMap (List.map f) n (appendMovingSlotLeaves n a b) =
      appendMovingSlotLeaves n (treeLeafMap (List.map f) n a) (treeLeafMap (List.map f) n b) := by
  induction n with
  | zero => exact List.map_append
  | succ n ih => exact Prod.ext (ih a.1 b.1) (ih a.2 b.2)

theorem movingCompensationSlots_map {A B : Type*} (f : A → B) (n : ℕ)
    (a : TreeLeafTuple (Fin 4 → A) n) :
    movingCompensationSlots n (treeLeafMap (fun a : Fin 4 → A => f ∘ a) n a) =
      treeLeafMap (List.map f) n (movingCompensationSlots n a) := by
  induction n with
  | zero => exact List.map_ofFn.symm
  | succ n ih => exact Prod.ext (ih a.1) (ih a.2)

theorem buildMovingSlotData_map {A B : Type*} (f : A → B) (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List A) n) (a : MovingSampleSlots A n) :
    (buildMovingSlotData n t small bulk a).map f =
      buildMovingSlotData n t (treeLeafMap (List.map f) n small)
        (treeLeafMap (List.map f) n bulk) (a.map f) := by
  induction a with
  | leaf => exact congrArg (MovingSlotData.leaf t) List.map_append
  | node u l r hl hr =>
      simp only [buildMovingSlotData, MovingSlotData.map, MovingSampleSlots.map,
        treeLeafMap, movingCompensationSlots_map, flattenMovingSlots_map,
        List.map_append, hl, hr, appendMovingSlotLeaves_map]

theorem movingSampleCoordinates_map {A B : Type*} (f : A → B) {n : ℕ}
    (a : MovingSampleSlots A n) (i : MovingSampleIndex n) :
    movingSampleCoordinates B n (a.map f) i = f (movingSampleCoordinates A n a i) := by
  induction a with
  | leaf => exact Empty.elim i
  | @node n u l r hl hr =>
      rcases i with ⟨t, j⟩ | ⟨b, i⟩
      · exact congrFun (treeLeafTupleEquiv_map (fun a : Fin 4 → A => f ∘ a) n u t) j
      · cases b
        · exact hr i
        · exact hl i

theorem canonicalMovingSamples_map {A : Type*} (n : ℕ) (x : MovingSampleIndex n → A) :
    (canonicalMovingSamples n).map x = (movingSampleCoordinates A n).symm x := by
  apply (movingSampleCoordinates A n).injective
  funext i
  rw [movingSampleCoordinates_map, canonicalMovingSamples, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RealNodeSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotReversal.realCompositePivot {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (L R : ℝ) : ℝ :=
  ((s.leftFrequency : ℝ) * realSlotProduct value s.rightSlots * R -
    (s.rightFrequency : ℝ) * realSlotProduct value s.leftSlots * L) / s.rootFrequency

noncomputable def realValueNodeSupport {σ : Type*} (value : σ → ℝ)
    (childBound pivotBound : ℕ → ℕ) : {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → Prop
  | _, .leaf _ _, _, _ => True
  | n + 1, .node s CL CR u left right, L, R =>
      let step := MovingSlotData.step s CL CR u left right false
      let Q := step.realCompositePivot value L R
      let p := step.realValuePivot value L R
      1 ≤ Q ∧ Q ≤ pivotBound (n + 1) ∧
        ((2 * pivotBound (n + 1) * childBound (n + 1) + 1 : ℕ) : ℝ) ≤
          R * realSlotProduct value CR ∧
        realValueNodeSupport value childBound pivotBound left p L ∧
        realValueNodeSupport value childBound pivotBound right p R

theorem MovingSlotReversal.giantFormula_realEval {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℕ) (hs : s.rootFrequency ≠ 0)
    (hu : MovingSlotReversal.naturalProduct value s.compensationSlots ≠ 0)
    (L R : HistoryFormula Bool) (x : Bool → ℝ) :
    (s.giantFormula value hs hu L R).realEval x =
      s.realValuePivot (fun i => (value i : ℝ)) (L.realEval x) (R.realEval x) := by
  simp only [giantFormula, HistoryFormula.realEval_solve, HistoryFormula.realEval_product,
    HistoryFormula.realEval_external, Int.cast_mul, Int.cast_natCast, realValuePivot,
    realSlotProduct_nat]
  ring

theorem movingNodeGuard_realEval (CL CR : ℕ) (s v w : ℤ) (hs : s ≠ 0)
    (childBound pivotBound : ℕ) (L R : HistoryFormula Bool) (x : Bool → ℝ) :
    (movingNodeGuard CL CR s v w hs childBound pivotBound L R).archimedeanAt x ↔
      1 ≤ ((v : ℝ) * (CR : ℝ) * R.realEval x - (w : ℝ) * (CL : ℝ) * L.realEval x) / s ∧
      ((v : ℝ) * (CR : ℝ) * R.realEval x - (w : ℝ) * (CL : ℝ) * L.realEval x) / s ≤ pivotBound ∧
      ((2 * pivotBound * childBound + 1 : ℕ) : ℝ) ≤ R.realEval x * CR := by
  simp only [movingNodeGuard, wordTransferGuard, WordTransferGuard.archimedeanAt,
    HistoryFormula.realEval_bind, HistoryPivotStep.formula, wordTransferStep, movingNodeWord,
    HistoryFormula.realEval_solve, HistoryFormula.realEval_listProduct, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, HistoryFormula.realEval_prime, Bool.false_eq_true, ite_false,
    ite_true, HistoryFormula.realEval_product, HistoryFormula.realEval_external, Int.cast_natCast, mul_one]
  ring_nf

theorem realValueNodeSupport_nat {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (L R : HistoryFormula Bool) (x : Bool → ℝ) :
    movingArchimedeanGate (T.formulaNodes value hvalue childBound pivotBound hf L R) x ↔
      realValueNodeSupport (fun i => (value i : ℝ)) childBound pivotBound T (L.realEval x) (R.realEval x) := by
  induction T generalizing L R with
  | leaf => simp [MovingSlotData.formulaNodes, movingArchimedeanGate, realValueNodeSupport]
  | node s CL CR u left right ihL ihR =>
    simp only [MovingSlotData.formulaNodes, movingArchimedeanGate, List.forall_mem_cons,
      List.forall_mem_append, realValueNodeSupport]
    rw [show (∀ f ∈ left.formulaNodes value hvalue childBound pivotBound hf.2.1
          ((MovingSlotData.step s CL CR u left right false).giantFormula value hf.1
            (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) L R) L, f.guard.archimedeanAt x) ↔ _ from
      ihL hf.2.1 _ L,
      show (∀ f ∈ right.formulaNodes value hvalue childBound pivotBound hf.2.2
          ((MovingSlotData.step s CL CR u left right false).giantFormula value hf.1
            (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) L R) R, f.guard.archimedeanAt x) ↔ _ from
      ihR hf.2.2 _ R]
    rw [movingNodeGuard_realEval]
    simp only [MovingSlotReversal.giantFormula_realEval, MovingSlotReversal.realCompositePivot,
      MovingSlotData.step, realSlotProduct_nat]
    tauto

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkNodeSupportPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotReversal.bulkCompositePolynomial {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ) (L R : Polynomial ℝ) : Polynomial ℝ :=
  { s with compensationSlots := [] }.bulkPivotPolynomial value i L R

theorem MovingSlotReversal.bulkCompositePolynomial_eval {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ) (L R : Polynomial ℝ) (z : ℝ) :
    (s.bulkCompositePolynomial value i L R).eval z =
      s.realCompositePivot (Function.update value i z) (L.eval z) (R.eval z) := by
  rw [bulkCompositePolynomial, bulkPivotPolynomial_eval _ _ _ (by simp) L R z]
  simp only [realValuePivot, realCompositePivot, realSlotProduct, List.map_nil, List.prod_nil, mul_one]

theorem MovingSlotReversal.bulkCompositePolynomial_degree {σ : Type*}
    (s : MovingSlotReversal σ) (value : σ → ℝ) (i : σ) (L R : Polynomial ℝ)
    (d e : ℕ) (hs : s.lengthLE d) (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    (s.bulkCompositePolynomial value i L R).natDegree ≤ d + e :=
  bulkPivotPolynomial_degree _ value i L R d e ⟨hs.1, hs.2.1, by simp⟩ hL hR

noncomputable def MovingSlotData.bulkNodeSupportPolynomials {σ : Type*}
    (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ → List (Polynomial ℝ)
  | _, .leaf _ _, _, _ => []
  | n + 1, .node s CL CR u left right, L, R =>
      let step := MovingSlotData.step s CL CR u left right false
      let Q := step.bulkCompositePolynomial value i L R
      let p := step.bulkPivotPolynomial value i L R
      [Q - Polynomial.C 1, Polynomial.C (pivotBound (n + 1) : ℝ) - Q,
        R * bulkSlotProduct value i CR -
          Polynomial.C ((2 * pivotBound (n + 1) * childBound (n + 1) + 1 : ℕ) : ℝ)] ++
        (left.bulkNodeSupportPolynomials value i childBound pivotBound p L ++
          right.bulkNodeSupportPolynomials value i childBound pivotBound p R)

theorem MovingSlotData.bulkNodeSupportPolynomials_eval {σ : Type*}
    (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (z : ℝ) :
    (∀ P ∈ T.bulkNodeSupportPolynomials value i childBound pivotBound L R, 0 ≤ P.eval z) ↔
      realValueNodeSupport (Function.update value i z) childBound pivotBound T (L.eval z) (R.eval z) := by
  induction T generalizing L R with
  | leaf => simp [bulkNodeSupportPolynomials, realValueNodeSupport]
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_eval
      value i hT.1 L R z
    simp only [bulkNodeSupportPolynomials, List.forall_mem_append, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, bulkSlotProduct_eval,
      MovingSlotReversal.bulkCompositePolynomial_eval,
      ihL hT.2.1, ihR hT.2.2, hp, realValueNodeSupport, sub_nonneg]
    tauto

theorem MovingSlotData.bulkNodeSupportPolynomials_length {σ : Type*}
    (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) :
    (T.bulkNodeSupportPolynomials value i childBound pivotBound L R).length = 3 * (2 ^ n - 1) := by
  induction T generalizing L R with
  | leaf => rfl
  | @node n s CL CR u left right ihL ihR =>
    simp only [bulkNodeSupportPolynomials, List.length_append, List.length_cons,
      List.length_nil, ihL, ihR, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega


theorem MovingSlotData.bulkNodeSupportPolynomials_degree {σ : Type*}
    (value : σ → ℝ) (i : σ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (d e : ℕ)
    (hsize : T.SizeLE d) (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    ∀ P ∈ T.bulkNodeSupportPolynomials value i childBound pivotBound L R, P.natDegree ≤ n * d + e := by
  induction T generalizing L R e with
  | leaf => simp [bulkNodeSupportPolynomials]
  | @node n s CL CR u left right ihL ihR =>
    have hs : (MovingSlotData.step s CL CR u left right false).lengthLE d :=
      ⟨hsize.2.1, hsize.1, hsize.2.2.1⟩
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_degree
      value i L R d e hs hL hR
    have hQ := (MovingSlotData.step s CL CR u left right false).bulkCompositePolynomial_degree
      value i L R d e hs hL hR
    have hLR := Polynomial.natDegree_mul_le (p := R) (q := bulkSlotProduct value i CR)
    have hCR := (bulkSlotProduct_degree value i CR).trans hsize.2.1
    have hLe : L.natDegree ≤ d + e := hL.trans (Nat.le_add_left _ _)
    have hRe : R.natDegree ≤ d + e := hR.trans (Nat.le_add_left _ _)
    have hn : n * d + (d + e) = (n + 1) * d + e := by ring
    intro P hP
    simp only [bulkNodeSupportPolynomials, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hP
    rcases hP with (rfl | rfl | rfl) | hP | hP
    · have hd := Polynomial.natDegree_sub_le
        ((MovingSlotData.step s CL CR u left right false).bulkCompositePolynomial value i L R) (Polynomial.C 1)
      simp only [Polynomial.natDegree_C, max_zero] at hd
      exact hd.trans (hQ.trans (by omega))
    · have hd := Polynomial.natDegree_sub_le (Polynomial.C (pivotBound (n + 1) : ℝ))
        ((MovingSlotData.step s CL CR u left right false).bulkCompositePolynomial value i L R)
      simp only [Polynomial.natDegree_C, zero_max] at hd
      exact hd.trans (hQ.trans (by omega))
    · have hd := Polynomial.natDegree_sub_le (R * bulkSlotProduct value i CR)
        (Polynomial.C ((2 * pivotBound (n + 1) * childBound (n + 1) + 1 : ℕ) : ℝ))
      simp only [Polynomial.natDegree_C, max_zero] at hd
      exact hd.trans (hLR.trans (by omega))
    · simpa only [hn] using ihL _ _ (d + e) hsize.2.2.2.1 hp hLe P hP
    · simpa only [hn] using ihR _ _ (d + e) hsize.2.2.2.2 hp hRe P hP

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogSliceComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap BoundedContinuousFunction

noncomputable def bulkSmoothComparisonBudget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r : ℕ) (B D : ℝ) : ℝ :=
  (((2 ^ n + (2 ^ n - 1)) * (2 * (n * d) + r) + 1 : ℕ) : ℝ) *
    (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1))

noncomputable def bulkPrimeErrorFactor (P : PublishedProgressionInput) (Q : ℕ) (u : ℝ) : ℝ :=
  18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
    Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)


theorem PublishedProgressionInput.bulk_log_slice_comparison
    (P : PublishedProgressionInput) {σ : Type*} [Fintype σ]
    (base : σ → ℝ) (S : Finset σ) {n : ℕ} (T : MovingSlotData σ n)
    (i : σ) (hiS : i ∈ S) (hT : T.CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r : ℕ) (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (L R : ℝ) (f : (σ → ℝ) →ᵇ ℂ)
    (hf : ∀ x, f x = realValueSmoothWeight (bulkLogValues base S x) T ψ X lo hi hlo hhi φ G L R)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let _ := finite_primeGiantMeasure P Q q a u v (by linarith : 0 < u)
    ‖coordinateAverage (primeLogCellMeasure q a u v) i f -
      coordinateAverage (primeGiantMeasure P Q q a u v) i f‖ ≤
        bulkSmoothComparisonBudget ψ V lo hi n d r B D * bulkPrimeErrorFactor P Q u := by
  let _ := finite_primeGiantMeasure P Q q a u v (by linarith : 0 < u)
  have hpoint (x : σ → ℝ) :
      ‖coordinateAverage (primeLogCellMeasure q a u v) i f x -
        coordinateAverage (primeGiantMeasure P Q q a u v) i f x‖ ≤
          bulkSmoothComparisonBudget ψ V lo hi n d r B D * bulkPrimeErrorFactor P Q u := by
    let value := bulkLogValues base S x
    have hprime : coordinateAverage (primeLogCellMeasure q a u v) i f x =
        realBulkPrimeSmoothSum value i T (Polynomial.C L) (Polynomial.C R)
          ψ X lo hi hlo hhi φ G q a u v := by
      rw [coordinateAverage_apply]
      change (∫ t, coordinateSlice f i x t ∂primeLogCellMeasure q a u v) = _
      rw [primeLogCellMeasure_integral]
      unfold realBulkPrimeSmoothSum
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 : (0 : ℝ) < p := by
        have hpprime : p.Prime := (Finset.mem_filter.mp hp).2.1
        exact_mod_cast hpprime.pos
      change f (Function.update x i (Real.log p)) * _ = _
      rw [hf, bulkLogValues_update base S x i hiS, Real.exp_log hp0]
      simp only [Polynomial.eval_C, value]
    have hpage : coordinateAverage (primeGiantMeasure P Q q a u v) i f x =
        ∫ y in Set.Ioc u v,
          smoothPolynomialWeight (bulkSmoothFactors value i T (Polynomial.C L) (Polynomial.C R)
            ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) (Real.exp y) *
              (selectedPrimeLogDensity P Q q a y : ℂ) := by
      rw [coordinateAverage_apply, primeGiantMeasure_integral P Q q a u v (by linarith)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y _
      dsimp only
      rw [hf, bulkLogValues_update base S x i hiS,
        bulkSmoothFactors_value value i T hT _ _ ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
      simp only [Polynomial.eval_C, value]
    rw [hprime, hpage]
    have h := P.real_bulk_prime_comparison value i T hT (Polynomial.C L) (Polynomial.C R)
      ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout d r 0 hsize hregular
      (by simp) (by simp) hQ hq hqQ ha u v hu huv hshort
    simpa only [bulkSmoothComparisonBudget, bulkPrimeErrorFactor,
      MovingSlotData.bulkNodePolynomials_length, add_zero] using h
  have hnonneg := (norm_nonneg _).trans (hpoint (fun _ => 0))
  exact (BoundedContinuousFunction.norm_le hnonneg).mpr hpoint

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPairPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def realValueSmoothPair {σ : Type*} (value : σ → ℝ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) : ℂ :=
  realValueSmoothWeight value (T false) ψ X lo hi hlo hhi φ G L R *
    conj (realValueSmoothWeight value (T true) ψ X lo hi hlo hhi φ G L R)

noncomputable def bulkPairComparisonBudget (ψ : 𝓢(ℝ, ℂ)) (V lo hi : ℝ)
    (n d r e : ℕ) (B D : ℝ) : ℝ :=
  ((2 * ((2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)) + 1 : ℕ) : ℝ) *
    (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) ^ 2


theorem PublishedProgressionInput.bulk_pair_prime_comparison (P : PublishedProgressionInput)
    {σ : Type*} (value : σ → ℝ) (i : σ) {n : ℕ} (T : Bool → MovingSlotData σ n)
    (hT : ∀ b, (T b).CompensationAbsent i) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : ∀ b, (T b).Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r e : ℕ) (hsize : ∀ b, (T b).SizeLE d) (hregular : ∀ b, (T b).RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let H := fun y => realValueSmoothPair (Function.update value i (Real.exp y)) T
      ψ X lo hi hlo hhi φ G (L.eval (Real.exp y)) (R.eval (Real.exp y))
    ‖complexPrimeInterval q a u v H -
      ∫ y in Set.Ioc u v, H y * (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
        bulkPairComparisonBudget ψ V lo hi n d r e B D * bulkPrimeErrorFactor P Q u := by
  dsimp only
  let F (b : Bool) := bulkSmoothFactors value i (T b) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let W := movingFourierVariationBudget ψ V lo hi n *
    (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)
  let K := (2 ^ n + (2 ^ n - 1)) * (2 * (n * d + e) + r)
  obtain ⟨S, hS, hrS⟩ := bulkSmoothFactors_root_cuts value i (T false) L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e (hsize false) (hregular false) hL hR
  obtain ⟨U, hU, hrU⟩ := bulkSmoothFactors_root_cuts value i (T true) L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e (hsize true) (hregular true) hL hR
  have hcard : (S ∪ U).card + 1 ≤ 2 * K + 1 := by
    simp only [MovingSlotData.bulkNodePolynomials_length] at hS hU
    have hc := Finset.card_union_le S U
    dsimp only [K]
    omega
  have hbudget : smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) ≤ W ^ 2 := by
    rw [pairedPolynomialFactors_budget, pow_two]
    have h0 := bulkSmoothFactors_budget value i (T false) L R ψ X lo hi V hlo hhi
      (hV false) φ G B D hB hD hφ hlip
    have h1 := bulkSmoothFactors_budget value i (T true) L R ψ X lo hi V hlo hhi
      (hV true) φ G B D hB hD hφ hlip
    exact mul_le_mul h0 h1 (smoothPolynomialBudget_nonneg _) ((smoothPolynomialBudget_nonneg _).trans h0)
  have he (z : ℝ) : smoothPolynomialWeight (pairedPolynomialFactors (F false) (F true)) z =
      realValueSmoothPair (Function.update value i z) T ψ X lo hi hlo hhi φ G (L.eval z) (R.eval z) := by
    rw [pairedPolynomialFactors_weight]
    exact congrArg₂ (fun a b => a * conj b)
      (bulkSmoothFactors_value value i (T false) (hT false) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z)
      (bulkSmoothFactors_value value i (T true) (hT true) L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z)
  have h := P.smooth_prime_all_roots hQ hq hqQ ha u v hu huv hshort
    (pairedPolynomialFactors (F false) (F true)) (S ∪ U)
    (pairedPolynomialFactors_roots (F false) (F true) S U hrS hrU)
  simp only [he] at h
  apply h.trans
  change ((S ∪ U).card + 1 : ℕ) * smoothPolynomialBudget (pairedPolynomialFactors (F false) (F true)) *
      bulkPrimeErrorFactor P Q u ≤ ((2 * K + 1 : ℕ) : ℝ) * W ^ 2 * bulkPrimeErrorFactor P Q u
  apply mul_le_mul_of_nonneg_right _ (by
    dsimp only [bulkPrimeErrorFactor]
    have := P.errorConstant_nonneg
    positivity)
  exact mul_le_mul (by exact_mod_cast hcard) hbudget (smoothPolynomialBudget_nonneg _) (by positivity)

end Ostmann

end OAI

end
