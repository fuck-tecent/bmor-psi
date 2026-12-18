import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingCoprimePeriods
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkPairPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageResidueReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def movingReducedPairModulusBase {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) : ℕ :=
  ∏ b : Bool, movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S *
    (movingAuxiliaryUnitPeriod value outside (T b)).natAbs

noncomputable def movingReducedPairModulus {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) : ℕ :=
  (movingReducedPairModulusBase value hvalue outside childBound pivotBound T hf q S) ^ 2

theorem movingReducedPairModulus_components {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) (b : Bool) :
    movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S ∣
      movingReducedPairModulusBase value hvalue outside childBound pivotBound T hf q S ∧
    (movingAuxiliaryUnitPeriod value outside (T b)).natAbs ∣
      movingReducedPairModulusBase value hvalue outside childBound pivotBound T hf q S := by
  have h := Finset.dvd_prod_of_mem
    (fun b => movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S *
      (movingAuxiliaryUnitPeriod value outside (T b)).natAbs) (Finset.mem_univ b)
  exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩

theorem movingReducedPairModulus_pos {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (hout : outside.prod ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) (hq : ∀ i ∈ S, 0 < q i) :
    0 < movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S := by
  apply pow_pos
  apply Finset.prod_pos
  intro b _
  exact Nat.mul_pos (movingSpectatorModulus_pos value hvalue childBound pivotBound (T b) (hf b) q S hq)
    (Int.natAbs_pos.mpr ((ne_zero_of_dvd_ne_zero (movingGiantUnitPeriod_ne_zero value hvalue outside hout (T b) (hf b)) (movingAuxiliaryUnitPeriod_dvd_full value outside (T b)))))


theorem movingReducedPairModulus_tests {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) :
    let M := movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S
    (∀ b, movingTopPeriod value hvalue childBound pivotBound (T b) (hf b) ∣ M) ∧
    (∀ b, ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value (T b) ∣ (M : ℤ)) ∧
    (∀ b, movingAuxiliaryUnitPeriod value outside (T b) ∣ (M : ℤ)) ∧
    (∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ)) := by
  let N := movingReducedPairModulusBase value hvalue outside childBound pivotBound T hf q S
  have hN : N ∣ N ^ 2 := ⟨N, pow_two N⟩
  have hc := movingReducedPairModulus_components value hvalue outside childBound pivotBound T hf q S
  have hs (b : Bool) : movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S ∣ N ^ 2 :=
    (hc b).1.trans hN
  refine ⟨fun b => (movingTopPeriod_dvd_spectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S).trans (hs b),
    fun b i hi => ?_, fun b => ?_, fun b o ho i hi => ?_⟩
  · exact (spectator_dvd_movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S i hi).trans
      (by exact_mod_cast hs b)
  · exact (Int.dvd_natAbs.mpr (dvd_refl (movingAuxiliaryUnitPeriod value outside (T b)))).trans
      (by exact_mod_cast (hc b).2.trans hN)
  · have hd : value i ∣ (movingSpectatorDenominator value (T b)).natAbs := by
      exact_mod_cast Int.dvd_natAbs.mpr ((T b).compensation_dvd_spectatorDenominator value o ho i hi)
    have hds : (movingSpectatorDenominator value (T b)).natAbs ∣
        movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S := by
      refine ⟨movingTopPeriod value hvalue childBound pivotBound (T b) (hf b) * ∏ j ∈ S, q j, ?_⟩
      simp only [movingSpectatorModulus]
      ring
    have hpow := pow_dvd_pow_of_dvd (hd.trans (hds.trans (hc b).1)) 2
    exact_mod_cast hpow

theorem movingReducedPairModulus_dvd_full {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) :
    movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S ∣
      movingFullPairModulus value hvalue outside childBound pivotBound T hf q S := by
  apply pow_dvd_pow_of_dvd
  apply Finset.prod_dvd_prod_of_dvd
  intro b _
  exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr
    (movingAuxiliaryUnitPeriod_dvd_full value outside (T b)))


theorem movingReducedPairModulus_coprime {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) (r : ℕ)
    (hfreq : ∀ b, (T b).Frequencies (fun s => r.Coprime s.natAbs))
    (haux : ∀ b, r.Coprime (movingAuxiliaryUnitPeriod value outside (T b)).natAbs)
    (hq : ∀ i ∈ S, r.Coprime (q i)) :
    r.Coprime (movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S) := by
  apply Nat.Coprime.pow_right
  apply Nat.coprime_prod_right_iff.mpr
  intro b _
  have ht := movingTopPeriod_coprime_of_auxiliary value hvalue outside childBound pivotBound
    (T b) (hf b) r (hfreq b) (haux b)
  have hd := (haux b).of_dvd_right (Int.natAbs_dvd_natAbs.mpr
    (movingSpectatorDenominator_dvd_auxiliary value outside (T b)))
  exact (((ht.mul_right hd).mul_right (Nat.coprime_prod_right_iff.mpr hq)).mul_right (haux b))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedOuterFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap

noncomputable def movingReducedPairResidueCoefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (a b : ℕ) : ℂ :=
  movingReducedResidueWeight value outside (T false) a b
      (movingResidueCoefficient q value (F false) (E false) g (Dq false) S (T false) (nodes false) a b) *
    conj (movingReducedResidueWeight value outside (T true) a b
      (movingResidueCoefficient q value (F true) (E true) g (Dq true) S (T true) (nodes true) a b))

theorem movingOriginalSupportedOuterPair_reduced_factor {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ b, (T b).Follows (t b)) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hlevels : ∀ b, (T b).Levels tier) (hcoh : ∀ b, (T b).RegularCoherent)
    (hc : ∀ b, (T b).CompensationPrimeData value)
    (hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (R : ℕ) (hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = R)
    (XL XR : ℕ) :
    let hv := fun i => (hprime i).ne_zero
    let M := movingReducedPairModulus value hv outside childBound pivotBound T hf q S
    let nodes := fun b => (T b).formulaNodes value hv childBound pivotBound (hf b) (.prime false) (.prime true)
    let c := movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes
    movingOriginalSupportedOuterPair q value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        Jleft Jright diagonal T t XL XR =
      if XL.Coprime XR ∧ XL.Coprime R ∧ XR.Coprime R then c (XL % M) (XR % M) *
        movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal XL XR else 0 := by
  dsimp only
  let hv := fun i => (hprime i).ne_zero
  let M := movingReducedPairModulus value hv outside childBound pivotBound T hf q S
  have ht := movingReducedPairModulus_tests value hv outside childBound pivotBound T hf q S
  have h := movingOriginalGiantWeight_reduced_pair_factor q tier value hprime hdisjoint outside childBound pivotBound
    F E g hg Dq S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf hlevels hcoh hc hsmall hfmod
    R hregular XL XR (XL % M) (XR % M) M ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XL M).symm)
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq XR M).symm)
  dsimp only [movingOriginalSupportedOuterPair]
  rw [h]
  by_cases hp : XL.Coprime XR ∧ XL.Coprime R ∧ XR.Coprime R
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact mul_assoc _ _ _
  · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]

theorem movingOriginalSupportedReducedRegular_factor {σ I J : Type*} [Fintype J] (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Jleft Jright B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (diagonal : Bool)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (t : Bool → FrequencyTree ℤ n)
    (hT : ∀ b, (T b).Follows (t b)) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (hlevels : ∀ b, (T b).Levels tier) (hcoh : ∀ b, (T b).RegularCoherent)
    (hc : ∀ b, (T b).CompensationPrimeData value)
    (hsmall : ∀ b i, (T b).Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ b i, (T b).Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (reg : J → ℕ) [∀ i, Fact (reg i).Prime]
    (hregular : ∀ b, MovingSlotReversal.naturalProduct value (T b).regularSlots = ∏ i, reg i)
    (active : J → Bool) (s : ℤ) (other : ∀ i, ZMod (reg i)) (greg : ∀ i, ZMod (reg i) → ℂ)
    (XL XR : ℕ) :
    let hv := fun i => (hprime i).ne_zero
    let M := movingReducedPairModulus value hv outside childBound pivotBound T hf q S
    let nodes := fun b => (T b).formulaNodes value hv childBound pivotBound (hf b) (.prime false) (.prime true)
    let c := movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes
    movingOriginalSupportedOuterPair q value outside childBound pivotBound F E g Dq S ψ X lo hi φ G
        Jleft Jright diagonal T t XL XR *
        (naturalRegularMultiplier reg active s other greg XL XR : ℂ) =
      if XL.Coprime XR then
        (c (XL % M) (XR % M) * (guardedRegularMultiplier reg active s other greg XL XR : ℂ)) *
        movingOuterKernel value T nodes ψ X lo hi hlo hhi φ G Jleft Jright diagonal XL XR else 0 := by
  dsimp only
  apply multiply_regular_after_support reg active s other greg XL XR
  exact movingOriginalSupportedOuterPair_reduced_factor q tier value hprime hdisjoint outside childBound pivotBound
    F E g hg Dq S ψ X lo hi hlo hhi φ G Jleft Jright B D hB hD hφ hlip hout diagonal
    T t hT hf hlevels hcoh hc hsmall hfmod (∏ i, reg i) hregular XL XR

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingReducedCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate

theorem crtSplitExternalEquiv_snd (c r : ℕ) (hcop : c.Coprime r)
    (z : ZMod (c * r) × (ZMod (c * r))ˣ) :
    (crtSplitExternalEquiv c r hcop z).2 = externalResidueReduction (dvd_mul_left r c) z := by
  have he (a : ZMod (c * r)) : (ZMod.chineseRemainder hcop a).2 =
      ZMod.castHom (dvd_mul_left r c) (ZMod r) a :=
    RingHom.congr_fun (Subsingleton.elim
      ((RingHom.snd (ZMod c) (ZMod r)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (ZMod.castHom (dvd_mul_left r c) (ZMod r))) a
  apply Prod.ext
  · exact he z.1
  · apply Units.ext
    exact he (z.2 : ZMod (c * r))

theorem movingReducedPairResidueCoefficient_modEq {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (a b c d : ℕ)
    (hL : (a : ℤ) ≡ (c : ℤ) [ZMOD movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S])
    (hR : (b : ℤ) ≡ (d : ℤ) [ZMOD movingReducedPairModulus value hvalue outside childBound pivotBound T hf q S]) :
    let nodes := fun b => (T b).formulaNodes value hvalue childBound pivotBound (hf b) (.prime false) (.prime true)
    movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes a b =
      movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes c d := by
  dsimp only
  have ht := movingReducedPairModulus_tests value hvalue outside childBound pivotBound T hf q S
  have he (side : Bool) := movingReducedResidueWeight_modEq value hvalue outside (T side) (hf side)
    a b c d _ _ _ (ht.2.2.1 side) (ht.2.2.2 side) hL hR
    (movingResidueCoefficient_modEq q value hvalue childBound pivotBound (F side) (E side)
      g (Dq side) S (T side) (hf side) a b c d _ (ht.1 side) (ht.2.1 side) hL hR)
  exact congrArg₂ (fun x y : ℂ => x * conj y) (he false) (he true)


theorem periodic_coefficient_crt (C : ℕ → ℕ → ℂ) (c r : ℕ) [NeZero r] [NeZero (c * r)]
    (hcop : c.Coprime r)
    (hC : ∀ a b d e, Nat.ModEq r a d → Nat.ModEq r b e → C a b = C d e)
    (z : ZMod (c * r) × (ZMod (c * r))ˣ) :
    C z.1.val (z.2 : ZMod (c * r)).val =
      C (crtSplitExternalEquiv c r hcop z).2.1.val
        ((crtSplitExternalEquiv c r hcop z).2.2 : ZMod r).val := by
  rw [crtSplitExternalEquiv_snd]
  apply hC
  · exact nat_modEq_castHom_val (dvd_mul_left r c) z.1
  · exact nat_modEq_castHom_val (dvd_mul_left r c) (z.2 : ZMod (c * r))


theorem periodic_coefficient_regular_average {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)] [NeZero (∏ i, p i)]
    (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (r : ℕ) [NeZero r] [NeZero ((∏ i, p i) * r)] (hcop : (∏ i, p i).Coprime r)
    (active : I → Bool) (s : ℤ) (other : ∀ i, ZMod (p i))
    (hs : ∀ i, (s : ZMod (p i)) ≠ 0) (ho : ∀ i, other i ≠ 0)
    (g : ∀ i, ZMod (p i) → ℂ) (hg : ∀ i, g i 0 = 0)
    (henergy : ∀ i, (∑ x : ZMod (p i), ‖g i x‖ ^ 2) = p i)
    (C : ℕ → ℕ → ℂ)
    (hC : ∀ a b d e, Nat.ModEq r a d → Nat.ModEq r b e → C a b = C d e) :
    (Fintype.card (ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ) : ℂ)⁻¹ *
      (∑ z : ZMod ((∏ i, p i) * r) × (ZMod ((∏ i, p i) * r))ˣ, (guardedRegularMultiplier p active s other g z.1.val
        (z.2 : ZMod ((∏ i, p i) * r)).val : ℂ) * C z.1.val (z.2 : ZMod ((∏ i, p i) * r)).val) =
      ((∏ i, if active i then (1 : ℝ) else 1 - (p i : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Fintype.card (ZMod r × (ZMod r)ˣ) : ℂ)⁻¹ * ∑ z : ZMod r × (ZMod r)ˣ, C z.1.val (z.2 : ZMod r).val) := by
  simp_rw [periodic_coefficient_crt C (∏ i, p i) r hcop hC]
  exact guardedRegularMultiplier_average p hc r hcop active s other hs ho g hg henergy
    (fun z => C z.1.val (z.2 : ZMod r).val)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSeparatedPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

noncomputable def movingSeparatedPairResidueCoefficient {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (a b : ℕ) : ℂ :=
  movingSeparatedResidueCoefficient q value outside (F false) (E false) g (Dq false) S
      (T false) (nodes false) R a b *
    conj (movingSeparatedResidueCoefficient q value outside (F true) (E true) g (Dq true) S
      (T true) (nodes true) R a b)

theorem movingSeparatedPairResidueCoefficient_modEq {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (outside : List ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (nodes : Bool → List MovingFormulaNode)
    (R : ℤ) (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hR : ∀ side, (T side).frequencyProduct ∣ R)
    (a b c d : ℕ) (M : ℤ) (hfrequency : R ^ (n + 1) ∣ M)
    (hsquare : ∀ side, ∀ o ∈ (T side).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hspectator : ∀ i ∈ S, (q i : ℤ) ∣ M)
    (hL : (a : ℤ) ≡ (c : ℤ) [ZMOD M]) (hRight : (b : ℤ) ≡ (d : ℤ) [ZMOD M]) :
    movingSeparatedPairResidueCoefficient q value outside F E g Dq S T nodes R a b =
      movingSeparatedPairResidueCoefficient q value outside F E g Dq S T nodes R c d := by
  have he (side : Bool) := movingSeparatedResidueCoefficient_modEq q value outside
    (F side) (E side) g (Dq side) S (T side) (nodes side) R (hf side) (hR side)
    a b c d M hfrequency (hsquare side) hspectator hL hRight
  unfold movingSeparatedPairResidueCoefficient
  rw [he false, he true]

theorem movingReducedPairResidueCoefficient_eq_separated {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    (F : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : Bool → {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : Bool → ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (hcover : ∀ p ∈ outside, ∃ i ∈ S, q i = p) (hg0 : ∀ i ∈ S, g i 0 = 0)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (hf : ∀ side, (T side).Frequencies (· ≠ 0))
    (hsmall : ∀ side i, (T side).Frequencies (fun f => IsCoprime f (value i : ℤ)))
    (hfmod : ∀ side i, (T side).Frequencies (fun f => (f : ZMod (value i)) ≠ 0))
    (R : ℤ) (hR : ∀ side, (T side).frequencyProduct ∣ R)
    (hsmallR : ∀ i, IsCoprime (value i : ℤ) R)
    (hdistinct : ∀ side, (T side).CompensationDistinct value)
    (hden : ∀ side i, i ∈ S → (T side).ModularDenominators value (q i)) (a b : ℕ) :
    let nodes := fun side => (T side).formulaNodes value (fun i => (hprime i).ne_zero)
      childBound pivotBound (hf side) (.prime false) (.prime true)
    movingReducedPairResidueCoefficient q value outside F E g Dq S T nodes a b =
      movingSeparatedPairResidueCoefficient q value outside F E g Dq S T nodes R a b := by
  have he (side : Bool) := movingReducedResidueCoefficient_eq_separated q tier value hprime hdisjoint
    outside childBound pivotBound (F side) (E side) g (Dq side) S hcover hg0 (T side)
    (hlevels side) (hf side) (hsmall side) (hfmod side) R (hR side) hsmallR (hdistinct side)
    (hden side) a b
  dsimp only
  unfold movingReducedPairResidueCoefficient movingSeparatedPairResidueCoefficient
  rw [he false, he true]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalLocalFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


noncomputable def movingInternalLocalSupport {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (p : ℕ) (x y : ZMod (p ^ 2)) : Prop :=
  ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, value i = p →
    let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
    let z := φ (movingSlotLine o.path o.current).a * x +
      φ (movingSlotLine o.path o.current).b * y
    squareReduction p z = 0 ∧ z ≠ 0

theorem movingInternalLocalSupport_iff {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (P : Finset ℕ)
    (hcover : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, value i ∈ P)
    (x y : ℤ) :
    (∀ p ∈ P, movingInternalLocalSupport value T p x y) ↔
      movingPrimeLineSupport value T x y ∧ movingSquareLineSupport value T x y := by
  have he (p : ℕ) (o : MovingSlotOccurrence σ) :
      squareReduction p
          (MovingSlotReversal.naturalReduction (p ^ 2) value (movingSlotLine o.path o.current).a *
            (x : ZMod (p ^ 2)) +
           MovingSlotReversal.naturalReduction (p ^ 2) value (movingSlotLine o.path o.current).b *
            (y : ZMod (p ^ 2))) =
        MovingSlotReversal.naturalReduction p value (movingSlotLine o.path o.current).a *
            (x : ZMod p) +
          MovingSlotReversal.naturalReduction p value (movingSlotLine o.path o.current).b *
            (y : ZMod p) := by
    simp
  constructor
  · intro h
    constructor
    · intro o ho i hi
      have hz := (h (value i) (hcover o ho i hi) o ho i hi rfl).1
      dsimp only at hz ⊢
      rw [he] at hz
      exact hz
    · intro o ho i hi
      exact (h (value i) (hcover o ho i hi) o ho i hi rfl).2
  · rintro ⟨hline, hsquare⟩ p _ o ho i hi rfl
    exact ⟨by simpa only [he] using hline o ho i hi, hsquare o ho i hi⟩

noncomputable def movingInternalPairFactor {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x y : ZMod (p ^ 2)) : ℂ :=
  if ∀ side, movingInternalLocalSupport value (T side) p x y then 1 else 0

theorem movingInternalPairFactor_product {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (P : Finset ℕ)
    (hcover : ∀ side, ∀ o ∈ (T side).occurrences,
      ∀ i ∈ o.current.compensationSlots, value i ∈ P) (x y : ℤ) :
    (∏ p ∈ P, movingInternalPairFactor value T p x y) =
      if ∀ side, movingPrimeLineSupport value (T side) x y ∧
        movingSquareLineSupport value (T side) x y then 1 else 0 := by
  have hiff : (∀ p ∈ P, ∀ side, movingInternalLocalSupport value (T side) p x y) ↔
      ∀ side, movingPrimeLineSupport value (T side) x y ∧
        movingSquareLineSupport value (T side) x y := by
    constructor
    · intro h side
      exact (movingInternalLocalSupport_iff value (T side) P (hcover side) x y).mp
        (fun p hp => h p hp side)
    · intro h p hp side
      exact (movingInternalLocalSupport_iff value (T side) P (hcover side) x y).mpr
        (h side) p hp
  by_cases h : ∀ p ∈ P, ∀ side, movingInternalLocalSupport value (T side) p x y
  · rw [ite_eq_left (hiff.mp h)]
    apply Finset.prod_eq_one
    intro p hp
    exact ite_eq_left (h p hp)
  · rw [ite_eq_right (fun hn => h (hiff.mpr hn))]
    obtain ⟨p, hp, hn⟩ := not_forall₂.mp h
    exact Finset.prod_eq_zero hp (ite_eq_right hn)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPrimeOccurrences.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingPrimeOccurrences {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) :=
  Σ side : Bool, {j : Fin (T side).occurrences.length //
    ∃ i ∈ ((T side).occurrences.get j).current.compensationSlots, value i = p}

def movingPrimeOccurrence {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (j : MovingPrimeOccurrences value T p) : MovingSlotOccurrence σ :=
  (T j.1).occurrences.get j.2.val

noncomputable def movingPrimeOccurrenceLine {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (j : MovingPrimeOccurrences value T p) : PolynomialGiantLine σ :=
  let o := movingPrimeOccurrence value T p j
  movingSlotLine o.path o.current

theorem movingPrimeOccurrences_card {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) :
    Fintype.card (MovingPrimeOccurrences value T p) ≤ 2 * (2 ^ n - 1) := by
  have h (side : Bool) : Fintype.card {j : Fin (T side).occurrences.length //
      ∃ i ∈ ((T side).occurrences.get j).current.compensationSlots, value i = p} ≤ 2 ^ n - 1 := by
    calc
      _ ≤ Fintype.card (Fin (T side).occurrences.length) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := by rw [Fintype.card_fin, MovingSlotData.occurrences_length]
  rw [Fintype.card_sigma, Fintype.sum_bool]
  have h0 := h false
  have h1 := h true
  omega

theorem movingInternalLocalSupport_occurrences {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x y : ZMod (p ^ 2)) :
    (∀ side, movingInternalLocalSupport value (T side) p x y) ↔
      ∀ j : MovingPrimeOccurrences value T p,
        let L := movingPrimeOccurrenceLine value T p j
        let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
        squareReduction p (φ L.a * x + φ L.b * y) = 0 ∧ φ L.a * x + φ L.b * y ≠ 0 := by
  constructor
  · intro h j
    obtain ⟨i, hi, hpi⟩ := j.2.property
    exact h j.1 _ (List.get_mem _ _) i hi hpi
  · intro h side o ho i hi hpi
    obtain ⟨k, hk, hko⟩ := List.mem_iff_getElem.mp ho
    let j : MovingPrimeOccurrences value T p :=
      ⟨side, ⟨⟨k, hk⟩, by simpa only [List.get_eq_getElem, hko] using ⟨i, hi, hpi⟩⟩⟩
    simpa only [movingPrimeOccurrenceLine, movingPrimeOccurrence, j, List.get_eq_getElem, hko] using h j


theorem movingPrimeOccurrenceLine_nonzero {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (j : MovingPrimeOccurrences value T p) :
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a ≠ 0 ∨ φ L.b ≠ 0 := by
  obtain ⟨i, hi, hpi⟩ := j.2.property
  subst p
  let : Fact (value i).Prime := ⟨hprime i⟩
  let o := movingPrimeOccurrence value T (value i) j
  have hu := (T j.1).occurrence_units_of_prime_types tier value hprime hdisjoint (hlevels j.1)
    o (List.get_mem _ _) i
    ((T j.1).occurrence_compensation_level tier (hlevels j.1) o (List.get_mem _ _) i hi) (hf j.1)
  change MovingSlotReversal.naturalReduction (value i) value (movingSlotLine o.path o.current).a ≠ 0 ∨
    MovingSlotReversal.naturalReduction (value i) value (movingSlotLine o.path o.current).b ≠ 0
  apply movingHistoryLine_nonzero (o.path.map MovingSlotReversal.polynomial)
    o.current.polynomial.v o.current.polynomial.w (MovingSlotReversal.naturalReduction (value i) value)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact hu.1 t ht
  · exact hu.2.1
  · exact hu.2.2

theorem movingPrimeOccurrenceLine_denominator_ne_zero {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (j : MovingPrimeOccurrences value T p) :
    MovingSlotReversal.naturalReduction p value
      (movingPrimeOccurrenceLine value T p j).denominator ≠ 0 := by
  obtain ⟨i, hi, hpi⟩ := j.2.property
  subst p
  let : Fact (value i).Prime := ⟨hprime i⟩
  let o := movingPrimeOccurrence value T (value i) j
  have hu := (T j.1).occurrence_units_of_prime_types tier value hprime hdisjoint (hlevels j.1)
    o (List.get_mem _ _) i
    ((T j.1).occurrence_compensation_level tier (hlevels j.1) o (List.get_mem _ _) i hi) (hf j.1)
  apply movingPolynomialAncestors_denominator (o.path.map MovingSlotReversal.polynomial)
    (MovingSlotReversal.naturalReduction (value i) value)
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact (hu.1 t ht).2.2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingInternalBaseAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingInternalBaseFactor {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x y : ZMod p) : ℂ :=
  if ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * x + φ L.b * y = 0 then 1 else 0


theorem movingInternalBaseFactor_average {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ) [Fact p.Prime] :
    (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ z : ZMod p × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2) =
    (internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) : ℂ) := by
  classical
  let P := fun z : ZMod p × (ZMod p)ˣ => ∀ j : MovingPrimeOccurrences value T p,
    let φ := MovingSlotReversal.naturalReduction p value
    let L := movingPrimeOccurrenceLine value T p j
    φ L.a * z.1 + φ L.b * z.2 = 0
  have hs : (∑ z : ZMod p × (ZMod p)ˣ, movingInternalBaseFactor value T p z.1 z.2) =
      (Fintype.card {z : ZMod p × (ZMod p)ˣ // P z} : ℂ) := by
    rw [Fintype.card_subtype]
    simp only [movingInternalBaseFactor, P, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  dsimp only [P] at hs
  rw [hs]
  simp only [internalLineProbability, ite_true, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [mul_comm, ← div_eq_mul_inv]
  simp only [← Nat.card_eq_fintype_card]


theorem movingInternalBaseProbability_eq_flags {σ : Type*} {n : ℕ}
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : ℕ) [Fact p.Prime]
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod p) ≠ 0))
    (base : MovingPrimeOccurrences value T p) :
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).a)
      (fun j => MovingSlotReversal.naturalReduction p value
        (movingPrimeOccurrenceLine value T p j).b) =
      internalLineFlagWeight true p (fun s => arithmeticTestFlag
        (MovingSlotReversal.naturalReduction p value
          (lineTestPolynomials (movingPrimeOccurrenceLine value T p) base s) = 0)) := by
  classical
  let φ := MovingSlotReversal.naturalReduction p value
  let L := movingPrimeOccurrenceLine value T p
  have hd := movingPrimeOccurrenceLine_denominator_ne_zero tier value hprime hdisjoint T hlevels p hf
  have hr := movingPrimeOccurrenceLine_nonzero tier value hprime hdisjoint T hlevels p hf base
  have he (x y : ZMod p) : (∀ j, φ (L j).a * x + φ (L j).b * y = 0) ↔
      (∀ j, ((L j).normalized φ).1 * x + ((L j).normalized φ).2 * y = 0) := by
    apply forall_congr'
    intro j
    simp only [PolynomialGiantLine.normalized]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff, or_iff_left (hd j)]
  have hc := Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : ZMod p × (ZMod p)ˣ => he z.1 z.2))
  have hr' : ((L base).normalized φ).1 ≠ 0 ∨ ((L base).normalized φ).2 ≠ 0 := by
    have hz := (L base).normalized_zero_iff φ (hd base)
    exact hr.imp (fun h h0 => h (hz.1.mp h0)) (fun h h0 => h (hz.2.mp h0))
  have hext := external_lineSystem_integral_eq_flags L base φ hd hr'
  unfold internalLineProbability
  simp only [ite_true, ← Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card] at hext
  change (Nat.card {z : ZMod p × (ZMod p)ˣ //
    ∀ j, φ (L j).a * z.1 + φ (L j).b * z.2 = 0} : ℝ) /
      Nat.card (ZMod p × (ZMod p)ˣ) = _
  rw [hc]
  exact hext

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingRepresentativeLineSystem.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingPairRepresentativeOccurrences {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ) :=
  Σ side : Bool, MovingRepresentativeOccurrences (T side) rep

noncomputable def movingRepresentativeLine {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ)
    (j : MovingPairRepresentativeOccurrences T rep) : PolynomialGiantLine σ :=
  let o := (T j.1).occurrences.get j.2.val
  movingSlotLine o.path o.current


theorem movingPrimeLineSystem_representative_iff {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (rep : σ)
    (hunique : ∀ i, value i = value rep → i = rep)
    (x y : ZMod (value rep)) :
    (∀ j : MovingPrimeOccurrences value T (value rep),
      let φ := MovingSlotReversal.naturalReduction (value rep) value
      let L := movingPrimeOccurrenceLine value T (value rep) j
      φ L.a * x + φ L.b * y = 0) ↔
    (∀ j : MovingPairRepresentativeOccurrences T rep,
      let φ := MovingSlotReversal.naturalReduction (value rep) value
      let L := movingRepresentativeLine T rep j
      φ L.a * x + φ L.b * y = 0) := by
  constructor
  · intro h j
    let k : MovingPrimeOccurrences value T (value rep) :=
      ⟨j.1, ⟨j.2.val, ⟨rep, j.2.property, rfl⟩⟩⟩
    exact h k
  · intro h j
    obtain ⟨i, hi, hv⟩ := j.2.property
    have he : i = rep := hunique i hv
    subst i
    let k : MovingPairRepresentativeOccurrences T rep := ⟨j.1, ⟨j.2.val, hi⟩⟩
    exact h k


theorem movingInternalBaseProbability_representative {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (rep : σ)
    [Fact (value rep).Prime] (hunique : ∀ i, value i = value rep → i = rep) :
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingRepresentativeLine T rep j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingRepresentativeLine T rep j).b) := by
  unfold internalLineProbability
  simp only [ite_true, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card (ZMod (value rep) × (ZMod (value rep))ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : ZMod (value rep) × (ZMod (value rep))ˣ =>
      movingPrimeLineSystem_representative_iff value T rep hunique z.1 z.2))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIndexedLineSystem.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

abbrev MovingPairOccurrenceIndex {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) := Σ side : Bool, Fin (T side).occurrences.length

theorem movingPairOccurrenceIndex_card {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) :
    Fintype.card (MovingPairOccurrenceIndex T) = 2 * (2 ^ n - 1) := by
  simp only [MovingPairOccurrenceIndex, Fintype.card_sigma, Fintype.card_fin,
    Fintype.sum_bool, MovingSlotData.occurrences_length]
  omega


noncomputable def movingRepresentativeIndex {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ) (base : MovingPairRepresentativeOccurrences T rep)
    (o : MovingPairOccurrenceIndex T) : MovingPairRepresentativeOccurrences T rep :=
  if h : rep ∈ ((T o.1).occurrences.get o.2).current.compensationSlots then
    ⟨o.1, ⟨o.2, h⟩⟩ else base

theorem movingRepresentativeIndex_surjective {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ) (base : MovingPairRepresentativeOccurrences T rep) :
    Function.Surjective (movingRepresentativeIndex T rep base) := by
  intro j
  refine ⟨⟨j.1, j.2.val⟩, ?_⟩
  simp only [movingRepresentativeIndex, dite_eq_left j.2.property]

noncomputable def movingIndexedOccurrence {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ) (base : MovingPairRepresentativeOccurrences T rep)
    (o : MovingPairOccurrenceIndex T) : MovingSlotOccurrence σ :=
  let j := movingRepresentativeIndex T rep base o
  (T j.1).occurrences.get j.2.val

noncomputable def movingIndexedLine {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (rep : σ) (base : MovingPairRepresentativeOccurrences T rep)
    (o : MovingPairOccurrenceIndex T) : PolynomialGiantLine σ :=
  movingSlotLine (movingIndexedOccurrence T rep base o).path
    (movingIndexedOccurrence T rep base o).current

theorem movingIndexedOccurrence_absent {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) (base : MovingPairRepresentativeOccurrences T rep) (o : MovingPairOccurrenceIndex T) :
    (∀ s ∈ (movingIndexedOccurrence T rep base o).path,
      rep ∉ s.leftSlots ∧ rep ∉ s.rightSlots ∧ rep ∉ s.compensationSlots) ∧
      rep ∉ (movingIndexedOccurrence T rep base o).current.leftSlots ∧
      rep ∉ (movingIndexedOccurrence T rep base o).current.rightSlots := by
  let j := movingRepresentativeIndex T rep base o
  let t := (T j.1).occurrences.get j.2.val
  have ht : t ∈ (T j.1).occurrences := List.get_mem _ _
  have hbound := (T j.1).occurrence_bounds tier (hlevels j.1) t ht
  have hrep := (T j.1).occurrence_compensation_level tier (hlevels j.1) t ht rep j.2.property
  exact t.absent_of_level tier hbound.2.2 rep hrep

theorem movingIndexedOccurrence_path_length {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) (base : MovingPairRepresentativeOccurrences T rep) (o : MovingPairOccurrenceIndex T) :
    (movingIndexedOccurrence T rep base o).path.length ≤ n := by
  let j := movingRepresentativeIndex T rep base o
  have h := (T j.1).occurrence_bounds tier (hlevels j.1)
    ((T j.1).occurrences.get j.2.val) (List.get_mem _ _)
  exact (Nat.le_add_left _ _).trans h.2.1

theorem movingIndexedOccurrence_units {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) (base : MovingPairRepresentativeOccurrences T rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (value rep)) ≠ 0))
    (o : MovingPairOccurrenceIndex T) :
    let φ := MovingSlotReversal.naturalReduction (value rep) value
    let t := movingIndexedOccurrence T rep base o
    (∀ s ∈ t.path, φ s.polynomial.v ≠ 0 ∧ φ s.polynomial.w ≠ 0 ∧ φ s.polynomial.u ≠ 0) ∧
      φ t.current.polynomial.v ≠ 0 ∧ φ t.current.polynomial.w ≠ 0 := by
  let j := movingRepresentativeIndex T rep base o
  let t := (T j.1).occurrences.get j.2.val
  have ht : t ∈ (T j.1).occurrences := List.get_mem _ _
  exact (T j.1).occurrence_units_of_prime_types tier value hprime hdisjoint (hlevels j.1)
    t ht rep ((T j.1).occurrence_compensation_level tier (hlevels j.1) t ht rep j.2.property)
    (hf j.1)

theorem movingIndexedOccurrence_size {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (d : ℕ) (F : ℝ)
    (hsize : ∀ side, (T side).SizeLE d)
    (hfreq : ∀ side, (T side).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (rep : σ) (base : MovingPairRepresentativeOccurrences T rep) (o : MovingPairOccurrenceIndex T) :
    (∀ s ∈ (movingIndexedOccurrence T rep base o).path, s.lengthLE d ∧ s.frequencyLE F) ∧
      (movingIndexedOccurrence T rep base o).current.lengthLE d ∧
      (movingIndexedOccurrence T rep base o).current.frequencyLE F := by
  let j := movingRepresentativeIndex T rep base o
  let t := (T j.1).occurrences.get j.2.val
  have ht : t ∈ (T j.1).occurrences := List.get_mem _ _
  have hs := (T j.1).occurrence_size (hsize j.1) t ht
  have hf := (T j.1).occurrence_frequencies _ (hfreq j.1) t ht
  exact ⟨fun s h => ⟨hs.2 s h, hf.2 s h⟩, hs.1, hf.1⟩

theorem movingInternalBaseProbability_indexed {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (rep : σ)
    [Fact (value rep).Prime] (hunique : ∀ i, value i = value rep → i = rep)
    (base : MovingPairRepresentativeOccurrences T rep) :
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingIndexedLine T rep base j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingIndexedLine T rep base j).b) := by
  rw [movingInternalBaseProbability_representative value T rep hunique]
  have he (x y : ZMod (value rep)) :
      (∀ j : MovingPairRepresentativeOccurrences T rep,
        let φ := MovingSlotReversal.naturalReduction (value rep) value
        let L := movingRepresentativeLine T rep j
        φ L.a * x + φ L.b * y = 0) ↔
      (∀ o : MovingPairOccurrenceIndex T,
        let φ := MovingSlotReversal.naturalReduction (value rep) value
        let L := movingIndexedLine T rep base o
        φ L.a * x + φ L.b * y = 0) :=
    (movingRepresentativeIndex_surjective T rep base).forall
  unfold internalLineProbability
  simp only [ite_true, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card (ZMod (value rep) × (ZMod (value rep))ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight
    (fun z : ZMod (value rep) × (ZMod (value rep))ˣ => he z.1 z.2))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingIndexedProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem externalLineProbability_normalized {σ J : Type*} {p : ℕ} [Fact p.Prime]
    (L : J → PolynomialGiantLine σ) (φ : MvPolynomial σ ℤ →+* ZMod p)
    (hd : ∀ j, φ (L j).denominator ≠ 0) :
    internalLineProbability true (fun j => φ (L j).a) (fun j => φ (L j).b) =
      internalLineProbability true (fun j => ((L j).normalized φ).1)
        (fun j => ((L j).normalized φ).2) := by
  have he (x y : ZMod p) : (∀ j, φ (L j).a * x + φ (L j).b * y = 0) ↔
      (∀ j, ((L j).normalized φ).1 * x + ((L j).normalized φ).2 * y = 0) := by
    apply forall_congr'
    intro j
    simp only [PolynomialGiantLine.normalized]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff, or_iff_left (hd j)]
  unfold internalLineProbability
  simp only [ite_true, ← Nat.card_eq_fintype_card]
  apply congrArg (fun k : ℕ => (k : ℝ) / Nat.card (ZMod p × (ZMod p)ˣ))
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun z : ZMod p × (ZMod p)ˣ => he z.1 z.2))

theorem movingIndexedLine_denominator_ne_zero {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) (base : MovingPairRepresentativeOccurrences T rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (value rep)) ≠ 0))
    (o : MovingPairOccurrenceIndex T) :
    MovingSlotReversal.naturalReduction (value rep) value
      (movingIndexedLine T rep base o).denominator ≠ 0 := by
  let : Fact (value rep).Prime := ⟨hprime rep⟩
  have hu := movingIndexedOccurrence_units T tier value hprime hdisjoint hlevels rep base hf o
  change MovingSlotReversal.naturalReduction (value rep) value
    (movingPolynomialAncestors
      ((movingIndexedOccurrence T rep base o).path.map MovingSlotReversal.polynomial)).denominator ≠ 0
  apply movingPolynomialAncestors_denominator
    ((movingIndexedOccurrence T rep base o).path.map MovingSlotReversal.polynomial)
    (MovingSlotReversal.naturalReduction (value rep) value)
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact (hu.1 t ht).2.2

theorem movingInternalBaseProbability_indexed_normalized {σ : Type*} {n : ℕ}
    (T : Bool → MovingSlotData σ n) (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : σ) [Fact (value rep).Prime] (base : MovingPairRepresentativeOccurrences T rep)
    (hunique : ∀ i, value i = value rep → i = rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (value rep)) ≠ 0)) :
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).a)
      (fun j => MovingSlotReversal.naturalReduction (value rep) value
        (movingPrimeOccurrenceLine value T (value rep) j).b) =
      internalLineProbability true
        (fun j => ((movingIndexedLine T rep base j).normalized
          (MovingSlotReversal.naturalReduction (value rep) value)).1)
        (fun j => ((movingIndexedLine T rep base j).normalized
          (MovingSlotReversal.naturalReduction (value rep) value)).2) := by
  rw [movingInternalBaseProbability_indexed value T rep hunique base]
  exact externalLineProbability_normalized (movingIndexedLine T rep base)
    (MovingSlotReversal.naturalReduction (value rep) value)
    (movingIndexedLine_denominator_ne_zero T tier value hprime hdisjoint hlevels rep base hf)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSampledIndexedProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingSampledInternalProbability {A : Type*} {N n : ℕ}
    (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (T : Bool → MovingSlotData (Fin N) n) (x : Fin N → A) (rep : Fin N) : ℝ :=
  letI : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
  internalLineProbability true
    (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
      (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).a)
    (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
      (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).b)

theorem movingSampledIndexedProbability {A : Type*} {N n : ℕ}
    (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime) (x : Fin N → A)
    (T : Bool → MovingSlotData (Fin N) n) (tier : Fin N → ℕ)
    (hdisjoint : ∀ i j, tier i ≠ tier j → prime (x i) ≠ prime (x j))
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : Fin N) (base : MovingPairRepresentativeOccurrences T rep)
    (hunique : ∀ i, prime (x i) = prime (x rep) → i = rep)
    (hf : ∀ side, (T side).Frequencies (fun s => (s : ZMod (prime (x rep))) ≠ 0)) :
    letI : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
    internalLineProbability true
      (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
        (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).a)
      (fun j => MovingSlotReversal.naturalReduction (prime (x rep)) (fun i => prime (x i))
        (movingPrimeOccurrenceLine (fun i => prime (x i)) T (prime (x rep)) j).b) =
      movingSlotLineProbability (fun a => (prime a : ℤ)) prime hprime
        (fun o => (movingIndexedOccurrence T rep base o).path)
        (fun o => (movingIndexedOccurrence T rep base o).current) true x (x rep) := by
  let : Fact (prime (x rep)).Prime := ⟨hprime (x rep)⟩
  have h := movingInternalBaseProbability_indexed_normalized T tier (fun i => prime (x i))
    (fun i => hprime (x i)) hdisjoint hlevels rep base hunique hf
  simpa only [movingSlotLineProbability, integerLineReduction,
    MovingSlotReversal.naturalReduction, Int.cast_natCast, movingIndexedLine] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingActualLineComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem moving_actual_line_product_comparison {A J : Type*}
    [Fintype A] [Nonempty A] [Fintype J] {N n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (T : Bool → MovingSlotData (Fin (N + 1)) n) (tier : Fin (N + 1) → ℕ)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : J → Fin (N + 1)) (base : ∀ j, MovingPairRepresentativeOccurrences T (rep j))
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ side, (T side).SizeLE d)
    (hfreq : ∀ side, (T side).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : Fin (N + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (rep j) a ≤ β)
    (hprimeSize : ∀ j a, μ (rep j) a ≠ 0 → V ≤ Real.log (prime a : ℝ))
    (weight : (Fin (N + 1) → A) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hweight : ∀ x, ‖weight x‖ * ∏ j, internalLineScalar true (prime (x (rep j))) ≤ B)
    (hdisjoint : ∀ x, weight x ≠ 0 → ∀ i j,
      tier i ≠ tier j → prime (x i) ≠ prime (x j))
    (hunique : ∀ x, weight x ≠ 0 → ∀ j i, prime (x i) = prime (x (rep j)) → i = rep j)
    (hfmod : ∀ x, weight x ≠ 0 → ∀ j side,
      (T side).Frequencies (fun s => (s : ZMod (prime (x (rep j)))) ≠ 0)) :
    ‖∑ x, (productPrior μ x : ℂ) * weight x *
      ((∏ j, (movingSampledInternalProbability prime hprime T x (rep j) : ℂ)) -
       ∏ j, (internalLineFlagWeight true (prime (x (rep j)))
         (fun s => arithmeticTestFlag (lineTestPolynomials
           (movingIndexedLine T (rep j) (base j)) ⟨(base j).1, (base j).2.val⟩ s = 0)) : ℂ))‖ ≤
      2 * B * (Fintype.card J * (2 + Fintype.card (MovingPairOccurrenceIndex T))) *
        ((2 * ((n + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β) := by
  let path := fun j o => (movingIndexedOccurrence T (rep j) (base j) o).path
  let current := fun j o => (movingIndexedOccurrence T (rep j) (base j) o).current
  let b : J → MovingPairOccurrenceIndex T := fun j => ⟨(base j).1, (base j).2.val⟩
  have hi : Function.Injective (fun a => (prime a : ℤ)) := by
    intro a b h
    apply hpInj
    exact Int.ofNat.inj h
  have hu (x : Fin (N + 1) → A) (hx : weight x ≠ 0) (j : J) (o : MovingPairOccurrenceIndex T) :=
    movingIndexedOccurrence_units T tier (fun i => prime (x i)) (fun i => hprime (x i))
      (hdisjoint x hx) hlevels (rep j) (base j) (hfmod x hx j) o
  have h := moving_slot_line_product_comparison (fun a => (prime a : ℤ)) hi prime hpInj hprime
    path current b rep (fun _ => true) n d F U hF hU
    (fun j o => movingIndexedOccurrence_path_length T tier hlevels (rep j) (base j) o)
    (fun j o => movingIndexedOccurrence_size T d F hsize hfreq (rep j) (base j) o)
    (fun j o => movingIndexedOccurrence_absent T tier hlevels (rep j) (base j) o)
    hvalues μ hμ hmass α β V hα hβ hV hmax hpmax hprimeSize weight B hB hweight
    (by
      intro x hx j o s hs
      simpa only [integerLineReduction, MovingSlotReversal.naturalReduction, Int.cast_natCast] using
        (hu x hx j o).1 s hs)
    (by
      intro x hx j
      simpa only [integerLineReduction, MovingSlotReversal.naturalReduction, Int.cast_natCast] using
        (hu x hx j (b j)).2)
  have he (x : Fin (N + 1) → A) :
      weight x * (∏ j, (movingSampledInternalProbability prime hprime T x (rep j) : ℂ)) =
      weight x * ∏ j, (movingSlotLineProbability (fun a => (prime a : ℤ)) prime hprime
        (path j) (current j) true x (x (rep j)) : ℂ) := by
    by_cases hx : weight x = 0
    · simp only [hx, zero_mul]
    · congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact congrArg (fun r : ℝ => (r : ℂ))
        (movingSampledIndexedProbability prime hprime x T tier (hdisjoint x hx) hlevels
          (rep j) (base j) (hunique x hx j) (hfmod x hx j))
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_assoc, mul_sub, he, ← mul_sub, ← mul_assoc]
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingDominatedLineComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem moving_dominated_line_product_comparison {A J : Type*}
    [Fintype A] [Nonempty A] [Fintype J] {N n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (T : Bool → MovingSlotData (Fin (N + 1)) n) (tier : Fin (N + 1) → ℕ)
    (hlevels : ∀ side, (T side).Levels tier)
    (rep : J → Fin (N + 1)) (base : ∀ j, MovingPairRepresentativeOccurrences T (rep j))
    (d : ℕ) (F U : ℝ) (hF : 1 ≤ F) (hU : 1 ≤ U)
    (hsize : ∀ side, (T side).SizeLE d)
    (hfreq : ∀ side, (T side).Frequencies (fun s => |(s : ℝ)| ≤ F))
    (hvalues : ∀ a, |((prime a : ℤ) : ℝ)| ≤ U)
    (μ : Fin (N + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (rep j) a ≤ β)
    (hprimeSize : ∀ j a, μ (rep j) a ≠ 0 → V ≤ Real.log (prime a : ℝ))
    (weight : (Fin (N + 1) → A) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hweight : ∀ x, ‖weight x‖ * ∏ j, internalLineScalar true (prime (x (rep j))) ≤ B * productPrior μ x)
    (hdisjoint : ∀ x, weight x ≠ 0 → ∀ i j,
      tier i ≠ tier j → prime (x i) ≠ prime (x j))
    (hunique : ∀ x, weight x ≠ 0 → ∀ j i, prime (x i) = prime (x (rep j)) → i = rep j)
    (hfmod : ∀ x, weight x ≠ 0 → ∀ j side,
      (T side).Frequencies (fun s => (s : ZMod (prime (x (rep j)))) ≠ 0)) :
    ‖∑ x, weight x *
      ((∏ j, (movingSampledInternalProbability prime hprime T x (rep j) : ℂ)) -
       ∏ j, (internalLineFlagWeight true (prime (x (rep j)))
         (fun s => arithmeticTestFlag (lineTestPolynomials
           (movingIndexedLine T (rep j) (base j)) ⟨(base j).1, (base j).2.val⟩ s = 0)) : ℂ))‖ ≤
      2 * B * (Fintype.card J * (2 + Fintype.card (MovingPairOccurrenceIndex T))) *
        ((2 * ((n + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * (F * U ^ d)) ^ (n + 1)) ^ 2) / V) * β) := by
  let prior := fun x : Fin (N + 1) → A => productPrior μ x
  let c := fun x : Fin (N + 1) → A =>
    ∏ j, internalLineScalar true (prime (x (rep j)))
  have hc (x : Fin (N + 1) → A) : 0 < c x := by
    apply Finset.prod_pos
    intro j _
    simp only [internalLineScalar, ite_true]
    exact inv_pos.mpr (Nat.cast_pos.mpr (hprime (x (rep j))).pos)
  have hprior (x : Fin (N + 1) → A) : 0 ≤ prior x := productPrior_nonneg μ hμ x
  have hd (x : Fin (N + 1) → A) : finitePriorDensity prior weight x ≠ 0 → weight x ≠ 0 :=
    finitePriorDensity_ne_zero prior weight x
  have h := moving_actual_line_product_comparison prime hpInj hprime T tier hlevels rep base
    d F U hF hU hsize hfreq hvalues μ hμ hmass α β V hα hβ hV hmax hpmax hprimeSize
    (finitePriorDensity prior weight) B hB
    (finitePriorDensity_bound prior weight c B hprior hB hweight)
    (fun x hx => hdisjoint x (hd x hx)) (fun x hx => hunique x (hd x hx))
    (fun x hx => hfmod x (hd x hx))
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [finitePriorDensity_cancel prior weight c B hc hweight x]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPairSquareLoss.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingInternalPairFactor_on_fiber {σ : Type*} {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : ℕ)
    (x₀ y₀ : ZMod p)
    (hbase : ∀ j : MovingPrimeOccurrences value T p,
      let φ := MovingSlotReversal.naturalReduction p value
      let L := movingPrimeOccurrenceLine value T p j
      φ L.a * x₀ + φ L.b * y₀ = 0)
    (v : SquareLiftPairs p x₀ y₀) :
    movingInternalPairFactor value T p v.1.1 v.2.1 =
      if ∀ j : MovingPrimeOccurrences value T p,
        let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
        let L := movingPrimeOccurrenceLine value T p j
        φ L.a * v.1.1 + φ L.b * v.2.1 ≠ 0 then 1 else 0 := by
  have hz (j : MovingPrimeOccurrences value T p) :
      let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
      let L := movingPrimeOccurrenceLine value T p j
      squareReduction p (φ L.a * v.1.1 + φ L.b * v.2.1) = 0 := by
    simpa only [map_add, map_mul, naturalReduction_square, v.1.property, v.2.property] using hbase j
  have hs : (∀ side, movingInternalLocalSupport value (T side) p v.1.1 v.2.1) ↔
      ∀ j : MovingPrimeOccurrences value T p,
        let φ := MovingSlotReversal.naturalReduction (p ^ 2) value
        let L := movingPrimeOccurrenceLine value T p j
        φ L.a * v.1.1 + φ L.b * v.2.1 ≠ 0 := by
    refine (movingInternalLocalSupport_occurrences value T p v.1.1 v.2.1).trans ?_
    exact ⟨fun h j => (h j).2, fun h j => ⟨hz j, h j⟩⟩
  by_cases h : ∀ side, movingInternalLocalSupport value (T side) p v.1.1 v.2.1
  · simp only [movingInternalPairFactor, ite_eq_left h, ite_eq_left (hs.mp h)]
  · have hn := fun hn => h (hs.mpr hn)
    simp only [movingInternalPairFactor, ite_eq_right h, ite_eq_right hn]

theorem moving_internal_pair_fiber_product {σ I : Type*} [Fintype I] {n : ℕ}
    (value : σ → ℕ) (T : Bool → MovingSlotData σ n) (p : I → ℕ)
    (x₀ y₀ : ∀ i, ZMod (p i))
    (hbase : ∀ i (j : MovingPrimeOccurrences value T (p i)),
      let φ := MovingSlotReversal.naturalReduction (p i) value
      let L := movingPrimeOccurrenceLine value T (p i) j
      φ L.a * x₀ i + φ L.b * y₀ i = 0)
    (v : ∀ i, SquareLiftPairs (p i) (x₀ i) (y₀ i)) (w : ℂ) :
    (∏ i, movingInternalPairFactor value T (p i) (v i).1.1 (v i).2.1) * w =
      if ∀ i (j : MovingPrimeOccurrences value T (p i)),
        let φ := MovingSlotReversal.naturalReduction (p i ^ 2) value
        let L := movingPrimeOccurrenceLine value T (p i) j
        φ L.a * (v i).1.1 + φ L.b * (v i).2.1 ≠ 0 then w else 0 := by
  simp_rw [movingInternalPairFactor_on_fiber value T _ _ _ (hbase _)]
  by_cases h : ∀ i (j : MovingPrimeOccurrences value T (p i)),
      let φ := MovingSlotReversal.naturalReduction (p i ^ 2) value
      let L := movingPrimeOccurrenceLine value T (p i) j
      φ L.a * (v i).1.1 + φ L.b * (v i).2.1 ≠ 0
  · rw [ite_eq_left h]
    have he : (∏ i, if ∀ j : MovingPrimeOccurrences value T (p i),
        let φ := MovingSlotReversal.naturalReduction (p i ^ 2) value
        let L := movingPrimeOccurrenceLine value T (p i) j
        φ L.a * (v i).1.1 + φ L.b * (v i).2.1 ≠ 0 then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
    rw [he, one_mul]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    have he : (∏ i, if ∀ j : MovingPrimeOccurrences value T (p i),
        let φ := MovingSlotReversal.naturalReduction (p i ^ 2) value
        let L := movingPrimeOccurrenceLine value T (p i) j
        φ L.a * (v i).1.1 + φ L.b * (v i).2.1 ≠ 0 then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [he, zero_mul]


theorem moving_pair_joint_square_loss {σ I : Type*} [Fintype I] [DecidableEq I]
    (tier : σ → ℕ) (value : σ → ℕ) (hprime : ∀ i, (value i).Prime)
    (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hlevels : ∀ side, (T side).Levels tier)
    (p : I → ℕ) [∀ i, Fact (p i).Prime]
    (hf : ∀ i side, (T side).Frequencies (fun s => (s : ZMod (p i)) ≠ 0))
    (x₀ y₀ : ∀ i, ZMod (p i)) (hy : ∀ i, y₀ i ≠ 0)
    (hbase : ∀ i (j : MovingPrimeOccurrences value T (p i)),
      let φ := MovingSlotReversal.naturalReduction (p i) value
      let L := movingPrimeOccurrenceLine value T (p i) j
      φ L.a * x₀ i + φ L.b * y₀ i = 0)
    (F : (∀ i, SquareLiftPairs (p i) (x₀ i) (y₀ i)) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hF : ∀ v, ‖F v‖ ≤ B) :
    (Fintype.card (∀ i, SquareLiftPairs (p i) (x₀ i) (y₀ i)) : ℝ)⁻¹ *
      ‖(∑ v, (∏ i, movingInternalPairFactor value T (p i) (v i).1.1 (v i).2.1) * F v) -
        ∑ v, F v‖ ≤
      4 * B * (2 ^ n - 1 : ℕ) * ∑ i, (p i : ℝ)⁻¹ := by
  let J := fun i => MovingPrimeOccurrences value T (p i)
  let φ := fun i => MovingSlotReversal.naturalReduction (p i ^ 2) value
  let L := fun i (j : J i) => movingPrimeOccurrenceLine value T (p i) j
  have hr (i : I) (j : J i) :
      squareReduction (p i) (φ i (L i j).a) ≠ 0 ∨
        squareReduction (p i) (φ i (L i j).b) ≠ 0 := by
    simp only [φ, naturalReduction_square]
    exact movingPrimeOccurrenceLine_nonzero tier value hprime hdisjoint T hlevels (p i) (hf i) j
  have hb := joint_square_lift_removed_mass_le p J
    (fun i j => φ i (L i j).a) (fun i j => φ i (L i j).b) x₀ y₀ hy hr
    (by simpa only [φ, naturalReduction_square] using hbase) F B hB hF
  simp_rw [moving_internal_pair_fiber_product value T p x₀ y₀ hbase]
  refine hb.trans ?_
  calc
    2 * B * ∑ i, (Fintype.card (J i) : ℝ) / p i ≤
        2 * B * ∑ i, (2 * (2 ^ n - 1 : ℕ) : ℝ) / (p i : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast movingPrimeOccurrences_card value T (p i)
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.mul_sum]; ring

end Ostmann

end OAI

end
