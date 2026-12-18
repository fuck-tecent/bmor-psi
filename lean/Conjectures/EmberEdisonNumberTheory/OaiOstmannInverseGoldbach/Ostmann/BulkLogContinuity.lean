import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingFullSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOriginalGiantWeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGatedPrimeRoots
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLeafAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingLogLeaves
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSignedSpectator
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WholePrimeGrid
import Mathlib.Topology.ContinuousMap.Bounded.Normed

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullResidues.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingSquareLineSupport {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) : Prop :=
  ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
    let φ := MovingSlotReversal.naturalReduction (value i ^ 2) value
    φ (movingSlotLine o.path o.current).a * (XL : ZMod (value i ^ 2)) +
      φ (movingSlotLine o.path o.current).b * (XR : ZMod (value i ^ 2)) ≠ 0

theorem movingSquareLineSupport_modEq {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR YL YR M : ℤ)
    (hM : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    movingSquareLineSupport value T XL XR ↔ movingSquareLineSupport value T YL YR := by
  apply forall₂_congr
  intro o ho
  apply forall₂_congr
  intro i hi
  have hl : (XL : ZMod (value i ^ 2)) = (YL : ZMod (value i ^ 2)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hL.of_dvd (by exact_mod_cast hM o ho i hi))
  have hr : (XR : ZMod (value i ^ 2)) = (YR : ZMod (value i ^ 2)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hR.of_dvd (by exact_mod_cast hM o ho i hi))
  dsimp only
  rw [hl, hr]

noncomputable def movingFullResidueSupport {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) : Prop :=
  movingRegularOutsidePairwise value outside T ∧ movingSquareLineSupport value T XL XR ∧
    movingSignedGiantUnits value outside T XL XR

theorem movingFullResidueSupport_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR M : ℤ)
    (hunit : movingGiantUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : XL ≡ YL [ZMOD M]) (hR : XR ≡ YR [ZMOD M]) :
    movingFullResidueSupport value outside T XL XR ↔ movingFullResidueSupport value outside T YL YR := by
  unfold movingFullResidueSupport
  rw [movingSquareLineSupport_modEq value T XL XR YL YR M hsquare hL hR,
    movingSignedGiantUnits_modEq value hvalue outside T hf XL XR YL YR
      (hL.of_dvd hunit) (hR.of_dvd hunit)]


theorem movingFullSupport_residue_iff {σ : Type*} (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR a b : ℕ) (M : ℤ) (hI : T.Integral value XL XR)
    (hunit : movingGiantUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    (movingFullOutsidePairwise value outside T XL XR ∧ movingNaturalGiantUnits value outside T XL XR) ↔
      XL.Coprime XR ∧ movingFullResidueSupport value outside T a b := by
  have hvalue : ∀ i, value i ≠ 0 := fun i => (hprime i).ne_zero
  rw [movingFullOutsidePairwise_square_iff value outside T hcoh hc hsmall XL XR hI,
    T.squareTests_iff_lines tier value hprime hdisjoint hlevels hfmod XL XR hI]
  have hsq : (∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
      let φ := MovingSlotReversal.naturalReduction (value i ^ 2) value
      φ (movingSlotLine o.path o.current).a * (XL : ZMod (value i ^ 2)) +
        φ (movingSlotLine o.path o.current).b * (XR : ZMod (value i ^ 2)) ≠ 0) ↔
      movingSquareLineSupport value T XL XR := by
    simp only [movingSquareLineSupport, Int.cast_natCast]
  rw [hsq, ← movingSignedGiantUnits_nat value hvalue outside T hf XL XR hI]
  change XL.Coprime XR ∧ movingFullResidueSupport value outside T XL XR ↔ _
  rw [movingFullResidueSupport_modEq value hvalue outside T hf XL XR a b M hunit hsquare hL hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical SchwartzMap

noncomputable def movingFullSupport {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) : Prop :=
  movingFullOutsidePairwise value outside T XL XR ∧ movingNaturalGiantUnits value outside T XL XR


noncomputable def movingSupportedWeight {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) (z : ℂ) : ℂ :=
  if movingFullSupport value outside T XL XR then z else 0

noncomputable def movingResidueSupportedWeight {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (a b : ℤ) (z : ℂ) : ℂ :=
  if movingFullResidueSupport value outside T a b then z else 0

theorem movingResidueSupportedWeight_norm {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (a b : ℤ) (z : ℂ) :
    ‖movingResidueSupportedWeight value outside T a b z‖ ≤ ‖z‖ := by
  unfold movingResidueSupportedWeight
  split_ifs <;> simp

theorem movingSupportedWeight_residue {σ : Type*} (tier : σ → ℕ) (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (hdisjoint : ∀ i j, tier i ≠ tier j → value i ≠ value j)
    (outside : List ℕ) {n : ℕ} (T : MovingSlotData σ n)
    (hlevels : T.Levels tier) (hcoh : T.RegularCoherent) (hc : T.CompensationPrimeData value)
    (hf : T.Frequencies (· ≠ 0))
    (hsmall : ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)))
    (hfmod : ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0))
    (XL XR a b : ℕ) (M : ℤ) (z : ℂ) (hI : z ≠ 0 → T.Integral value XL XR)
    (hunit : movingGiantUnitPeriod value outside T ∣ M)
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ M)
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    movingSupportedWeight value outside T XL XR z =
      if XL.Coprime XR then movingResidueSupportedWeight value outside T a b z else 0 := by
  by_cases hz : z = 0
  · simp [movingSupportedWeight, movingResidueSupportedWeight, hz]
  · have hs := movingFullSupport_residue_iff tier value hprime hdisjoint outside T hlevels hcoh hc
      hf hsmall hfmod XL XR a b M (hI hz) hunit hsquare hL hR
    unfold movingSupportedWeight movingFullSupport movingResidueSupportedWeight
    rw [hs]
    split_ifs <;> simp_all

theorem movingOriginalGiantWeight_integral {σ I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (childBound pivotBound : ℕ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ)
    (hw : movingOriginalGiantWeight q value childBound pivotBound F E g Dq S
      ψ X lo hi φ G T t XL XR ≠ 0) : T.Integral value XL XR := by
  exact MovingSlotData.ArithmeticSupport.integral value hvalue childBound pivotBound T XL XR
    (movingSlotWeight_arithmeticSupport value hvalue childBound pivotBound _ _ T t hT hf XL XR hw)


theorem movingOriginalGiantWeight_full_factor {σ I : Type*} (q : I → ℕ)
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
    (hunit : movingGiantUnitPeriod value outside T ∣ (M : ℤ))
    (hsquare : ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := T.formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound hf (.prime false) (.prime true)
    movingSupportedWeight value outside T XL XR
      (movingOriginalGiantWeight q value childBound pivotBound F E g Dq S ψ X lo hi φ G T t XL XR) =
      if XL.Coprime XR then
        movingResidueSupportedWeight value outside T a b
          (movingResidueCoefficient q value F E g Dq S T nodes a b) *
            movingRealKernel value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  dsimp only
  have hvalue : ∀ i, value i ≠ 0 := fun i => (hprime i).ne_zero
  rw [movingSupportedWeight_residue tier value hprime hdisjoint outside T hlevels hcoh hc hf
    hsmall hfmod XL XR a b M _
    (movingOriginalGiantWeight_integral q value hvalue childBound pivotBound F E g Dq S
      ψ X lo hi φ G T t hT hf XL XR) hunit hsquare hL hR,
    movingOriginalGiantWeight_factor q value hvalue childBound pivotBound F E g hg Dq S
      ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout T t hT hf XL XR a b M hM hMq hL hR]
  split_ifs
  · unfold movingResidueSupportedWeight
    split_ifs <;> simp
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportedPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical ComplexConjugate SchwartzMap

theorem movingSupportedPair_norm {σ : Type*} (value : σ → ℕ) (outside : List ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (a b : ℤ) (c : Bool → ℂ) :
    ‖movingResidueSupportedWeight value outside (T false) a b (c false) *
      conj (movingResidueSupportedWeight value outside (T true) a b (c true))‖ ≤
      ‖c false * conj (c true)‖ := by
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_mul (movingResidueSupportedWeight_norm value outside _ a b _)
    (movingResidueSupportedWeight_norm value outside _ a b _) (norm_nonneg _) (norm_nonneg _)

theorem movingOriginalGiantWeight_supported_pair_factor {σ I : Type*} (q : I → ℕ)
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
    (XL XR a b M : ℕ)
    (hM : ∀ b, movingTopPeriod value (fun i => (hprime i).ne_zero) childBound pivotBound (T b) (hf b) ∣ M)
    (hMq : ∀ b, ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value (T b) ∣ (M : ℤ))
    (hunit : ∀ b, movingGiantUnitPeriod value outside (T b) ∣ (M : ℤ))
    (hsquare : ∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    let nodes := fun b => (T b).formulaNodes value (fun i => (hprime i).ne_zero) childBound pivotBound (hf b) (.prime false) (.prime true)
    let c := fun side => movingResidueSupportedWeight value outside (T side) a b
      (movingResidueCoefficient q value (F side) (E side) g (Dq side) S (T side) (nodes side) a b)
    movingSupportedWeight value outside (T false) XL XR
      (movingOriginalGiantWeight q value childBound pivotBound (F false) (E false) g (Dq false) S
        ψ X lo hi φ G (T false) (t false) XL XR) *
      conj (movingSupportedWeight value outside (T true) XL XR
        (movingOriginalGiantWeight q value childBound pivotBound (F true) (E true) g (Dq true) S
          ψ X lo hi φ G (T true) (t true) XL XR)) =
      if XL.Coprime XR then (c false * conj (c true)) *
        movingRealKernelPair value T nodes ψ X lo hi hlo hhi φ G XL XR else 0 := by
  dsimp only
  rw [movingOriginalGiantWeight_full_factor q tier value hprime hdisjoint outside childBound pivotBound
    (F false) (E false) g hg (Dq false) S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    (T false) (t false) (hT false) (hlevels false) (hcoh false) (hc false) (hf false)
    (hsmall false) (hfmod false) XL XR a b M (hM false) (hMq false) (hunit false) (hsquare false) hL hR,
    movingOriginalGiantWeight_full_factor q tier value hprime hdisjoint outside childBound pivotBound
    (F true) (E true) g hg (Dq true) S ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
    (T true) (t true) (hT true) (hlevels true) (hcoh true) (hc true) (hf true)
    (hsmall true) (hfmod true) XL XR a b M (hM true) (hMq true) (hunit true) (hsquare true) hL hR]
  by_cases hp : XL.Coprime XR
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, map_mul, movingRealKernelPair]
    ring
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, map_zero, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSmallFrequencyUnits.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem MovingSlotData.Frequencies.mono {σ : Type*} {P Q : ℤ → Prop}
    {n : ℕ} {T : MovingSlotData σ n} (h : T.Frequencies P) (hPQ : ∀ s, P s → Q s) :
    T.Frequencies Q := by
  induction T with
  | leaf => exact hPQ _ h
  | node s CL CR U left right ihL ihR => exact ⟨hPQ s h.1, ihL h.2.1, ihR h.2.2⟩

theorem small_prime_frequency_unit (p : ℕ) (hp : p.Prime) (s : ℤ)
    (hs : s ≠ 0) (hsp : s.natAbs < p) : IsCoprime s (p : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  exact (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hs) hsp)).symm

theorem MovingSlotData.small_frequency_units {σ : Type*} (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (V : ℕ) (hlarge : ∀ i, V < value i)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (hV : T.Frequencies (fun s => s.natAbs ≤ V)) :
    ∀ i, T.Frequencies (fun s => IsCoprime s (value i : ℤ)) := by
  intro i
  induction T with
  | leaf s regular => exact small_prime_frequency_unit (value i) (hprime i) s hf (hV.trans_lt (hlarge i))
  | node s CL CR U left right ihL ihR =>
    exact ⟨small_prime_frequency_unit (value i) (hprime i) s hf.1 (hV.1.trans_lt (hlarge i)),
      ihL hf.2.1 hV.2.1, ihR hf.2.2 hV.2.2⟩

theorem MovingSlotData.small_frequency_residues {σ : Type*} (value : σ → ℕ)
    (hprime : ∀ i, (value i).Prime) (V : ℕ) (hlarge : ∀ i, V < value i)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (hV : T.Frequencies (fun s => s.natAbs ≤ V)) :
    ∀ i, T.Frequencies (fun s => (s : ZMod (value i)) ≠ 0) := by
  intro i
  let : Fact (value i).Prime := ⟨hprime i⟩
  apply (T.small_frequency_units value hprime V hlarge hf hV i).mono
  intro s hs
  have hu : IsUnit (s : ZMod (value i)) := by
    apply isCoprime_zero_right.mp
    simpa only [Int.cast_natCast, ZMod.natCast_self] using hs.intCast (R := ZMod (value i))
  exact hu.ne_zero

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingUnitSampleBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def MovingSlotData.RegularLengthLE {σ : Type*} (D : ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, T@(.leaf _ _) => T.regularSlots.length ≤ D
  | _, T@(.node _ _ _ _ left right) =>
      T.regularSlots.length ≤ D ∧ left.RegularLengthLE D ∧ right.RegularLengthLE D

theorem MovingSlotData.RegularLengthLE.mono {σ : Type*} {n D E : ℕ}
    {T : MovingSlotData σ n} (h : T.RegularLengthLE D) (hDE : D ≤ E) :
    T.RegularLengthLE E := by
  induction T with
  | leaf => exact h.trans hDE
  | node s CL CR U left right ihL ihR =>
    exact ⟨h.1.trans hDE, ihL h.2.1, ihR h.2.2⟩

theorem buildMovingSlotData_regular_length {σ : Type*} (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
    (A B : ℕ) (hsmall : MovingLeafLengthLE n small A) (hbulk : MovingLeafLengthLE n bulk B) :
    (buildMovingSlotData n t small bulk samples).RegularLengthLE (2 ^ n * (A + B + 4 * n)) := by
  induction samples generalizing A B with
  | leaf =>
    simpa only [buildMovingSlotData, MovingSlotData.RegularLengthLE, MovingSlotData.regularSlots,
      flattenMovingSlots, List.length_append, pow_zero, Nat.mul_zero, Nat.add_zero, one_mul] using
      Nat.add_le_add hsmall hbulk
  | @node n samples left right ihL ihR =>
    have hleft := ihL t.2.1 (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.1)
      bulk.1 (4 + A) B (moving_append_length_le n _ _ 4 A
        (moving_compensation_length n samples) hsmall.1) hbulk.1
    have hright := ihR t.2.2 (appendMovingSlotLeaves n (movingCompensationSlots n samples) small.2)
      bulk.2 (4 + A) B (moving_append_length_le n _ _ 4 A
        (moving_compensation_length n samples) hsmall.2) hbulk.2
    have hD : 2 ^ n * (4 + A + B + 4 * n) ≤ 2 ^ (n + 1) * (A + B + 4 * (n + 1)) := by
      rw [show 4 + A + B + 4 * n = A + B + 4 * (n + 1) by omega]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨?_, hleft.mono hD, hright.mono hD⟩
    have hp := (buildMovingSlotData_regular_perm (n + 1) t small bulk (.node samples left right)).length_eq
    change (buildMovingSlotData (n + 1) t small bulk (.node samples left right)).regularSlots.length ≤ _
    rw [hp, List.length_append]
    have hs := moving_flatten_length_le (n + 1) small A hsmall
    have hb := moving_flatten_length_le (n + 1) bulk B hbulk
    exact (Nat.add_le_add hs hb).trans (by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega))

theorem MovingSlotData.RegularLengthLE.product_bound {σ : Type*} {n D : ℕ}
    (T : MovingSlotData σ n) (hT : T.RegularLengthLE D) (value : σ → ℕ)
    (P : ℕ) (hP : 1 ≤ P) (hvalue : ∀ i, value i ≤ P) :
    T.RegularBound value (P ^ D) := by
  induction T with
  | leaf s regular =>
    exact (movingNaturalProduct_le_pow value P hvalue regular).trans (Nat.pow_le_pow_right hP hT)
  | node s CL CR U left right ihL ihR =>
    exact ⟨(movingNaturalProduct_le_pow value P hvalue (CL ++ CR)).trans
      (Nat.pow_le_pow_right hP hT.1), ihL hT.2.1, ihR hT.2.2⟩

theorem MovingSlotData.RegularBound.mono {σ : Type*} {n B C : ℕ}
    (T : MovingSlotData σ n) (value : σ → ℕ) (h : T.RegularBound value B) (hBC : B ≤ C) :
    T.RegularBound value C := by
  induction T with
  | leaf => exact h.trans hBC
  | node s CL CR U left right ihL ihR => exact ⟨h.1.trans hBC, ihL h.2.1, ihR h.2.2⟩


theorem movingSample_unitPeriod_bound {σ : Type*} (value : σ → ℕ)
    (P V : ℕ) (hP : 1 ≤ P) (hV : 1 ≤ V) (hvalue : ∀ i, value i ≤ P)
    (outside : List ℕ) (hout : 1 ≤ outside.prod)
    (n : ℕ) (t : FrequencyTree ℤ n) (small bulk : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n) (A B : ℕ)
    (hsmall : MovingLeafLengthLE n small A) (hbulk : MovingLeafLengthLE n bulk B)
    (hfreq : (buildMovingSlotData n t small bulk samples).Frequencies (fun s => s.natAbs ≤ V)) :
    (movingGiantUnitPeriod value outside (buildMovingSlotData n t small bulk samples)).natAbs ≤
      (V * P ^ (2 ^ n * (A + B + 4 * n) + 4 * 2 ^ n) * outside.prod) ^ movingGiantUnitExponent n := by
  let D := 2 ^ n * (A + B + 4 * n)
  let K := V * P ^ (D + 4 * 2 ^ n) * outside.prod
  have hp : 1 ≤ P ^ (D + 4 * 2 ^ n) := Nat.one_le_pow _ _ hP
  have hvK : V ≤ K := by
    change V ≤ V * P ^ (D + 4 * 2 ^ n) * outside.prod
    calc
      V = V * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left V hp) hout
  have hpK : P ^ (D + 4 * 2 ^ n) ≤ K := by
    change P ^ (D + 4 * 2 ^ n) ≤ V * P ^ (D + 4 * 2 ^ n) * outside.prod
    calc
      _ = 1 * P ^ (D + 4 * 2 ^ n) * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hV) hout
  have hoK : outside.prod ≤ K := by
    change outside.prod ≤ V * P ^ (D + 4 * 2 ^ n) * outside.prod
    calc
      _ = (1 * 1) * outside.prod := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hV hp)
  have hD : P ^ D ≤ K := (Nat.pow_le_pow_right hP (Nat.le_add_right _ _)).trans hpK
  have hc : P ^ (4 * 2 ^ n) ≤ K :=
    (Nat.pow_le_pow_right hP (Nat.le_add_left _ _)).trans hpK
  exact movingGiantUnitPeriod_bound value outside _ K
    (hfreq.mono (fun _ hs => hs.trans hvK))
    ((buildMovingSlotData_compensation_bound value P hP hvalue n t small bulk samples).mono value hc)
    (MovingSlotData.RegularBound.mono _ value
      (MovingSlotData.RegularLengthLE.product_bound _
        (buildMovingSlotData_regular_length n t small bulk samples A B hsmall hbulk) value P hP hvalue) hD) hoK

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem MovingSlotData.compensation_dvd_spectatorDenominator {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) :
    ∀ o ∈ T.occurrences, ∀ i ∈ o.current.compensationSlots,
      (value i : ℤ) ∣ movingSpectatorDenominator value T := by
  induction T with
  | leaf => simp [occurrences]
  | node s CL CR U left right ihL ihR =>
    intro o ho i hi
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      have hd : value i ∣ MovingSlotReversal.naturalProduct value U :=
        List.dvd_prod (List.mem_map.mpr ⟨i, hi, rfl⟩)
      have hz : (value i : ℤ) ∣ (MovingSlotReversal.naturalProduct value U : ℤ) := by exact_mod_cast hd
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz s) _) _
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (ihL o' ho' i hi) _) _
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        exact dvd_mul_of_dvd_right (ihR o' ho' i hi) _

noncomputable def movingFullPairModulusBase {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) : ℕ :=
  ∏ b : Bool, movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S *
    (movingGiantUnitPeriod value outside (T b)).natAbs

noncomputable def movingFullPairModulus {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) : ℕ :=
  (movingFullPairModulusBase value hvalue outside childBound pivotBound T hf q S) ^ 2

theorem movingFullPairModulus_components {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) (b : Bool) :
    movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S ∣
      movingFullPairModulusBase value hvalue outside childBound pivotBound T hf q S ∧
    (movingGiantUnitPeriod value outside (T b)).natAbs ∣
      movingFullPairModulusBase value hvalue outside childBound pivotBound T hf q S := by
  have h := Finset.dvd_prod_of_mem
    (fun b => movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S *
      (movingGiantUnitPeriod value outside (T b)).natAbs) (Finset.mem_univ b)
  exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩

theorem movingFullPairModulus_pos {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (hout : outside.prod ≠ 0)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) (hq : ∀ i ∈ S, 0 < q i) :
    0 < movingFullPairModulus value hvalue outside childBound pivotBound T hf q S := by
  apply pow_pos
  apply Finset.prod_pos
  intro b _
  exact Nat.mul_pos (movingSpectatorModulus_pos value hvalue childBound pivotBound (T b) (hf b) q S hq)
    (Int.natAbs_pos.mpr (movingGiantUnitPeriod_ne_zero value hvalue outside hout (T b) (hf b)))


theorem movingFullPairModulus_tests {σ I : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (outside : List ℕ) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (hf : ∀ b, (T b).Frequencies (· ≠ 0))
    (q : I → ℕ) (S : Finset I) :
    let M := movingFullPairModulus value hvalue outside childBound pivotBound T hf q S
    (∀ b, movingTopPeriod value hvalue childBound pivotBound (T b) (hf b) ∣ M) ∧
    (∀ b, ∀ i ∈ S, (q i : ℤ) * movingSpectatorDenominator value (T b) ∣ (M : ℤ)) ∧
    (∀ b, movingGiantUnitPeriod value outside (T b) ∣ (M : ℤ)) ∧
    (∀ b, ∀ o ∈ (T b).occurrences, ∀ i ∈ o.current.compensationSlots, (value i ^ 2 : ℤ) ∣ (M : ℤ)) := by
  let N := movingFullPairModulusBase value hvalue outside childBound pivotBound T hf q S
  have hN : N ∣ N ^ 2 := ⟨N, pow_two N⟩
  have hc := movingFullPairModulus_components value hvalue outside childBound pivotBound T hf q S
  have hs (b : Bool) : movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S ∣ N ^ 2 :=
    (hc b).1.trans hN
  refine ⟨fun b => (movingTopPeriod_dvd_spectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S).trans (hs b),
    fun b i hi => ?_, fun b => ?_, fun b o ho i hi => ?_⟩
  · exact (spectator_dvd_movingSpectatorModulus value hvalue childBound pivotBound (T b) (hf b) q S i hi).trans
      (by exact_mod_cast hs b)
  · exact (Int.dvd_natAbs.mpr (dvd_refl (movingGiantUnitPeriod value outside (T b)))).trans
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

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLeafPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def MovingSlotData.bulkLeafPolynomials {σ : Type*} (value : σ → ℝ) (i : σ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ →
      TreeLeafIndex n → Polynomial ℝ
  | _, .leaf _ regular, L, R, _ => L * R * bulkSlotProduct value i regular
  | _, .node s CL CR u left right, L, R, j =>
      let p := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial value i L R
      match j with
      | .inl j => left.bulkLeafPolynomials value i p L j
      | .inr j => right.bulkLeafPolynomials value i p R j

theorem MovingSlotData.bulkLeafPolynomials_eval {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (p : ℝ) (j : TreeLeafIndex n) :
    (T.bulkLeafPolynomials value i L R j).eval (p : ℝ) =
      T.realValueLeafModuli (Function.update value i p) (L.eval (p : ℝ)) (R.eval (p : ℝ)) j := by
  induction T generalizing L R with
  | leaf => simp only [bulkLeafPolynomials, Polynomial.eval_mul, bulkSlotProduct_eval,
      realValueLeafModuli]
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_eval
      value i hT.1 L R p
    cases j with
    | inl j => simp only [bulkLeafPolynomials, realValueLeafModuli, ihL hT.2.1, hp]
    | inr j => simp only [bulkLeafPolynomials, realValueLeafModuli, ihR hT.2.2, hp]


theorem MovingSlotData.bulkLeafPolynomials_degree {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (d D e : ℕ)
    (hsize : T.SizeLE d) (hregular : T.RegularLengthLE D)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) (j : TreeLeafIndex n) :
    (T.bulkLeafPolynomials value i L R j).natDegree ≤ 2 * (n * d + e) + D := by
  induction T generalizing L R e with
  | leaf s regular =>
    change (L * R * bulkSlotProduct value i regular).natDegree ≤ _
    apply Polynomial.natDegree_mul_le.trans
    have hr := bulkSlotProduct_degree value i regular
    have hLR := Polynomial.natDegree_mul_le (p := L) (q := R)
    change regular.length ≤ D at hregular
    omega
  | @node n s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_degree
      value i L R d e ⟨hsize.2.1, hsize.1, hsize.2.2.1⟩ hL hR
    have hLe : L.natDegree ≤ d + e := hL.trans (Nat.le_add_left _ _)
    have hRe : R.natDegree ≤ d + e := hR.trans (Nat.le_add_left _ _)
    have hn : n * d + (d + e) = (n + 1) * d + e := by ring
    cases j with
    | inl j =>
      simpa only [bulkLeafPolynomials, hn] using
        ihL _ _ (d + e) hsize.2.2.2.1 hregular.2.1 hp hLe j
    | inr j =>
      simpa only [bulkLeafPolynomials, hn] using
        ihR _ _ (d + e) hsize.2.2.2.2 hregular.2.2 hp hRe j

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkNodePolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def MovingSlotData.bulkNodePolynomials {σ : Type*} (value : σ → ℝ) (i : σ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ → List (ℕ × Polynomial ℝ)
  | _, .leaf _ _, _, _ => []
  | n + 1, .node s CL CR u left right, L, R =>
      let p := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial value i L R
      (n + 1, p) :: (left.bulkNodePolynomials value i p L ++ right.bulkNodePolynomials value i p R)

theorem MovingSlotData.bulkNodePolynomials_length {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) :
    (T.bulkNodePolynomials value i L R).length = 2 ^ n - 1 := by
  induction T generalizing L R with
  | leaf => rfl
  | @node n s CL CR u left right ihL ihR =>
    simp only [bulkNodePolynomials, List.length_cons, List.length_append, ihL, ihR, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem MovingSlotData.bulkNodePolynomials_degree {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (d e : ℕ)
    (hsize : T.SizeLE d) (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    ∀ f ∈ T.bulkNodePolynomials value i L R, f.2.natDegree ≤ n * d + e := by
  induction T generalizing L R e with
  | leaf => simp [bulkNodePolynomials]
  | @node n s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_degree
      value i L R d e ⟨hsize.2.1, hsize.1, hsize.2.2.1⟩ hL hR
    have hLe : L.natDegree ≤ d + e := hL.trans (Nat.le_add_left _ _)
    have hRe : R.natDegree ≤ d + e := hR.trans (Nat.le_add_left _ _)
    intro f hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst f
      exact hp.trans (by rw [Nat.succ_mul]; omega)
    · have hn : n * d + (d + e) = (n + 1) * d + e := by ring
      rcases List.mem_append.mp hf with hf | hf
      · simpa only [hn] using ihL _ _ (d + e) hsize.2.2.2.1 hp hLe f hf
      · simpa only [hn] using ihR _ _ (d + e) hsize.2.2.2.2 hp hRe f hf

theorem MovingSlotData.bulkNodePolynomials_value {σ : Type*} (value : σ → ℝ) (i : σ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.CompensationAbsent i) (L R : Polynomial ℝ) (p : ℝ) :
    ((T.bulkNodePolynomials value i L R).map
      (fun f => (positiveLogCutoff φ (G f.1) (f.2.eval (p : ℝ)) : ℂ))).prod =
      realValueNodeCutoff (Function.update value i p) φ G T
        (L.eval (p : ℝ)) (R.eval (p : ℝ)) := by
  induction T generalizing L R with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).bulkPivotPolynomial_eval
      value i hT.1 L R p
    simp only [bulkNodePolynomials, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, ihL hT.2.1, ihR hT.2.2, hp, realValueNodeCutoff]
    ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkNodeFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def bulkNodeFactors {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    Fin (T.bulkNodePolynomials value i L R).length → ClippedPolynomialFactor := fun j =>
  let f := (T.bulkNodePolynomials value i L R)[j]
  logCutoffPolynomialFactor f.2 φ (G f.1) B D hB hD hφ hlip

theorem bulkNodeFactors_value {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℝ) :
    smoothPolynomialWeight (bulkNodeFactors value i T L R φ G B D hB hD hφ hlip) (p : ℝ) =
      realValueNodeCutoff (Function.update value i p) φ G T (L.eval (p : ℝ)) (R.eval (p : ℝ)) := by
  unfold smoothPolynomialWeight
  simp only [bulkNodeFactors, logCutoffPolynomialFactor_value _ _ _ _ _ _ _ hφ hlip hout]
  rw [← T.bulkNodePolynomials_value value i φ G hT L R p]
  exact (Fin.prod_ofFn _).symm.trans (congrArg List.prod
    (List.ofFn_getElem_eq_map (T.bulkNodePolynomials value i L R)
      (fun f => (positiveLogCutoff φ (G f.1) (f.2.eval (p : ℝ)) : ℂ))))

theorem bulkNodeFactors_budget {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    smoothPolynomialBudget (bulkNodeFactors value i T L R φ G B D hB hD hφ hlip) =
      (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  unfold smoothPolynomialBudget
  simp only [bulkNodeFactors, logCutoffPolynomialFactor_budget, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, T.bulkNodePolynomials_length]

theorem bulkNodeFactors_degree {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (d e : ℕ) (hsize : T.SizeLE d) (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    (j : Fin (T.bulkNodePolynomials value i L R).length) :
    (bulkNodeFactors value i T L R φ G B D hB hD hφ hlip j).polynomial.natDegree ≤ n * d + e :=
  T.bulkNodePolynomials_degree value i L R d e hsize hL hR _ (List.getElem_mem j.isLt)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkFourierFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate

noncomputable def bulkFourierFactors {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) : Fin (2 ^ n) → ClippedPolynomialFactor :=
  fun j =>
    let leaf := (movingLeafIndexEquiv n).symm j
    let f := fourierPolynomialFactor (Polynomial.C X⁻¹ * T.bulkLeafPolynomials value i L R leaf)
      ψ (T.leafFrequencies leaf) lo hi hlo hhi
    if treeLeafTupleEquiv Bool n (transferConjugations n false) leaf then f.conjugate else f

theorem bulkFourierFactors_degree {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (d D e : ℕ)
    (hsize : T.SizeLE d) (hregular : T.RegularLengthLE D)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) (j : Fin (2 ^ n)) :
    (bulkFourierFactors value i T L R ψ X lo hi hlo hhi j).polynomial.natDegree ≤
      2 * (n * d + e) + D := by
  have hp := T.bulkLeafPolynomials_degree value i L R d D e hsize hregular hL hR
    ((movingLeafIndexEquiv n).symm j)
  have hn : (Polynomial.C X⁻¹ * T.bulkLeafPolynomials value i L R
      ((movingLeafIndexEquiv n).symm j)).natDegree ≤ 2 * (n * d + e) + D := by
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, zero_add] using hp)
  dsimp only [bulkFourierFactors]
  split_ifs <;> exact hn

theorem bulkFourierFactors_value {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (p : ℝ) :
    smoothPolynomialWeight (bulkFourierFactors value i T L R ψ X lo hi hlo hhi) (p : ℝ) =
      realValueFourierWeight (Function.update value i p) T ψ X lo hi hlo hhi
        (L.eval (p : ℝ)) (R.eval (p : ℝ)) := by
  unfold smoothPolynomialWeight realValueFourierWeight
  rw [← (movingLeafIndexEquiv n).prod_comp]
  apply Finset.prod_congr rfl
  intro leaf _
  have hm := T.bulkLeafPolynomials_eval value i hT L R p leaf
  have he : (Polynomial.C X⁻¹ * T.bulkLeafPolynomials value i L R leaf).eval (p : ℝ) =
      T.realValueLeafModuli (Function.update value i p) (L.eval (p : ℝ)) (R.eval (p : ℝ)) leaf / X := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hm]
    ring
  simp only [bulkFourierFactors, Equiv.symm_apply_apply]
  split_ifs <;> simp only [ClippedPolynomialFactor.conjugate, ClippedPolynomialFactor.value,
    fourierPolynomialFactor, he, Polynomial.eval_X]

theorem bulkFourierFactors_budget {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) :
    smoothPolynomialBudget (bulkFourierFactors value i T L R ψ X lo hi hlo hhi) ≤
      movingFourierVariationBudget ψ V lo hi n := by
  unfold smoothPolynomialBudget movingFourierVariationBudget
  calc
    _ ≤ ∏ _j : Fin (2 ^ n),
        (2 * SchwartzMap.seminorm ℝ 0 0 ψ +
          (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 0 1 ψ * V) * (hi - lo)) := by
      apply Finset.prod_le_prod₀
      · intro j _
        let f := bulkFourierFactors value i T L R ψ X lo hi hlo hhi j
        exact add_nonneg (mul_nonneg (by norm_num) f.bound_nonneg)
          (mul_nonneg f.lip_nonneg (sub_nonneg.mpr f.lo_le_hi))
      · intro j _
        have hv := T.leafFrequencies_bound V hV ((movingLeafIndexEquiv n).symm j)
        have hd := mul_le_mul_of_nonneg_left hv (schwartz_profile_lip_nonneg ψ)
        have he := mul_le_mul_of_nonneg_right
          (add_le_add (le_rfl : SchwartzMap.seminorm ℝ 0 0 ψ ≤ SchwartzMap.seminorm ℝ 0 0 ψ) hd)
          (sub_nonneg.mpr hhi)
        dsimp only [bulkFourierFactors]
        split_ifs <;> exact add_le_add le_rfl he
    _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSmoothFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def bulkSmoothFactors {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    Fin (2 ^ n + (T.bulkNodePolynomials value i L R).length) → ClippedPolynomialFactor :=
  Fin.append (bulkFourierFactors value i T L R ψ X lo hi hlo hhi)
    (bulkNodeFactors value i T L R φ G B D hB hD hφ hlip)

theorem bulkSmoothFactors_value {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℝ) :
    smoothPolynomialWeight (bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip)
      (p : ℝ) = realValueSmoothWeight (Function.update value i p) T ψ X lo hi hlo hhi φ G
        (L.eval (p : ℝ)) (R.eval (p : ℝ)) := by
  simp only [smoothPolynomialWeight, bulkSmoothFactors, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]
  exact congrArg₂ (· * ·) (bulkFourierFactors_value value i T hT L R ψ X lo hi hlo hhi p)
    (bulkNodeFactors_value value i T hT L R φ G B D hB hD hφ hlip hout p)

theorem bulkSmoothFactors_budget {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    smoothPolynomialBudget (bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) ≤
      movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  change smoothPolynomialBudget (Fin.append _ _) ≤ _
  simp only [smoothPolynomialBudget, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  change smoothPolynomialBudget (bulkFourierFactors value i T L R ψ X lo hi hlo hhi) *
    smoothPolynomialBudget (bulkNodeFactors value i T L R φ G B D hB hD hφ hlip) ≤ _
  rw [bulkNodeFactors_budget]
  apply mul_le_mul_of_nonneg_right (bulkFourierFactors_budget value i T L R ψ X lo hi V hlo hhi hV)
  have hE := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
  positivity

theorem bulkSmoothFactors_nat_value {σ : Type*} (value : σ → ℕ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (p : ℕ) :
    smoothPolynomialWeight (bulkSmoothFactors (fun j => (value j : ℝ)) i T L R ψ X lo hi
      hlo hhi φ G B D hB hD hφ hlip) (p : ℝ) =
      movingRealSmoothWeight (Function.update value i p) T ψ X lo hi hlo hhi φ G
        (L.eval (p : ℝ)) (R.eval (p : ℝ)) := by
  have hv : Function.update (fun j => (value j : ℝ)) i (p : ℝ) =
      (fun j => (Function.update value i p j : ℝ)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [bulkSmoothFactors_value (fun j => (value j : ℝ)) i T hT L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip hout (p : ℝ), hv, realValueSmoothWeight_nat]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSmoothRootCuts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem bulkSmoothFactors_root_cuts {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (d r e : ℕ) (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e) :
    ∃ S : Finset ℝ,
      S.card ≤ (2 ^ n + (T.bulkNodePolynomials value i L R).length) * (2 * (n * d + e) + r) ∧
      ∀ j z, z ∈ (bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip j).polynomial.derivative.roots → z ∈ S := by
  let F := bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let H := 2 * (n * d + e) + r
  let S := polynomialRootCuts (fun j => (F j).polynomial.derivative)
  have hd (j) : (F j).polynomial.natDegree ≤ H := by
    refine Fin.addCases ?_ ?_ j
    · intro j
      simp only [F, bulkSmoothFactors, Fin.append_left]
      exact bulkFourierFactors_degree value i T L R ψ X lo hi hlo hhi d r e hsize hregular hL hR j
    · intro j
      simp only [F, bulkSmoothFactors, Fin.append_right]
      have h := bulkNodeFactors_degree value i T L R φ G B D hB hD hφ hlip d e hsize hL hR j
      exact h.trans (by dsimp only [H]; omega)
  have hdr (j) : (F j).polynomial.derivative.natDegree ≤ H :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hd j))
  refine ⟨S, ?_, ?_⟩
  · apply (polynomialRootCuts_card _).trans
    calc
      _ ≤ ∑ _j, H := Finset.sum_le_sum (fun j _ => hdr j)
      _ = _ := by simp [H]
  · intro j z hz
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr hz⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap
open MeasureTheory

noncomputable def bulkPrimeSmoothSum {σ : Type*} (value : σ → ℕ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (q a : ℕ) (u v : ℝ) : ℂ :=
  ∑ p ∈ primeLogCellSet q a u v,
    movingRealSmoothWeight (Function.update value i p) T ψ X lo hi hlo hhi φ G
      (L.eval (p : ℝ)) (R.eval (p : ℝ)) * ((p : ℝ)⁻¹ : ℂ)

theorem bulkPrimeSmoothSum_polynomial {σ : Type*} (value : σ → ℕ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (q a : ℕ) (u v : ℝ) :
    bulkPrimeSmoothSum value i T L R ψ X lo hi hlo hhi φ G q a u v =
      complexPrimeInterval q a u v (fun y => smoothPolynomialWeight
        (bulkSmoothFactors (fun j => (value j : ℝ)) i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) (Real.exp y)) := by
  unfold bulkPrimeSmoothSum primeLogCellSet complexPrimeInterval
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ Nat.ModEq q p a
  · rw [ite_eq_left hp, ite_eq_left hp]
    dsimp only
    rw [Real.exp_log (show (0 : ℝ) < p by exact_mod_cast hp.1.pos)]
    rw [bulkSmoothFactors_nat_value value i T hT L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout p]
  · rw [ite_eq_right hp, ite_eq_right hp]


theorem PublishedProgressionInput.bulk_prime_comparison (P : PublishedProgressionInput)
    {σ : Type*} (value : σ → ℕ) (i : σ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.CompensationAbsent i) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r e : ℕ) (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let F := bulkSmoothFactors (fun j => (value j : ℝ)) i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    let K := (2 ^ n + (T.bulkNodePolynomials (fun j => (value j : ℝ)) i L R).length) * (2 * (n * d + e) + r)
    ‖bulkPrimeSmoothSum value i T L R ψ X lo hi hlo hhi φ G q a u v -
      ∫ y in Set.Ioc u v, smoothPolynomialWeight F (Real.exp y) *
        (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      (K + 1 : ℕ) *
        (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)) := by
  dsimp only
  obtain ⟨S, hcard, hroots⟩ := bulkSmoothFactors_root_cuts (fun j => (value j : ℝ)) i T L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e hsize hregular hL hR
  rw [bulkPrimeSmoothSum_polynomial value i T hT L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
  apply (P.smooth_prime_all_roots hQ hq hqQ ha u v hu huv hshort _ S hroots).trans
  have hC := P.errorConstant_nonneg
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul
  · exact_mod_cast Nat.add_le_add_right hcard 1
  · exact bulkSmoothFactors_budget (fun j => (value j : ℝ)) i T L R ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip
  · exact smoothPolynomialBudget_nonneg _
  · positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RealBulkPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap
open MeasureTheory

noncomputable def realBulkPrimeSmoothSum {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (q a : ℕ) (u v : ℝ) : ℂ :=
  ∑ p ∈ primeLogCellSet q a u v,
    realValueSmoothWeight (Function.update value i p) T ψ X lo hi hlo hhi φ G
      (L.eval (p : ℝ)) (R.eval (p : ℝ)) * ((p : ℝ)⁻¹ : ℂ)

theorem realBulkPrimeSmoothSum_polynomial {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (q a : ℕ) (u v : ℝ) :
    realBulkPrimeSmoothSum value i T L R ψ X lo hi hlo hhi φ G q a u v =
      complexPrimeInterval q a u v (fun y => smoothPolynomialWeight
        (bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) (Real.exp y)) := by
  unfold realBulkPrimeSmoothSum primeLogCellSet complexPrimeInterval
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime ∧ Nat.ModEq q p a
  · rw [ite_eq_left hp, ite_eq_left hp]
    dsimp only
    rw [Real.exp_log (show (0 : ℝ) < p by exact_mod_cast hp.1.pos)]
    rw [bulkSmoothFactors_value value i T hT L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout p]
  · rw [ite_eq_right hp, ite_eq_right hp]


theorem PublishedProgressionInput.real_bulk_prime_comparison (P : PublishedProgressionInput)
    {σ : Type*} (value : σ → ℝ) (i : σ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : T.CompensationAbsent i) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (d r e : ℕ) (hsize : T.SizeLE d) (hregular : T.RegularLengthLE r)
    (hL : L.natDegree ≤ e) (hR : R.natDegree ≤ e)
    {Q q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1) :
    let F := bulkSmoothFactors value i T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
    let K := (2 ^ n + (T.bulkNodePolynomials value i L R).length) * (2 * (n * d + e) + r)
    ‖realBulkPrimeSmoothSum value i T L R ψ X lo hi hlo hhi φ G q a u v -
      ∫ y in Set.Ioc u v, smoothPolynomialWeight F (Real.exp y) *
        (selectedPrimeLogDensity P Q q a y : ℂ)‖ ≤
      (K + 1 : ℕ) *
        (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1)) *
        (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt u) +
          Real.exp (-P.kappa * u / Real.log (4 * (Q : ℝ))) + 2 * Real.exp (-u)) := by
  dsimp only
  obtain ⟨S, hcard, hroots⟩ := bulkSmoothFactors_root_cuts value i T L R ψ X lo hi hlo hhi
    φ G B D hB hD hφ hlip d r e hsize hregular hL hR
  rw [realBulkPrimeSmoothSum_polynomial value i T hT L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout]
  apply (P.smooth_prime_all_roots hQ hq hqQ ha u v hu huv hshort _ S hroots).trans
  have hC := P.errorConstant_nonneg
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul
  · exact_mod_cast Nat.add_le_add_right hcard 1
  · exact bulkSmoothFactors_budget value i T L R ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip
  · exact smoothPolynomialBudget_nonneg _
  · positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkLogContinuity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap ComplexConjugate BoundedContinuousFunction

noncomputable def bulkLogValues {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (x : σ → ℝ) (i : σ) : ℝ := if i ∈ S then Real.exp (x i) else base i

theorem bulkLogValues_update {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (x : σ → ℝ) (i : σ) (hi : i ∈ S) (t : ℝ) :
    bulkLogValues base S (Function.update x i t) =
      Function.update (bulkLogValues base S x) i (Real.exp t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [bulkLogValues, hi, ite_true, Function.update_self]
  · simp only [bulkLogValues, Function.update_of_ne hj]

theorem bulkLogValues_nat {σ : Type*} (base sample : σ → ℕ) (S : Finset σ)
    (hp : ∀ i ∈ S, 0 < sample i) :
    bulkLogValues (fun i => (base i : ℝ)) S (fun i => Real.log (sample i)) =
      (fun i => ((if i ∈ S then sample i else base i : ℕ) : ℝ)) := by
  funext i
  by_cases hi : i ∈ S
  · simp only [bulkLogValues, hi, ite_true]
    exact Real.exp_log (by exact_mod_cast hp i hi)
  · simp only [bulkLogValues, hi, ite_false]


theorem realValueSmoothWeight_bulkLog_nat {σ : Type*}
    (base sample : σ → ℕ) (S : Finset σ) (hp : ∀ i ∈ S, 0 < sample i)
    {n : ℕ} (T : MovingSlotData σ n) (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) :
    realValueSmoothWeight (bulkLogValues (fun i => (base i : ℝ)) S
      (fun i => Real.log (sample i))) T ψ X lo hi hlo hhi φ G L R =
        movingRealSmoothWeight (fun i => if i ∈ S then sample i else base i)
          T ψ X lo hi hlo hhi φ G L R := by
  rw [bulkLogValues_nat base sample S hp, realValueSmoothWeight_nat]

theorem continuous_bulkLogValues {σ : Type*} (base : σ → ℝ) (S : Finset σ) (i : σ) :
    Continuous (fun x => bulkLogValues base S x i) := by
  unfold bulkLogValues
  split_ifs
  · exact Real.continuous_exp.comp (continuous_apply i)
  · exact continuous_const

theorem continuous_realSlotProduct {σ A : Type*} [TopologicalSpace A]
    (value : A → σ → ℝ) (hv : ∀ i, Continuous (fun x => value x i)) (l : List σ) :
    Continuous (fun x => realSlotProduct (value x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (hv i).mul ih

theorem realSlotProduct_bulkLogValues {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (l : List σ) (hl : ∀ i ∈ l, i ∉ S) (x : σ → ℝ) :
    realSlotProduct (bulkLogValues base S x) l = realSlotProduct base l := by
  unfold realSlotProduct
  congr 1
  apply List.map_congr_left
  intro i hi
  exact ite_eq_right (hl i hi)

theorem MovingSlotReversal.continuous_bulkLogPivot {σ : Type*}
    (base : σ → ℝ) (S : Finset σ) (s : MovingSlotReversal σ)
    (hs : ∀ i ∈ S, i ∉ s.compensationSlots)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => s.realValuePivot (bulkLogValues base S x) (L x) (R x)) := by
  have hc (x : σ → ℝ) : realSlotProduct (bulkLogValues base S x) s.compensationSlots =
      realSlotProduct base s.compensationSlots :=
    realSlotProduct_bulkLogValues base S _ (fun i hi hS => hs i hS hi) x
  simp_rw [realValuePivot, hc]
  exact (((continuous_const.mul
    (continuous_realSlotProduct _ (continuous_bulkLogValues base S) s.rightSlots)).mul hR).sub
    ((continuous_const.mul
    (continuous_realSlotProduct _ (continuous_bulkLogValues base S) s.leftSlots)).mul hL)).div_const _

theorem MovingSlotData.continuous_bulkLogLeafModuli {σ : Type*}
    (base : σ → ℝ) (S : Finset σ) {n : ℕ} (T : MovingSlotData σ n)
    (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) (j : TreeLeafIndex n) :
    Continuous (fun x => T.realValueLeafModuli (bulkLogValues base S x) (L x) (R x) j) := by
  induction T generalizing L R with
  | leaf s regular =>
    exact (hL.mul hR).mul (continuous_realSlotProduct _ (continuous_bulkLogValues base S) regular)
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).continuous_bulkLogPivot
      base S (fun i hi => (hT i hi).1) L R hL hR
    cases j with
    | inl j => exact ihL (fun i hi => (hT i hi).2.1) _ L hp hL j
    | inr j => exact ihR (fun i hi => (hT i hi).2.2) _ R hp hR j

theorem continuous_bulkLogFourierWeight {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => realValueFourierWeight (bulkLogValues base S x) T ψ X lo hi hlo hhi
      (L x) (R x)) := by
  apply continuous_finsetProd
  intro j _
  have hc := (fourierPolynomialFactor Polynomial.X ψ (T.leafFrequencies j) lo hi hlo hhi).continuous_value.comp
    ((T.continuous_bulkLogLeafModuli base S hT L R hL hR j).div_const X)
  dsimp only
  split_ifs
  · exact Complex.continuous_conj.comp hc
  · exact hc

theorem continuous_bulkLogNodeCutoff {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => realValueNodeCutoff (bulkLogValues base S x) φ G T (L x) (R x)) := by
  have hp (g : ℝ) : Continuous (fun x => (positiveLogCutoff φ g x : ℂ)) := by
    have he (x : ℝ) := logCutoffPolynomialFactor_value Polynomial.X φ g B D hB hD hφ hlip hout x
    simp only [Polynomial.eval_X] at he
    exact ((logCutoffPolynomialFactor Polynomial.X φ g B D hB hD hφ hlip).continuous_value).congr he
  induction T generalizing L R with
  | leaf => exact continuous_const
  | @node n s CL CR u left right ihL ihR =>
    have hc := (MovingSlotData.step s CL CR u left right false).continuous_bulkLogPivot
      base S (fun i hi => (hT i hi).1) L R hL hR
    exact (((hp (G (n + 1))).comp hc).mul
      (ihL (fun i hi => (hT i hi).2.1) _ L hc hL)).mul
      (ihR (fun i hi => (hT i hi).2.2) _ R hc hR)

theorem continuous_bulkLogSmoothWeight {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    (L R : (σ → ℝ) → ℝ) (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun x => realValueSmoothWeight (bulkLogValues base S x) T ψ X lo hi hlo hhi
      φ G (L x) (R x)) :=
  (continuous_bulkLogFourierWeight base S T hT ψ X lo hi hlo hhi L R hL hR).mul
    (continuous_bulkLogNodeCutoff base S φ G B D hB hD hφ hlip hout T hT L R hL hR)

theorem realValueSmoothWeight_norm {σ : Type*} (value : σ → ℝ) (i : σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : T.CompensationAbsent i)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) :
    ‖realValueSmoothWeight value T ψ X lo hi hlo hhi φ G L R‖ ≤
      movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  have he := bulkSmoothFactors_value value i T hT (Polynomial.C L) (Polynomial.C R)
    ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout (value i)
  simp only [Function.update_eq_self, Polynomial.eval_C] at he
  rw [← he]
  exact (smoothPolynomialWeight_norm _ _).trans
    (bulkSmoothFactors_budget value i T _ _ ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip)

noncomputable def bulkLogSmoothFunction {σ : Type*} (base : σ → ℝ) (S : Finset σ)
    {n : ℕ} (T : MovingSlotData σ n) (hT : ∀ i ∈ S, T.CompensationAbsent i)
    (i : σ) (hiS : i ∈ S) (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V))
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ) : (σ → ℝ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _
    (continuous_bulkLogSmoothWeight base S T hT ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout
      (fun _ => L) (fun _ => R) continuous_const continuous_const)
    (movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1))
    (fun x => realValueSmoothWeight_norm (bulkLogValues base S x) i T (hT i hiS)
      ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip hout L R)

end Ostmann

end OAI

end
