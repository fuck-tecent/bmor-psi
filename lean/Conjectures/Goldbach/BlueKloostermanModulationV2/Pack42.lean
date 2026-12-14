import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack27
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack33
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack40
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack41

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 42 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/CutoffFifthDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


variable {KSpace : Type*} [TopologicalSpace KSpace] [CompactSpace KSpace]

set_option maxHeartbeats 1200000 in
def fifthRegularSurfaceWeight (r : ℝ) : ℝ :=
  SpectralProbe.regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4)) ^ 5

set_option maxHeartbeats 1200000 in
lemma fifthRegularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ fifthRegularSurfaceWeight r :=
  div_nonneg (SpectralProbe.regularSurfaceWeight_nonneg r) (by positivity)

set_option maxHeartbeats 1200000 in
lemma fifthRegularSurfaceWeight_eq (r : ℝ) :
    fifthRegularSurfaceWeight r = SpectralProbe.decayingRegularSurfaceWeight r /
      (1 + Real.sqrt (r - 1 / 4)) := by
  unfold fifthRegularSurfaceWeight SpectralProbe.decayingRegularSurfaceWeight
  rw [div_div]
  congr 1

set_option maxHeartbeats 1200000 in
lemma diTestProfile_dilate_regular_fifth_bound (q : C(KSpace, ℝ)) {Y l : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (s : ℝ) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖diTestProfile q (dilateDITest g.physical s) r‖ ≤
      (Real.pi / 2 * dilationFifthDecayConstant g l) * inverseWatsonRoot s ^ 6 *
        fifthRegularSurfaceWeight (q r) := by
  have hφ := SpectralProbe.logTest_physical_continuous g hY
  have hcut : ∀ P, g.physical P ≠ 0 → Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    fun P hP => ⟨(SpectralProbe.logTest_physical_support g hY hP).1,
      (SpectralProbe.logTest_physical_support g hY hP).2.1⟩
  have hroot := inverseWatsonRoot_pos s
  have hscaled := dilateDITest_support hcut s
  rw [diTestProfile_regular_eq q (dilateDITest_continuous hφ s)
    (mul_pos (div_pos (Real.exp_pos _) hY) hroot) hscaled r hr, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (mul_pos (by norm_num) (Real.cosh_pos _)))]
  have hh := mul_le_mul_of_nonneg_left (oppositeSignTransform_dilate_fifth_bound g hl hlower s
    (Real.sqrt (q r - 1 / 4)))
      (show 0 ≤ Real.pi / (2 * Real.cosh (Real.pi * Real.sqrt (q r - 1 / 4))) by positivity)
  have hs := Real.sqrt_nonneg (q r - 1 / 4)
  rw [abs_of_nonneg hs] at hh
  convert hh using 1 <;>
    simp only [fifthRegularSurfaceWeight, SpectralProbe.regularSurfaceWeight,
      div_eq_mul_inv] <;> ring

set_option maxHeartbeats 1200000 in
def cutoffFifthDecayBudget {Y : ℝ} (g : LogTest Y) (l : ℝ) : ℝ :=
  (Real.pi / 2 * dilationFifthDecayConstant g l) *
    ∫ s : ℝ, (1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖

set_option maxHeartbeats 1200000 in
theorem cutoffDITestProfile_regular_fifth_bound (q : C(KSpace, ℝ)) {Y l D : ℝ} (g : LogTest Y)
    (hY : 0 < Y) (hl : 0 < l) (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (hD : 1 ≤ D) (r : KSpace) (hr : 1 / 4 ≤ q r) :
    ‖cutoffDITestProfile q g.physical D r‖ ≤
      cutoffFifthDecayBudget g l * fifthRegularSurfaceWeight (q r) := by
  have hφ := SpectralProbe.logTest_physical_continuous g hY
  have hlφ := div_pos (Real.exp_pos (-10)) hY
  have hcut : ∀ P, g.physical P ≠ 0 → Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    fun P hP => ⟨(SpectralProbe.logTest_physical_support g hY hP).1,
      (SpectralProbe.logTest_physical_support g hY hP).2.1⟩
  have hi := integrable_kTestProfile_dilation_average q hφ hlφ hcut D
  rw [cutoffDITestProfile_eq_dilation_average q hφ hlφ hcut (by linarith), ← integral_smul]
  have htwo : (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
      kTestProfile (doubleOrderCoordinate q) (dilateDITest g.physical (s / D)))) =
      fun s : ℝ => watsonCutoffDensity s • diTestProfile q (dilateDITest g.physical (s / D)) := by
    funext s
    exact smul_comm _ _ _
  have hi2 := hi.smul (2 : ℝ)
  change Integrable (fun s : ℝ => (2 : ℝ) • (watsonCutoffDensity s •
    kTestProfile (doubleOrderCoordinate q) (dilateDITest g.physical (s / D)))) at hi2
  rw [htwo] at hi2
  rw [htwo, ContinuousMap.integral_apply hi2]
  let C := (Real.pi / 2 * dilationFifthDecayConstant g l) * fifthRegularSurfaceWeight (q r)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (dilationFifthDecayConstant_nonneg g hl))
    (fifthRegularSurfaceWeight_nonneg _)
  calc
    _ ≤ ∫ s : ℝ, ((1 + |s|) ^ 6 * ‖watsonCutoffDensity s‖) * C := by
      apply norm_integral_le_of_norm_le ((watsonCutoffDensity_polynomial_integrable 6).mul_const C)
      apply Eventually.of_forall
      intro s
      simp only [ContinuousMap.smul_apply, norm_mul, smul_eq_mul]
      have hb := diTestProfile_dilate_regular_fifth_bound q g hY hl hlower (s / D) r hr
      have hp := pow_le_pow_left₀ (inverseWatsonRoot_pos (s / D)).le (inverseWatsonRoot_div_le hD s) 6
      calc
        _ ≤ ‖watsonCutoffDensity s‖ * (C * inverseWatsonRoot (s / D) ^ 6) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hb
        _ ≤ ‖watsonCutoffDensity s‖ * (C * (1 + |s|) ^ 6) := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_mul_const]; dsimp only [C, cutoffFifthDecayBudget]; ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffSpectralTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1600000 in
lemma cutoffFifthDecayBudget_nonneg {Y l : ℝ} (g : LogTest Y) (hl : 0 < l) :
    0 ≤ cutoffFifthDecayBudget g l := by
  unfold cutoffFifthDecayBudget
  exact mul_nonneg (mul_nonneg (by positivity) (dilationFifthDecayConstant_nonneg g hl))
    (integral_nonneg (fun s => mul_nonneg (by positivity) (norm_nonneg _)))

set_option maxHeartbeats 1600000 in
lemma fifthRegularSurfaceWeight_tail {V r : ℝ} (hVr : V ≤ r) :
    fifthRegularSurfaceWeight r ≤
      (1 / (1 + Real.sqrt (V - 1 / 4))) * decayingRegularSurfaceWeight r := by
  rw [fifthRegularSurfaceWeight_eq, div_eq_mul_inv, one_div]
  have hs : Real.sqrt (V - 1 / 4) ≤ Real.sqrt (r - 1 / 4) := Real.sqrt_le_sqrt (by linarith)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < 1 + Real.sqrt (V - 1 / 4))
    (show 1 + Real.sqrt (V - 1 / 4) ≤ 1 + Real.sqrt (r - 1 / 4) by linarith)
  simpa only [one_div, mul_comm] using mul_le_mul_of_nonneg_right hi (decayingRegularSurfaceWeight_nonneg r)

set_option maxHeartbeats 1600000 in
theorem subband_regular_profile_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc (1 / 4) U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (f : C(spectrum ℝ (bandLaplacian hN U), ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ r : spectrum ℝ (bandLaplacian hN U), r.val ∈ B →
      ‖f r‖ ≤ C * decayingRegularSurfaceWeight r.val) :
    (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (subbandCoefficientVector hN U B hB I a hn0)) ≤
        C * Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := subbandCoefficientVector hN U B hB I a hn0
  let D : C(spectrum ℝ M, ℝ) := ⟨fun r => decayingRegularSurfaceWeight r.val,
    decayingRegularSurfaceWeight_continuous.comp continuous_subtype_val⟩
  let F : C(spectrum ℝ M, ℝ) := ⟨fun r => ‖f r‖, f.continuous.norm⟩
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (surfaceSubband_fixed_band hN U B hB hB0 _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hgen : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (w : E) (φ ψ : C(spectrum ℝ A, ℝ)),
      (∀ᵐ r ∂scalarMeasure A hA w, φ r ≤ C * ψ r) →
        (∫ r, φ r ∂scalarMeasure A hA w) ≤ C * ∫ r, ψ r ∂scalarMeasure A hA w := by
    intro E _ _ _ A hA w φ ψ h
    rw [← integral_const_mul]
    exact integral_mono_ae (((BoundedBorelFunction.ofContinuous φ).memLp _).integrable (by norm_num))
      ((((BoundedBorelFunction.ofContinuous ψ).memLp _).integrable (by norm_num)).const_mul C) h
  have hdom : (∫ r, ‖f r‖ ∂scalarMeasure M hM v) ≤ C * ∫ r, D r ∂scalarMeasure M hM v := by
    apply hgen M hM v F D
    filter_upwards [hmem] with r hr
    exact hpoint r hr
  have hD : (∫ r, D r ∂scalarMeasure M hM v) ≤ Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have he : (∫ r, D r ∂scalarMeasure M hM v) =
        ∫ r in B, decayingRegularSurfaceWeight r ∂surfaceSpectralMeasure hN
          (bandCoefficientVector hN U I (fun n => conj (a n)) hn0) :=
      integral_band_scalarMeasure_projection hN U hM B hB hB0 _ decayingRegularSurfaceWeight
        decayingRegularSurfaceWeight_continuous.stronglyMeasurable
    rw [he]
    apply (setIntegral_mono_set (integrable_decayingRegularSurfaceWeight _).integrableOn
      (Eventually.of_forall (fun r => decayingRegularSurfaceWeight_nonneg r))
      (Eventually.of_forall (fun r hr => hBU hr))).trans
    exact fixed_regular_decaying_surface_large_sieve hN U I a hP hn0 hnP
  apply hdom.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hD hC

set_option maxHeartbeats 1600000 in
theorem cutoff_regular_tail_integral_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, ‖cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D r‖
      ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (subbandCoefficientVector hN U B hB I a hn0)) ≤
      (cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) *
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hC := cutoffFifthDecayBudget_nonneg g hl
  apply subband_regular_profile_integral_bound hN U B hB
    (fun r hr => ⟨hV.trans (hBU hr).1, (hBU hr).2⟩) I a hP hn0 hnP _ (div_nonneg hC (by positivity))
  intro r hr
  apply (cutoffDITestProfile_regular_fifth_bound (operatorCoordinate (bandLaplacian hN U))
    g hY hl hlower hD r (hV.trans (hBU hr).1)).trans
  have hh := mul_le_mul_of_nonneg_left (fifthRegularSurfaceWeight_tail (hBU hr).1) hC
  calc _ = cutoffFifthDecayBudget g l * fifthRegularSurfaceWeight r.val := rfl
    _ ≤ _ := hh
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem cutoff_regular_tail_bilinear_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (subbandCoefficientVector hN U B hB I a hn0)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D)
          (subbandCoefficientVector hN U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU J b hQ hm0 hmQ
  have hC := cutoffFifthDecayBudget_nonneg g hl
  have hmul := mul_le_mul ha hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) _ _ _).trans
  convert hmul using 1 <;> ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffPairingTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1800000 in
lemma inner_tail_eq_sub (P C : H →L[ℂ] H) (hP : IsSelfAdjoint P) (hPP : P * P = P)
    (hPC : P * C = C * P) (u v : H) :
    inner ℂ (u - P u) (C (v - P v)) = inner ℂ u (C v) - inner ℂ (P u) (C (P v)) := by
  have hPi (v : H) : P (P v) = P v := congrArg (fun A : H →L[ℂ] H => A v) hPP
  have hmove (v : H) : inner ℂ (P u) (C v) = inner ℂ u (C (P v)) := by
    have hh := hP.isSymmetric u (C v)
    change inner ℂ (P u) (C v) = inner ℂ u (P (C v)) at hh
    exact hh.trans (congrArg (fun w : H => inner ℂ u w)
      (congrArg (fun A : H →L[ℂ] H => A v) hPC))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hmove, hmove, hPi]
  ring

end Generic

set_option maxHeartbeats 1800000 in
lemma surface_projection_disjoint_union {N : ℕ} (hN : 0 < N) (B C : Set ℝ)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : Disjoint B C) :
    surfaceSpectralProjection hN (B ∪ C) (hB.union hC) =
      surfaceSpectralProjection hN B hB + surfaceSpectralProjection hN C hC := by
  let f := fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)
  have hh := spectralProjection_disjoint_union (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (f ⁻¹' B) (f ⁻¹' C)
    (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe))
    (hC.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) (hBC.preimage f)
  exact hh

set_option maxHeartbeats 1800000 in
lemma surface_band_tail_vector {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc u = u) :
    surfaceSpectralProjection hN (Ioc T U) measurableSet_Ioc u =
      u - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hdis : Disjoint (Icc (0 : ℝ) T) (Ioc T U) := by
    apply Set.disjoint_left.mpr
    intro r hr hs
    exact not_lt_of_ge hr.2 hs.1
  have hh := surface_projection_disjoint_union hN (Icc 0 T) (Ioc T U) measurableSet_Icc measurableSet_Ioc hdis
  have he := Icc_union_Ioc_eq_Icc hT hTU
  simp only [he] at hh
  have hv := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u) hh
  rw [hu] at hv
  change u = surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u +
    surfaceSpectralProjection hN (Ioc T U) measurableSet_Ioc u at hv
  exact (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hv.symm))

set_option maxHeartbeats 1800000 in
lemma cutoff_calculus_commute_surface_projection {N : ℕ} (hN : 0 < N) (U : ℝ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l b D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ b) (hD : 0 < D) (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB *
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) =
      complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) *
          surfaceSpectralProjection hN B hB := by
  rw [cutoffDITestProfile_eq_global _ hφ hl hcut hD]
  exact complex_cfc_global_borel_projection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (bandMomentFunction hN U) (bandMomentFunction hN U) (globalCutoffDITestProfile hφ hl hcut hD)
    {r | operatorParameter (r : ℝ) ∈ B}
    (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) (fun _ _ => rfl)

set_option maxHeartbeats 1800000 in
def cutoffBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  inner ℂ (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
        (bandCoefficientVector hN U J (fun m => conj (b m)) hm0))

set_option maxHeartbeats 1800000 in
theorem cutoffBandPairing_sub_eq_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D) :
    cutoffBandPairing hN U I J a b hn0 hm0 φ D - cutoffBandPairing hN T I J a b hn0 hm0 φ D =
      inner ℂ (subbandCoefficientVector hN U (Ioc T U) measurableSet_Ioc I a hn0)
        (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
          (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
            (subbandCoefficientVector hN U (Ioc T U) measurableSet_Ioc J b hm0)) := by
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let C := complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hP := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hPP : P * P = P := by
    simpa only [inter_self] using (surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T)
      measurableSet_Icc measurableSet_Icc).symm
  have hPC := cutoff_calculus_commute_surface_projection hN U hφ hl hcut hD (Icc 0 T) measurableSet_Icc
  have hsmall : inner ℂ (P u) (C (P v)) = cutoffBandPairing hN T I J a b hn0 hm0 φ D := by
    have hpair := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A v)
      (cutoff_calculus_nested hN hTU hφ hl hcut hD)
    have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A v) hPC
    change P (C v) = C (P v) at hcomm
    change P (C v) = complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) (P v) at hpair
    rw [← hcomm, hpair]
    simp only [P, u, v, bandCoefficientVector_nested hN hTU]
    rfl
  have hu := surface_band_tail_vector hN hT hTU u (bandCoefficientVector_projection hN U I _ hn0)
  have hv := surface_band_tail_vector hN hT hTU v (bandCoefficientVector_projection hN U J _ hm0)
  rw [← hsmall]
  exact (inner_tail_eq_sub P C hP hPP hPC u v).symm.trans (by rw [← hu, ← hv]; rfl)

set_option maxHeartbeats 1800000 in
theorem cutoffBandPairing_uniform_tail {N : ℕ} (hN : 0 < N) {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y l D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖cutoffBandPairing hN U I J a b hn0 hm0 g.physical D -
      cutoffBandPairing hN T I J a b hn0 hm0 g.physical D‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  rw [cutoffBandPairing_sub_eq_tail hN (by linarith) hTU I J a b hn0 hm0 hφ
    (div_pos (Real.exp_pos _) hY) hcut (by linarith)]
  exact cutoff_regular_tail_bilinear_bound hN U g hY hl hlower hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/CutoffTwoLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
def diBandPairing {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (φ : ℝ → ℂ) : ℂ :=
  inner ℂ (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
    (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (diTestProfile (operatorCoordinate (bandLaplacian hN U)) φ)
        (bandCoefficientVector hN U J (fun m => conj (b m)) hm0))

set_option maxHeartbeats 1800000 in
theorem cutoffBandPairing_tendsto {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) :
    Tendsto (cutoffBandPairing hN U I J a b hn0 hm0 φ) atTop
      (𝓝 (diBandPairing hN U I J a b hn0 hm0 φ)) := by
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hp := cutoffDITestProfile_tendsto (operatorCoordinate M) hφ hl hcut
  have hop := (complexCFCRealMap M hM).continuous.continuousAt.tendsto.comp hp
  have hvec := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (quotientArea N)) v).continuous.continuousAt.tendsto.comp hop
  have hh := (innerSL ℂ u).continuous.continuousAt.tendsto.comp hvec
  exact hh

set_option maxHeartbeats 1800000 in
theorem diBandPairing_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical) atTop (𝓝 L) := by
  let E₁ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / N) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((cutoffFifthDecayBudget g l / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => cutoffBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical)
    (fun j : ℕ => diBandPairing hN (j : ℝ) I J a b hn0 hm0 g.physical) G L R 1
  · intro j
    exact cutoffBandPairing_tendsto hN (j : ℝ) I J a b hn0 hm0 hφ
      (div_pos (Real.exp_pos _) hY) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := cutoffFifthDecayBudget g l)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact cutoffBandPairing_uniform_tail hN (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hl hlower hD I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/MixedCutoffTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
lemma cutoff_pairing_projected_sub {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D)
    (f g : Lp ℂ 2 (quotientArea N)) :
    inner ℂ f (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D) g) -
      inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc f)
        (complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
          (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D)
            (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc g)) =
    inner ℂ (f - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc f)
      (complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
          (g - surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc g)) := by
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let C := complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) φ D)
  have hPC := cutoff_calculus_commute_surface_projection hN U hφ hl hcut hD (Icc 0 T) measurableSet_Icc
  have hh := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A g)
    (cutoff_calculus_nested hN hTU hφ hl hcut hD)
  have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A g) hPC
  change P (C g) = C (P g) at hcomm
  change P (C g) = complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN T)) φ D) (P g) at hh
  rw [hcomm] at hh
  rw [← hh]
  exact (inner_tail_eq_sub P C
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
    (by simpa only [inter_self] using (surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T)
      measurableSet_Icc measurableSet_Icc).symm) hPC f g).symm

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 1800000 in
def mixedCutoffBandPairing (U : ℝ) (I J : Finset ℤ) (a b : ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  inner ℂ (CuspTransport.unitary w hu
    (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ D)
        (bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0))

set_option maxHeartbeats 1800000 in
theorem mixedCutoffBandPairing_sub_eq_tail {T U : ℝ} (hT : 0 ≤ T) (hTU : T ≤ U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt D : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) (hD : 0 < D) :
    mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 φ D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 φ D =
    inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U (Ioc T U) measurableSet_Ioc I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U (Ioc T U) measurableSet_Ioc J b hm0)) := by
  let hN := Nat.mul_pos hu hv
  let f := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let g := bandCoefficientVector hN U J (fun m => conj (b m)) hm0
  have hh := cutoff_pairing_projected_sub hN hTU hφ hl hcut hD (CuspTransport.unitary w hu f) g
  have hf := surface_band_tail_vector hN hT hTU f (bandCoefficientVector_projection hN U I _ hn0)
  have hg := surface_band_tail_vector hN hT hTU g (bandCoefficientVector_projection hN U J _ hm0)
  rw [CuspTransport.surfaceSpectralProjection_unitary w hu hv] at hh
  rw [← (CuspTransport.unitary w hu).map_sub, ← hf, ← hg] at hh
  simpa only [f, g, bandCoefficientVector_nested hN hTU,
    CuspTransport.surfaceSpectralProjection_unitary w hu hv, subbandCoefficientVector,
    mixedCutoffBandPairing] using hh

set_option maxHeartbeats 1800000 in
theorem mixed_cutoff_regular_tail_bilinear_bound (U : ℝ)
    {Y l V D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (hD : 1 ≤ D) (hV : 1 / 4 ≤ V)
    (B : Set ℝ) (hB : MeasurableSet B) (hBU : B ⊆ Icc V U)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖inner ℂ (CuspTransport.unitary w hu
      (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB I a hn0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) g.physical D)
          (subbandCoefficientVector (Nat.mul_pos hu hv) U B hB J b hm0))‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  let hN := Nat.mul_pos hu hv
  let f := cutoffDITestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical D
  let z := subbandCoefficientVector hN U B hB I a hn0
  let z' := subbandCoefficientVector hN U B hB J b hm0
  have hB0 : B ⊆ Icc (0 : ℝ) U := fun r hr => ⟨by linarith [(hBU hr).1], (hBU hr).2⟩
  have hz := surfaceSubband_fixed_band hN U B hB hB0 (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)
  have hmeasure := band_scalarMeasure_unitary w hu hv U (bandLaplacian_isSelfAdjoint hN U) z hz
  change scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) (CuspTransport.unitary w hu z) =
    scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) z at hmeasure
  have ha := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU I a hP hn0 hnP
  have hb := cutoff_regular_tail_integral_bound hN U g hY hl hlower hD hV B hB hBU J b hQ hm0 hmQ
  have ha' : (∫ r, ‖f r‖ ∂scalarMeasure (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (CuspTransport.unitary w hu z)) ≤
      (cutoffFifthDecayBudget g l / (1 + Real.sqrt (V - 1 / 4))) * Real.exp 301000 *
        (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2 := by rw [hmeasure]; exact ha
  have hN0 : (0 : ℝ) < u * v := by exact_mod_cast hN
  have hC := cutoffFifthDecayBudget_nonneg g hl
  have hmul := mul_le_mul ha' hb (integral_nonneg (fun r => norm_nonneg _)) (by positivity)
  apply (complexContinuousCalculus_cauchy_schwarz (bandLaplacian hN U)
    (bandLaplacian_isSelfAdjoint hN U) f (CuspTransport.unitary w hu z) z').trans
  convert hmul using 1 <;> ring

set_option maxHeartbeats 1800000 in
theorem mixedCutoffBandPairing_uniform_tail {T U : ℝ} (hT : 1 / 4 ≤ T) (hTU : T ≤ U)
    {Y l D : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (hD : 1 ≤ D)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q) :
    ‖mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 g.physical D -
      mixedCutoffBandPairing w hu hv T I J a b hn0 hm0 g.physical D‖ ^ 2 ≤
      ((cutoffFifthDecayBudget g l / (1 + Real.sqrt (T - 1 / 4))) * Real.exp 301000) ^ 2 *
        ((1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2) * ((1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2) := by
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  rw [mixedCutoffBandPairing_sub_eq_tail w hu hv (by linarith) hTU I J a b hn0 hm0 hφ
    (div_pos (Real.exp_pos _) hY) hcut (by linarith)]
  exact mixed_cutoff_regular_tail_bilinear_bound w hu hv U g hY hl hlower hD hT (Ioc T U) measurableSet_Ioc
    (fun _ hr => ⟨hr.1.le, hr.2⟩) I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/MixedCutoffTwoLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

set_option maxHeartbeats 1800000 in
def mixedDiBandPairing (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (φ : ℝ → ℂ) : ℂ :=
  inner ℂ (CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0))
    (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) U) (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U)
      (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) U)) φ)
        (bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0))

set_option maxHeartbeats 1800000 in
theorem mixedCutoffBandPairing_tendsto (U : ℝ)
    (I J : Finset ℤ) (a b : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {l Hgt : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ Hgt) :
    Tendsto (mixedCutoffBandPairing w hu hv U I J a b hn0 hm0 φ) atTop
      (𝓝 (mixedDiBandPairing w hu hv U I J a b hn0 hm0 φ)) := by
  let M := bandLaplacian (Nat.mul_pos hu hv) U
  let hM := bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) U
  let z := CuspTransport.unitary w hu (bandCoefficientVector (Nat.mul_pos hu hv) U I (fun n => conj (a n)) hn0)
  let z' := bandCoefficientVector (Nat.mul_pos hu hv) U J (fun m => conj (b m)) hm0
  have hp := cutoffDITestProfile_tendsto (operatorCoordinate M) hφ hl hcut
  have hop := (complexCFCRealMap M hM).continuous.continuousAt.tendsto.comp hp
  have hvec := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 (quotientArea (u * v))) z').continuous.continuousAt.tendsto.comp hop
  have hh := (innerSL ℂ z).continuous.continuousAt.tendsto.comp hvec
  exact hh

set_option maxHeartbeats 1800000 in
theorem mixedDiBandPairing_tendsto_of_cutoff_trace
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ u ∈ tsupport g.profile, l ≤ Real.exp u)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ m ∈ J, m ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (hmQ : ∀ m ∈ J, (m.natAbs : ℝ) ≤ 2 * Q)
    (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 g.physical D)
      atTop (𝓝 (G D))) (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 g.physical) atTop (𝓝 L) := by
  let E₁ := (1 + P / (u * v : ℕ)) * ∑ n ∈ I, ‖a n‖ ^ 2
  let E₂ := (1 + Q / (u * v : ℕ)) * ∑ m ∈ J, ‖b m‖ ^ 2
  let R : ℕ → ℝ := fun j =>
    ((cutoffFifthDecayBudget g l / (1 + Real.sqrt ((j : ℝ) - 1 / 4))) * Real.exp 301000) ^ 2 * E₁ * E₂
  have hφ := logTest_physical_continuous g hY
  have hcut : ∀ x, g.physical x ≠ 0 → Real.exp (-10) / Y ≤ x ∧ x ≤ Real.exp 10 / Y :=
    fun x hx => ⟨(logTest_physical_support g hY hx).1, (logTest_physical_support g hY hx).2.1⟩
  apply tendsto_of_uniform_band_sq_tail
    (fun j : ℕ => mixedCutoffBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 g.physical)
    (fun j : ℕ => mixedDiBandPairing w hu hv (j : ℝ) I J a b hn0 hm0 g.physical) G L R 1
  · intro j
    exact mixedCutoffBandPairing_tendsto w hu hv (j : ℝ) I J a b hn0 hm0 hφ
      (div_pos (Real.exp_pos _) hY) hcut
  · exact hG
  · exact hL
  · have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun j : ℕ => (j : ℝ) - 1 / 4) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / 4 : ℝ)) hnat
    have hden : Tendsto (fun j : ℕ => 1 + Real.sqrt ((j : ℝ) - 1 / 4)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Real.tendsto_sqrt_atTop.comp harg)
    have hh := (((tendsto_const_nhds (x := cutoffFifthDecayBudget g l)).div_atTop hden).mul_const
      (Real.exp 301000)).pow 2 |>.mul_const E₁ |>.mul_const E₂
    simpa only [R, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh
  · intro j hj k hjk D hD
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact mixedCutoffBandPairing_uniform_tail w hu hv (by linarith : (1 / 4 : ℝ) ≤ j)
      (by exact_mod_cast hjk : (j : ℝ) ≤ k) g hY hl hlower hD I J a b hP hQ hn0 hm0 hnP hmQ

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/MixedSingletonLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
lemma bandCoefficientVector_singleton {N : ℕ} (hN : 0 < N) (U : ℝ) (n : ℤ) (hn : n ≠ 0)
    (hn0 : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0) :
    bandCoefficientVector hN U {n} (fun _ => 1) hn0 = bandRadialCoefficient hN U n hn := by
  classical
  unfold bandCoefficientVector
  let i : ({n} : Finset ℤ) := ⟨n, by simp⟩
  have hi (j : ({n} : Finset ℤ)) : j = i := by
    apply Subtype.ext
    exact Finset.mem_singleton.mp j.property
  rw [Fintype.sum_eq_single i (fun j hj => False.elim (hj (hi j)))]
  simp only [one_smul]
  rfl

set_option maxHeartbeats 1800000 in
theorem mixed_singleton_di_tendsto_of_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) g.physical D)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w hu (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) m hm))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos hu hv) (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := mixedDiBandPairing_tendsto_of_cutoff_trace w hu hv g hY hl hlower {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [mixedCutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [mixedDiBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralGap/Hecke/ParityFamily.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section


def SymmetryIndex (N : ℕ) := GoodPrime N ⊕ Bool

def smallEigenSymmetry {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    SymmetryIndex N → allCuspLaplacianEigenSpace hN (lam : ℂ) →L[ℂ]
      allCuspLaplacianEigenSpace hN (lam : ℂ)
  | .inl p => smallEigenHecke hN lam h0 hle p
  | .inr false => smallEigenFricke hN lam h0 hle
  | .inr true => smallEigenReflection hN lam h0 hle

lemma smallEigenSymmetry_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i : SymmetryIndex N) :
    (smallEigenSymmetry hN lam h0 hle i).toLinearMap.IsSymmetric := by
  cases i with
  | inl p => exact smallEigenHecke_isSymmetric hN lam h0 hle p
  | inr b => cases b
             exact smallEigenFricke_isSymmetric hN lam h0 hle
             exact smallEigenReflection_isSymmetric hN lam h0 hle

lemma smallEigenSymmetry_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) (i j : SymmetryIndex N) :
    Commute (smallEigenSymmetry hN lam h0 hle i).toLinearMap
      (smallEigenSymmetry hN lam h0 hle j).toLinearMap := by
  cases i with
  | inl p =>
    cases j with
    | inl q =>
      by_cases hpq : p = q
      · subst q; exact Commute.refl _
      · exact smallEigenHecke_pairwise_commute hN lam h0 hle hpq
    | inr b =>
      cases b
      · exact (smallEigenFricke_commute_Hecke hN lam h0 hle p).symm
      · exact (smallEigenReflection_commute_Hecke hN lam h0 hle p).symm
  | inr b =>
    cases j with
    | inl p =>
      cases b
      · exact smallEigenFricke_commute_Hecke hN lam h0 hle p
      · exact smallEigenReflection_commute_Hecke hN lam h0 hle p
    | inr c =>
      cases b <;> cases c
      · exact Commute.refl _

      · exact (smallEigenReflection_commute_Fricke hN lam h0 hle).symm
      · exact smallEigenReflection_commute_Fricke hN lam h0 hle
      · exact Commute.refl _

lemma smallEigenSymmetry_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    Pairwise (fun i j : SymmetryIndex N => Commute (smallEigenSymmetry hN lam h0 hle i).toLinearMap
      (smallEigenSymmetry hN lam h0 hle j).toLinearMap) :=
  fun i j _ => smallEigenSymmetry_commute hN lam h0 hle i j

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/ParityJointBasis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare Module.End

noncomputable section


set_option maxHeartbeats 600000 in
local instance (N : ℕ) : DecidableEq (SymmetryIndex N → ℂ) := Classical.decEq _

set_option maxHeartbeats 600000 in
def parityJointSpace {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (χ : SymmetryIndex N → ℂ) : Submodule ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) :=
  ⨅ p, eigenspace (smallEigenSymmetry hN lam h0 hle p).toLinearMap (χ p)

set_option maxHeartbeats 600000 in
lemma parityJointSpace_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ => parityJointSpace hN lam h0 hle χ)
      (fun χ => (parityJointSpace hN lam h0 hle χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces
    (fun p => smallEigenSymmetry_isSymmetric hN lam h0 hle p)

set_option maxHeartbeats 600000 in
def ParityCharacterSupport {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :=
  {χ : SymmetryIndex N → ℂ // parityJointSpace hN lam h0 hle χ ≠ ⊥}

set_option maxHeartbeats 600000 in
local instance {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    DecidableEq (ParityCharacterSupport hN lam h0 hle) := Classical.decEq _

set_option maxHeartbeats 600000 in
instance parityCharacterSupport_fintype {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) : Fintype (ParityCharacterSupport hN lam h0 hle) := by
  letI := finiteDimensional_allCuspLaplacianEigenSpace hN lam h0
  exact (parityJointSpace_orthogonal hN lam h0 hle).independent.fintypeNeBotOfFiniteDimensional

set_option maxHeartbeats 600000 in
lemma parityCharacterSupport_orthogonal {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    OrthogonalFamily ℂ (fun χ : ParityCharacterSupport hN lam h0 hle =>
      parityJointSpace hN lam h0 hle χ.val)
      (fun χ => (parityJointSpace hN lam h0 hle χ.val).subtypeₗᵢ) := by
  intro χ ψ hne u v
  exact parityJointSpace_orthogonal hN lam h0 hle
    (fun he => hne (Subtype.ext he)) u v

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/ParityNative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/ParityMaass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/ParityCoefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Residual/NonzeroFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke SpectralProbe
open scoped MatrixGroups

noncomputable section


lemma heightFunction_fourier (φ : ℝ → ℂ) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (fun z => φ z.im) n y = if n = 0 then φ y else 0 := by
  have hh := TauCetiPort.Smooth.heightFourierCoefficient_add_height
    (F := fun _ => 0) continuous_const φ n hy
  simpa only [zero_add, heightFourierCoefficient, zero_mul, intervalIntegral.integral_zero] using hh

lemma eq_heightMean_of_nonzeroFourier_zero {N : ℕ} (F : smoothL2Domain N)
    (hF : ∀ (n : ℤ), n ≠ 0 → ∀ y, 0 < y → heightFourierCoefficient F.val n y = 0)
    (z : UpperHalfPlane) : F.val z = heightFourierCoefficient F.val 0 z.im := by
  let G : UpperHalfPlane → ℂ := fun w => heightFourierCoefficient F.val 0 w.im
  have hrow : Continuous (fun x : ℝ => G (horocyclePoint x z.im z.im_pos)) := by
    simpa only [G, horocyclePoint_im] using
      (continuous_const : Continuous (fun _ : ℝ => heightFourierCoefficient F.val 0 z.im))
  have hperiod : ∀ (k : ℤ) w, G ((k : ℝ) +ᵥ w) = G w := by
    intros
    simp only [G, UpperHalfPlane.vadd_im]
  have he (n : ℤ) : heightFourierCoefficient F.val n z.im = heightFourierCoefficient G n z.im := by
    rw [heightFunction_fourier _ n z.im_pos]
    by_cases hn : n = 0
    · simp only [hn, ite_true]
    · rw [ite_eq_right hn, hF n hn z.im z.im_pos]
  have hh := TauCetiPort.Smooth.horocycle_eq_of_fourier_eq z.im_pos
    (F.property.2.1.continuous.comp (horocyclePoint_continuous z.im_pos))
    hrow (smooth_horizontal_periodic F) hperiod he z.re
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext rfl rfl
  simpa only [hz] using hh

theorem eq_zero_of_heightPower {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {a : ℝ} (ha : 0 < a) (c : ℂ)
    (hF : ∀ z, F.val z = c * ZeroMode.power a z.im) : F = 0 := by
  let γ : CongruenceSubgroup.Gamma0 N :=
    ⟨⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩,
      CongruenceSubgroup.Gamma0_mem.mpr (by simp)⟩
  let z := horocyclePoint 0 1 zero_lt_one
  have him : (γ.val • z).im = 1 / ((N : ℝ) ^ 2 + 1) := by
    change ((γ.val • z : UpperHalfPlane) : ℂ).im = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, z, horocyclePoint, Complex.div_im, Complex.normSq_apply]
    ring
  have hinv := invariant_gamma_of_effective F.property.1 γ z
  rw [hF, hF, him] at hinv
  have hc : c = 0 := by
    by_contra hc
    have hp : ZeroMode.power a (1 / ((N : ℝ) ^ 2 + 1)) = 1 := by
      apply mul_left_cancel₀ hc
      simpa only [z, horocyclePoint_im, ZeroMode.power_one, mul_one] using hinv
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hden : 1 < (N : ℝ) ^ 2 + 1 := by nlinarith
    have hlt : (1 / ((N : ℝ) ^ 2 + 1)) ^ a < 1 :=
      Real.rpow_lt_one (by positivity)
        ((div_lt_iff₀ (by positivity : 0 < (N : ℝ) ^ 2 + 1)).mpr (by linarith)) ha
    have heq : (1 / ((N : ℝ) ^ 2 + 1)) ^ a = 1 := Complex.ofReal_injective hp
    linarith
  apply Subtype.ext
  funext w
  change F.val w = 0
  simpa only [hc, zero_mul] using hF w

theorem exists_nonzero_fullCoefficient_of_positive {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (hu : u.val ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ exceptionalCoefficient hN u.val r n ≠ 0 := by
  let F := TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative hN u hr.le
    (hr'.le.trans (by norm_num)) heig
  have hF : smoothL2Embedding N F = u.val :=
    TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative_embedding hN u hr.le
      (hr'.le.trans (by norm_num)) heig
  have hLap : ∀ z, hyperbolicLaplacian F.val z = ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z :=
    TauCetiPort.Smooth.originalEigenfunction_laplacian hN u hr.le (hr'.le.trans (by norm_num)) heig
  by_contra hh
  push Not at hh
  have hfour : ∀ n : ℤ, n ≠ 0 → ∀ y, 0 < y → heightFourierCoefficient F.val n y = 0 := by
    intro n hn y hy
    rw [smoothEigenvector_fourier_fullCoefficient hN u hr.le (hr'.le.trans (by norm_num))
      heig F hF hn hy, hh n hn, mul_zero, zero_mul]
  have hz : F = 0 := by
    apply eq_zero_of_heightPower hN F (sub_pos.mpr hr') (heightFourierCoefficient F.val 0 1)
    intro z
    rw [eq_heightMean_of_nonzeroFourier_zero F hfour z, infinityMean_eq_power hN F hr hLap z.im_pos]
  apply hu
  rw [← hF, hz, map_zero]

end

end Erdos287.SpectralGap.Residual
end

-- Source: Erdos287/ClassicalDI/Selberg/FourierDetection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg
noncomputable section
open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralProbe SpectralResolution PoincareBound
open scoped Topology ComplexConjugate

set_option maxHeartbeats 1200000 in
lemma singleProbe_scaledCombination {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n≠0) :
    let I : Finset ℤ := {n}
    let hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
    let hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
    let hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := fun m hm => by
      rw [Finset.mem_singleton.mp hm]
      linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
    scaledCombinationL2 hN I (fun _=>1) (scaledProbe (1/100)) (scaledProbe_continuous _)
      (by norm_num : (0 : ℝ)<1/100) hP (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs)
      hI hbound = singleVector hN n hn := by
  classical
  dsimp only
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
  have heq := combinationL2_eq_sum hN I (fun _=>1) (scaledProfile (scaledProbe (1/100)))
    (fun _ _ => sqrtProfile_continuous (scaledProbe_continuous _) _)
    (div_pos (by norm_num : (0 : ℝ)<1/100) (mul_pos (by norm_num : (0 : ℝ)<2) hP))
    (scaledProfile_heightSupport I (by norm_num : (0 : ℝ)<1/100) hP
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound)
  change scaledCombinationL2 hN I (fun _=>1) (scaledProbe (1/100)) (scaledProbe_continuous _)
    (by norm_num : (0 : ℝ)<1/100) hP
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound = _ at heq
  rw [heq]
  let i : I := ⟨n,Finset.mem_singleton_self n⟩
  have hi (j : I) : j=i := Subtype.ext (Finset.mem_singleton.mp j.property)
  rw [Fintype.sum_eq_single i (fun j hj => False.elim (hj (hi j)))]
  simp only [one_smul]
  rfl

set_option maxHeartbeats 1200000 in
lemma singleVector_badBand_projection_zero_of_radial {N : ℕ} (hN : 0 < N)
    (n : ℤ) (hn : n≠0)
    (hzero : surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n hn)=0) :
    surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo (singleVector hN n hn)=0 := by
  classical
  let I : Finset ℤ := {n}
  have hI : ∀ m∈I,m≠0 := fun m hm => (Finset.mem_singleton.mp hm) ▸ hn
  have hP : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hbound : ∀ m∈I,(m.natAbs : ℝ)≤2*(n.natAbs : ℝ) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    linarith [show (0 : ℝ) ≤ (n.natAbs : ℝ) from Nat.cast_nonneg _]
  have hh := subband_project_scaledCombination_eq_nAtive_calculus hN (3/16) (Ioo 0 (3/16))
    measurableSet_Ioo (fun _ he => ⟨he.1.le,he.2.le⟩) I (fun _=>1)
    (scaledProbe (1/100)) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ)<1/100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ)<1/100) hs) hI hbound
  rw [bandCoefficientVector_singleton hN (3/16) n hn hI,hzero,map_zero] at hh
  rw [singleProbe_scaledCombination hN n hn] at hh
  exact hh.symm

set_option maxHeartbeats 1200000 in
lemma bad_eigengraph_eq_zero_of_radial {N : ℕ} (hN : 0 < N) {lam : ℝ}
    (hlam : lam∈Ioo (0 : ℝ) (3/16)) (u : Lp ℂ 2 (quotientArea N))
    (hg : (u,(lam : ℂ) • u)∈(surfaceLaplacian hN).graph)
    (hzero : ∀ n (hn : n≠0), surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo
      (bandRadialCoefficient hN (3/16) n hn)=0) : u=0 := by
  by_contra hu
  let r := Real.sqrt (1/4-lam)
  have hlamlo := hlam.1
  have hlamhi := hlam.2
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrsq : r^2=1/4-lam := Real.sq_sqrt (by linarith)
  have hrhalf : r < 1/2 := by nlinarith [Real.sqrt_nonneg (1/4-lam)]
  let v : (surfaceLaplacian hN).domain := ⟨u,LinearPMap.mem_domain_of_mem_graph hg⟩
  have heig : surfaceLaplacian hN v = ((1/4-r^2 : ℝ) : ℂ) • v.val := by
    rw [show 1/4-r^2=lam by linarith]
    exact ((LinearPMap.image_iff v.property).mpr hg).symm
  obtain ⟨n,hn,hcoeff⟩ := SpectralGap.Residual.exists_nonzero_fullCoefficient_of_positive hN v hr hrhalf heig hu
  have hprobe := singleVector_badBand_projection_zero_of_radial hN n hn (hzero n hn)
  have hfix := SpectralGap.FullBand.projection_eigengraph hN hlam.1.le u hg (Ioo 0 (3/16)) measurableSet_Ioo
  rw [ite_eq_left hlam] at hfix
  have hsym := (surfaceSpectralProjection_isStarProjection hN (Ioo 0 (3/16)) measurableSet_Ioo).isSelfAdjoint.isSymmetric u (singleVector hN n hn)
  change inner ℂ (surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo u)
    (singleVector hN n hn) = inner ℂ u
      (surfaceSpectralProjection hN (Ioo 0 (3/16)) measurableSet_Ioo (singleVector hN n hn)) at hsym
  rw [hfix,hprobe,inner_zero_right] at hsym
  apply hcoeff
  change exceptionalCoefficient hN u r n=0
  simp only [exceptionalCoefficient,dite_eq_right hn,hsym,map_zero,zero_div]

end
end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/DoubleHeight/MixedCutoffTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial MaassPoincare SpectralResolution
open scoped Topology ContDiff


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def mixedCutoffGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ mixedPhysicalModuli hu hv hn hm hl,
    star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      cutoffPhysicalAverage φ D (mixedPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def mixedPhysicalGeometricSum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) : ℂ :=
  ∑ q ∈ mixedPhysicalModuli hu hv hn hm hl,
    star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) • φ (mixedPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mixedCutoffGeometricSum_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (mixedCutoffGeometricSum hu hv hn hm hl φ) atTop
      (𝓝 (mixedPhysicalGeometricSum hu hv hn hm hl φ)) := by
  apply tendsto_finsetSum
  intro q hq
  exact ((cutoffPhysicalAverage_tendsto hφ hcut (mixedPhysicalArgument n m q)).const_smul
    (1 / mixedRealModulus q : ℝ)).const_mul _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma cutoffWatson_window_exp_le {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D) :
    Real.exp (-(logWindowRadius (Real.log (l ^ 2 / (4 * (U + 2 * D + 1))))
      (Real.log (U + 2 * D + 1))) - 1) ≤ l / 2 := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  have hU : 0 < U := hl.trans_le hlU
  have hδ : 0 < l ^ 2 / (4 * (U + 2 * D + 1)) := by positivity
  have hA : -(logWindowRadius A C) - 1 ≤ A := by
    unfold logWindowRadius
    linarith [neg_abs_le A, abs_nonneg C]
  have hbound : l ^ 2 / (4 * (U + 2 * D + 1)) ≤ l / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (U + 2 * D + 1))).mpr
    nlinarith
  exact (Real.exp_le_exp.mpr hA).trans (by simpa only [A, Real.exp_log hδ] using hbound)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_cutoff_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedCutoffGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm) hl φ D)) := by
  let hu0 : 0 < u := by omega
  let hn0 := ne_of_gt hn
  let hm0 := ne_of_lt hm
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  let B := cutoffWatsonSchwartz hφ hl hD hcut
  let A₀ := -(logWindowRadius A C + 1)
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → A₀ ≤ r ∧ r ≤ logWindowRadius A C + 1 := fun _ hr => logWindow_support hr
  have hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1 := by
    intro x y hxy
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have hψone : ∀ x y, B !₂[x, y] ≠ 0 → χ y = 1 := by
    intro x y hxy
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have ht := nAtiveDI_mixed_double_height_trace w hu hv n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  let S := mixedActiveModuliFinset hu0 hv (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : mixedPhysicalModuli hu0 hv hn0 hm0 hl ⊆ S := by
    apply mixedPhysicalModuli_subset_tensor hu0 hv hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = -1 := by simp only [Int.sign_eq_neg_one_of_neg hm, Int.cast_neg, Int.cast_one]
  have hgeom : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (mixedPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • mixedCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, star (mixedKloostermanSum q m n) * ((1 / mixedRealModulus q : ℝ) •
        cutoffPhysicalAverage φ D (mixedPhysicalArgument n m q))) = mixedCutoffGeometricSum hu0 hv hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : mixedPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_mixedPhysicalModuli_iff hu0 hv hn0 hm0 hl q).mpr h))
      rw [cutoffPhysicalAverage_zero_of_small hl hcut D hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson hφ hl hD hcut
      (mixedPhysicalArgument_pos hu0 hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) B)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (CuspTransport.unitary w hu0 (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m hm0))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
      (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, star (mixedKloostermanSum q m n) *
    ((1 / mixedRealModulus q : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (mixedPhysicalArgument n m q)))) at ht
  rw [hgeom] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_smul, hcanc, one_smul] using hr

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/KuznetsovRadial/OrdinaryCutoffTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare SpectralResolution
open scoped Topology ContDiff ComplexConjugate


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinaryCutoffGeometricSum (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) (D : ℝ) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli N hn hm hl,
    conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      cutoffPhysicalAverage φ D (ordinaryPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def ordinaryPhysicalGeometricSum (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {l : ℝ} (hl : 0 < l) (φ : ℝ → ℂ) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli N hn hm hl,
    conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) • φ (ordinaryPhysicalArgument n m q))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ordinaryCutoffGeometricSum_tendsto (N : ℕ) {n m : ℤ}
    (hn : n ≠ 0) (hm : m ≠ 0) {φ : ℝ → ℂ} (hφ : Continuous φ) {l U : ℝ} (hl : 0 < l)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (ordinaryCutoffGeometricSum N hn hm hl φ) atTop
      (𝓝 (ordinaryPhysicalGeometricSum N hn hm hl φ)) := by
  apply tendsto_finsetSum
  intro q hq
  exact ((cutoffPhysicalAverage_tendsto hφ hcut (ordinaryPhysicalArgument n m q)).const_smul
    (1 / (q.val : ℝ) : ℝ)).const_mul _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_ordinary_cutoff_trace {N : ℕ} (hN : 0 < N)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {l U D : ℝ} (hl : 0 < l) (hlU : l ≤ U) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m (ne_of_lt hm))
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (ordinaryCutoffGeometricSum N (ne_of_gt hn) (ne_of_lt hm) hl φ D)) := by
  let hn0 := ne_of_gt hn
  let hm0 := ne_of_lt hm
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  let χ := logWindow A C
  let B := cutoffWatsonSchwartz hφ hl hD hcut
  let A₀ := -(logWindowRadius A C + 1)
  have hc : Continuous χ := (logWindow_contDiff A C).continuous
  have hs : ∀ r, χ r ≠ 0 → A₀ ≤ r ∧ r ≤ logWindowRadius A C + 1 := fun _ hr => logWindow_support hr
  have hχone : ∀ x y, B !₂[x, y] ≠ 0 → χ x = 1 := by
    intro x y hxy
    obtain ⟨ha, hb, _, _⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have hψone : ∀ x y, B !₂[x, y] ≠ 0 → χ y = 1 := by
    intro x y hxy
    obtain ⟨_, _, ha, hb⟩ := cutoffWatsonLogKernel_support hl hD hcut hxy
    exact logWindow_eq_one ha hb
  have ht := nAtiveDI_ordinary_double_height_trace hN n m hn0 hm0 B hc hc
    (logWindow_hasCompactSupport A C) (logWindow_hasCompactSupport A C) hs hs hχone hψone
  have hnm : n ≠ m := by omega
  simp only [hnm, ↓reduceIte, zero_add] at ht
  let S := activeModuliFinset N (tensorHeight_pos n hn0 A₀) (tensorHeight_pos m hm0 A₀)
  have hsub : ordinaryPhysicalModuli N hn0 hm0 hl ⊆ S := by
    apply ordinaryPhysicalModuli_subset_tensor hn0 hm0 hl
    have he := cutoffWatson_window_exp_le hl hlU hD
    simpa only [A, C, A₀, neg_add_rev, sub_eq_add_neg, add_comm] using he
  have hnSign : (n.sign : ℝ) = 1 := by simp only [Int.sign_eq_one_of_pos hn, Int.cast_one]
  have hmSign : (m.sign : ℝ) = -1 := by simp only [Int.sign_eq_neg_one_of_neg hm, Int.cast_neg, Int.cast_one]
  have hgeom : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
      doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ) (ordinaryPhysicalArgument n m q))) =
      (2 / Real.pi : ℝ) • ordinaryCutoffGeometricSum N hn0 hm0 hl φ D := by
    have heq : (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) * ((1 / (q.val : ℝ) : ℝ) •
        cutoffPhysicalAverage φ D (ordinaryPhysicalArgument n m q))) = ordinaryCutoffGeometricSum N hn0 hm0 hl φ D := by
      symm
      apply Finset.sum_subset hsub
      intro q hq hnq
      have hx : ordinaryPhysicalArgument n m q < l :=
        lt_of_not_ge (fun h => hnq ((mem_ordinaryPhysicalModuli_iff hn0 hm0 hl q).mpr h))
      rw [cutoffPhysicalAverage_zero_of_small hl hcut D hx, smul_zero, mul_zero]
    rw [← heq, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hnSign, hmSign, doubleGeometricProfile_cutoffWatson hφ hl hD hcut
      (ordinaryPhysicalArgument_pos hn0 hm0 q)]
    simp only [Complex.real_smul]
    ac_rfl
  have hspec (j : ℕ) : inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (doubleLogKProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) B)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) =
      (2 / Real.pi : ℝ) • inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm0)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)
        (bandRadialCoefficient hN (j : ℝ) n hn0)) := by
    rw [doubleLogKProfile_cutoffWatson _ hφ hl hD hcut]
    change inner ℂ _ (((complexCFCRealMap (bandLaplacian hN (j : ℝ))
      (bandLaplacian_isSelfAdjoint hN (j : ℝ)))
      ((2 / Real.pi : ℝ) • cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) φ D)) _) = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, smul_eq_mul]
    rfl
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, _)) at ht
  change Tendsto _ atTop (𝓝 (∑ q ∈ S, conj (Kloosterman.sum q.val (n : ZMod q.val) (m : ZMod q.val)) *
    ((1 / (q.val : ℝ) : ℝ) • doubleGeometricProfile B (n.sign : ℝ) (m.sign : ℝ)
      (ordinaryPhysicalArgument n m q)))) at ht
  rw [hgeom] at ht
  simp_rw [hspec] at ht
  have hcanc : (Real.pi / 2) * (2 / Real.pi) = (1 : ℝ) := by field_simp
  have hr := ht.const_smul (Real.pi / 2 : ℝ)
  simpa only [smul_smul, hcanc, one_smul] using hr

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignOrdinaryLinearArithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter DoubleHeight MaassPoincare HolomorphicPoincare BesselTransform
open scoped Topology


set_option maxHeartbeats 1200000 in
def ordinaryLinearGeometricTerm {N : ℕ} (n m : ℕ) (φ : ℝ → ℂ) (q : Modulus N) : ℂ :=
  star (kloostermanSum q.val n m) * ((1 / (q.val : ℝ) : ℝ) •
    φ (ordinaryPhysicalArgument n m q))

set_option maxHeartbeats 1200000 in
def ordinaryLinearGeometricMajorant {N : ℕ} (n m : ℕ) (C : ℝ) (q : Modulus N) : ℝ :=
  (C * (4 * Real.pi * Real.sqrt ((n : ℝ) * m))) *
    ((Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)))

set_option maxHeartbeats 1200000 in
theorem summable_ordinaryLinearGeometricMajorant {N : ℕ} (n m : ℕ) (C : ℝ) :
    Summable (ordinaryLinearGeometricMajorant (N := N) n m C) := by
  have hinj : Function.Injective (fun q : Modulus N => q.val) := Subtype.val_injective
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : Modulus N => (Real.sqrt m) * (q.val.divisors.card : ℝ) *
      (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  exact hs'.mul_left _

set_option maxHeartbeats 1200000 in
theorem norm_ordinaryLinearGeometricTerm_le {N : ℕ}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {φ : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, 0 < x → x ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) → ‖φ x‖ ≤ C * x)
    (q : Modulus N) :
    ‖ordinaryLinearGeometricTerm n m φ q‖ ≤ ordinaryLinearGeometricMajorant n m C q := by
  let X := 4 * Real.pi * Real.sqrt ((n : ℝ) * m)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hR : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hR0 : 0 < (q.val : ℝ) := zero_lt_one.trans_le hR
  have hc : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
  have hcR : (q.val : ℝ) ≤ q.val := le_rfl
  have hx : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q = X / (q.val : ℝ) := by
    simp only [ordinaryPhysicalArgument, Int.natAbs_natCast, X]
  have harg : 0 < ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q :=
    ordinaryPhysicalArgument_pos (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne') q
  have hargX : ordinaryPhysicalArgument (n : ℤ) (m : ℤ) q ≤ X := by
    rw [hx]
    exact div_le_self hX.le hR
  have hφb := hφ _ harg hargX
  have hK := norm_kloostermanSum_le_seed q.val n m hm
  rw [ordinaryLinearGeometricTerm, norm_mul, norm_star, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hR0)]
  calc
    _ ≤ ((q.val.divisors.card : ℝ) * Real.sqrt m * Real.sqrt q.val) *
        ((1 / (q.val : ℝ)) * (C * (X / (q.val : ℝ)))) := by
      rw [← hx]
      exact mul_le_mul hK (mul_le_mul_of_nonneg_left hφb (by positivity)) (by positivity) (by positivity)
    _ = (C * X) * ((q.val.divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt q.val / (q.val : ℝ) ^ 2) := by ring
    _ ≤ (C * X) * ((q.val.divisors.card : ℝ) * Real.sqrt m *
        Real.sqrt q.val / (q.val : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hc.le hcR 2)
    _ = _ := by
      have he : Real.sqrt q.val / (q.val : ℝ) ^ 2 =
          (q.val : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hc]
        norm_num
      unfold ordinaryLinearGeometricMajorant
      dsimp only [X]
      rw [show ((q.val.divisors.card : ℝ) * Real.sqrt m * Real.sqrt q.val /
          (q.val : ℝ) ^ 2) =
          (Real.sqrt m * (q.val.divisors.card : ℝ)) *
            (Real.sqrt q.val / (q.val : ℝ) ^ 2) by ring, he]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/OrdinarySingletonLimits.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
theorem ordinary_singleton_di_tendsto_of_cutoff_trace {N : ℕ} (hN : 0 < N) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    {Y l : ℝ} (g : LogTest Y) (hY : 0 < Y) (hl : 0 < l)
    (hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z) (G : ℝ → ℂ) (L : ℂ)
    (hG : ∀ D, 1 ≤ D → Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (cutoffDITestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical D)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 (G D)))
    (hL : Tendsto G atTop (𝓝 L)) :
    Tendsto (fun j : ℕ => inner ℂ
      (bandRadialCoefficient hN (j : ℝ) m hm)
      (complexContinuousCalculus (bandLaplacian hN (j : ℝ))
        (bandLaplacian_isSelfAdjoint hN (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian hN (j : ℝ))) g.physical)
        (bandRadialCoefficient hN (j : ℝ) n hn))) atTop (𝓝 L) := by
  classical
  have hnI : ∀ k ∈ ({n} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hn
  have hmI : ∀ k ∈ ({m} : Finset ℤ), k ≠ 0 := by intro k hk; rcases Finset.mem_singleton.mp hk with rfl; exact hm
  have hnP : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hmP : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hboundn : ∀ k ∈ ({n} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * n.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hboundm : ∀ k ∈ ({m} : Finset ℤ), (k.natAbs : ℝ) ≤ 2 * m.natAbs := by
    intro k hk
    rcases Finset.mem_singleton.mp hk with rfl
    linarith
  have hh := diBandPairing_tendsto_of_cutoff_trace hN g hY hl hlower {m} {n}
    (fun _ => 1) (fun _ => 1) hmP hnP hmI hnI hboundm hboundn G L
    (fun D hD => by
      simpa only [cutoffBandPairing, map_one,
        bandCoefficientVector_singleton _ _ m hm hmI,
        bandCoefficientVector_singleton _ _ n hn hnI] using hG D hD) hL
  simpa only [diBandPairing, map_one,
    bandCoefficientVector_singleton _ _ m hm hmI,
    bandCoefficientVector_singleton _ _ n hn hnI] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/DIOppositeInverse.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter SpectralResolution SpectralProbe MaassPoincare BesselTransform
open scoped Topology


set_option maxHeartbeats 1600000 in
theorem diTestProfile_eq_oppositeRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    diTestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical =
      (Real.pi / 2 : ℝ) • oppositeRegularProfile hN U g := by
  have hl : 0 < Real.exp (-10) / Y := div_pos (Real.exp_pos _) hY
  have hcut (P : ℝ) (hP : g.physical P ≠ 0) : Real.exp (-10) / Y ≤ P ∧ P ≤ Real.exp 10 / Y :=
    ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  rw [diTestProfile, kTestProfile_eq_nAtiveProbeProfile _ (logTest_physical_continuous g hY) hl hcut]
  change (2 : ℝ) • nAtiveProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g) =
    (Real.pi / 2 : ℝ) • ((4 / Real.pi : ℂ) •
      nAtiveProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g))
  ext r
  simp only [ContinuousMap.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
theorem complexCFC_diTestProfile_eq_opposite {N : ℕ} (hN : 0 < N) (U : ℝ)
    {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    complexContinuousCalculus (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U)
      (diTestProfile (operatorCoordinate (bandLaplacian hN U)) g.physical) =
      (Real.pi / 2 : ℝ) • complexContinuousCalculus (bandLaplacian hN U)
        (bandLaplacian_isSelfAdjoint hN U) (oppositeRegularProfile hN U g) := by
  rw [diTestProfile_eq_oppositeRegularProfile hN U g hY]
  exact map_smul (complexCFCRealMap (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U))
    (Real.pi / 2 : ℝ) (oppositeRegularProfile hN U g)

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/DoubleHeight/MixedOppositeTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter KuznetsovRadial MaassPoincare SpectralResolution SpectralProbe BesselTransform
open scoped Topology


set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtiveDI_mixed_opposite_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 (mixedPhysicalGeometricSum (by omega : 0 < u) hv (ne_of_gt hn) (ne_of_lt hm)
        (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let hu0 : 0 < u := by omega
  let l := Real.exp (-10) / Y
  let U := Real.exp 10 / Y
  have hl : 0 < l := div_pos (Real.exp_pos _) hY
  have hlU : l ≤ U := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hY.le
  have hcut : ∀ P, g.physical P ≠ 0 → l ≤ P ∧ P ≤ U := by
    intro P hP
    exact ⟨(logTest_physical_support g hY hP).1, (logTest_physical_support g hY hP).2.1⟩
  have hlower : ∀ z ∈ tsupport g.profile, l ≤ Real.exp z := by
    intro z hz
    exact (div_le_iff₀ hY).mpr (by simpa only [mul_comm] using (g.window_on_tsupport hz).1)
  exact mixed_singleton_di_tendsto_of_cutoff_trace w hu0 hv n m (ne_of_gt hn) (ne_of_lt hm)
    g hY hl hlower
    (mixedCutoffGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (mixedPhysicalGeometricSum hu0 hv (ne_of_gt hn) (ne_of_lt hm) hl g.physical)
    (fun D hD => nAtiveDI_mixed_cutoff_trace w hu hv hn hm (logTest_physical_contDiff g hY)
      hl hlU (lt_of_lt_of_le zero_lt_one hD) hcut)
    (mixedCutoffGeometricSum_tendsto hu0 hv (ne_of_gt hn) (ne_of_lt hm)
      (logTest_physical_continuous g hY) hl hcut)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nAtive_opposite_mixed_trace {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 1 < u) (hv : 0 < v)
    {n m : ℤ} (hn : 0 < n) (hm : m < 0) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y) :
    Tendsto (fun j : ℕ => inner ℂ
      (CuspTransport.unitary w (by omega : 0 < u)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) g)
        (bandRadialCoefficient (Nat.mul_pos (by omega : 0 < u) hv) (j : ℝ) n (ne_of_gt hn)))) atTop
      (𝓝 ((2 / Real.pi : ℝ) • mixedPhysicalGeometricSum (by omega : 0 < u) hv
        (ne_of_gt hn) (ne_of_lt hm) (div_pos (Real.exp_pos (-10)) hY) g.physical)) := by
  let hu0 : 0 < u := by omega
  have ht := (nAtiveDI_mixed_opposite_trace w hu hv hn hm g hY).const_smul (2 / Real.pi : ℝ)
  have he (j : ℕ) : (2 / Real.pi : ℝ) • inner ℂ
      (CuspTransport.unitary w hu0
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (diTestProfile (operatorCoordinate (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))) g.physical)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n (ne_of_gt hn))) =
      inner ℂ (CuspTransport.unitary w hu0
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm)))
      (complexContinuousCalculus (bandLaplacian (Nat.mul_pos hu0 hv) (j : ℝ))
        (bandLaplacian_isSelfAdjoint (Nat.mul_pos hu0 hv) (j : ℝ))
        (oppositeRegularProfile (Nat.mul_pos hu0 hv) (j : ℝ) g)
        (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) n (ne_of_gt hn))) := by
    rw [complexCFC_diTestProfile_eq_opposite _ _ g hY, ContinuousLinearMap.smul_apply]
    change (2 / Real.pi : ℝ) • ((innerSL ℂ (CuspTransport.unitary w hu0
      (bandRadialCoefficient (Nat.mul_pos hu0 hv) (j : ℝ) m (ne_of_lt hm))))
      ((Real.pi / 2 : ℝ) • _)) = _
    have hc : (2 / Real.pi : ℝ) * (Real.pi / 2) = 1 := by field_simp
    rw [(innerSL ℂ _).map_smul_of_tower, smul_smul, hc, one_smul]
    rfl
  simpa only [he] using ht

end
end Erdos287.DoubleHeight
end

