import Mathlib.Order.Interval.Finset.Nat
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack24
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack27
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 33 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/SpectralProbe/SubbandNative.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section


open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

lemma surfaceSpectralProjection_idempotent {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN B hB u) = surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN B B hB hB).symm
  simpa only [inter_self, mul_apply_eq_comp] using hh

lemma surfaceSubband_fixed_band {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (hBT : B ⊆ Icc 0 T) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (surfaceSpectralProjection hN B hB u) =
      surfaceSpectralProjection hN B hB u := by
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
  simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp] using hh

theorem subband_project_scaledCombination_eq_nAtive_calculus {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (I : Finset ℤ) (a : ℤ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) {P l U : ℝ}
    (hP : 0 < P) (hl : 0 < l) (hcut : ∀ s, g s ≠ 0 → l ≤ s ∧ s ≤ U)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) g)
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP) := by
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let F := scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP
  let v := bandCoefficientVector hN T I a hn0
  let p := nAtiveProbeProfile (operatorCoordinate M) g
  have hbase : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc F = complexContinuousCalculus M hM p v :=
    band_project_scaledCombination_eq_nAtive_calculus hN T I a g hg hP hl hcut hn0 hnP
  have hbandv : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v = v :=
    bandCoefficientVector_projection hN T I a hn0
  have hbandC : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (complexContinuousCalculus M hM p v) =
      complexContinuousCalculus M hM p v := by
    rw [← hbase]
    exact surface_band_projection_idempotent hN T F
  calc
    _ = complexContinuousCalculus M hM p (realProjection M hM B hB v) := by
      have he : realProjection M hM B hB v = surfaceSpectralProjection hN B hB v :=
        surfaceBand_realProjection_eq hN T hM B hB v hbandv
      exact congrArg (complexContinuousCalculus M hM p) he.symm
    _ = realProjection M hM B hB (complexContinuousCalculus M hM p v) :=
      (realProjection_complexContinuousCalculus M hM B hB p v).symm
    _ = surfaceSpectralProjection hN B hB (complexContinuousCalculus M hM p v) :=
      surfaceBand_realProjection_eq hN T hM B hB _ hbandC
    _ = surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc F) := by rw [hbase]
    _ = _ := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S F)
      (surfaceSpectralProjection_mul_of_subset hN B (Icc 0 T) hB measurableSet_Icc hBT)

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SubbandRegular.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

theorem subband_high_probe_identity {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (τ : ℝ) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (highAverageProfile (bandLaplacian hN T) τ)
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (chirpedVector hN I a P hP hn0 hnP τ) := by
  let v := surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have he : nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) (chirpedProbe τ (1 / 1000)) =ᵐ[
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v]
      highAverageProfile (bandLaplacian hN T) τ := by
    filter_upwards [hmem] with r hr
    exact nAtiveProbeProfile_high_regular _ τ (hBreg hr)
  rw [← complexContinuousCalculus_congr_ae _ _ _ _ v he]
  exact subband_project_scaledCombination_eq_nAtive_calculus hN T B hB hBT I a
    (chirpedProbe τ (1 / 1000)) (chirpedProbe_continuous τ (by norm_num)) hP
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (fun s hs => chirpedProbe_support τ (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP

theorem subband_low_probe_identity {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    complexContinuousCalculus (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (lowAverageProfile (bandLaplacian hN T))
      (surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)) =
        surfaceSpectralProjection hN B hB (lowVector hN I a P hP hn0 hnP) := by
  let v := surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I a hn0)
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have he : nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) (scaledProbe 10000) =ᵐ[
      scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v]
      lowAverageProfile (bandLaplacian hN T) := by
    filter_upwards [hmem] with r hr
    exact nAtiveProbeProfile_low_regular _ (hBreg hr)
  rw [← complexContinuousCalculus_congr_ae _ _ _ _ v he]
  exact subband_project_scaledCombination_eq_nAtive_calculus hN T B hB hBT I a
    (scaledProbe 10000) (scaledProbe_continuous _) hP (by norm_num : (0 : ℝ) < 10000)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 10000) hs) hn0 hnP

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ContinuousFixed.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate

def subbandCoefficientVector {N : ℕ} (hN : 0 < N) (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) : Lp ℂ 2 (quotientArea N) :=
  surfaceSpectralProjection hN B hB (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)

theorem fixed_continuous_unit_high_large_sieve {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hfreq : ∀ r ∈ B, 10 ≤ Real.sqrt (r - 1 / 4) ∧ |τ - Real.sqrt (r - 1 / 4)| ≤ 1 / 2) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) ≤
      1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      10 ≤ Real.sqrt (r.val - 1 / 4) ∧ |τ - Real.sqrt (r.val - 1 / 4)| ≤ 1 / 2 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  exact continuous_unit_high_large_sieve_of_projection hN (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) v B hB I a hP hn0 hnP hτ hrange
    (subband_high_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP τ)

theorem fixed_continuous_low_large_sieve {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hfreq : ∀ r ∈ B, Real.sqrt (r - 1 / 4) ≤ 10) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) ≤
      Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let v := subbandCoefficientVector hN T B hB I a hn0
  have hmem := bandScalarMeasure_fixed_projection_ae hN T (bandLaplacian_isSelfAdjoint hN T) v
    (surfaceSubband_fixed_band hN T B hB hBT _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) v,
      Real.sqrt (r.val - 1 / 4) ≤ 10 := by
    filter_upwards [hmem] with r hr
    exact hfreq r.val hr
  exact continuous_low_large_sieve_of_projection hN (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) v B hB I a hP hn0 hnP hrange
    (subband_low_probe_identity hN T B hB hBT hBreg I (fun n => conj (a n)) hP hn0 hnP)

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SurfaceWindows.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate


set_option maxHeartbeats 1600000 in
lemma regular_surface_window_integral {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ r, regularSpectralWeight (bandLaplacian hN T) r
      ∂scalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (subbandCoefficientVector hN T B hB I a hn0)) =
      ∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN T I (fun n => conj (a n)) hn0) :=
  integral_band_scalarMeasure_projection hN T (bandLaplacian_isSelfAdjoint hN T) B hB hBT _
    regularSurfaceWeight regularSurfaceWeight_continuous.stronglyMeasurable

set_option maxHeartbeats 1600000 in
theorem fixed_regular_surface_high_window {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hfreq : ∀ r ∈ B, 10 ≤ Real.sqrt (r - 1 / 4) ∧ |τ - Real.sqrt (r - 1 / 4)| ≤ 1 / 2) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        1000000 * (1 + τ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  exact fixed_continuous_unit_high_large_sieve hN T B hB hBT hBreg I a hP hn0 hnP hτ hfreq

set_option maxHeartbeats 1600000 in
theorem fixed_regular_surface_low_window {N : ℕ} (hN : 0 < N) (T : ℝ)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) (hBreg : B ⊆ Ici (1 / 4 : ℝ))
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hfreq : ∀ r ∈ B, Real.sqrt (r - 1 / 4) ≤ 10) :
    (∫ r in B, regularSurfaceWeight r ∂surfaceSpectralMeasure hN
      (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)) ≤
        Real.exp 300000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← regular_surface_window_integral hN T B hB hBT I a hn0]
  exact fixed_continuous_low_large_sieve hN T B hB hBT hBreg I a hP hn0 hnP hfreq

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SurfaceDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial
open scoped ComplexConjugate


set_option maxHeartbeats 1600000 in
theorem fixed_regular_decaying_surface_bound {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤
        (Real.exp 300000 + 4000000) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let E : ℝ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  apply (decaying_regular_integral_of_windows _ U hE ?_ ?_).trans_eq
    (by dsimp only [E]; ring)
  · have hh := fixed_regular_surface_low_window hN U (lowRegularWindow U) (measurableSet_lowRegularWindow U)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) I a hP hn0 hnP (fun r hr => hr.2)
    simpa only [E, mul_assoc] using hh
  · intro j
    have hh := fixed_regular_surface_high_window hN U (highRegularWindow U j) (measurableSet_highRegularWindow U j)
      (fun r hr => ⟨by linarith [hr.1.1], hr.1.2⟩) (fun r hr => hr.1.1) I a hP hn0 hnP
      (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) (fun r hr => by
        refine ⟨hr.2.1.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hr.2.2.1, hr.2.2.2])
    simpa only [E, mul_assoc] using hh

set_option maxHeartbeats 1600000 in
lemma regular_decay_constant_bound : Real.exp 300000 + 4000000 ≤ Real.exp 301000 := by
  have he0 : (150001 : ℝ) ≤ Real.exp 150000 := by linarith [Real.add_one_le_exp (150000 : ℝ)]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 150001) he0 2
  have heq : Real.exp (150000 : ℝ) ^ 2 = Real.exp 300000 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [heq] at hs
  have he : (4000000 : ℝ) ≤ Real.exp 300000 := by norm_num at hs; linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1000 := by linarith [Real.add_one_le_exp (1000 : ℝ)]
  have hm := mul_le_mul_of_nonneg_left htwo (Real.exp_pos 300000).le
  rw [← Real.exp_add] at hm
  norm_num at hm
  linarith

set_option maxHeartbeats 1600000 in
theorem fixed_regular_decaying_surface_large_sieve {N : ℕ} (hN : 0 < N) (U : ℝ)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN U I (fun n => conj (a n)) hn0)) ≤
        Real.exp 301000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  apply (fixed_regular_decaying_surface_bound hN U I a hP hn0 hnP).trans
  have hmass : 0 ≤ (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right regular_decay_constant_bound hmass

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/RegularBilinear.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate


end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/OppositeProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform


set_option maxHeartbeats 1600000 in
lemma oppositeSignTransform_eq_probe (g : ℝ → ℂ) (t : ℝ) :
    oppositeSignTransform g (t : ℂ) =
      (4 / Real.pi : ℂ) * (Real.cosh (Real.pi * t) : ℂ) *
        complexProbeAverage (fun s => g (2 * Real.pi * s)) (fun s => kCosine (2 * t) (2 * Real.pi * s)) := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hcosh : Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  have hI : (∫ x in Ioi (0 : ℝ), K (2 * Complex.I * (t : ℂ)) x * (g x / (x : ℂ))) =
      complexProbeAverage (fun s => g (2 * Real.pi * s)) (fun s => kCosine (2 * t) (2 * Real.pi * s)) := by
    rw [hν]
    calc
      _ = ∫ x in Ioi (0 : ℝ), (1 / x : ℝ) • (g x * (kCosine (2 * t) x : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [K_imag_eq_kCosine]
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
        ring
      _ = _ := (complex_logIntegral_dilate
        (fun x => g x * (kCosine (2 * t) x : ℂ)) (by positivity : (0 : ℝ) < 2 * Real.pi)).symm
  rw [oppositeSignTransform, hcosh, hI]

set_option maxHeartbeats 1600000 in
def twiceOrderParameter {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) : C(K, ℝ) :=
  (4 : ℝ) • p - ContinuousMap.const K (3 / 4)

set_option maxHeartbeats 1600000 in
lemma twiceOrderParameter_sqrt {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) {r : K} :
    Real.sqrt (twiceOrderParameter p r - 1 / 4) = 2 * Real.sqrt (p r - 1 / 4) := by
  have he : twiceOrderParameter p r - 1 / 4 = 4 * (p r - 1 / 4) := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
    ring
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

set_option maxHeartbeats 1600000 in
def oppositeRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) :
    C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  (4 / Real.pi : ℂ) • nAtiveProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g)

set_option maxHeartbeats 1600000 in
theorem oppositeRegularProfile_apply {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 0 < Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : 1 / 4 ≤ r.val) :
    oppositeRegularProfile hN U g r =
      oppositeSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
        (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) := by
  have hp : 1 / 4 ≤ twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)) r := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    change 1 / 4 ≤ 4 * r.val - 3 / 4
    linarith
  have hl : 0 < (Real.exp (-10) / Y) / (2 * Real.pi) := by positivity
  have hnAtive := nAtiveProbeProfile_regular_apply
    (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest_continuous g hY) hl
      (fun s hs => diNativeTest_support g hY hs) hp
  have hs : oppositeRegularProfile hN U g r = (4 / Real.pi : ℂ) •
      nAtiveProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g) r := rfl
  rw [hs, hnAtive]
  erw [twiceOrderParameter_sqrt]
  rw [oppositeSignTransform_eq_probe]
  have hcoord : operatorCoordinate (bandLaplacian hN U) r = r.val := rfl
  erw [hcoord]
  let A := complexProbeAverage (fun s => g.physical (2 * Real.pi * s))
    (fun s => kCosine (2 * Real.sqrt (r.val - 1 / 4)) (2 * Real.pi * s))
  change (4 / Real.pi : ℂ) * A =
    ((4 / Real.pi : ℂ) * (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) * A) /
      (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ)
  have hc : (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  apply (eq_div_iff hc).mpr
  ring

set_option maxHeartbeats 1600000 in
lemma oppositeRegularProfile_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) (hr : 1 / 4 ≤ r.val) :
    ‖oppositeRegularProfile hN U g r‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * decayingRegularSurfaceWeight r.val := by
  rw [oppositeRegularProfile_apply hN U g (by linarith) r hr, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (oppositeSignTransform_real_upper g hY
    (t := Real.sqrt (r.val - 1 / 4))) (Real.cosh_pos (Real.pi * Real.sqrt (r.val - 1 / 4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution

lemma complexProbeAverage_real_scaledProbe (k : ℝ → ℝ) (u : ℝ) :
    complexProbeAverage (scaledProbe u) k = (realProbeAverage k u : ℂ) := by
  unfold complexProbeAverage realProbeAverage scaledProbe probe
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
  ring

lemma nAtiveProbeProfile_exceptional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (p : C(K, ℝ)) {r : K} (hr : p r ≤ 1 / 4) {u : ℝ} (hu : 0 < u) :
    nAtiveProbeProfile p (scaledProbe u) r = (besselAverage (Real.sqrt (1 / 4 - p r)) u : ℂ) := by
  rw [nAtiveProbeProfile_apply p (scaledProbe_continuous u) hu (fun s hs => scaledProbe_support hu hs) r]
  simp only [spectralOrder_of_le hr, BesselTransform.K_ofReal, Complex.ofReal_re]
  rw [complexProbeAverage_real_scaledProbe]
  rfl

def exceptionalWeightProfile {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : H →L[ℂ] H) (N : ℕ) (P : ℝ) : C(spectrum ℝ R, ℝ) :=
  ⟨fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val)), by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)))⟩

def exceptionalSpectralBand : Set ℝ := Icc (1 / 4 - (7 / 64 : ℝ) ^ 2) (1 / 4)

lemma measurableSet_exceptionalSpectralBand : MeasurableSet exceptionalSpectralBand := measurableSet_Icc

lemma exceptionalSpectralBand_subset_band : exceptionalSpectralBand ⊆ Icc 0 (1 / 4) := by
  intro r hr
  exact ⟨by norm_num [exceptionalSpectralBand] at hr; linarith [hr.1], hr.2⟩

lemma exceptionalSpectralBand_parameter {r : ℝ} (hr : r ∈ exceptionalSpectralBand) :
    0 ≤ Real.sqrt (1 / 4 - r) ∧ Real.sqrt (1 / 4 - r) ≤ 7 / 64 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hs : 1 / 4 - r ≤ (7 / 64 : ℝ) ^ 2 := by have hh := hr.1; linarith
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 64))

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/Atoms.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap

noncomputable section

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/ZeroEigenvalue/RadialAtoms.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap KuznetsovRadial SpectralResolution Filter
open scoped Topology

noncomputable section


lemma band_projection_zero_commute {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)) := by
  rw [commute_iff_eq, ← surfaceSpectralProjection_inter, ← surfaceSpectralProjection_inter]
  simp only [inter_comm]

lemma bandFourier_zeroAtom_eq_zero {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) y = 0 := by
  have hcomm := congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
    (band_projection_zero_commute hN T).eq
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hcomm
  have hg := surfaceSpectralProjection_singleton_graph hN 0
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
  change (_, (0 : ℂ) • _) ∈ _ at hg
  rw [zero_smul] at hg
  rw [← hcomm] at hg
  have hzero := surface_zero_eigengraph_fourier_eq_zero hN _ hg hn
  have hae : bandFourier hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [ae_restrict_of_ae (bandFourier_rep hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u)),
      ae_restrict_of_ae hzero, ae_restrict_mem measurableSet_Ioi] with t ht hz htpos
    exact (ht htpos).symm.trans (hz htpos)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi (bandFourier_contDiff hN T n _).continuousOn
    continuousOn_const hy

lemma deriv_bandFourier_zeroAtom_eq_zero {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u)) y = 0 := by
  have he : bandFourier hN T n
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hy)] with t ht
    exact bandFourier_zeroAtom_eq_zero hN T hn u (Set.mem_Ioi.mp ht)
  exact he.deriv_eq.trans (hasDerivAt_const y (0 : ℂ)).deriv

lemma zero_projection_bandRadialVector {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialVector hN T n y) = 0 := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN {0} (measurableSet_singleton 0)).isSelfAdjoint.isSymmetric
    (bandRadialVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (bandRadialVector hN T n y)) u = inner ℂ (bandRadialVector hN T n y)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) at hh
  rw [hh, inner_zero_left, bandRadialVector_inner hN T n hy, bandFourier_zeroAtom_eq_zero hN T hn u hy]

lemma zero_projection_bandRadialDerivativeVector {N : ℕ} (hN : 0 < N) (T : ℝ)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialDerivativeVector hN T n y) = 0 := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN {0} (measurableSet_singleton 0)).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)
      (bandRadialDerivativeVector hN T n y)) u = inner ℂ (bandRadialDerivativeVector hN T n y)
      (surfaceSpectralProjection hN {0} (measurableSet_singleton 0) u) at hh
  rw [hh, inner_zero_left, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_zeroAtom_eq_zero hN T hn u hy]

lemma bandLaplacian_zero_projection_commute {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (bandLaplacian hN T) (surfaceSpectralProjection hN {0} (measurableSet_singleton 0)) := by
  rw [commute_iff_eq, bandLaplacian, ← surfaceBorelCalculus_indicator,
    ← surfaceBorelCalculus_mul, ← surfaceBorelCalculus_mul]
  apply surfaceBorelCalculus_congr hN
  intro t
  exact mul_comm _ _

lemma radialCoefficient_annihilated_of_commuting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (P : H →L[ℂ] H) (hMP : Commute M P) {a : ℝ} (ha : 0 < a)
    (u v : H) (hu : P u = 0) (hv : P v = 0) :
    P (radialCoefficient M hM a ha u v) = 0 := by
  have hcomm (f : C(spectrum ℝ M, ℝ)) (w : H) :
      P (cfcHom (R := ℝ) hM f w) = cfcHom (R := ℝ) hM f (P w) :=
    congrArg (fun A : H →L[ℂ] H => A w) (hM.commute_cfcHom hM hMP f).eq.symm
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hcomm, map_add, hcomm, hcomm, hu, hv, map_zero, map_zero, add_zero, map_zero]

theorem zero_projection_bandRadialCoefficient {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralProjection hN {0} (measurableSet_singleton 0) (bandRadialCoefficient hN T n hn) = 0 := by
  unfold bandRadialCoefficient
  exact radialCoefficient_annihilated_of_commuting
    (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
    (surfaceSpectralProjection hN {0} (measurableSet_singleton 0))
    (bandLaplacian_zero_projection_commute hN T) (bandFourierFrequency_pos hn) _ _
    (zero_projection_bandRadialVector hN T hn (radialBaseHeight_pos (bandFourierFrequency_pos hn)))
    (zero_projection_bandRadialDerivativeVector hN T hn (radialBaseHeight_pos (bandFourierFrequency_pos hn)))

theorem bandRadialCoefficient_zero_spectral_mass {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn) {0} = 0 := by
  have hi := surfaceSpectralProjection_inner hN {0} (measurableSet_singleton 0)
    (bandRadialCoefficient hN T n hn)
  rw [zero_projection_bandRadialCoefficient, inner_zero_right] at hi
  have hreal : (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)).real {0} = 0 :=
    Complex.ofReal_injective hi.symm
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal

theorem bandRadialCoefficient_zero_realScalarMeasure {N : ℕ} (hN : 0 < N) (T : ℝ)
    (n : ℤ) (hn : n ≠ 0) :
    realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn) {0} = 0 := by
  have he : realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
      (bandRadialCoefficient hN T n hn) = surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn) :=
    SpectralProbe.surface_band_realScalarMeasure hN T _
      (bandRadialCoefficient_projection hN T n hn) (bandLaplacian_isSelfAdjoint hN T)
  exact (congrArg (fun μ : Measure ℝ => μ {0}) he).trans
    (bandRadialCoefficient_zero_spectral_mass hN T n hn)

end

end Erdos287.TauCetiPort.Smooth
end

-- Source: Erdos287/TauCetiPort/Smooth/InverseMoment/LowRadial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe PoincareBound


set_option maxHeartbeats 1600000 in
lemma bandLaplacian_spectrum_le_quarter {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) :
    ∀ t ∈ spectrum ℝ (bandLaplacian hN T), t ≤ 1 / 4 := by
  have hnorm : ‖bandLaplacian hN T‖ ≤ T := by
    apply ContinuousLinearMap.opNorm_le_bound _ hT
    intro x
    simpa only [bandLaplacian, spectralBandMoment, Real.coe_nnabs, abs_of_nonneg hT] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) x
  intro t ht
  rcases subsingleton_or_nontrivial (Lp ℂ 2 (quotientArea N)) with hH | hH
  · letI := hH
    simpa only [spectrum.of_subsingleton, Set.mem_empty_iff_false] using ht
  · letI := hH
    exact (le_abs_self t).trans ((spectrum.norm_le_norm_of_mem ht).trans (hnorm.trans hTq))

set_option maxHeartbeats 1600000 in
local instance lowRadialSpectrumCompact {N : ℕ}
    (A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) : CompactSpace (spectrum ℝ A) :=
  (fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (B : E →L[ℂ] E) =>
    (inferInstance : CompactSpace (spectrum ℝ B))) _ A

set_option maxHeartbeats 1600000 in
local instance lowRadialRealOperatorCFC {N : ℕ} :
    ContinuousFunctionalCalculus ℝ (Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) IsSelfAdjoint :=
  (fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] =>
    (inferInstance : ContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint)) _

set_option maxHeartbeats 1600000 in
lemma nAtiveProbeProfile_smallBand_pos {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (t : spectrum ℝ (bandLaplacian hN T)) :
    0 < continuousRealPart
      (nAtiveProbeProfile (operatorCoordinate (bandLaplacian hN T)) (scaledProbe (1 / 100))) t := by
  change 0 < (nAtiveProbeProfile _ _ t).re
  erw [nAtiveProbeProfile_exceptional _
    (bandLaplacian_spectrum_le_quarter hN hT hTq t t.prop) (by norm_num : (0 : ℝ) < 1 / 100)]
  rw [Complex.ofReal_re]
  exact SpectralGap.besselAverage_pos_all _ (by norm_num)

set_option maxHeartbeats 1600000 in
theorem bandRadialCoefficient_eq_inverseProfile {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    ∃ q : C(spectrum ℝ (bandLaplacian hN T), ℝ),
      bandRadialCoefficient hN T n hn =
        cfcHom (bandLaplacian_isSelfAdjoint hN T) q
          (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (singleVector hN n hn)) := by
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let f := nAtiveProbeProfile (operatorCoordinate M) (scaledProbe (1 / 100))
  let a : C(spectrum ℝ M, ℝ) := continuousRealPart f
  have ha (t : spectrum ℝ M) : 0 < a t := nAtiveProbeProfile_smallBand_pos hN hT hTq t
  let q : C(spectrum ℝ M, ℝ) := ⟨fun t => (a t)⁻¹,
    a.continuous.inv₀ (fun t => (ha t).ne')⟩
  have him : continuousImaginaryPart f = 0 := by
    ext t
    change (nAtiveProbeProfile _ _ t).im = 0
    rw [nAtiveProbeProfile_exceptional _
      (bandLaplacian_spectrum_le_quarter hN hT hTq t t.prop) (by norm_num : (0 : ℝ) < 1 / 100)]
    exact Complex.ofReal_im _
  have hf : complexContinuousCalculus M hM f = cfcHom hM a := by
    simp only [complexContinuousCalculus, him, map_zero, smul_zero, add_zero]
    rfl
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hp := band_project_scaledPoincare_eq_nAtive_calculus hN T n hn
    (scaledProbe_continuous (1 / 100)) (by norm_num : (0 : ℝ) < 1 / 100)
    (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)
  change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (singleVector hN n hn) =
    complexContinuousCalculus M hM f (bandRadialCoefficient hN T n hn) at hp
  rw [hf] at hp
  have hqa : q * a = 1 := by
    ext t
    exact inv_mul_cancel₀ (ha t).ne'
  refine ⟨q, ?_⟩
  rw [hp]
  change _ = (cfcHom hM q * cfcHom hM a) _
  rw [← map_mul, hqa, map_one]
  rfl

set_option maxHeartbeats 1600000 in
theorem exists_smallBandRadialCoefficient_energy_bound {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Lp ℂ 2 (quotientArea N),
      ‖inner ℂ x (bandRadialCoefficient hN T n hn)‖ ^ 2 ≤
        C * (inner ℂ x (bandLaplacian hN T x)).re := by
  have hm : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  obtain ⟨C, hC, hc⟩ := exists_band_poincare_energy_bound hN hn
    (sqrtProfile_continuous (scaledProbe_continuous (1 / 100)) _)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 100) hm)
    (div_le_div_of_nonneg_right (by norm_num : (1 / 100 : ℝ) ≤ 2 * (1 / 100)) hm.le)
    (fun y hy => sqrtProfile_heightSupport hm
      (fun s hs => scaledProbe_support (by norm_num : (0 : ℝ) < 1 / 100) hs) hy)
  obtain ⟨q, hq⟩ := bandRadialCoefficient_eq_inverseProfile hN hT hTq n hn
  refine ⟨C * ‖q‖ ^ 2, mul_nonneg hC (sq_nonneg _), fun x => ?_⟩
  rw [hq]
  exact energy_dual_real_multiplier (bandLaplacian hN T)
    (bandLaplacian_isSelfAdjoint hN T) (surfaceBandMoment_spectrum_nonneg hN T)
    _ C hC (hc T) q x

set_option maxHeartbeats 1600000 in
theorem smallBandRadialCoefficient_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (hTq : T ≤ 1 / 4) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹)
      (realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn)) := by
  obtain ⟨C, hC, hc⟩ := exists_smallBandRadialCoefficient_energy_bound hN hT hTq n hn
  exact (inverse_moment_realScalarMeasure_of_energy_bound
    (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T) _
    (surfaceBandMoment_spectrum_nonneg hN T)
    (bandRadialCoefficient_zero_realScalarMeasure hN T n hn) C hC hc).1

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Smooth/InverseMoment/FullRadial.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralProbe


theorem bandRadialCoefficient_surface_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹) (surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)) := by
  have hsmall : Integrable (fun t : ℝ => t⁻¹)
      (surfaceSpectralMeasure hN (bandRadialCoefficient hN (1 / 4) n hn)) := by
    have h := smallBandRadialCoefficient_inverse_moment hN
      (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl n hn
    simp only [bandLaplacian] at h
    rwa [surface_band_realScalarMeasure hN (1 / 4) _
      (bandRadialCoefficient_projection hN (1 / 4) n hn)] at h
  by_cases hTq : T ≤ 1 / 4
  · have h := smallBandRadialCoefficient_inverse_moment hN hT hTq n hn
    simp only [bandLaplacian] at h
    rwa [surface_band_realScalarMeasure hN T _
      (bandRadialCoefficient_projection hN T n hn)] at h
  · have hqT : (1 / 4 : ℝ) ≤ T := le_of_not_ge hTq
    let μ := surfaceSpectralMeasure hN (bandRadialCoefficient hN T n hn)
    let B : Set ℝ := Icc 0 (1 / 4)
    have hlow : IntegrableOn (fun t : ℝ => t⁻¹) B μ := by
      have he := surfaceSpectralMeasure_projection hN B measurableSet_Icc
        (bandRadialCoefficient hN T n hn)
      rw [bandRadialCoefficient_nested hN hqT n hn] at he
      change Integrable _ (μ.restrict B)
      rwa [← he]
    have hhigh : IntegrableOn (fun t : ℝ => t⁻¹) Bᶜ μ := by
      apply Integrable.of_mem_Icc 0 4 measurable_inv.aemeasurable
      have hs := surfaceSpectralMeasure_fixed_projection_ae hN (Icc 0 T) measurableSet_Icc
        (bandRadialCoefficient hN T n hn) (bandRadialCoefficient_projection hN T n hn)
      filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem (measurableSet_Icc.compl)] with t ht htB
      have hqt : (1 / 4 : ℝ) < t := by
        have hb : ¬(0 ≤ t ∧ t ≤ 1 / 4) := htB
        exact lt_of_not_ge (fun h => hb ⟨ht.1, h⟩)
      refine ⟨inv_nonneg.mpr ht.1, ?_⟩
      calc
        t⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hqt.le
        _ = 4 := by norm_num
    rw [← integrableOn_univ, ← union_compl_self B, integrableOn_union]
    exact ⟨hlow, hhigh⟩

theorem bandRadialCoefficient_inverse_moment {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT : 0 ≤ T) (n : ℤ) (hn : n ≠ 0) :
    Integrable (fun t : ℝ => t⁻¹)
      (realScalarMeasure (bandLaplacian hN T) (bandLaplacian_isSelfAdjoint hN T)
        (bandRadialCoefficient hN T n hn)) := by
  simp only [bandLaplacian]
  rw [surface_band_realScalarMeasure hN T _ (bandRadialCoefficient_projection hN T n hn)]
  exact bandRadialCoefficient_surface_inverse_moment hN hT n hn

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/SpectralProbe/OppositeRegularBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform


set_option maxHeartbeats 1600000 in
lemma diRegularBudget_nonneg {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (derivativeBudget_nonneg g)

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SameSignRegularBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform


set_option maxHeartbeats 1600000 in
def sameSignRegularProfile {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    C(spectrum ℝ (bandLaplacian hN U), ℂ) :=
  ⟨fun r => sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
    (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ), by
    have hs : Continuous (fun r : spectrum ℝ (bandLaplacian hN U) => Real.sqrt (r.val - 1 / 4)) := by fun_prop
    exact ((continuous_sameSignTransform_real g hY).comp hs).div
      (by fun_prop) (fun r => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')⟩

set_option maxHeartbeats 1600000 in
lemma sameSignRegularProfile_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (r : spectrum ℝ (bandLaplacian hN U)) :
    ‖sameSignRegularProfile hN U g hY r‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * decayingRegularSurfaceWeight r.val := by
  change ‖sameSignTransform g.physical (Real.sqrt (r.val - 1 / 4) : ℂ) /
    (Real.cosh (Real.pi * Real.sqrt (r.val - 1 / 4)) : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  have hh := div_le_div_of_nonneg_right (sameSignTransform_real_upper g hY
    (t := Real.sqrt (r.val - 1 / 4))) (Real.cosh_pos (Real.pi * Real.sqrt (r.val - 1 / 4))).le
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  convert hh using 1
  unfold decayingRegularSurfaceWeight regularSurfaceWeight
  ring

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/ClassicalDI/Selberg/FixedSieve.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Selberg

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution SpectralProbe
open Erdos287.ClassicalDI.Bessel
open scoped ComplexConjugate



set_option maxHeartbeats 1600000 in
def exceptionalSpectralBand : Set ℝ := Icc (3 / 16) (1 / 4)

set_option maxHeartbeats 1600000 in
lemma measurableSet_exceptionalSpectralBand : MeasurableSet exceptionalSpectralBand := measurableSet_Icc

set_option maxHeartbeats 1600000 in
lemma exceptionalSpectralBand_subset_band : exceptionalSpectralBand ⊆ Icc 0 (1 / 4) := by
  intro x hx
  exact ⟨by have h := hx.1; norm_num [exceptionalSpectralBand] at h ⊢; linarith, hx.2⟩

set_option maxHeartbeats 1600000 in
lemma exceptionalSpectralBand_parameter {r : ℝ} (hr : r ∈ exceptionalSpectralBand) :
    0 ≤ Real.sqrt (1 / 4 - r) ∧ Real.sqrt (1 / 4 - r) ≤ 1 / 4 := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by norm_num, by have h := hr.1; change (3 / 16 : ℝ) ≤ r at h; nlinarith⟩

set_option maxHeartbeats 1600000 in
theorem fixed_exceptional_spectral_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN (1 / 4)
  let hM := bandLaplacian_isSelfAdjoint hN (1 / 4)
  let v := subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0
  let g := scaledProbe (probeHeight N P)
  let A := nAtiveProbeProfile (operatorCoordinate M) g
  have hu := probeHeight_pos hN hP
  have hmem := bandScalarMeasure_fixed_projection_ae hN (1 / 4) hM v
    (surfaceSubband_fixed_band hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      exceptionalSpectralBand_subset_band _) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (surfaceSpectralProjection_idempotent hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand _)
  have hcoercive : (∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM v) ≤
      62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := by
    rw [← spectrumComplexBorelCalculus_continuous]
    apply spectrumComplexBorelCalculus_weighted_bound M hM (.ofContinuous A)
      (.ofContinuous (exceptionalWeightProfile M N P))
    filter_upwards [hmem] with r hr
    have hpar := exceptionalSpectralBand_parameter hr
    have hA : A r = (besselAverage (Real.sqrt (1 / 4 - r.val)) (probeHeight N P) : ℂ) :=
      nAtiveProbeProfile_exceptional (operatorCoordinate M) hr.2 hu
    change (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 62500 * ‖A r‖ ^ 2
    rw [hA, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Erdos287.ClassicalDI.Bessel.weighted_besselAverage_square hN hP hpar.1 hpar.2
  have hprobe : complexContinuousCalculus M hM A v =
      surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP) :=
    subband_project_scaledCombination_eq_nAtive_calculus hN (1 / 4) exceptionalSpectralBand
      measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band I (fun n => conj (a n))
      g (scaledProbe_continuous _) hP hu (fun s hs => scaledProbe_support hu hs) hn0 hnP
  calc
    _ ≤ 62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := hcoercive
    _ ≤ 62500 * ‖fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN _ _ _) 2) (by norm_num)
    _ ≤ 62500 * (1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := fixedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem fixed_exceptional_surface_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in exceptionalSpectralBand, (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0)) ≤
        100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let w : ℝ → ℝ := fun r => (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r))
  have hw : Continuous w := by
    have hb : max (1 : ℝ) ((N : ℝ) / P) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact (Real.continuous_const_rpow hb).comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have he : (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) =
      ∫ r in exceptionalSpectralBand, w r ∂surfaceSpectralMeasure hN
        (bandCoefficientVector hN (1 / 4) I (fun n => conj (a n)) hn0) :=
    integral_band_scalarMeasure_projection hN (1 / 4) (bandLaplacian_isSelfAdjoint hN (1 / 4))
      exceptionalSpectralBand measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band _ w hw.stronglyMeasurable
  rw [← he]
  exact fixed_exceptional_spectral_large_sieve hN I a hP hn0 hnP

end

end Erdos287.ClassicalDI.Selberg
end

-- Source: Erdos287/SpectralProbe/ContinuousExceptional.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution
open scoped ComplexConjugate



set_option maxHeartbeats 1600000 in
theorem fixed_exceptional_spectral_large_sieve {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, exceptionalWeightProfile (bandLaplacian hN (1 / 4)) N P r
      ∂scalarMeasure (bandLaplacian hN (1 / 4)) (bandLaplacian_isSelfAdjoint hN (1 / 4))
        (subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0)) ≤
      100000000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let M := bandLaplacian hN (1 / 4)
  let hM := bandLaplacian_isSelfAdjoint hN (1 / 4)
  let v := subbandCoefficientVector hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand I a hn0
  let g := scaledProbe (probeHeight N P)
  let A := nAtiveProbeProfile (operatorCoordinate M) g
  have hu := probeHeight_pos hN hP
  have hmem := bandScalarMeasure_fixed_projection_ae hN (1 / 4) hM v
    (surfaceSubband_fixed_band hN (1 / 4) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
      exceptionalSpectralBand_subset_band _) exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (surfaceSpectralProjection_idempotent hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand _)
  have hcoercive : (∫ r, exceptionalWeightProfile M N P r ∂scalarMeasure M hM v) ≤
      62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := by
    rw [← spectrumComplexBorelCalculus_continuous]
    apply spectrumComplexBorelCalculus_weighted_bound M hM (.ofContinuous A)
      (.ofContinuous (exceptionalWeightProfile M N P))
    filter_upwards [hmem] with r hr
    have hpar := exceptionalSpectralBand_parameter hr
    have hA : A r = (besselAverage (Real.sqrt (1 / 4 - r.val)) (probeHeight N P) : ℂ) :=
      nAtiveProbeProfile_exceptional (operatorCoordinate M) hr.2 hu
    change (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * Real.sqrt (1 / 4 - r.val)) ≤ 62500 * ‖A r‖ ^ 2
    rw [hA, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact weighted_besselAverage_square hN hP hpar.1 hpar.2
  have hprobe : complexContinuousCalculus M hM A v =
      surfaceSpectralProjection hN exceptionalSpectralBand measurableSet_exceptionalSpectralBand
        (fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP) :=
    subband_project_scaledCombination_eq_nAtive_calculus hN (1 / 4) exceptionalSpectralBand
      measurableSet_exceptionalSpectralBand exceptionalSpectralBand_subset_band I (fun n => conj (a n))
      g (scaledProbe_continuous _) hP hu (fun s hs => scaledProbe_support hu hs) hn0 hnP
  calc
    _ ≤ 62500 * ‖complexContinuousCalculus M hM A v‖ ^ 2 := hcoercive
    _ ≤ 62500 * ‖fixedVector hN I (fun n => conj (a n)) P hP hn0 hnP‖ ^ 2 := by
      rw [hprobe]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (surfaceSpectralProjection_norm_le hN _ _ _) 2) (by norm_num)
    _ ≤ 62500 * (1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2) := by
      have hh := fixedVector_norm_sq_le hN I (fun n => conj (a n)) P hP hn0 hnP
      simp only [Complex.norm_conj] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalWindow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial PoincareBound SpectralResolution
open scoped ComplexConjugate



end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalGrowth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution


end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalScale.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial


end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalMean.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial


end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalRealMean.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial


end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/MellinTwist.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ExceptionalEnvelope.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set


end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/BandMassCompatibility.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial


lemma bandCoefficientVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandCoefficientVector hN U I a hn0) =
      bandCoefficientVector hN T I a hn0 := by
  simp only [bandCoefficientVector, map_sum, map_smul, bandRadialCoefficient_nested hN hTU]

lemma bandCoefficientVector_surfaceMeasure_restrict {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn0 : ∀ n ∈ I, n ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T) :
    (surfaceSpectralMeasure hN (bandCoefficientVector hN T I a hn0)).restrict B =
      (surfaceSpectralMeasure hN (bandCoefficientVector hN U I a hn0)).restrict B := by
  rw [← bandCoefficientVector_nested hN hTU I a hn0, surfaceSpectralMeasure_projection,
    Measure.restrict_restrict hB, inter_eq_left.mpr hBT]

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/OppositeExceptionalProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution BesselTransform BesselConnection


set_option maxHeartbeats 1600000 in
lemma oppositeSignTransform_imag_eq_probe (g : ℝ → ℂ) (r : ℝ) :
    oppositeSignTransform g ((r : ℂ) * Complex.I) =
      (4 / Real.pi : ℂ) * (Real.cos (Real.pi * r) : ℂ) *
        complexProbeAverage (fun s => g (2 * Real.pi * s))
          (fun s => SpectralKernel.K (2 * r) (2 * Real.pi * s)) := by
  have hν : 2 * Complex.I * ((r : ℂ) * Complex.I) = -((2 * r : ℝ) : ℂ) := by
    push_cast
    rw [mul_assoc, mul_left_comm Complex.I, ← sq, Complex.I_sq]
    ring
  have hc : Complex.cosh ((Real.pi : ℂ) * ((r : ℂ) * Complex.I)) = (Real.cos (Real.pi * r) : ℂ) := by
    have he : (Real.pi : ℂ) * ((r : ℂ) * Complex.I) = ((Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  have hI : (∫ x in Ioi (0 : ℝ), K (2 * Complex.I * ((r : ℂ) * Complex.I)) x * (g x / (x : ℂ))) =
      complexProbeAverage (fun s => g (2 * Real.pi * s))
        (fun s => SpectralKernel.K (2 * r) (2 * Real.pi * s)) := by
    rw [hν]
    calc
      _ = ∫ x in Ioi (0 : ℝ), (1 / x : ℝ) • (g x * (SpectralKernel.K (2 * r) x : ℂ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [BesselConnection.K_neg_order, K_ofReal]
        simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
        ring
      _ = _ := (complex_logIntegral_dilate (fun x => g x * (SpectralKernel.K (2 * r) x : ℂ))
        (by positivity : (0 : ℝ) < 2 * Real.pi)).symm
  rw [oppositeSignTransform, hc, hI]

set_option maxHeartbeats 1600000 in
lemma twiceOrderParameter_sqrt_neg {K : Type*} [TopologicalSpace K] (p : C(K, ℝ)) {r : K} :
    Real.sqrt (1 / 4 - twiceOrderParameter p r) = 2 * Real.sqrt (1 / 4 - p r) := by
  have he : 1 / 4 - twiceOrderParameter p r = 4 * (1 / 4 - p r) := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul]
    ring
  rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

set_option maxHeartbeats 1600000 in
theorem oppositeRegularProfile_exceptional_apply {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 0 < Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ≤ 1 / 4)
    (hcos : Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) ≠ 0) :
    oppositeRegularProfile hN U g r =
      oppositeSignTransform g.physical ((Real.sqrt (1 / 4 - r.val) : ℂ) * Complex.I) /
        (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) := by
  have hp : twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)) r ≤ 1 / 4 := by
    simp only [twiceOrderParameter, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.const_apply, smul_eq_mul]
    change 4 * r.val - 3 / 4 ≤ 1 / 4
    linarith
  have hl : 0 < (Real.exp (-10) / Y) / (2 * Real.pi) := by positivity
  have hnAtive := nAtiveProbeProfile_apply (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U)))
    (diNativeTest_continuous g hY) hl (fun s hs => diNativeTest_support g hY hs) r
  simp only [spectralOrder_of_le hp, K_ofReal, Complex.ofReal_re] at hnAtive
  have hs : oppositeRegularProfile hN U g r = (4 / Real.pi : ℂ) •
      nAtiveProbeProfile (twiceOrderParameter (operatorCoordinate (bandLaplacian hN U))) (diNativeTest g) r := rfl
  rw [hs, hnAtive]
  erw [twiceOrderParameter_sqrt_neg]
  rw [oppositeSignTransform_imag_eq_probe]
  have hcoord : operatorCoordinate (bandLaplacian hN U) r = r.val := rfl
  erw [hcoord]
  let A := complexProbeAverage (fun s => g.physical (2 * Real.pi * s))
    (fun s => SpectralKernel.K (2 * Real.sqrt (1 / 4 - r.val)) (2 * Real.pi * s))
  change (4 / Real.pi : ℂ) * A =
    ((4 / Real.pi : ℂ) * (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ) * A) /
      (Real.cos (Real.pi * Real.sqrt (1 / 4 - r.val)) : ℂ)
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hcos)).mpr
  ring

set_option maxHeartbeats 1600000 in
lemma exceptional_cos_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) : 1 / 2 ≤ Real.cos (Real.pi * r) := by
  have hp : 0 ≤ Real.pi * r := mul_nonneg Real.pi_pos.le hr
  have hu : Real.pi * r ≤ 7 / 16 := by
    have hh := mul_le_mul_of_nonneg_right Real.pi_le_four hr
    linarith
  have hs : (Real.pi * r) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by nlinarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := Real.pi * r)]

set_option maxHeartbeats 1600000 in
theorem oppositeRegularProfile_exceptional_upper {N : ℕ} (hN : 0 < N) (U : ℝ) {Y : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (r : spectrum ℝ (bandLaplacian hN U)) (hr : r.val ∈ exceptionalSpectralBand) :
    ‖oppositeRegularProfile hN U g r‖ ≤
      2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
  let s := Real.sqrt (1 / 4 - r.val)
  have hs := exceptionalSpectralBand_parameter hr
  have hc := exceptional_cos_half hs.1 hs.2
  have hc0 : 0 < Real.cos (Real.pi * s) := by dsimp only [s]; linarith
  have hupper : ‖oppositeSignTransform g.physical ((s : ℂ) * Complex.I)‖ ≤
      (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g) * Y ^ (2 * s) := by
    by_cases hz : s = 0
    · have hh := oppositeSignTransform_real_upper g hY (t := 0)
      simpa only [hz, Complex.ofReal_zero, zero_mul, mul_zero, abs_zero, add_zero, one_pow, div_one, Real.rpow_zero, mul_one] using hh
    · exact oppositeSignTransform_exceptional_upper g hY (lt_of_le_of_ne hs.1 (Ne.symm hz)) hs.2
  rw [oppositeRegularProfile_exceptional_apply hN U g (by linarith) r hr.2 hc0.ne', norm_div,
    Complex.norm_real, Real.norm_of_nonneg hc0.le]
  apply (div_le_iff₀ hc0).mpr
  have hC := diRegularBudget_nonneg g hY
  have hYpow : 0 ≤ Y ^ (2 * s) := Real.rpow_nonneg (by linarith) _
  have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hC hYpow)
  dsimp only [s] at *
  nlinarith

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/ContinuousRegular.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate



set_option maxHeartbeats 1600000 in
def regularSpectralBand (T : ℝ) : Set ℝ := Icc (1 / 4) (1 / 4 + T ^ 2)

set_option maxHeartbeats 1600000 in
lemma measurableSet_regularSpectralBand (T : ℝ) : MeasurableSet (regularSpectralBand T) := measurableSet_Icc

set_option maxHeartbeats 1600000 in
lemma regularSpectralBand_subset_band (T : ℝ) : regularSpectralBand T ⊆ Icc 0 (1 / 4 + T ^ 2) := by
  intro r hr
  exact ⟨by linarith [hr.1], hr.2⟩

set_option maxHeartbeats 1600000 in
def lowFrequencyRegion : Set ℝ := {r | Real.sqrt (r - 1 / 4) ≤ 10}
set_option maxHeartbeats 1600000 in
def highFrequencyRegion (j : ℕ) : Set ℝ :=
  {r | 10 < Real.sqrt (r - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r - 1 / 4) ∧ Real.sqrt (r - 1 / 4) < j + 1}

set_option maxHeartbeats 1600000 in
lemma measurableSet_lowFrequencyRegion : MeasurableSet lowFrequencyRegion :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

set_option maxHeartbeats 1600000 in
lemma measurableSet_highFrequencyRegion (j : ℕ) : MeasurableSet (highFrequencyRegion j) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (r - 1 / 4)) := by fun_prop
  simp only [highFrequencyRegion, Set.ofPred_and]
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet)

set_option maxHeartbeats 1600000 in
lemma surfaceBand_realProjection_subband_inter {N : ℕ} (hN : 0 < N) (U : ℝ)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hCU : C ⊆ Icc 0 U)
    (u : Lp ℂ 2 (quotientArea N)) :
    realProjection (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) B hB
      (surfaceSpectralProjection hN C hC u) = surfaceSpectralProjection hN (C ∩ B) (hC.inter hB) u := by
  have he : realProjection (bandLaplacian hN U) (bandLaplacian_isSelfAdjoint hN U) B hB
      (surfaceSpectralProjection hN C hC u) =
        surfaceSpectralProjection hN B hB (surfaceSpectralProjection hN C hC u) :=
    surfaceBand_realProjection_eq hN U (bandLaplacian_isSelfAdjoint hN U) B hB _
      (surfaceSubband_fixed_band hN U C hC hCU u)
  rw [he]
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_inter hN B C hB hC).symm
  simpa only [inter_comm, mul_apply_eq_comp] using hh

set_option maxHeartbeats 1600000 in
theorem fixed_regular_spectral_large_sieve {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r, regularSpectralWeight (bandLaplacian hN (1 / 4 + T ^ 2)) r
      ∂scalarMeasure (bandLaplacian hN (1 / 4 + T ^ 2)) (bandLaplacian_isSelfAdjoint hN (1 / 4 + T ^ 2))
        (subbandCoefficientVector hN (1 / 4 + T ^ 2) (regularSpectralBand T)
          (measurableSet_regularSpectralBand T) I a hn0)) ≤
      Real.exp 300000 * (1 + T) ^ 2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let U : ℝ := 1 / 4 + T ^ 2
  let B := regularSpectralBand T
  have hB : MeasurableSet B := measurableSet_regularSpectralBand T
  have hBU : B ⊆ Icc 0 U := regularSpectralBand_subset_band T
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let v := subbandCoefficientVector hN U B hB I a hn0
  let E : ℝ := (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hT0 : 0 ≤ T := by linarith
  have hmem := bandScalarMeasure_fixed_projection_ae hN U hM v
    (surfaceSubband_fixed_band hN U B hB hBU _) B hB (surfaceSpectralProjection_idempotent hN B hB _)
  have hrange : ∀ᵐ r ∂scalarMeasure M hM v, Real.sqrt (r.val - 1 / 4) ≤ T := by
    filter_upwards [hmem] with r hr
    have hu : r.val - 1 / 4 ≤ T ^ 2 := by have hh := hr.2; change r.val ≤ 1 / 4 + T ^ 2 at hh; linarith
    exact (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_sq hT0)
  have hlow : (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM
      (spectralProjection M hM (lowFrequencySet M) (measurableSet_lowFrequencySet M) v)) ≤ Real.exp 300000 * E := by
    have hvec : spectralProjection M hM (lowFrequencySet M) (measurableSet_lowFrequencySet M) v =
        subbandCoefficientVector hN U (B ∩ lowFrequencyRegion) (hB.inter measurableSet_lowFrequencyRegion) I a hn0 :=
      surfaceBand_realProjection_subband_inter hN U lowFrequencyRegion B measurableSet_lowFrequencyRegion hB hBU _
    rw [hvec]
    have hh := fixed_continuous_low_large_sieve hN U (B ∩ lowFrequencyRegion)
      (hB.inter measurableSet_lowFrequencyRegion) (fun r hr => hBU hr.1) (fun r hr => hr.1.1)
      I a hP hn0 hnP (fun r hr => hr.2)
    simpa only [E, mul_assoc] using hh
  have hhigh (j : ℕ) (_hj : j ∈ Finset.range (Nat.floor T + 1)) :
      (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM
        (spectralProjection M hM (highFrequencySet M j) (measurableSet_highFrequencySet M j) v)) ≤
          1000000 * (1 + ((j : ℝ) + 1 / 2)) * E := by
    have hvec : spectralProjection M hM (highFrequencySet M j) (measurableSet_highFrequencySet M j) v =
        subbandCoefficientVector hN U (B ∩ highFrequencyRegion j)
          (hB.inter (measurableSet_highFrequencyRegion j)) I a hn0 :=
      surfaceBand_realProjection_subband_inter hN U (highFrequencyRegion j) B
        (measurableSet_highFrequencyRegion j) hB hBU _
    rw [hvec]
    have hh := fixed_continuous_unit_high_large_sieve hN U (B ∩ highFrequencyRegion j)
      (hB.inter (measurableSet_highFrequencyRegion j)) (fun r hr => hBU hr.1) (fun r hr => hr.1.1)
      I a hP hn0 hnP (show 0 ≤ (j : ℝ) + 1 / 2 by positivity) (fun r hr => by
        refine ⟨hr.2.1.le, ?_⟩
        rw [abs_le]
        constructor <;> linarith [hr.2.2.1, hr.2.2.2])
    simpa only [E, mul_assoc] using hh
  have hh := continuous_regular_bound_of_windows M hM v hT hE hrange hlow hhigh
  simpa only [E, mul_assoc] using hh

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/SurfaceRegular.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution
open scoped ComplexConjugate



set_option maxHeartbeats 1600000 in
theorem fixed_regular_surface_large_sieve {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 1 ≤ T)
    (I : Finset ℤ) (a : ℤ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    (∫ r in regularSpectralBand T, 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
      ∂surfaceSpectralMeasure hN (bandCoefficientVector hN (1 / 4 + T ^ 2) I (fun n => conj (a n)) hn0)) ≤
        Real.exp 300000 * (1 + T) ^ 2 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  let U : ℝ := 1 / 4 + T ^ 2
  let M := bandLaplacian hN U
  let hM := bandLaplacian_isSelfAdjoint hN U
  let B := regularSpectralBand T
  have hB : MeasurableSet B := measurableSet_regularSpectralBand T
  let u := bandCoefficientVector hN U I (fun n => conj (a n)) hn0
  let v := subbandCoefficientVector hN U B hB I a hn0
  let w : ℝ → ℝ := fun r => 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))
  have hw : Continuous w := by
    unfold w
    apply Continuous.div continuous_const (by fun_prop)
    intro r
    exact (Real.cosh_pos _).ne'
  have he : (∫ r, regularSpectralWeight M r ∂scalarMeasure M hM v) =
      ∫ r in B, w r ∂surfaceSpectralMeasure hN u := by
    calc
      _ = ∫ r, w r ∂realScalarMeasure M hM v := by
        rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := w)
          measurable_subtype_coe hw.stronglyMeasurable]
        rfl
      _ = ∫ r, w r ∂surfaceSpectralMeasure hN v := by
        have hm : realScalarMeasure M hM v = surfaceSpectralMeasure hN v :=
          surface_band_realScalarMeasure hN U v
            (surfaceSubband_fixed_band hN U B hB (regularSpectralBand_subset_band T) _) hM
        rw [hm]
      _ = _ := by
        change (∫ r, w r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u)) = _
        rw [surfaceSpectralMeasure_projection]
  rw [← he]
  exact fixed_regular_spectral_large_sieve hN hT I a hP hn0 hnP

end

end Erdos287.SpectralProbe
end

