import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.RealVectorSpace
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack18

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 22 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/PacketRegularity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

theorem exists_contDiff_one_rep_of_weak_secondDeriv {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hg : LocallyIntegrableOn g (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • g y) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 1 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∃ C : ℂ, ∀ y, 0 < y → HasDerivAt r ((∫ t in (1 : ℝ)..y, g t) + C) y := by
  let G : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, g t
  let H : ℝ → ℂ := fun y => ∫ t in (1 : ℝ)..y, G t
  have hGc : ContinuousOn G (Ioi 0) := positivePrimitive_continuousOn hg
  have hGi := hGc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hHc : ContinuousOn H (Ioi 0) := positivePrimitive_continuousOn hGi
  have hHi := hHc.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have hzero : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • (f y - H y)) = 0 := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    have hc : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
      intro y hy
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
      exact real_deriv_support_height_interval (deriv φ)
        (fun _ h => real_deriv_support_height_interval φ hcut h) hy
    have hφ2 : Continuous (iteratedDeriv 2 φ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
    simp only [smul_sub]
    rw [integral_sub (integrable_positive_test_smul hf hφ2 hb hc)
      (integrable_positive_test_smul hHi hφ2 hb hc), hweak φ hφ ⟨b, B, hb, hcut⟩,
      integral_positive_test_secondDeriv_smul_secondPrimitive hg hφ hb hcut, sub_self]
  obtain ⟨A, B, hAB⟩ := ae_eq_affine_of_weak_secondDeriv_zero_positive (hf.sub hHi) hzero
  let r : ℝ → ℂ := fun y => H y + A + (y : ℂ) * B
  have hr : ∀ᵐ y, 0 < y → f y = r y := by
    filter_upwards [hAB] with y hy hypos
    dsimp only [r]
    have hh := hy hypos
    change f y - H y = _ at hh
    linear_combination hh
  have hrd : ∀ y, 0 < y → HasDerivAt r (G y + B) y := by
    intro y hy
    have hh := ((positivePrimitive_hasDerivAt hGc hy).add_const A).add
      (Complex.ofRealCLM.hasDerivAt.mul_const B)
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using! hh
  refine ⟨r, ?_, hr, B, hrd⟩
  have hdrc : ContinuousOn (deriv r) (Ioi 0) :=
    (hGc.add continuousOn_const).congr (fun y hy => (hrd y hy).deriv)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
  exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr hdrc⟩

theorem exists_contDiff_two_rep_of_weak_secondDeriv {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • f y) = ∫ y, φ y • g y) :
    ∃ r : ℝ → ℂ, ContDiffOn ℝ 2 r (Ioi 0) ∧
      (∀ᵐ y, 0 < y → f y = r y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 r y = g y := by
  obtain ⟨r, hr, hfr, C, hrd⟩ := exists_contDiff_one_rep_of_weak_secondDeriv hf
    (hg.locallyIntegrableOn measurableSet_Ioi) hweak
  have hrdd : ∀ y, 0 < y → HasDerivAt (deriv r) (g y) y := by
    intro y hy
    have he : deriv r =ᶠ[𝓝 y] (fun x => (∫ t in (1 : ℝ)..x, g t) + C) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
      exact (hrd x hx).deriv
    exact ((positivePrimitive_hasDerivAt hg hy).add_const C).congr_of_eventuallyEq he
  have hdrc : ContinuousOn (deriv (deriv r)) (Ioi 0) :=
    hg.congr (fun y hy => (hrdd y hy).deriv)
  have hdr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrdd y hy).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr hdrc⟩
  refine ⟨r, ?_, hfr, ?_⟩
  · apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
    exact ⟨fun y hy => (hrd y hy).differentiableAt.differentiableWithinAt, by simp, hdr1⟩
  · intro y hy
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero] using (hrdd y hy).deriv

lemma surface_domain_fourier_source_locallyIntegrable {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) :
    LocallyIntegrableOn (fun y =>
      (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
          heightFourierCoefficient (surfaceL2Lift u.val) n y -
        (1 / y ^ 2 : ℝ) •
          heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y) (Ioi 0) := by
  apply LocallyIntegrableOn.sub
  · exact (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n).continuousOn_mul
      continuousOn_const isOpen_Ioi.isLocallyClosed
  · apply LocallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (surfaceL2Lift_fourier_locallyIntegrableOn hN (surfaceLaplacian hN u) n)
    · exact continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))

theorem surface_domain_fourier_exists_contDiff_one_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) := by
  obtain ⟨c, hc, hrep, _⟩ := exists_contDiff_one_rep_of_weak_secondDeriv
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n)
    (surface_domain_fourier_source_locallyIntegrable hN u n) (by
      intro φ hφ hcut
      obtain ⟨b, B, hb, hcut⟩ := hcut
      exact surface_domain_fourier_weakODE hN u n hφ hb hcut)
  exact ⟨c, hc, hrep⟩

theorem surface_secondDomain_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain)
    (hAu : surfaceLaplacian hN u ∈ (surfaceLaplacian hN).domain) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift (surfaceLaplacian hN u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  obtain ⟨c, hc, hcrep⟩ := surface_domain_fourier_exists_contDiff_one_rep hN u n
  obtain ⟨d, hd, hdrep⟩ := surface_domain_fourier_exists_contDiff_one_rep hN
    ⟨surfaceLaplacian hN u, hAu⟩ n
  let q : ℝ → ℂ := fun y => ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y -
    (1 / y ^ 2 : ℝ) • d y
  have hq : ContinuousOn q (Ioi 0) := by
    have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
      continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy))
    exact (continuousOn_const.mul hc.continuousOn).sub (hquot.smul hd.continuousOn)
  have hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      (∃ b B : ℝ, 0 < b ∧ ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) →
      (∫ y, iteratedDeriv 2 φ y • heightFourierCoefficient (surfaceL2Lift u.val) n y) =
        ∫ y, φ y • q y := by
    intro φ hφ hcut
    obtain ⟨b, B, hb, hcut⟩ := hcut
    rw [surface_domain_fourier_weakODE hN u n hφ hb hcut]
    apply integral_congr_ae
    filter_upwards [hcrep, hdrep] with y hyc hyd
    by_cases hy : 0 < y
    · simp only [hyc hy, hyd hy, q]
    · have hzero : φ y = 0 := by
        by_contra hn
        exact hy (hb.trans_le (hcut y hn).1)
      simp only [hzero, zero_smul]
  obtain ⟨r, hr, hrrep, hrODE⟩ := exists_contDiff_two_rep_of_weak_secondDeriv
    (surfaceL2Lift_fourier_locallyIntegrableOn hN u.val n) hq hweak
  have hcr : c =ᵐ[volume.restrict (Ioi (0 : ℝ))] r := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hcrep, hrrep] with y hyc hyr hy
    exact (hyc hy).symm.trans (hyr hy)
  have heq := Measure.eqOn_open_of_ae_eq hcr isOpen_Ioi hc.continuousOn hr.continuousOn
  refine ⟨r, d, hr, hd, hrrep, hdrep, ?_⟩
  intro y hy
  rw [hrODE y hy]
  dsimp only [q]
  rw [heq hy]

theorem surface_packet_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N)
    (f g h : BoundedBorelFunction ℝ)
    (hfg : ∀ r, g r = r * f r) (hgh : ∀ r, h r = r * g r)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN f u)) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN g u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  have hfgraph := surface_packet_graph hN f g hfg u
  have hggraph := surface_packet_graph hN g h hgh u
  have hfu := LinearPMap.mem_domain_of_mem_graph hfgraph
  have hgu := LinearPMap.mem_domain_of_mem_graph hggraph
  let v : (surfaceLaplacian hN).domain := ⟨_, hfu⟩
  have hAv : surfaceLaplacian hN v = surfaceBorelCalculus hN g u :=
    ((LinearPMap.image_iff hfu).mpr hfgraph).symm
  have hAvdom : surfaceLaplacian hN v ∈ (surfaceLaplacian hN).domain := by rwa [hAv]
  have hh := surface_secondDomain_fourier_exists_contDiff_two_rep hN v hAvdom n
  rwa [hAv] at hh

def spectralBandSecondMoment (T : ℝ) : BoundedBorelFunction ℝ where
  toFun := (Icc 0 T).indicator (fun r => r ^ 2)
  measurable := (measurable_id.pow_const 2).indicator measurableSet_Icc
  bound := (Real.nnabs T) ^ 2
  norm_le r := by
    by_cases hr : r ∈ Icc 0 T
    · simp only [Set.indicator_of_mem hr, Real.norm_eq_abs,
        NNReal.coe_pow, Real.coe_nnabs]
      rw [abs_of_nonneg (sq_nonneg r)]
      exact (sq_le_sq₀ hr.1 (abs_nonneg T)).mpr (hr.2.trans (le_abs_self T))
    · simp only [Set.indicator_of_notMem hr, norm_zero]
      exact ((Real.nnabs T) ^ 2).property

lemma spectralBandSecondMoment_eq (T r : ℝ) :
    spectralBandSecondMoment T r = r * spectralBandMoment T r := by
  by_cases hr : r ∈ Icc 0 T <;>
    simp [spectralBandSecondMoment, spectralBandMoment, Set.indicator, hr, pow_two]

theorem surface_band_fourier_exists_contDiff_two_rep {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) :
    ∃ c d : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧ ContDiffOn ℝ 1 d (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = c y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = d y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 c y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y := by
  rw [← surfaceBorelCalculus_band]
  exact surface_packet_fourier_exists_contDiff_two_rep hN _ _ _
    (spectralBandMoment_eq T) (spectralBandSecondMoment_eq T) u n

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/KuznetsovRadial/EvaluationBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

theorem inhomogeneous_local_cauchy_bound {c : ℝ → ℂ} (hc : ContDiffOn ℝ 2 c (Ioi 0))
    {y D : ℝ} (hy : 0 < y) (hD : 0 ≤ D)
    (hdd : (∫ t in y..y + 3, ‖deriv (deriv c) t‖) ≤ D) :
    ‖c y‖ + ‖deriv c y‖ ≤ 5 * (∫ t in y..y + 3, ‖c t‖) + 7 * D := by
  let J : ℝ := ∫ t in y..y + 3, ‖c t‖
  have hpos {t : ℝ} (ht : t ∈ Icc y (y + 3)) : 0 < t := hy.trans_le ht.1
  have hdc : ContDiffOn ℝ 1 (deriv c) (Ioi 0) :=
    hc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hddc : ContDiffOn ℝ 0 (deriv (deriv c)) (Ioi 0) :=
    hdc.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hc0 : ContinuousOn c (Icc y (y + 3)) := hc.continuousOn.mono (fun _ h => hpos h)
  have hc1 : ContinuousOn (deriv c) (Icc y (y + 3)) := hdc.continuousOn.mono (fun _ h => hpos h)
  have hc2 : ContinuousOn (deriv (deriv c)) (Icc y (y + 3)) := hddc.continuousOn.mono (fun _ h => hpos h)
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hsub {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      uIcc a b ⊆ Icc y (y + 3) := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc ha.1 hb.2
  have hFTC {a b : ℝ} (ha : a ∈ Icc y (y + 3)) (hb : b ∈ Icc y (y + 3)) (hab : a ≤ b) :
      (∫ t in a..b, deriv c t) = c b - c a := by
    exact intervalIntegral.integral_deriv_eq_sub
      (fun t ht => (hc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub ha hb hab ht)))).differentiableAt (by norm_num))
      (hc1.mono (hsub ha hb hab)).intervalIntegrable
  have hvar {t : ℝ} (ht : t ∈ Icc y (y + 3)) : ‖deriv c t - deriv c y‖ ≤ D := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hI := intervalIntegral.integral_deriv_eq_sub
      (fun x hx => (hdc.contDiffAt (isOpen_Ioi.mem_nhds (hpos (hsub hyy ht ht.1 hx)))).differentiableAt (by norm_num))
      (hc2.mono (hsub hyy ht ht.1)).intervalIntegrable
    rw [← hI]
    calc
      _ ≤ ∫ x in y..t, ‖deriv (deriv c) x‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ x in y..y + 3, ‖deriv (deriv c) x‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ (fun _ => norm_nonneg _))
          (hc2.norm.intervalIntegrable_of_Icc (by linarith))
      _ ≤ D := hdd

  obtain ⟨a, ha, hca⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc y (y + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc le_rfl (by linarith)))
  obtain ⟨b, hb, hcb⟩ := exists_norm_le_unit_integral
    (hc0.mono (show Icc (y + 2) (y + 2 + 1) ⊆ Icc y (y + 3) from Icc_subset_Icc (by linarith) (by linarith)))
  have ha' : a ∈ Icc y (y + 3) := ⟨ha.1, by linarith [ha.2]⟩
  have hb' : b ∈ Icc y (y + 3) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hgap : 1 ≤ b - a := by linarith [ha.2, hb.1]
  have hgap3 : b - a ≤ 3 := by linarith [ha'.1, hb'.2]
  have hcaJ : ‖c a‖ ≤ J := hca.trans
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hcbJ : ‖c b‖ ≤ J := hcb.trans
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ (fun _ => norm_nonneg _)) (hc0.norm.intervalIntegrable_of_Icc (by linarith)))
  have hder : ‖deriv c y‖ ≤ 2 * J + 3 * D := by
    have hErr : ‖∫ t in a..b, deriv c t - deriv c y‖ ≤ D * (b - a) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t ht => hvar (hsub ha' hb' hab (uIoc_subset_uIcc ht)))
      simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh
    have hEq : (b - a : ℝ) • deriv c y = (c b - c a) - ∫ t in a..b, deriv c t - deriv c y := by
      rw [intervalIntegral.integral_sub (hc1.mono (hsub ha' hb' hab)).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, hFTC ha' hb' hab]
      abel
    have hbound : (b - a) * ‖deriv c y‖ ≤ 2 * J + D * (b - a) := by
      calc
        _ = ‖(b - a : ℝ) • deriv c y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
        _ ≤ ‖c b - c a‖ + ‖∫ t in a..b, deriv c t - deriv c y‖ := hEq ▸ norm_sub_le _ _
        _ ≤ (‖c b‖ + ‖c a‖) + D * (b - a) := add_le_add (norm_sub_le _ _) hErr
        _ ≤ 2 * J + D * (b - a) := by linarith
    have hCJ : 0 ≤ D := hD
    nlinarith [mul_le_mul_of_nonneg_left hgap3 hCJ,
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (deriv c y))]
  have hvalue : ‖c y‖ ≤ 3 * J + 4 * D := by
    have hyy : y ∈ Icc y (y + 3) := ⟨le_rfl, by linarith⟩
    have hlocal : ∀ t ∈ uIoc y a, ‖deriv c t‖ ≤ 2 * J + 3 * D + D := by
      intro t ht
      have hh := hvar (hsub hyy ha' ha.1 (uIoc_subset_uIcc ht))
      calc
        _ ≤ ‖deriv c t - deriv c y‖ + ‖deriv c y‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hlocal
    rw [hFTC hyy ha' ha.1] at hI
    rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at hI
    have h1 : a - y ≤ 1 := by linarith [ha.2]
    have hnonneg : 0 ≤ 2 * J + 3 * D + D := by positivity
    have hbound := mul_le_mul_of_nonneg_left h1 hnonneg
    have hh : ‖c y‖ ≤ ‖c a‖ + ‖c a - c y‖ := by
      exact norm_le_norm_add_norm_sub (c a) (c y)
    nlinarith
  nlinarith

lemma integral_three_sq_le {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Icc a (a + 3))) :
    (∫ t in a..a + 3, f t) ^ 2 ≤ 3 * ∫ t in a..a + 3, (f t) ^ 2 := by
  let J := ∫ t in a..a + 3, f t
  have hi : IntervalIntegrable f volume a (a + 3) := hf.intervalIntegrable_of_Icc (by linarith : a ≤ a + 3)
  have hi2 : IntervalIntegrable (fun t => f t ^ 2) volume a (a + 3) := (hf.pow 2).intervalIntegrable_of_Icc (by linarith : a ≤ a + 3)
  have hn : 0 ≤ ∫ t in a..a + 3, (f t - J / 3) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have he : (∫ t in a..a + 3, (f t - J / 3) ^ 2) =
      (∫ t in a..a + 3, f t ^ 2) - 2 * (J / 3) * J + 3 * (J / 3) ^ 2 := by
    calc
      _ = ∫ t in a..a + 3, (f t ^ 2 - (2 * (J / 3)) * f t) + (J / 3) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const]
        simp only [add_sub_cancel_left, smul_eq_mul, J]
  rw [he] at hn
  dsimp only [J] at hn
  nlinarith

lemma local_norm_integral_le_of_weighted_mass {c : ℝ → ℂ} {b B y M U : ℝ}
    (hb : 0 < b) (hy : b ≤ y) (hyB : y ≤ B) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hc : ContinuousOn c (Icc y (y + 3)))
    (hi : IntegrableOn (fun t : ℝ => ‖c t / (t : ℂ)‖ ^ 2) (Ici b))
    (hmass : (∫ t in Ici b, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * U ^ 2) :
    (∫ t in y..y + 3, ‖c t‖) ≤ (B + 3) * (3 + M) * U := by
  have hy0 : 0 < y := hb.trans_le hy
  have hquot : ContinuousOn (fun t : ℝ => c t / (t : ℂ)) (Icc y (y + 3)) :=
    hc.div (Complex.continuous_ofReal.continuousOn)
      (fun t ht => Complex.ofReal_ne_zero.mpr (ne_of_gt (hy0.trans_le ht.1)))
  let J := ∫ t in y..y + 3, ‖c t / (t : ℂ)‖
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have hJ2 := integral_three_sq_le hquot.norm
  have hlocalMass : (∫ t in y..y + 3, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * U ^ 2 := by
    apply le_trans _ hmass
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_mono_set hi (ae_of_all _ (fun _ => sq_nonneg _))
      (show Ioc y (y + 3) ⊆ Ici b from fun t ht => hy.trans ht.1.le).eventuallySubset
  have hJ : J ≤ (3 + M) * U := by
    have hJ2' : J ^ 2 ≤ 3 * M * U ^ 2 := by
      dsimp only [J]
      nlinarith
    have hK0 : 0 ≤ (3 + M) * U := by positivity
    have hcompare : 3 * M * U ^ 2 ≤ ((3 + M) * U) ^ 2 := by
      nlinarith [sq_nonneg (M * U), sq_nonneg U, mul_nonneg hM (sq_nonneg U)]
    exact (sq_le_sq₀ hJ0 hK0).mp (hJ2'.trans hcompare)
  have hpoint : ∀ t ∈ Icc y (y + 3), ‖c t‖ ≤ (B + 3) * ‖c t / (t : ℂ)‖ := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have he : ‖c t‖ = t * ‖c t / (t : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) (norm_nonneg _)
  calc
    _ ≤ ∫ t in y..y + 3, (B + 3) * ‖c t / (t : ℂ)‖ :=
      intervalIntegral.integral_mono_on (by linarith)
        (hc.norm.intervalIntegrable_of_Icc (by linarith))
        ((continuousOn_const.mul hquot.norm).intervalIntegrable_of_Icc (by linarith)) hpoint
    _ = (B + 3) * J := intervalIntegral.integral_const_mul _ _
    _ ≤ (B + 3) * ((3 + M) * U) :=
      mul_le_mul_of_nonneg_left hJ (by linarith)
    _ = _ := by ring

lemma fourier_rep_weighted_mass {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c : ℝ → ℂ}
    (hrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) ∧
      (∫ y in Ici b, ‖c y / (y : ℂ)‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  have he : (fun y : ℝ => ‖heightFourierCoefficient (surfaceL2Lift u) n y / (y : ℂ)‖ ^ 2) =ᵐ[
      volume.restrict (Ici b)] (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem measurableSet_Ici] with y hy hyb
    rw [hy (hb.trans_le hyb)]
  have hh := surfaceL2Lift_fourier_integrable_quotient_sq_and_mass_le hN u n hb
  exact ⟨hh.1.congr he, (integral_congr_ae he).symm.trans_le hh.2⟩

lemma surfaceBorelCalculus_norm_le {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBorelCalculus hN f u‖ ≤ (f.bound : ℝ) * ‖u‖ :=
  boundedBorelValue_norm_le _ _ _ _

def bandEvaluationConstant (N : ℕ) (n : ℤ) (T b B : ℝ) : ℝ :=
  (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 / b ^ 2 * |T|) *
    (B + 3) * (4 + Real.pi / ((N : ℝ) * b))

theorem surface_band_cauchy_uniform_bound {N : ℕ} (hN : 0 < N)
    (T : ℝ) (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c d : ℝ → ℂ}
    (hc : ContDiffOn ℝ 2 c (Ioi 0)) (hd : ContinuousOn d (Ioi 0))
    (hcrep : ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = c y)
    (hdrep : ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = d y)
    (hODE : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * c y - (1 / y ^ 2 : ℝ) • d y)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖c y‖ + ‖deriv c y‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let M : ℝ := 1 + Real.pi / ((N : ℝ) * b)
  let L : ℝ := (B + 3) * (3 + M)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 < B := hb.trans_le (hy.1.trans hy.2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hy0 : 0 < y := hb.trans_le hy.1
  have hsub : Icc y (y + 3) ⊆ Ioi (0 : ℝ) := fun _ ht => hy0.trans_le ht.1
  have hc0 := hc.continuousOn.mono hsub
  have hd0 := hd.mono hsub
  have hnorm0 : ‖surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u‖ ≤ ‖u‖ := by
    rw [← surfaceBorelCalculus_band]
    simpa only [spectralBand, BoundedBorelFunction.indicator, NNReal.coe_one, one_mul] using
      surfaceBorelCalculus_norm_le hN (spectralBand T) u
  have hnorm1 : ‖surfaceBorelCalculus hN (spectralBandMoment T) u‖ ≤ |T| * ‖u‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) u
  have hcm := fourier_rep_weighted_mass hN _ n hcrep hb
  have hdm := fourier_rep_weighted_mass hN _ n hdrep hb
  have hcmass : (∫ t in Ici b, ‖c t / (t : ℂ)‖ ^ 2) ≤ M * ‖u‖ ^ 2 :=
    hcm.2.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm0) hM)
  have hdmass : (∫ t in Ici b, ‖d t / (t : ℂ)‖ ^ 2) ≤ M * (|T| * ‖u‖) ^ 2 :=
    hdm.2.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm1) hM)
  have hJc : (∫ t in y..y + 3, ‖c t‖) ≤ L * ‖u‖ :=
    local_norm_integral_le_of_weighted_mass hb hy.1 hy.2 hM (norm_nonneg _) hc0 hcm.1 hcmass
  have hJd : (∫ t in y..y + 3, ‖d t‖) ≤ L * (|T| * ‖u‖) :=
    local_norm_integral_le_of_weighted_mass hb hy.1 hy.2 hM (by positivity) hd0 hdm.1 hdmass
  have hdc := hc.deriv_of_isOpen isOpen_Ioi (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  have hddc := hdc.deriv_of_isOpen isOpen_Ioi (by norm_num : 0 + 1 ≤ (1 : ℕ∞ω))
  have hddpoint : ∀ t ∈ Icc y (y + 3), ‖deriv (deriv c) t‖ ≤ k * ‖c t‖ + (1 / b ^ 2) * ‖d t‖ := by
    intro t ht
    have ht0 := hsub ht
    have hbt : b ≤ t := hy.1.trans ht.1
    have hq : 1 / t ^ 2 ≤ 1 / b ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hb) ((sq_le_sq₀ hb.le ht0.le).mpr hbt)
    have hh := hODE t ht0
    rw [iteratedDeriv_two_eq] at hh
    rw [hh]
    calc
      _ ≤ ‖(k : ℂ) * c t‖ + ‖(1 / t ^ 2 : ℝ) • d t‖ := norm_sub_le _ _
      _ = k * ‖c t‖ + (1 / t ^ 2) * ‖d t‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _), norm_smul,
          Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) _
  have hddMass : (∫ t in y..y + 3, ‖deriv (deriv c) t‖) ≤
      k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖)) := by
    calc
      _ ≤ ∫ t in y..y + 3, k * ‖c t‖ + (1 / b ^ 2) * ‖d t‖ :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hddc.continuousOn.mono hsub).norm.intervalIntegrable_of_Icc (by linarith))
          (((continuousOn_const.mul hc0.norm).add (continuousOn_const.mul hd0.norm)).intervalIntegrable_of_Icc
            (by linarith)) hddpoint
      _ = k * (∫ t in y..y + 3, ‖c t‖) + (1 / b ^ 2) * (∫ t in y..y + 3, ‖d t‖) := by
        rw [intervalIntegral.integral_add (hc0.norm.intervalIntegrable_of_Icc (by linarith) |>.const_mul _)
          (hd0.norm.intervalIntegrable_of_Icc (by linarith) |>.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hJc (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hJd (by positivity))
  have hh := inhomogeneous_local_cauchy_bound hc
    (D := k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖)))
    hy0 (by dsimp [k]; positivity) hddMass
  calc
    _ ≤ 5 * (L * ‖u‖) + 7 * (k * (L * ‖u‖) + (1 / b ^ 2) * (L * (|T| * ‖u‖))) :=
      hh.trans (add_le_add (mul_le_mul_of_nonneg_left hJc (show (0 : ℝ) ≤ 5 by norm_num)) le_rfl)
    _ = _ := by dsimp [bandEvaluationConstant, k, L, M]; ring

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/KuznetsovRadial/BandEvaluation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate


namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

def heightTest (χ : ℝ → ℝ) (y : ℝ) : ℂ := (y ^ 2 : ℂ) * (χ y : ℂ)

lemma heightTest_continuous {χ : ℝ → ℝ} (hχ : Continuous χ) : Continuous (heightTest χ) := by
  unfold heightTest
  fun_prop

lemma heightTest_support (χ : ℝ → ℝ) {b B : ℝ}
    (hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∀ y, heightTest χ y ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  exact hcut y (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hy))

theorem integral_test_fourier_rep {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) (n : ℤ) {c : ℝ → ℂ}
    (hrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    {χ : ℝ → ℝ} (hχ : Continuous χ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y, χ y • c y) = conj (inner ℂ u
      (poincareL2 hN n (heightTest_continuous hχ) hb (heightTest_support χ hcut))) := by
  rw [SpectralProbe.surfaceL2_inner_poincare_eq_height]
  rw [← integral_conj]
  have hs : (∫ y in Ioi (0 : ℝ), χ y • c y) = ∫ y, χ y • c y :=
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))
  rw [← hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0]
  simp only [heightTest, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, starRingEnd_self_apply,
    map_div₀, map_pow, map_one, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hy0)]

theorem continuous_fourier_rep_linear {N : ℕ} (hN : 0 < N)
    (u v w : Lp ℂ 2 (quotientArea N)) (n : ℤ) (a b : ℂ)
    (hw : w = a • u + b • v) {c d e : ℝ → ℂ}
    (hc : ContinuousOn c (Ioi 0)) (hd : ContinuousOn d (Ioi 0)) (he : ContinuousOn e (Ioi 0))
    (hcrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u) n y = c y)
    (hdrep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift v) n y = d y)
    (herep : ∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift w) n y = e y) :
    ∀ y, 0 < y → e y = a * c y + b * d y := by
  let F : ℝ → ℂ := fun y => e y - a * c y - b * d y
  have hFc : ContinuousOn F (Ioi 0) :=
    (he.sub (continuousOn_const.mul hc)).sub (continuousOn_const.mul hd)
  have hF : ∀ᵐ y, 0 < y → F y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFc.locallyIntegrableOn measurableSet_Ioi)
    intro χ hχ hχc hχs
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨l, hl, hmin⟩ := hχc.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨U, hU, hmax⟩ := hχc.exists_isMaxOn hne continuous_id.continuousOn
      have hl0 : 0 < l := hχs hl
      have hcut : ∀ y, χ y ≠ 0 → l ≤ y ∧ y ≤ U :=
        fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
      have hiu := integrable_positive_test_smul (hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hiv := integrable_positive_test_smul (hd.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hiw := integrable_positive_test_smul (he.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hl0 hcut
      have hEq : (∫ y, χ y • F y) =
          (∫ y, χ y • e y) - a * (∫ y, χ y • c y) - b * (∫ y, χ y • d y) := by
        calc
          _ = ∫ y, (χ y • e y - a * (χ y • c y)) - b * (χ y • d y) := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp only [F, Complex.real_smul]
            ring
          _ = _ := by
            have h1 := integral_sub (hiw.sub (hiu.const_mul a)) (hiv.const_mul b)
            have h2 := integral_sub hiw (hiu.const_mul a)
            simp only [Pi.sub_apply] at h1 h2
            rw [h1, h2, integral_const_mul, integral_const_mul]
      rw [hEq, integral_test_fourier_rep hN w n herep hχ.continuous hl0 hcut,
        integral_test_fourier_rep hN u n hcrep hχ.continuous hl0 hcut,
        integral_test_fourier_rep hN v n hdrep hχ.continuous hl0 hcut,
        hw, inner_add_left, inner_smul_left, inner_smul_left, map_add, map_mul, map_mul,
        starRingEnd_self_apply, starRingEnd_self_apply]
      ring
    · have hχ0 : χ = 0 := by
        ext y
        by_contra hn
        exact hne ⟨y, subset_tsupport χ hn⟩
      simp only [hχ0, Pi.zero_apply, zero_smul, integral_zero]
  have hF' : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact hF
  have hz := Measure.eqOn_open_of_ae_eq hF' isOpen_Ioi hFc continuousOn_const
  intro y hy
  have hh := hz hy
  change e y - a * c y - b * d y = 0 at hh
  linear_combination hh

lemma exists_bandFourierPair {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ∃ p : (ℝ → ℂ) × (ℝ → ℂ),
      ContDiffOn ℝ 2 p.1 (Ioi 0) ∧ ContDiffOn ℝ 1 p.2 (Ioi 0) ∧
        (∀ᵐ y, 0 < y → heightFourierCoefficient
          (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y = p.1 y) ∧
        (∀ᵐ y, 0 < y → heightFourierCoefficient
          (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y = p.2 y) ∧
        ∀ y, 0 < y → iteratedDeriv 2 p.1 y =
          ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * p.1 y - (1 / y ^ 2 : ℝ) • p.2 y := by
  obtain ⟨c, d, hh⟩ := surface_band_fourier_exists_contDiff_two_rep hN T u n
  exact ⟨(c, d), hh⟩

def bandFourierPair {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : (ℝ → ℂ) × (ℝ → ℂ) :=
  Classical.choose (exists_bandFourierPair hN T n u)

lemma bandFourierPair_spec {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ContDiffOn ℝ 2 (bandFourierPair hN T n u).1 (Ioi 0) ∧
      ContDiffOn ℝ 1 (bandFourierPair hN T n u).2 (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y =
          (bandFourierPair hN T n u).1 y) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient
        (surfaceL2Lift (surfaceBorelCalculus hN (spectralBandMoment T) u)) n y =
          (bandFourierPair hN T n u).2 y) ∧
      ∀ y, 0 < y → iteratedDeriv 2 (bandFourierPair hN T n u).1 y =
        ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * (bandFourierPair hN T n u).1 y -
          (1 / y ^ 2 : ℝ) • (bandFourierPair hN T n u).2 y :=
  Classical.choose_spec (exists_bandFourierPair hN T n u)

def bandFourier {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ℝ → ℂ := (bandFourierPair hN T n u).1

lemma bandFourier_contDiff {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) : ContDiffOn ℝ 2 (bandFourier hN T n u) (Ioi 0) :=
  (bandFourierPair_spec hN T n u).1

lemma bandFourier_rep {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ y, 0 < y → heightFourierCoefficient
      (surfaceL2Lift (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) n y =
        bandFourier hN T n u y := (bandFourierPair_spec hN T n u).2.2.1

lemma bandFourier_cauchy_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandFourier hN T n u y‖ + ‖deriv (bandFourier hN T n u) y‖ ≤
      bandEvaluationConstant N n T b B * ‖u‖ := by
  have hh := bandFourierPair_spec hN T n u
  exact surface_band_cauchy_uniform_bound hN T u n hh.1 hh.2.1.continuousOn
    hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2 hb hy

lemma bandFourier_add {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u v : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (u + v) y = bandFourier hN T n u y + bandFourier hN T n v y := by
  have hh := continuous_fourier_rep_linear hN
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (u + v)) n 1 1
    (by simp only [map_add, one_smul])
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n v).continuousOn
    (bandFourier_contDiff hN T n (u + v)).continuousOn
    (bandFourier_rep hN T n u) (bandFourier_rep hN T n v) (bandFourier_rep hN T n (u + v)) y hy
  simpa only [one_mul] using hh

lemma bandFourier_smul {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (a : ℂ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (a • u) y = a * bandFourier hN T n u y := by
  have hh := continuous_fourier_rep_linear hN
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (a • u)) n a 0
    (by simp only [map_smul, zero_smul, add_zero])
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n u).continuousOn
    (bandFourier_contDiff hN T n (a • u)).continuousOn
    (bandFourier_rep hN T n u) (bandFourier_rep hN T n u) (bandFourier_rep hN T n (a • u)) y hy
  simpa only [zero_mul, add_zero] using hh

lemma deriv_bandFourier_add {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u v : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (u + v)) y =
      deriv (bandFourier hN T n u) y + deriv (bandFourier hN T n v) y := by
  have he : bandFourier hN T n (u + v) =ᶠ[𝓝 y]
      (fun t => bandFourier hN T n u t + bandFourier hN T n v t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_add hN T n u v ht
  rw [he.deriv_eq]
  exact deriv_add
    (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    (((bandFourier_contDiff hN T n v).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))

lemma deriv_bandFourier_smul {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (a : ℂ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (a • u)) y = a * deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN T n (a • u) =ᶠ[𝓝 y]
      (fun t => a * bandFourier hN T n u t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_smul hN T n a u ht
  rw [he.deriv_eq]
  exact (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.const_mul a |>.deriv

def bandValueLinearMap {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →ₗ[ℂ] ℂ where
  toFun u := if 0 < y then bandFourier hN T n u y else 0
  map_add' u v := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, bandFourier_add hN T n u v hy]
    · simp only [hy, ↓reduceIte, add_zero]
  map_smul' a u := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, bandFourier_smul hN T n a u hy, smul_eq_mul, RingHom.id_apply]
    · simp only [hy, ↓reduceIte, smul_zero]

def bandDerivativeLinearMap {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →ₗ[ℂ] ℂ where
  toFun u := if 0 < y then deriv (bandFourier hN T n u) y else 0
  map_add' u v := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, deriv_bandFourier_add hN T n u v hy]
    · simp only [hy, ↓reduceIte, add_zero]
  map_smul' a u := by
    by_cases hy : 0 < y
    · simp only [hy, ↓reduceIte, deriv_bandFourier_smul hN T n a u hy, smul_eq_mul, RingHom.id_apply]
    · simp only [hy, ↓reduceIte, smul_zero]

lemma bandValueLinearMap_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandValueLinearMap hN T n y u‖ ≤
      (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0) * ‖u‖ := by
  by_cases hy : 0 < y
  · have hh := bandFourier_cauchy_bound hN T n u (show 0 < y / 2 by linarith)
      (show y ∈ Icc (y / 2) y by constructor <;> linarith)
    change ‖if 0 < y then bandFourier hN T n u y else 0‖ ≤ _
    simp only [hy, ↓reduceIte]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  · simp only [bandValueLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceIte, norm_zero, zero_mul,
      le_refl]

lemma bandDerivativeLinearMap_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandDerivativeLinearMap hN T n y u‖ ≤
      (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0) * ‖u‖ := by
  by_cases hy : 0 < y
  · have hh := bandFourier_cauchy_bound hN T n u (show 0 < y / 2 by linarith)
      (show y ∈ Icc (y / 2) y by constructor <;> linarith)
    change ‖if 0 < y then deriv (bandFourier hN T n u) y else 0‖ ≤ _
    simp only [hy, ↓reduceIte]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  · simp only [bandDerivativeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hy, ↓reduceIte, norm_zero, zero_mul,
      le_refl]

def bandValueOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  (bandValueLinearMap hN T n y).mkContinuous
    (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0)
    (bandValueLinearMap_bound hN T n y)

def bandDerivativeOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  (bandDerivativeLinearMap hN T n y).mkContinuous
    (if 0 < y then bandEvaluationConstant N n T (y / 2) y else 0)
    (bandDerivativeLinearMap_bound hN T n y)

@[simp] lemma bandValueOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandValueOperator hN T n y u = bandFourier hN T n u y := ite_eq_left hy

@[simp] lemma bandDerivativeOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandDerivativeOperator hN T n y u = deriv (bandFourier hN T n u) y := ite_eq_left hy

def bandRadialVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) : Lp ℂ 2 (quotientArea N) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm (bandValueOperator hN T n y)

def bandRadialDerivativeVector {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) : Lp ℂ 2 (quotientArea N) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm (bandDerivativeOperator hN T n y)

lemma bandRadialVector_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (bandRadialVector hN T n y) u = bandFourier hN T n u y := by
  rw [bandRadialVector, InnerProductSpace.toDual_symm_apply, bandValueOperator_apply hN T n hy]

lemma bandRadialDerivativeVector_inner {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (bandRadialDerivativeVector hN T n y) u = deriv (bandFourier hN T n u) y := by
  rw [bandRadialDerivativeVector, InnerProductSpace.toDual_symm_apply, bandDerivativeOperator_apply hN T n hy]

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/KuznetsovRadial/RadialODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate


namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedBorelCalculus_congr (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (hfg : ∀ t, f t = g t) :
    boundedBorelCalculus R hR f = boundedBorelCalculus R hR g := by
  ext u
  change cyclicIsometry R hR u ((f.memLp _).toLp f) =
    cyclicIsometry R hR u ((g.memLp _).toLp g)
  congr 1
  apply Lp.ext
  filter_upwards [(f.memLp _).coeFn_toLp, (g.memLp _).coeFn_toLp] with t hf hg
  rw [hf, hg, hfg]

omit [CompleteSpace H] in

theorem operator_lipschitzOn_of_scalar_derivative {A B : ℝ → H →L[ℂ] ℂ}
    {a b C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ y ∈ Icc a b, ∀ u, HasDerivAt (fun t => A t u) (B y u) y)
    (hbound : ∀ y ∈ Icc a b, ∀ u, ‖B y u‖ ≤ C * ‖u‖) :
    LipschitzOnWith C.toNNReal A (Icc a b) := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx z hz
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro u
  have hh := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht u).hasDerivWithinAt) (fun t ht => hbound t ht u) hz hx
  simpa only [sub_apply, mul_assoc, mul_left_comm, mul_comm] using hh

omit [CompleteSpace H] in

theorem operator_hasDerivAt_of_scalar {A B : ℝ → H →L[ℂ] ℂ}
    (hB : ContinuousOn B (Ioi 0))
    (hderiv : ∀ y, 0 < y → ∀ u, HasDerivAt (fun t => A t u) (B y u) y)
    {y : ℝ} (hy : 0 < y) : HasDerivAt A (B y) y := by
  have he : A =ᶠ[𝓝 y] (fun x => A y + ∫ t in y..x, B t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
    have hs : uIcc y x ⊆ Ioi (0 : ℝ) := fun t ht => (lt_min hy hx).trans_le ht.1
    have hi : IntervalIntegrable B volume y x := (hB.mono hs).intervalIntegrable
    apply ContinuousLinearMap.ext
    intro u
    rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hi u]
    have hscont : ContinuousOn (fun t => B t u) (uIcc y x) :=
      (hB.mono hs).clm_apply continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hs ht) u)
      hscont.intervalIntegrable]
    abel
  have hd := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl : IntervalIntegrable B volume y y)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hB y hy)
    (hB.continuousAt (isOpen_Ioi.mem_nhds hy))
  exact (hd.const_add (A y)).congr_of_eventuallyEq he

end Operators

lemma surfaceBorelCalculus_congr {N : ℕ} (hN : 0 < N)
    (f g : BoundedBorelFunction ℝ) (hfg : ∀ r, f r = g r) :
    surfaceBorelCalculus hN f = surfaceBorelCalculus hN g :=
  boundedBorelCalculus_congr _ _ _ _ (fun t => hfg (operatorParameter t))

lemma surface_band_firstMoment_projection {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceBorelCalculus hN (spectralBandMoment T) u) =
        surfaceBorelCalculus hN (spectralBandMoment T) u := by
  rw [← surfaceBorelCalculus_band]
  change (surfaceBorelCalculus hN (spectralBand T) *
    surfaceBorelCalculus hN (spectralBandMoment T)) u = _
  rw [← surfaceBorelCalculus_mul]
  apply congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
  apply surfaceBorelCalculus_congr
  intro r
  by_cases hr : 0 ≤ r ∧ r ≤ T <;>
    simp [BoundedBorelFunction.mul, spectralBand, spectralBandMoment,
      BoundedBorelFunction.indicator, Set.indicator, Set.mem_Icc, hr]

lemma bandFourierPair_moment_eq {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    (bandFourierPair hN T n u).2 y =
      bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) y := by
  have hd := (bandFourierPair_spec hN T n u).2.1.continuousOn
  have hc := (bandFourier_contDiff hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u)).continuousOn
  have he : (bandFourierPair hN T n u).2 =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [(bandFourierPair_spec hN T n u).2.2.2.1,
      bandFourier_rep hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u)] with t ht hs ht0
    rw [surface_band_firstMoment_projection] at hs
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi hd hc hy

lemma bandFourier_second_derivative {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (deriv (bandFourier hN T n u)) y =
      ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) * bandFourier hN T n u y -
        (1 / y ^ 2 : ℝ) • bandFourier hN T n (surfaceBorelCalculus hN (spectralBandMoment T) u) y := by
  have hh := (bandFourierPair_spec hN T n u).2.2.2.2 y hy
  rw [bandFourierPair_moment_eq hN T n u hy] at hh
  simpa only [bandFourier, iteratedDeriv_two_eq] using hh

def bandSecondOperator {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] ℂ :=
  ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandValueOperator hN T n y -
    (1 / y ^ 2 : ℝ) • (bandValueOperator hN T n y).comp
      (surfaceBorelCalculus hN (spectralBandMoment T))

lemma bandSecondOperator_apply {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) {y : ℝ}
    (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    bandSecondOperator hN T n y u = deriv (deriv (bandFourier hN T n u)) y := by
  rw [bandFourier_second_derivative hN T n u hy]
  simp only [bandSecondOperator, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, bandValueOperator_apply hN T n hy, Complex.real_smul]

lemma bandValueOperator_scalar_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    HasDerivAt (fun t => bandValueOperator hN T n t u) (bandDerivativeOperator hN T n y u) y := by
  rw [bandDerivativeOperator_apply hN T n hy]
  have he : (fun t => bandValueOperator hN T n t u) =ᶠ[𝓝 y] bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandValueOperator_apply hN T n ht u
  exact (((bandFourier_contDiff hN T n u).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.congr_of_eventuallyEq he

lemma bandDerivativeOperator_scalar_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) (u : Lp ℂ 2 (quotientArea N)) :
    HasDerivAt (fun t => bandDerivativeOperator hN T n t u) (bandSecondOperator hN T n y u) y := by
  rw [bandSecondOperator_apply hN T n hy]
  have he : (fun t => bandDerivativeOperator hN T n t u) =ᶠ[𝓝 y] deriv (bandFourier hN T n u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandDerivativeOperator_apply hN T n ht u
  have hc := (bandFourier_contDiff hN T n u).deriv_of_isOpen isOpen_Ioi
    (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  exact ((hc.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt
    (by norm_num)).hasDerivAt.congr_of_eventuallyEq he

lemma bandEvaluationConstant_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) : 0 ≤ bandEvaluationConstant N n T b B := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold bandEvaluationConstant
  positivity

lemma bandValueOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandValueOperator hN T n t u‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  rw [bandValueOperator_apply hN T n (hb.trans_le ht.1)]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (bandFourier_cauchy_bound hN T n u hb ht)

lemma bandDerivativeOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandDerivativeOperator hN T n t u‖ ≤ bandEvaluationConstant N n T b B * ‖u‖ := by
  rw [bandDerivativeOperator_apply hN T n (hb.trans_le ht.1)]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans (bandFourier_cauchy_bound hN T n u hb ht)

lemma bandSecondOperator_slab_bound {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B t : ℝ} (hb : 0 < b) (ht : t ∈ Icc b B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖bandSecondOperator hN T n t u‖ ≤
      (((2 * Real.pi * (n : ℝ)) ^ 2 + |T| / b ^ 2) * bandEvaluationConstant N n T b B) * ‖u‖ := by
  let k : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  let C := bandEvaluationConstant N n T b B
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  have ht0 : 0 < t := hb.trans_le ht.1
  have hB : 0 < B := hb.trans_le (ht.1.trans ht.2)
  have hC : 0 ≤ C := bandEvaluationConstant_nonneg hN T n hb hB
  have hnormM : ‖M u‖ ≤ |T| * ‖u‖ := by
    simpa only [M, spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) u
  have h0 := bandValueOperator_slab_bound hN T n hb ht u
  have h1 := (bandValueOperator_slab_bound hN T n hb ht (M u)).trans
    (mul_le_mul_of_nonneg_left hnormM hC)
  have hq : 1 / t ^ 2 ≤ 1 / b ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hb) ((sq_le_sq₀ hb.le ht0.le).mpr ht.1)
  change ‖(k : ℝ) • (bandValueOperator hN T n t u) -
    (1 / t ^ 2 : ℝ) • (bandValueOperator hN T n t (M u))‖ ≤ _
  calc
    _ ≤ ‖(k : ℝ) • (bandValueOperator hN T n t u)‖ +
        ‖(1 / t ^ 2 : ℝ) • (bandValueOperator hN T n t (M u))‖ := norm_sub_le _ _
    _ = k * ‖bandValueOperator hN T n t u‖ +
        (1 / t ^ 2) * ‖bandValueOperator hN T n t (M u)‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (by positivity)]
    _ ≤ k * (C * ‖u‖) + (1 / b ^ 2) * (C * (|T| * ‖u‖)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
        (mul_le_mul hq h1 (norm_nonneg _) (by positivity))
    _ = _ := by dsimp [k, C]; ring

lemma bandValueOperator_lipschitzOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    LipschitzOnWith (bandEvaluationConstant N n T b B).toNNReal
      (bandValueOperator hN T n) (Icc b B) :=
  operator_lipschitzOn_of_scalar_derivative (bandEvaluationConstant_nonneg hN T n hb hB)
    (fun _t ht u => bandValueOperator_scalar_hasDerivAt hN T n (hb.trans_le ht.1) u)
    (fun _t ht u => bandDerivativeOperator_slab_bound hN T n hb ht u)

lemma bandDerivativeOperator_lipschitzOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    LipschitzOnWith
      ((((2 * Real.pi * (n : ℝ)) ^ 2 + |T| / b ^ 2) * bandEvaluationConstant N n T b B)).toNNReal
      (bandDerivativeOperator hN T n) (Icc b B) := by
  apply operator_lipschitzOn_of_scalar_derivative
    (mul_nonneg (by positivity) (bandEvaluationConstant_nonneg hN T n hb hB))
  · exact fun t ht u => bandDerivativeOperator_scalar_hasDerivAt hN T n (hb.trans_le ht.1) u
  · exact fun t ht u => bandSecondOperator_slab_bound hN T n hb ht u

lemma bandValueOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandValueOperator hN T n) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  have hh := (bandValueOperator_lipschitzOn hN T n
    (show 0 < y / 2 by linarith) (show 0 < y + 1 by linarith)).continuousOn
  exact (hh.continuousAt (Icc_mem_nhds (by linarith : y / 2 < y) (by linarith))).continuousWithinAt

lemma bandDerivativeOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandDerivativeOperator hN T n) (Ioi 0) := by
  intro y hy
  change 0 < y at hy
  have hh := (bandDerivativeOperator_lipschitzOn hN T n
    (show 0 < y / 2 by linarith) (show 0 < y + 1 by linarith)).continuousOn
  exact (hh.continuousAt (Icc_mem_nhds (by linarith : y / 2 < y) (by linarith))).continuousWithinAt

lemma bandSecondOperator_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandSecondOperator hN T n) (Ioi 0) := by
  have hquot : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  have hfirst : ContinuousOn
      (fun y => ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandValueOperator hN T n y) (Ioi 0) :=
    (bandValueOperator_continuousOn hN T n).const_smul (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))
  have hcomp : ContinuousOn (fun y => (bandValueOperator hN T n y).comp
      (surfaceBorelCalculus hN (spectralBandMoment T))) (Ioi 0) :=
    (bandValueOperator_continuousOn hN T n).clm_comp continuousOn_const
  exact hfirst.sub (hquot.smul hcomp)

theorem bandValueOperator_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandValueOperator hN T n) (bandDerivativeOperator hN T n y) y :=
  operator_hasDerivAt_of_scalar (bandDerivativeOperator_continuousOn hN T n)
    (fun _t ht u => bandValueOperator_scalar_hasDerivAt hN T n ht u) hy

theorem bandDerivativeOperator_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandDerivativeOperator hN T n) (bandSecondOperator hN T n y) y :=
  operator_hasDerivAt_of_scalar (bandSecondOperator_continuousOn hN T n)
    (fun _t ht u => bandDerivativeOperator_scalar_hasDerivAt hN T n ht u) hy

def rieszRealMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] ℂ) →L[ℝ] H :=
  (InnerProductSpace.toDual ℂ H).symm.toLinearEquiv.toAddMonoidHom.toRealLinearMap
    (InnerProductSpace.toDual ℂ H).symm.continuous

theorem bandRadialVector_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandRadialVector hN T n) (bandRadialDerivativeVector hN T n y) y :=
  (rieszRealMap (Lp ℂ 2 (quotientArea N))).hasFDerivAt.comp_hasDerivAt y
    (bandValueOperator_hasDerivAt hN T n hy)

theorem bandRadialDerivativeVector_hasDerivAt {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (bandRadialDerivativeVector hN T n)
      (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
        (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) y := by
  have hh := (rieszRealMap (Lp ℂ 2 (quotientArea N))).hasFDerivAt.comp_hasDerivAt y
    (bandDerivativeOperator_hasDerivAt hN T n hy)
  change HasDerivAt (bandRadialDerivativeVector hN T n)
    ((rieszRealMap (Lp ℂ 2 (quotientArea N))) (bandSecondOperator hN T n y)) y at hh
  have hsource :
      ((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • bandRadialVector hN T n y -
          (1 / y ^ 2 : ℝ) • surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y) =
        (rieszRealMap (Lp ℂ 2 (quotientArea N))) (bandSecondOperator hN T n y) := by
    apply ext_inner_right ℂ
    intro u
    have hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)) :=
      boundedBorelCalculus_isSelfAdjoint _ _ _
    have hsym := hM.isSymmetric (bandRadialVector hN T n y) u
    change inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) (bandRadialVector hN T n y)) u =
      inner ℂ (bandRadialVector hN T n y) (surfaceBorelCalculus hN (spectralBandMoment T) u) at hsym
    change inner ℂ _ u = inner ℂ ((InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
      (bandSecondOperator hN T n y)) u
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [inner_sub_left, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
      RCLike.conj_ofReal, hsym, bandRadialVector_inner hN T n hy,
      bandSecondOperator, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      bandValueOperator_apply hN T n hy, smul_eq_mul]
  rwa [← hsource] at hh

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/KuznetsovRadial/BandSupport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Erdos287.KuznetsovRadial

open MaassPoincare SpectralResolution

lemma surface_band_projection_idempotent {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hh := surfaceSpectralProjection_inter hN (Icc 0 T) (Icc 0 T) measurableSet_Icc measurableSet_Icc
  simp only [inter_self] at hh
  exact congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u) hh.symm

lemma bandFourier_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) y =
      bandFourier hN T n u y := by
  have he : bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] bandFourier hN T n u := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [bandFourier_rep hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u),
      bandFourier_rep hN T n u] with t ht hs ht0
    rw [surface_band_projection_idempotent] at ht
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi
    (bandFourier_contDiff hN T n _).continuousOn (bandFourier_contDiff hN T n u).continuousOn hy

lemma deriv_bandFourier_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) y =
      deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN T n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᶠ[𝓝 y]
      bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_projection hN T n u ht
  exact he.deriv_eq

theorem bandRadialVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN T n y) =
      bandRadialVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN T n y)) u =
    inner ℂ (bandRadialVector hN T n y) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialVector_inner hN T n hy, bandRadialVector_inner hN T n hy,
    bandFourier_projection hN T n u hy]

theorem bandRadialDerivativeVector_projection {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialDerivativeVector hN T n y) =
      bandRadialDerivativeVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN T n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
    (bandRadialDerivativeVector hN T n y)) u = inner ℂ (bandRadialDerivativeVector hN T n y)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialDerivativeVector_inner hN T n hy, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_projection hN T n u hy]

lemma bandRadialVector_continuousOn {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) :
    ContinuousOn (bandRadialVector hN T n) (Ioi 0) :=
  (rieszRealMap (Lp ℂ 2 (quotientArea N))).continuous.comp_continuousOn
    (bandValueOperator_continuousOn hN T n)

lemma bandRadialVector_norm_slab_le {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandRadialVector hN T n y‖ ≤ bandEvaluationConstant N n T b B := by
  change ‖(InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
    (bandValueOperator hN T n y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _
    (bandEvaluationConstant_nonneg hN T n hb (hb.trans_le (hy.1.trans hy.2)))
    (fun u => bandValueOperator_slab_bound hN T n hb hy u)

lemma bandRadialDerivativeVector_norm_slab_le {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {b B y : ℝ} (hb : 0 < b) (hy : y ∈ Icc b B) :
    ‖bandRadialDerivativeVector hN T n y‖ ≤ bandEvaluationConstant N n T b B := by
  change ‖(InnerProductSpace.toDual ℂ (Lp ℂ 2 (quotientArea N))).symm
    (bandDerivativeOperator hN T n y)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _
    (bandEvaluationConstant_nonneg hN T n hb (hb.trans_le (hy.1.trans hy.2)))
    (fun u => bandDerivativeOperator_slab_bound hN T n hb hy u)

def bandRadialGrowthConstant (n : ℤ) (T : ℝ) : ℝ :=
  4 * (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (4 + Real.pi)

theorem bandRadialVectors_linear_growth {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖bandRadialVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y ∧
      ‖bandRadialDerivativeVector hN T n y‖ ≤ bandRadialGrowthConstant n T * y := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : Real.pi / (N : ℝ) ≤ Real.pi :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < N)).mpr
      (by nlinarith [Real.pi_pos])
  have hC : bandEvaluationConstant N n T 1 y ≤ bandRadialGrowthConstant n T * y := by
    simp only [bandEvaluationConstant, one_pow, div_one, mul_one, bandRadialGrowthConstant]
    have hk : 0 ≤ 5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T| := by positivity
    calc
      _ ≤ (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (y + 3) * (4 + Real.pi) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpi) (by positivity)
      _ ≤ (5 + 7 * (2 * Real.pi * (n : ℝ)) ^ 2 + 7 * |T|) * (4 * y) * (4 + Real.pi) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : y + 3 ≤ 4 * y) hk) (by positivity)
      _ = _ := by ring
  exact ⟨(bandRadialVector_norm_slab_le hN T n (by norm_num : (0 : ℝ) < 1) ⟨hy, le_rfl⟩).trans hC,
    (bandRadialDerivativeVector_norm_slab_le hN T n (by norm_num : (0 : ℝ) < 1) ⟨hy, le_rfl⟩).trans hC⟩

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/SpectralProbe/BandPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Filter MaassPoincare KuznetsovRadial
open scoped Topology ComplexConjugate

def weightedBandRadial {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (φ : ℝ → ℂ) (y : ℝ) :
    Lp ℂ 2 (quotientArea N) :=
  (1 / y ^ 2 : ℝ) • (φ y • bandRadialVector hN T n y)

lemma weightedBandRadial_support {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (φ : ℝ → ℂ)
    {b B : ℝ} (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B)
    {y : ℝ} (hy : weightedBandRadial hN T n φ y ≠ 0) : b ≤ y ∧ y ≤ B :=
  hcut y (left_ne_zero_of_smul (right_ne_zero_of_smul hy))

lemma weightedBandRadial_continuous {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Continuous (weightedBandRadial hN T n φ) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hby : b ≤ y
  · have hy : 0 < y := hb.trans_le hby
    have hV : ContinuousAt (bandRadialVector hN T n) y :=
      (bandRadialVector_continuousOn hN T n).continuousAt (isOpen_Ioi.mem_nhds hy)
    have hw : ContinuousAt (fun y : ℝ => 1 / y ^ 2) y :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt hy))
    exact hw.smul (hφ.continuousAt.smul hV)
  · have hyb : y < b := lt_of_not_ge hby
    have he : weightedBandRadial hN T n φ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hyb] with t ht
      have hzero : φ t = 0 := by
        by_contra hne
        exact not_le_of_gt ht (hcut t hne).1
      simp only [weightedBandRadial, hzero, zero_smul, smul_zero, Pi.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq he

lemma weightedBandRadial_integrable {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) : Integrable (weightedBandRadial hN T n φ) := by
  apply (weightedBandRadial_continuous hN T n hφ hb hcut).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := Icc b B) isCompact_Icc
  intro y hy
  by_contra hne
  exact hy (weightedBandRadial_support hN T n φ hcut hne)

theorem band_project_poincare_eq_radial_integral {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), weightedBandRadial hN T n φ y := by
  apply ext_inner_left ℂ
  intro u
  have hE : inner ℂ u (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (poincareL2 hN n hφ hb hcut)) =
      inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) (poincareL2 hN n hφ hb hcut) :=
    ((surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric u _).symm
  rw [hE, surfaceL2_inner_poincare_eq_height]
  have hi := (weightedBandRadial_integrable hN T n hφ hb hcut).integrableOn (s := Ioi (0 : ℝ))
  have hinner := (innerSL ℂ u).integral_comp_comm hi
  change (∫ y in Ioi (0 : ℝ), inner ℂ u (weightedBandRadial hN T n φ y)) =
    inner ℂ u (∫ y in Ioi (0 : ℝ), weightedBandRadial hN T n φ y) at hinner
  rw [← hinner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (bandFourier_rep hN T n u), ae_restrict_mem measurableSet_Ioi] with y hy hy0
  rw [hy hy0]
  have hV : inner ℂ u (bandRadialVector hN T n y) = conj (bandFourier hN T n u y) := by
    rw [← bandRadialVector_inner hN T n hy0 u, inner_conj_symm]
  rw [weightedBandRadial, inner_smul_right_eq_smul, inner_smul_right, hV]

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/BandSynthesis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/BandRestriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial

lemma surfaceSpectralProjection_mul_of_subset {N : ℕ} (hN : 0 < N)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    surfaceSpectralProjection hN B hB * surfaceSpectralProjection hN C hC = surfaceSpectralProjection hN B hB := by
  simpa only [inter_eq_left.mpr hBC] using (surfaceSpectralProjection_inter hN B C hB hC).symm

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/BandMeasure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section



open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

set_option maxHeartbeats 600000 in
lemma scalarMeasure_fixed_projection_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hu : spectralProjection R hR s hs u = u) : ∀ᵐ r ∂scalarMeasure R hR u, r ∈ s := by
  have hh := scalarMeasure_spectralProjection_ae_mem R hR s hs u
  rw [hu] at hh
  exact hh

set_option maxHeartbeats 600000 in
lemma surfaceSpectralProjection_eq_resolvent_projection {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB =
      spectralProjection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
        {r | operatorParameter (r : ℝ) ∈ B}
        (hB.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) := rfl

set_option maxHeartbeats 600000 in
lemma resolventScalarMeasure_band_ae {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) :
    ∀ᵐ (r : spectrum ℝ (surfaceResolvent hN)) ∂scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u,
      operatorParameter (r : ℝ) ∈ Icc 0 T := by
  apply scalarMeasure_fixed_projection_ae (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    {r | operatorParameter (r : ℝ) ∈ Icc 0 T}
      (measurableSet_Icc.preimage (operatorParameter_measurable.comp measurable_subtype_coe)) u
  exact hu

set_option maxHeartbeats 600000 in
theorem surface_band_realScalarMeasure {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T))) :
    realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u = surfaceSpectralMeasure hN u := by
  have hpush : realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => spectralBandMoment T (operatorParameter (r : ℝ))) :=
    realScalarMeasure_boundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
      ((surfaceParameterFunction (spectralBandMoment T)).restrictSpectrum (surfaceResolvent hN)) u
  have hsurf : surfaceSpectralMeasure hN u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)) := by
    rw [surfaceSpectralMeasure, operatorScalarMeasure, realScalarMeasure,
      Measure.map_map operatorParameter_measurable measurable_subtype_coe]
    rfl
  rw [hpush, hsurf]
  apply Measure.map_congr
  filter_upwards [resolventScalarMeasure_band_ae hN T u hu] with r hr
  change (Icc 0 T).indicator (fun t : ℝ => t) (operatorParameter (r : ℝ)) = operatorParameter (r : ℝ)
  exact Set.indicator_of_mem hr _

set_option maxHeartbeats 600000 in
lemma surfaceBand_commute_projection {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Commute (surfaceBorelCalculus hN (spectralBandMoment T))
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc) := by
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  have hM : IsSelfAdjoint M := boundedBorelCalculus_isSelfAdjoint _ _ _
  have hP : IsSelfAdjoint P := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hPM : P * M = M := by
    apply ContinuousLinearMap.ext
    intro u
    exact surface_band_firstMoment_projection hN T u
  have hMP := congrArg star hPM
  simp only [star_mul, hM.star_eq, hP.star_eq] at hMP
  exact hMP.trans hPM.symm

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/BandProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution


theorem surfaceBand_projection_compression {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc *
      realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB *
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc =
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc * surfaceSpectralProjection hN B hB *
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc := by
  let E := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let Q := realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB
  let A := surfaceSpectralProjection hN B hB
  have hE : IsSelfAdjoint E := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint
  have hQ : IsSelfAdjoint Q := (realProjection_isStarProjection _ hM B hB).isSelfAdjoint
  have hA : IsSelfAdjoint A := (surfaceSpectralProjection_isStarProjection hN B hB).isSelfAdjoint
  have hTQ : IsSelfAdjoint (E * Q * E) := by
    change star (E * Q * E) = E * Q * E
    simp only [star_mul, hE.star_eq, hQ.star_eq, mul_assoc]
  have hTA : IsSelfAdjoint (E * A * E) := by
    change star (E * A * E) = E * A * E
    simp only [star_mul, hE.star_eq, hA.star_eq, mul_assoc]
  have hmove (S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) (w : Lp ℂ 2 (quotientArea N)) :
      inner ℂ w ((E * S * E) w) = inner ℂ (E w) (S (E w)) :=
    (hE.isSymmetric w (S (E w))).symm
  have hdiag (w : Lp ℂ 2 (quotientArea N)) : inner ℂ w ((E * Q * E) w) = inner ℂ w ((E * A * E) w) := by
    rw [hmove, hmove]
    change inner ℂ (E w) (realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB (E w)) =
      inner ℂ (E w) (surfaceSpectralProjection hN B hB (E w))
    rw [realProjection_inner, surfaceSpectralProjection_inner,
      surface_band_realScalarMeasure hN T (E w) (surface_band_projection_idempotent hN T w) hM]
  have heq : (fun w => (inner ℂ w ((E * Q * E) w)).re) = fun w => (inner ℂ w ((E * A * E) w)).re :=
    funext (fun w => congrArg Complex.re (hdiag w))
  change E * Q * E = E * A * E
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [selfAdjoint_pairing_polarization _ hTQ, selfAdjoint_pairing_polarization _ hTA, heq]

theorem surfaceBand_realProjection_eq {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u) :
    realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB u = surfaceSpectralProjection hN B hB u := by
  let E := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let Q := realProjection (surfaceBorelCalculus hN (spectralBandMoment T)) hM B hB
  let A := surfaceSpectralProjection hN B hB
  have hQcomm : Q u = E (Q u) := by
    have hh := realProjection_commuting (surfaceBorelCalculus hN (spectralBandMoment T)) hM E
      (surfaceBand_commute_projection hN T) B hB u
    rw [hu] at hh
    exact hh
  have hEA : E * A = A * E := by
    calc
      E * A = surfaceSpectralProjection hN (Icc 0 T ∩ B) (measurableSet_Icc.inter hB) :=
        (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
      _ = A * E := by
        simpa only [inter_comm] using surfaceSpectralProjection_inter hN B (Icc 0 T) hB measurableSet_Icc
  have hAband : E (A u) = A u := by
    have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u) hEA
    change E (A u) = A (E u) at hh
    rw [hu] at hh
    exact hh
  have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceBand_projection_compression hN T hM B hB)
  change E (Q (E u)) = E (A (E u)) at hh
  rw [hu, ← hQcomm, hAband] at hh
  exact hh

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/SurfaceMeasure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution



set_option maxHeartbeats 600000 in
lemma surfaceSpectralMeasure_eq_resolvent_map {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN u =
      (scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u).map
        (fun r : spectrum ℝ (surfaceResolvent hN) => operatorParameter (r : ℝ)) := by
  rw [surfaceSpectralMeasure, operatorScalarMeasure, realScalarMeasure,
    Measure.map_map operatorParameter_measurable measurable_subtype_coe]
  rfl

set_option maxHeartbeats 600000 in
theorem surfaceSpectralMeasure_projection {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u) = (surfaceSpectralMeasure hN u).restrict B := by
  rw [surfaceSpectralMeasure_eq_resolvent_map, surfaceSpectralMeasure_eq_resolvent_map,
    surfaceSpectralProjection_eq_resolvent_projection, scalarMeasure_spectralProjection]
  exact (Measure.restrict_map (operatorParameter_measurable.comp measurable_subtype_coe) hB).symm

set_option maxHeartbeats 600000 in
theorem surfaceSpectralMeasure_projection_ae {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) :
    ∀ᵐ r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u), r ∈ B := by
  rw [surfaceSpectralMeasure_projection]
  exact ae_restrict_mem hB

set_option maxHeartbeats 600000 in
theorem surfaceSpectralMeasure_fixed_projection_ae {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B)
    (u : Lp ℂ 2 (quotientArea N)) (hu : surfaceSpectralProjection hN B hB u = u) :
    ∀ᵐ r ∂surfaceSpectralMeasure hN u, r ∈ B := by
  have hh := surfaceSpectralMeasure_projection_ae hN B hB u
  rw [hu] at hh
  exact hh

set_option maxHeartbeats 600000 in
theorem bandScalarMeasure_fixed_projection_ae {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (u : Lp ℂ 2 (quotientArea N))
    (hu : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u = u)
    (B : Set ℝ) (hB : MeasurableSet B) (hBu : surfaceSpectralProjection hN B hB u = u) :
    ∀ᵐ (r : spectrum ℝ (surfaceBorelCalculus hN (spectralBandMoment T)))
      ∂scalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u, (r : ℝ) ∈ B := by
  have hh : ∀ᵐ r ∂realScalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM u, r ∈ B := by
    rw [surface_band_realScalarMeasure hN T u hu hM]
    exact surfaceSpectralMeasure_fixed_projection_ae hN B hB u hBu
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hh

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/BandIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution


set_option maxHeartbeats 1600000 in
theorem integral_band_scalarMeasure_projection {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus hN (spectralBandMoment T)))
    (B : Set ℝ) (hB : MeasurableSet B) (hBT : B ⊆ Icc 0 T)
    (u : Lp ℂ 2 (quotientArea N)) (w : ℝ → ℝ) (hw : StronglyMeasurable w) :
    (∫ r, w (r : ℝ) ∂scalarMeasure (surfaceBorelCalculus hN (spectralBandMoment T)) hM
      (surfaceSpectralProjection hN B hB u)) = ∫ r in B, w r ∂surfaceSpectralMeasure hN u := by
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let v := surfaceSpectralProjection hN B hB u
  have hband : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc v = v := by
    have hh := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
      (surfaceSpectralProjection_inter hN (Icc 0 T) B measurableSet_Icc hB).symm
    simpa only [inter_eq_right.mpr hBT, mul_apply_eq_comp] using hh
  have hmeasure : realScalarMeasure M hM v = surfaceSpectralMeasure hN v :=
    surface_band_realScalarMeasure hN T v hband hM
  calc
    _ = ∫ r, w r ∂realScalarMeasure M hM v := by
      rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := w) measurable_subtype_coe hw]
    _ = ∫ r, w r ∂surfaceSpectralMeasure hN v := by rw [hmeasure]
    _ = _ := by
      change (∫ r, w r ∂surfaceSpectralMeasure hN (surfaceSpectralProjection hN B hB u)) = _
      rw [surfaceSpectralMeasure_projection]

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/RegularWeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

def regularSurfaceWeight (r : ℝ) : ℝ := 1 / Real.cosh (Real.pi * Real.sqrt (r - 1 / 4))

lemma regularSurfaceWeight_continuous : Continuous regularSurfaceWeight := by
  apply Continuous.div continuous_const (by fun_prop)
  intro r
  exact (Real.cosh_pos _).ne'

lemma regularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ regularSurfaceWeight r := by unfold regularSurfaceWeight; positivity

lemma regularSurfaceWeight_le_one (r : ℝ) : regularSurfaceWeight r ≤ 1 :=
  (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/DecayingWeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory

def decayingRegularSurfaceWeight (r : ℝ) : ℝ :=
  regularSurfaceWeight r / (1 + Real.sqrt (r - 1 / 4)) ^ 4

lemma decayingRegularSurfaceWeight_nonneg (r : ℝ) : 0 ≤ decayingRegularSurfaceWeight r :=
  div_nonneg (regularSurfaceWeight_nonneg r) (by positivity)

lemma decayingRegularSurfaceWeight_continuous : Continuous decayingRegularSurfaceWeight := by
  apply regularSurfaceWeight_continuous.div (by fun_prop)
  intro r
  positivity

lemma decayingRegularSurfaceWeight_le (r : ℝ) : decayingRegularSurfaceWeight r ≤ regularSurfaceWeight r := by
  have hs := Real.sqrt_nonneg (r - 1 / 4)
  have hp : (1 : ℝ) ≤ (1 + Real.sqrt (r - 1 / 4)) ^ 4 := one_le_pow₀ (by linarith)
  unfold decayingRegularSurfaceWeight
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [regularSurfaceWeight_nonneg r]

lemma decayingRegularSurfaceWeight_high {r : ℝ} (j : ℕ)
    (hj : (j : ℝ) ≤ Real.sqrt (r - 1 / 4)) :
    decayingRegularSurfaceWeight r ≤ (1 / (1 + (j : ℝ)) ^ 4) * regularSurfaceWeight r := by
  have hp : (1 + (j : ℝ)) ^ 4 ≤ (1 + Real.sqrt (r - 1 / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have hrec := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 + (j : ℝ)) ^ 4) hp
  have hh := mul_le_mul_of_nonneg_right hrec (regularSurfaceWeight_nonneg r)
  simpa only [decayingRegularSurfaceWeight, div_eq_mul_inv, one_mul, mul_comm] using hh

lemma integrable_regularSurfaceWeight (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable regularSurfaceWeight μ := by
  apply Integrable.of_bound regularSurfaceWeight_continuous.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (regularSurfaceWeight_nonneg r)]
    exact regularSurfaceWeight_le_one r)

lemma integrable_decayingRegularSurfaceWeight (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable decayingRegularSurfaceWeight μ := by
  apply Integrable.of_bound decayingRegularSurfaceWeight_continuous.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (decayingRegularSurfaceWeight_nonneg r)]
    exact (decayingRegularSurfaceWeight_le r).trans (regularSurfaceWeight_le_one r))

def unitWindowBudget (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)

lemma unitWindowBudget_coefficient (j : ℕ) :
    (1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) ≤ 4 * unitWindowBudget j := by
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : 0 < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j : ℝ) + 2 := by positivity
  have ht : unitWindowBudget j = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    unfold unitWindowBudget
    field_simp
    ring
  rw [ht]
  have he : (1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2)) =
      (1 + ((j : ℝ) + 1 / 2)) / ((j : ℝ) + 1) ^ 4 := by ring
  rw [he, mul_one_div]
  apply (div_le_div_iff₀ (pow_pos h1 4) (mul_pos h1 h2)).mpr
  nlinarith [pow_nonneg hj 3, pow_nonneg hj 4]

lemma sum_unitWindowBudget (K : ℕ) :
    (∑ j ∈ Finset.range K, unitWindowBudget j) = 1 - 1 / ((K : ℝ) + 1) := by
  induction K with
  | zero => norm_num [unitWindowBudget]
  | succ K hK =>
    rw [Finset.sum_range_succ, hK]
    simp only [unitWindowBudget, Nat.cast_add, Nat.cast_one]
    ring

lemma sum_unitWindowBudget_le_one (K : ℕ) : (∑ j ∈ Finset.range K, unitWindowBudget j) ≤ 1 := by
  rw [sum_unitWindowBudget]
  have hh : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
  linarith

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/CoreCover.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff

noncomputable section

def HasHeightCover (N : ℕ) (F : UpperHalfPlane → ℂ) : Prop :=
  ∃ a A : ℝ, 0 < a ∧ ∀ z, F z ≠ 0 → ∃ δ : CongruenceSubgroup.Gamma0 N,
    a ≤ (δ.val • z).im ∧ (δ.val • z).im ≤ A

def heightCoverSubmodule {u v : ℕ} (w : Data u v) (hu : 0 < u) : Submodule ℂ (smoothL2Domain (u * v)) where
  carrier := {F | HasHeightCover (u * v) (fun z => F.val (w.element hu • z))} ; add_mem' := by
    rintro F G ⟨a, A, ha, hF⟩ ⟨b, B, hb, hG⟩
    refine ⟨min a b, max A B, lt_min ha hb, ?_⟩
    intro z hz
    change F.val (w.element hu • z) + G.val (w.element hu • z) ≠ 0 at hz
    by_cases hFz : F.val (w.element hu • z) = 0
    · have hGz : G.val (w.element hu • z) ≠ 0 := by
        simpa only [hFz, zero_add] using hz
      obtain ⟨δ, hδ⟩ := hG z hGz
      exact ⟨δ, (min_le_right _ _).trans hδ.1, hδ.2.trans (le_max_right _ _)⟩
    · obtain ⟨δ, hδ⟩ := hF z hFz
      exact ⟨δ, (min_le_left _ _).trans hδ.1, hδ.2.trans (le_max_left _ _)⟩
  zero_mem' := by
    refine ⟨1, 1, zero_lt_one, ?_⟩
    intro z hz
    exact False.elim (hz rfl)
  smul_mem' := by
    rintro c F ⟨a, A, ha, hF⟩
    refine ⟨a, A, ha, ?_⟩
    intro z hz
    change c • F.val (w.element hu • z) ≠ 0 at hz
    exact hF z (right_ne_zero_of_smul hz)

def heightCoverPairs {u v : ℕ} (w : Data u v) (hu : 0 < u) : Submodule ℂ
    (Lp ℂ 2 (quotientArea (u * v)) × Lp ℂ 2 (quotientArea (u * v))) where
  carrier := {p | ∃ F : smoothL2Domain (u * v), p.1 = smoothL2Embedding (u * v) F ∧
    F ∈ heightCoverSubmodule w hu} ; add_mem' := by
    rintro p q ⟨F, hF, hFc⟩ ⟨G, hG, hGc⟩
    exact ⟨F + G, by simp only [Prod.fst_add, map_add, hF, hG], (heightCoverSubmodule w hu).add_mem hFc hGc⟩
  zero_mem' := ⟨0, (map_zero _).symm, (heightCoverSubmodule w hu).zero_mem⟩
  smul_mem' := by
    rintro c p ⟨F, hF, hFc⟩
    exact ⟨c • F, by simp only [Prod.smul_fst, map_smul, hF],
      (heightCoverSubmodule w hu).smul_mem c hFc⟩

lemma poincareCoreGraph_le_heightCoverPairs {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v) :
    poincareCoreGraph (Nat.mul_pos hu hv) ≤ heightCoverPairs w hu := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  refine ⟨poincareSmoothL2 (Nat.mul_pos hu hv) n hφ hb hcut, rfl, ?_⟩
  exact exists_transported_height_slab w hu n hb hcut

lemma coreSmooth_hasHeightCover {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)
    (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    HasHeightCover (u * v) (fun z => (FormJet.coreSmooth (Nat.mul_pos hu hv) x).val (w.element hu • z)) := by
  have hp : ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x,
      (surfacePositiveCore (Nat.mul_pos hu hv)).coreOperator x) ∈ poincareCoreGraph (Nat.mul_pos hu hv) :=
    poincareCoreOperator_mem_graph (Nat.mul_pos hu hv) x
  obtain ⟨F, hF, hcover⟩ := poincareCoreGraph_le_heightCoverPairs w hu hv hp
  have he : F = FormJet.coreSmooth (Nat.mul_pos hu hv) x := by
    apply smoothL2Embedding_injective (u * v)
    exact hF.symm.trans (FormJet.coreSmooth_embedding (Nat.mul_pos hu hv) x).symm
  change HasHeightCover (u * v) (fun z => F.val (w.element hu • z)) at hcover
  simpa only [he] using hcover

lemma exists_denominator_of_heightCover {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hcover : HasHeightCover N F.val) :
    ∃ (χ : ℝ → ℝ) (a A : ℝ), ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ 0 < a ∧
      (∀ y, χ y ≠ 0 → a ≤ y ∧ y ≤ A) ∧
      ∀ z, F.val z ≠ 0 → 1 ≤ (series N 0 (fun y => (χ y : ℂ)) z).re := by
  obtain ⟨a, A, ha, hcover⟩ := hcover
  obtain ⟨χ, hχ, hχpos, hχcut, hχone⟩ := exists_real_height_cutoff (A := A) ha
  refine ⟨χ, a / 4, 2 * max A a, hχ, hχpos, by positivity, hχcut, ?_⟩
  intro z hz
  obtain ⟨δ, hδ⟩ := hcover z hz
  have hh := zeroMode_series_re_ge hN hχpos (by positivity : 0 < a / 4)
    (fun y hy => (hχcut y hy).1) (δ.val • z)
  rw [hχone _ hδ.1 hδ.2, series_invariant] at hh
  exact hh

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Form.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

@[simp] lemma unitary_inverse_apply (f : Lp ℂ 2 (quotientArea (u * v))) :
    unitary w.inverse hu f = (unitary w hu).symm f := by
  rw [unitary_apply_def, unitary_symm_apply_def]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving w.inverse hu),
    Lp.coeFn_compMeasurePreserving f (surfaceEquiv_symm_measurePreserving w hu)] with q hq hq'
  exact hq.trans ((congrArg f (surfaceEquiv_inverse_apply w hu q)).trans hq'.symm)

lemma integral_energy_smoothPullback (F : smoothL2Domain (u * v))
    (hI : IntegrableOn (dirichletDensity F.val F.val) (congruenceDomain (u * v))) :
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (smoothPullback w hu F).val z) =
      ∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy F.val z := by
  have hIt := (integrable_dirichlet_smoothPullback_iff w hu F F).mpr hI
  have he := congrArg Complex.re (integral_dirichlet_smoothPullback w hu F F)
  change RCLike.re (∫ z in congruenceDomain (u * v),
    dirichletDensity (smoothPullback w hu F).val (smoothPullback w hu F).val z) =
      RCLike.re (∫ z in congruenceDomain (u * v), dirichletDensity F.val F.val z) at he
  rw [← integral_re hIt, ← integral_re hI] at he
  exact he

lemma exists_coreFormTransport (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    ∃ q : SurfaceFormDomain (Nat.mul_pos hu hv),
      (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q =
        unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) ∧ ‖q‖ = ‖x‖ := by
  let F := FormJet.coreSmooth (Nat.mul_pos hu hv) x
  let TF := smoothPullback w hu F
  have hcover : HasHeightCover (u * v) TF.val := coreSmooth_hasHeightCover w hu hv x
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ :=
    exists_denominator_of_heightCover (Nat.mul_pos hu hv) TF hcover
  obtain ⟨hE, q, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator
    (Nat.mul_pos hu hv) TF hχ ha hχcut hχcover
  have hI := ((FormJet.coreSmooth_spec (Nat.mul_pos hu hv) x).2 F).1
  have henergy := integral_energy_smoothPullback w hu F hI
  have hvalue : (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) := by
    rw [hj]
    change smoothL2Embedding (u * v) (smoothPullback w hu F) = _
    rw [smoothL2Embedding_smoothPullback]
    exact congrArg (unitary w hu) (FormJet.coreSmooth_embedding (Nat.mul_pos hu hv) x)
  refine ⟨q, hvalue, ?_⟩
  change ‖q‖ ^ 2 = ‖smoothL2Embedding (u * v) (smoothPullback w hu F)‖ ^ 2 +
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (smoothPullback w hu F).val z) at hn
  rw [smoothL2Embedding_smoothPullback, unitary_norm, henergy] at hn
  change ‖q‖ ^ 2 = ‖smoothL2Embedding (u * v) (FormJet.coreSmooth (Nat.mul_pos hu hv) x)‖ ^ 2 +
    (∫ z in congruenceDomain (u * v), PeriodizationEnergy.energy (FormJet.coreSmooth (Nat.mul_pos hu hv) x).val z) at hn
  rw [← FormJet.coreSmooth_norm_sq (Nat.mul_pos hu hv) x] at hn
  nlinarith [norm_nonneg q, norm_nonneg x]

def coreFormTransportValue (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    SurfaceFormDomain (Nat.mul_pos hu hv) := (exists_coreFormTransport w hu hv x).choose

lemma coreFormTransportValue_spec (x : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (coreFormTransportValue w hu hv x) =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).coreInclusion x) ∧
      ‖coreFormTransportValue w hu hv x‖ = ‖x‖ :=
  (exists_coreFormTransport w hu hv x).choose_spec

def coreFormTransport : (surfacePositiveCore (Nat.mul_pos hu hv)).FormCore →ₗᵢ[ℂ]
    SurfaceFormDomain (Nat.mul_pos hu hv) where
  toFun := coreFormTransportValue w hu hv
  map_add' x y := by
    apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
    simp only [map_add, (coreFormTransportValue_spec w hu hv _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
    simp only [map_smul, (coreFormTransportValue_spec w hu hv _).1, RingHom.id_apply]
  norm_map' x := (coreFormTransportValue_spec w hu hv x).2

def formTransport : SurfaceFormDomain (Nat.mul_pos hu hv) →ₗᵢ[ℂ] SurfaceFormDomain (Nat.mul_pos hu hv) :=
  (coreFormTransport w hu hv).fromCompletion

lemma formTransport_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formTransport w hu hv q) =
      unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.continuous.comp
      (formTransport w hu hv).continuous) ((unitary w hu).continuous.comp
        (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((coreFormTransport w hu hv).fromCompletion (x : SurfaceFormDomain (Nat.mul_pos hu hv))) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (coreFormTransportValue w hu hv x) =
      unitary w hu ((surfacePositiveCore (Nat.mul_pos hu hv)).inclusion (x : SurfaceFormDomain (Nat.mul_pos hu hv)))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreFormTransportValue_spec w hu hv x).1

lemma formTransport_inverse (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    formTransport w.inverse hu hv (formTransport w hu hv q) = q := by
  apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
  rw [formTransport_value, formTransport_value, unitary_inverse_apply, LinearIsometryEquiv.symm_apply_apply]

lemma formTransport_inverse' (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    formTransport w hu hv (formTransport w.inverse hu hv q) = q := by
  apply (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).injective
  rw [formTransport_value, formTransport_value, unitary_inverse_apply, LinearIsometryEquiv.apply_symm_apply]

def formUnitary : SurfaceFormDomain (Nat.mul_pos hu hv) ≃ₗᵢ[ℂ] SurfaceFormDomain (Nat.mul_pos hu hv) where
  toLinearMap := (formTransport w hu hv).toLinearMap
  invFun := formTransport w.inverse hu hv
  left_inv := formTransport_inverse w hu hv
  right_inv := formTransport_inverse' w hu hv
  norm_map' := (formTransport w hu hv).norm_map

lemma formUnitary_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formUnitary w hu hv q) =
      unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) :=
  formTransport_value w hu hv q

lemma formUnitary_inner_left (q r : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    inner ℂ (formUnitary w hu hv q) r = inner ℂ q ((formUnitary w hu hv).symm r) :=
  (formUnitary w hu hv).inner_map_eq_flip q r

lemma formUnitary_symm_value (q : SurfaceFormDomain (Nat.mul_pos hu hv)) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j ((formUnitary w hu hv).symm q) =
      (unitary w hu).symm ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) := by
  change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j (formTransport w.inverse hu hv q) = _
  simpa only [unitary_inverse_apply] using! formTransport_value w.inverse hu hv q

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Resolvent.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

lemma inclusion_adjoint_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint (unitary w hu f) =
      formUnitary w hu hv ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f) := by
  apply ext_inner_right ℂ
  intro q
  calc
    _ = inner ℂ (unitary w hu f) ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ f ((unitary w hu).symm ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j q)) :=
      unitary_inner_left w hu f _
    _ = inner ℂ f ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j ((formUnitary w hu hv).symm q)) :=
      congrArg (fun t => inner ℂ f t) (formUnitary_symm_value w hu hv q).symm
    _ = inner ℂ ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f) ((formUnitary w hu hv).symm q) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := (formUnitary_inner_left w hu hv _ q).symm

lemma surfaceResolvent_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu f) =
      unitary w hu (surfaceResolvent (Nat.mul_pos hu hv) f) := by
  change (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint (unitary w hu f)) =
    unitary w hu ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
      ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j.adjoint f))
  exact (congrArg (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).j
    (inclusion_adjoint_unitary w hu hv f)).trans (formUnitary_value w hu hv _)

def unitaryOperator : Lp ℂ 2 (quotientArea (u * v)) →L[ℂ] Lp ℂ 2 (quotientArea (u * v)) :=
  (unitary w hu).toContinuousLinearEquiv.toContinuousLinearMap

lemma surfaceResolvent_commute_unitaryOperator :
    Commute (surfaceResolvent (Nat.mul_pos hu hv)) (unitaryOperator w hu) := by
  apply ContinuousLinearMap.ext
  intro f
  exact surfaceResolvent_unitary w hu hv f

lemma unitary_mem_surfaceLaplacian_domain (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    unitary w hu f.val ∈ (surfaceLaplacian (Nat.mul_pos hu hv)).domain := by
  change ∃ g, surfaceResolvent (Nat.mul_pos hu hv) g = unitary w hu f.val
  obtain ⟨g, hg⟩ := f.property
  refine ⟨unitary w hu g, ?_⟩
  rw [surfaceResolvent_unitary w hu hv]
  exact congrArg (unitary w hu) hg

lemma surfaceLaplacian_unitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    surfaceLaplacian (Nat.mul_pos hu hv) ⟨unitary w hu f.val,
      unitary_mem_surfaceLaplacian_domain w hu hv f⟩ =
        unitary w hu (surfaceLaplacian (Nat.mul_pos hu hv) f) := by
  rcases f with ⟨f, g, rfl⟩
  have hU : (⟨unitary w hu (surfaceResolvent (Nat.mul_pos hu hv) g),
      unitary_mem_surfaceLaplacian_domain w hu hv
        ⟨surfaceResolvent (Nat.mul_pos hu hv) g, ⟨g, rfl⟩⟩⟩ :
        (surfaceLaplacian (Nat.mul_pos hu hv)).domain) =
      ⟨surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g), ⟨unitary w hu g, rfl⟩⟩ :=
    Subtype.ext (surfaceResolvent_unitary w hu hv g).symm
  calc
    _ = surfaceLaplacian (Nat.mul_pos hu hv)
        ⟨surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g), ⟨unitary w hu g, rfl⟩⟩ :=
      congrArg (fun q : (surfaceLaplacian (Nat.mul_pos hu hv)).domain =>
        surfaceLaplacian (Nat.mul_pos hu hv) q) hU
    _ = unitary w hu g - surfaceResolvent (Nat.mul_pos hu hv) (unitary w hu g) :=
      (surfaceEnergyEmbedding (Nat.mul_pos hu hv)).operator_resolvent _
    _ = unitary w hu (g - surfaceResolvent (Nat.mul_pos hu hv) g) := by
      rw [map_sub, surfaceResolvent_unitary w hu hv]
    _ = _ := congrArg (unitary w hu) ((surfaceEnergyEmbedding (Nat.mul_pos hu hv)).operator_resolvent g).symm

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Spectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer SpectralResolution

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

lemma surfaceBorelCalculus_unitary (b : BoundedBorelFunction ℝ)
    (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceBorelCalculus (Nat.mul_pos hu hv) b (unitary w hu f) =
      unitary w hu (surfaceBorelCalculus (Nat.mul_pos hu hv) b f) :=
  KuznetsovRadial.surfaceBorelCalculus_commuting (Nat.mul_pos hu hv) (unitaryOperator w hu)
    (surfaceResolvent_commute_unitaryOperator w hu hv) b f

lemma surfaceSpectralProjection_unitary (B : Set ℝ) (hB : MeasurableSet B)
    (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceSpectralProjection (Nat.mul_pos hu hv) B hB (unitary w hu f) =
      unitary w hu (surfaceSpectralProjection (Nat.mul_pos hu hv) B hB f) :=
  KuznetsovRadial.surfaceSpectralProjection_commuting (Nat.mul_pos hu hv) (unitaryOperator w hu)
    (surfaceResolvent_commute_unitaryOperator w hu hv) B hB f

def domainUnitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) :
    (surfaceLaplacian (Nat.mul_pos hu hv)).domain :=
  ⟨unitary w hu f.val, unitary_mem_surfaceLaplacian_domain w hu hv f⟩

lemma surfaceEigenvector_unitary (f : (surfaceLaplacian (Nat.mul_pos hu hv)).domain) (r : ℂ)
    (heig : surfaceLaplacian (Nat.mul_pos hu hv) f = r • f.val) :
    surfaceLaplacian (Nat.mul_pos hu hv) (domainUnitary w hu hv f) = r • (domainUnitary w hu hv f).val := by
  calc
    _ = unitary w hu (surfaceLaplacian (Nat.mul_pos hu hv) f) := surfaceLaplacian_unitary w hu hv f
    _ = unitary w hu (r • f.val) := congrArg (unitary w hu) heig
    _ = _ := (unitary w hu).map_smul r f.val

lemma surfaceSpectralMeasure_unitary (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceSpectralMeasure (Nat.mul_pos hu hv) (unitary w hu f) =
      surfaceSpectralMeasure (Nat.mul_pos hu hv) f := by
  apply Measure.ext
  intro B hB
  have hpair := surfaceSpectralProjection_inner (Nat.mul_pos hu hv) B hB (unitary w hu f)
  rw [surfaceSpectralProjection_unitary w hu hv, unitary_inner,
    surfaceSpectralProjection_inner] at hpair
  have he := Complex.ofReal_injective hpair
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he.symm

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/SpectralProbe/CuspBandMeasure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution


variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u) (hv : 0 < v)

lemma band_scalarMeasure_unitary (T : ℝ)
    (hM : IsSelfAdjoint (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)))
    (f : Lp ℂ 2 (quotientArea (u * v)))
    (hf : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc f = f) :
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM
      (CuspTransport.unitary w hu f) =
    scalarMeasure (surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)) hM f := by
  let M := surfaceBorelCalculus (Nat.mul_pos hu hv) (spectralBandMoment T)
  apply (MeasurableEmbedding.subtype_coe (spectrum.isCompact M).isClosed.measurableSet).map_injective
  change realScalarMeasure M hM (CuspTransport.unitary w hu f) = realScalarMeasure M hM f
  have hband : surfaceSpectralProjection (Nat.mul_pos hu hv) (Icc 0 T) measurableSet_Icc
      (CuspTransport.unitary w hu f) = CuspTransport.unitary w hu f := by
    rw [CuspTransport.surfaceSpectralProjection_unitary w hu hv, hf]
  rw [surface_band_realScalarMeasure (Nat.mul_pos hu hv) T _ hband hM,
    surface_band_realScalarMeasure (Nat.mul_pos hu hv) T _ hf hM,
    CuspTransport.surfaceSpectralMeasure_unitary w hu hv]

end
end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/KuznetsovRadial/BandRieszRestriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter MaassPoincare
open scoped Topology


lemma surface_band_projection_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 U) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hsubset : Icc (0 : ℝ) T ⊆ Icc 0 U := fun _ hr => ⟨hr.1, hr.2.trans hTU⟩
  have hh := SpectralProbe.surfaceSpectralProjection_mul_of_subset hN
    (Icc 0 T) (Icc 0 U) measurableSet_Icc measurableSet_Icc hsubset
  have hd := congrArg star hh
  simp only [star_mul,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.star_eq,
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 U) measurableSet_Icc).isSelfAdjoint.star_eq] at hd
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A u)
    hd

lemma bandFourier_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) y =
      bandFourier hN T n u y := by
  have he : bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] bandFourier hN T n u := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [bandFourier_rep hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u),
      bandFourier_rep hN T n u] with t ht hs ht0
    rw [surface_band_projection_nested hN hTU] at ht
    exact (ht ht0).symm.trans (hs ht0)
  exact Measure.eqOn_open_of_ae_eq he isOpen_Ioi
    (bandFourier_contDiff hN U n _).continuousOn (bandFourier_contDiff hN T n u).continuousOn hy

lemma deriv_bandFourier_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u)) y =
      deriv (bandFourier hN T n u) y := by
  have he : bandFourier hN U n (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =ᶠ[𝓝 y]
      bandFourier hN T n u := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact bandFourier_nested hN hTU n u ht
  exact he.deriv_eq

theorem bandRadialVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN U n y) =
      bandRadialVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialVector hN U n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialVector hN U n y)) u =
    inner ℂ (bandRadialVector hN U n y) (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialVector_inner hN U n hy, bandRadialVector_inner hN T n hy,
    bandFourier_nested hN hTU n u hy]

theorem bandRadialDerivativeVector_nested {N : ℕ} (hN : 0 < N) {T U : ℝ} (hTU : T ≤ U) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc (bandRadialDerivativeVector hN U n y) =
      bandRadialDerivativeVector hN T n y := by
  apply ext_inner_right ℂ
  intro u
  have hh := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isSelfAdjoint.isSymmetric
    (bandRadialDerivativeVector hN U n y) u
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
    (bandRadialDerivativeVector hN U n y)) u = inner ℂ (bandRadialDerivativeVector hN U n y)
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) at hh
  rw [hh, bandRadialDerivativeVector_inner hN U n hy, bandRadialDerivativeVector_inner hN T n hy,
    deriv_bandFourier_nested hN hTU n u hy]

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/SpectralGap/Hecke/CompactCover.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer CuspTransport
open scoped MatrixGroups Pointwise

noncomputable section


lemma compact_positive_height_bounds {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ b B : ℝ, 0 < b ∧ ∀ z ∈ K, b ≤ z.im ∧ z.im ≤ B := by
  by_cases hne : K.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨B, hB⟩ := hK.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
    exact ⟨u.im, B, u.im_pos, fun z hz => ⟨hmin hz, hB ⟨z, hz, rfl⟩⟩⟩
  · exact ⟨1, 1, by norm_num, fun z hz => False.elim (hne ⟨z, hz⟩)⟩

theorem heightCover_change_level {N M : ℕ} (hM : 0 < M) {F : UpperHalfPlane → ℂ}
    (hF : HasHeightCover N F) : HasHeightCover M F := by
  obtain ⟨a, A, ha, hcover⟩ := hF
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset M)
  let K := ⋃ q : CongruenceCoset M, q.out • heightBox a A
  have hK : IsCompact K := isCompact_iUnion (fun q : CongruenceCoset M => (isCompact_heightBox ha A).smul q.out)
  obtain ⟨b, B, hb, hbounds⟩ := compact_positive_height_bounds hK
  refine ⟨b, B, hb, fun z hz => ?_⟩
  obtain ⟨δ, hδ⟩ := hcover z hz
  let w := δ.val • z
  let k : ℤ := -⌊w.re⌋
  let γ : SL(2, ℤ) := ModularGroup.T ^ k * δ.val
  have hγ : γ • z ∈ heightBox a A := by
    change (ModularGroup.T ^ k * δ.val) • z ∈ heightBox a A
    rw [mul_smul, UpperHalfPlane.modular_T_zpow_smul]
    change (k : ℝ) +ᵥ w ∈ heightBox a A
    change ((k : ℝ) +ᵥ w).re ∈ Icc (0 : ℝ) 1 ∧ ((k : ℝ) +ᵥ w).im ∈ Icc a A
    rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
    refine ⟨⟨?_, ?_⟩, hδ⟩
    · dsimp only [k]
      rw [Int.cast_neg]
      linarith [Int.floor_le w.re]
    · dsimp only [k]
      rw [Int.cast_neg]
      linarith [Int.lt_floor_add_one w.re]
  let q : CongruenceCoset M := congruenceClass (effectiveProjection γ)⁻¹
  have hmem : q.out * effectiveProjection γ ∈ effectiveGamma0 M := by
    have hh := QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq q))
    have hi := (effectiveGamma0 M).inv_mem hh
    simpa only [q, mul_inv_rev, inv_inv] using hi
  let h : effectiveGamma0 M := ⟨q.out * effectiveProjection γ, hmem⟩
  obtain ⟨η, hη⟩ := gammaEffectiveProjection_surjective M h
  refine ⟨η, hbounds _ ?_⟩
  apply mem_iUnion.mpr
  refine ⟨q, γ • z, hγ, ?_⟩
  have he := congrArg (fun t : effectiveGamma0 M => t • z) hη
  simpa only [gammaEffectiveProjection_smul, h, Subgroup.mk_smul, mul_smul,
    effectiveProjection_smul] using he.symm

def identityNormalizer (N : ℕ) : Data 1 N :=
  { a := 1, b := 0, c := 0, d := 1, bezout := by simp }

lemma identityNormalizer_element (N : ℕ) : (identityNormalizer N).element zero_lt_one = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Data.element, Data.matrix, Data.integralMatrix, identityNormalizer]

lemma normalizer_core_heightCover {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (x : (surfacePositiveCore hLp).FormCore) :
    HasHeightCover L (fun z => (FormJet.coreSmooth hLp x).val (w.element ha • z)) := by
  subst L
  exact CuspTransport.coreSmooth_hasHeightCover w ha hb x

lemma coreSmooth_heightCover {N : ℕ} (hN : 0 < N) (x : (surfacePositiveCore hN).FormCore) :
    HasHeightCover N (FormJet.coreSmooth hN x).val := by
  have hh := normalizer_core_heightCover (identityNormalizer N) zero_lt_one hN (Nat.one_mul N) hN x
  simpa only [identityNormalizer_element, one_smul] using hh

end

end Erdos287.SpectralGap.Hecke
end
end

