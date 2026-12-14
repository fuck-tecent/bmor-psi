import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack26

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 27 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
-/

-- Source: Erdos287/SpectralGap/FullFormRellich.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section


def allCuspFormUnitImage {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  (surfaceEnergyEmbedding hN).j '' {v | v ∈ allCuspFormSpace hN ∧ ‖v‖ ≤ 1}

set_option maxHeartbeats 800000 in

theorem isCompact_closure_allCuspFormUnitImage {N : ℕ} (hN : 0 < N) :
    IsCompact (closure (allCuspFormUnitImage hN)) := by
  have htb : TotallyBounded (surfaceDomainInclusion N '' allCuspFormUnitImage hN) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    let B0 := 2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) * (1 + Real.pi)
    let G0 := 2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi)
    have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
    have hG0 : 0 ≤ G0 := by dsimp [G0]; positivity
    let η := min 1 (Real.sqrt (ε ^ 2 / (16 * (B0 + 1))))
    have hηpos : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hηone : η ≤ 1 := min_le_left _ _
    have hηsq : η ^ 2 ≤ ε ^ 2 / (16 * (B0 + 1)) := by
      have hl := min_le_right (1 : ℝ) (Real.sqrt (ε ^ 2 / (16 * (B0 + 1))))
      have hs := Real.sq_sqrt (show 0 ≤ ε ^ 2 / (16 * (B0 + 1)) by positivity)
      dsimp only [η]
      nlinarith [Real.sqrt_nonneg (ε ^ 2 / (16 * (B0 + 1)))]
    have hηbudget : (2 + 2 * B0) * η ^ 2 ≤ ε ^ 2 / 8 := by
      have hh := mul_le_mul_of_nonneg_left hηsq (show 0 ≤ 16 * (B0 + 1) by positivity)
      rw [mul_div_cancel₀ _ (show 16 * (B0 + 1) ≠ 0 by positivity)] at hh
      nlinarith
    obtain ⟨H, hH1, hHsmall⟩ := exists_nat_inverse_square_lt
      (show 0 ≤ G0 * 4 by positivity) (show 0 < ε ^ 2 / 16 by positivity)
    have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hcore := isCompact_congruenceCore hN (H : ℝ)
    obtain ⟨b, B, hb, hbB, J, hcover⟩ := compact_subset_finite_cuspBoxes hcore
    let S := (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) * 4
    have hS : 0 ≤ S := by dsimp [S]; positivity
    obtain ⟨K, hK1, hKsmall⟩ := exists_nat_inverse_square_lt hS
      (show 0 < ε ^ 2 / 16 by positivity)
    have hKpos : 0 < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK1)
    let Q : Set (BoundedContinuousFunction UpperHalfPlane ℂ) := closure {g |
      ∃ F : smoothL2Domain N, g = clippedPartialSum F (horizontalCutoff K) hb hbB.le ∧
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 ∧
        IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
        (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4}
    have hQ : IsCompact Q := isCompact_closure_clippedPartialSum hN
      (horizontalCutoff K) hb hbB (by norm_num) (by norm_num)
    let A := domainCoreApproximation hN (congruenceCore N H) hcore.measurableSet
    refine ⟨A '' Q, hQ.image A.continuous, ?_⟩
    rintro _ ⟨u, ⟨v, ⟨hv, hvnorm⟩, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v hηpos
    have hwnorm : ‖w‖ < 2 := by
      have ht := dist_triangle (w : SurfaceFormDomain hN) v 0
      rw [dist_zero_right, dist_zero_right, dist_comm (w : SurfaceFormDomain hN) v,
        UniformSpace.Completion.norm_coe] at ht
      linarith
    let F := FormJet.coreSmooth hN w
    have hE := FormJet.coreSmooth_energy hN w
    have hvalue : smoothL2Embedding N F = (surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN) := by
      rw [FormJet.coreSmooth_embedding]
      exact ((surfacePositiveCore hN).inclusion_coe w).symm
    have hd : ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ < η := by
      rw [hvalue, ← map_sub]
      apply ((surfaceEnergyEmbedding hN).norm_le _).trans_lt
      simpa only [dist_eq_norm, norm_sub_rev] using hw
    have hn := FormJet.coreSmooth_norm_sq hN w
    rw [smoothL2Embedding_norm_sq_integral] at hn
    have hm0 : 0 ≤ ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      integral_nonneg (PeriodizationEnergy.energy_nonneg _)
    have hmass : (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 := by
      change ‖w‖ ^ 2 = _ + _ at hn
      nlinarith [norm_nonneg w]
    have henergy : (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4 := by
      change ‖w‖ ^ 2 = _ + _ at hn
      nlinarith [norm_nonneg w]
    let g := clippedPartialSum F (horizontalCutoff K) hb hbB.le
    refine ⟨A g, ⟨g, subset_closure ⟨F, rfl, hmass, hE, henergy⟩, rfl⟩, ?_⟩
    have hlocal : (K : ℝ) ^ 2 * (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S :=
      (smooth_compact_fourier_tail_le hN F hE hcore hb hbB.le J hcover K).trans
        (mul_le_mul_of_nonneg_left henergy (by positivity))
    have hlocal' : (∫ z in congruenceCore N H, ‖F.val z - g z‖ ^ 2) ≤ S / (K : ℝ) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hKpos)).mpr
      nlinarith
    have htail : (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
        B0 * η ^ 2 + (G0 * 4) / (H : ℝ) ^ 2 := by
      have hh := global_tail_integral_le_defect_inverse_square hN F hE hv hHreal
      change _ ≤ B0 * ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ ^ 2 +
        (G0 / (H : ℝ) ^ 2) * _ at hh
      apply hh.trans
      have hdsq : ‖smoothL2Embedding N F - (surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd.le 2
      convert add_le_add (mul_le_mul_of_nonneg_left hdsq hB0)
        (mul_le_mul_of_nonneg_left henergy (show 0 ≤ G0 / (H : ℝ) ^ 2 by positivity)) using 1 <;> ring
    have herr := (domainCoreApproximation_error_le hN F hcore g).trans (add_le_add hlocal' htail)
    change ‖domainValue F - A g‖ ^ 2 ≤ _ at herr
    have hdf : ‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ < η := by
      rw [← surfaceDomainInclusion_smooth, ← map_sub, (surfaceDomainInclusion N).norm_map,
        norm_sub_rev]
      exact hd
    have hdf2 := pow_le_pow_left₀ (norm_nonneg _ ) hdf.le 2
    have htriangle := norm_add_le
      (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F)
      (domainValue F - A g)
    rw [sub_add_sub_cancel] at htriangle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    rw [dist_eq_norm]
    nlinarith [sq_nonneg (‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ -
      ‖domainValue F - A g‖), norm_nonneg
      (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - A g)]
  have ht : TotallyBounded (allCuspFormUnitImage hN) :=
    (totallyBounded_image_iff (surfaceDomainInclusion N).isometry.isUniformInducing).mp htb
  exact ht.closure.isCompact_of_isClosed isClosed_closure

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspCompactOperator.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section


def allCuspFormInclusion {N : ℕ} (hN : 0 < N) :
    allCuspFormSpace hN →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfaceEnergyEmbedding hN).j.domRestrict (allCuspFormSpace hN)

theorem allCuspFormInclusion_isCompactOperator {N : ℕ} (hN : 0 < N) :
    IsCompactOperator (allCuspFormInclusion hN) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (allCuspFormInclusion hN).toLinearMap (by norm_num : (0 : ℝ) < 1)).mpr
  have he : (allCuspFormInclusion hN) '' Metric.closedBall 0 1 = allCuspFormUnitImage hN := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hn : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
      exact ⟨v.val, ⟨v.property, by simpa only [Submodule.norm_coe] using hn⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hn⟩, rfl⟩
      exact ⟨⟨v, hv⟩, by simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm] using hn, rfl⟩
  change IsCompact (closure ((allCuspFormInclusion hN) '' Metric.closedBall 0 1))
  rw [he]
  exact isCompact_closure_allCuspFormUnitImage hN

def cuspResolventInputSpace {N : ℕ} (hN : 0 < N) : Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (allCuspSurfaceSpace hN).comap (surfaceResolvent hN).toLinearMap

def cuspResolventAdjointLift {N : ℕ} (hN : 0 < N) :
    cuspResolventInputSpace hN →L[ℂ] allCuspFormSpace hN :=
  ((surfaceEnergyEmbedding hN).j.adjoint.domRestrict (cuspResolventInputSpace hN)).codRestrict
    (allCuspFormSpace hN) (fun u => u.property)

theorem surfaceResolvent_cuspInput_isCompactOperator {N : ℕ} (hN : 0 < N) :
    IsCompactOperator ((surfaceResolvent hN).domRestrict (cuspResolventInputSpace hN)) :=
  (allCuspFormInclusion_isCompactOperator hN).comp_clm (cuspResolventAdjointLift hN)

def allCuspResolventEigenSpace {N : ℕ} (hN : 0 < N) (c : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓ Module.End.eigenspace (surfaceResolvent hN).toLinearMap c

lemma allCuspResolventEigenSpace_isClosed {N : ℕ} (hN : 0 < N) (c : ℂ) :
    IsClosed (allCuspResolventEigenSpace hN c : Set (Lp ℂ 2 (quotientArea N))) :=
  (allCuspSurfaceSpace_isClosed hN).inter ((surfaceResolvent hN).isClosed_eigenspace c)

theorem finiteDimensional_allCuspResolventEigenSpace {N : ℕ} (hN : 0 < N)
    {c : ℂ} (hc : c ≠ 0) : FiniteDimensional ℂ (allCuspResolventEigenSpace hN c) := by
  let S := allCuspResolventEigenSpace hN c
  have hS : ∀ u : S, surfaceResolvent hN u.val = c • u.val :=
    fun u => Module.End.mem_eigenspace_iff.mp u.property.2
  let i : S →L[ℂ] cuspResolventInputSpace hN :=
    S.subtypeL.codRestrict (cuspResolventInputSpace hN) (fun u => by
      change surfaceResolvent hN u.val ∈ allCuspSurfaceSpace hN
      rw [hS u]
      exact (allCuspSurfaceSpace hN).smul_mem c u.property.1)
  have hcompact : IsCompactOperator (fun u : S => c⁻¹ • surfaceResolvent hN u.val) :=
    ((surfaceResolvent_cuspInput_isCompactOperator hN).comp_clm i).smul c⁻¹
  have hmem : ∀ u : S, c⁻¹ • surfaceResolvent hN u.val ∈ S := by
    intro u
    rw [hS, inv_smul_smul₀ hc]
    exact u.property
  have ht := hcompact.codRestrict hmem (allCuspResolventEigenSpace_isClosed hN c)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  convert ht using 1
  funext u
  apply Subtype.ext
  change u.val = c⁻¹ • surfaceResolvent hN u.val
  rw [hS u, inv_smul_smul₀ hc]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspEigenMultiplicity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section


lemma surfaceEigenvector_resolvent {N : ℕ} (hN : 0 < N) {lam : ℂ} (hlam : lam + 1 ≠ 0)
    (u : (surfaceLaplacian hN).domain)
    (he : surfaceLaplacian hN u = lam • u.val) :
    surfaceResolvent hN u.val = (lam + 1)⁻¹ • u.val := by
  have hc := (surfaceEnergyEmbedding hN).operator_coordinates u
  change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at hc
  have hsum : lam • u.val + u.val = (lam + 1) • u.val := by rw [add_smul, one_smul]
  rw [he, hsum, map_smul] at hc
  have hh := congrArg (fun v => (lam + 1)⁻¹ • v) hc
  rw [inv_smul_smul₀ hlam] at hh
  exact hh

def allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓ (surfaceLaplacian hN).graph.comap
    ((LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _).prod
      (lam • (LinearMap.id : Lp ℂ 2 (quotientArea N) →ₗ[ℂ] _)))

lemma allCuspLaplacianEigenSpace_le_resolvent {N : ℕ} (hN : 0 < N) {lam : ℂ}
    (hlam : lam + 1 ≠ 0) :
    allCuspLaplacianEigenSpace hN lam ≤ allCuspResolventEigenSpace hN (lam + 1)⁻¹ := by
  intro u hu
  refine ⟨hu.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
  have hg : (u, lam • u) ∈ (surfaceLaplacian hN).graph := hu.2
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨u, hd⟩ = lam • u :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  exact surfaceEigenvector_resolvent hN hlam ⟨u, hd⟩ he

theorem finiteDimensional_allCuspLaplacianEigenSpace {N : ℕ} (hN : 0 < N)
    (lam : ℝ) (hlam : 0 ≤ lam) : FiniteDimensional ℂ (allCuspLaplacianEigenSpace hN (lam : ℂ)) := by
  have hne : (lam : ℂ) + 1 ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  letI := finiteDimensional_allCuspResolventEigenSpace hN (inv_ne_zero hne)
  exact Submodule.finiteDimensional_of_le (allCuspLaplacianEigenSpace_le_resolvent hN hne)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/BoundedSpectralFinite.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare KuznetsovRadial

noncomputable section


def surfaceBandFormLift {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] SurfaceFormDomain hN :=
  (surfaceEnergyEmbedding hN).j.adjoint.comp
    (surfaceBorelCalculus hN (spectralBandMoment T) +
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc)

lemma surfaceBandFormLift_value {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T u) =
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have hg := surface_packet_graph hN (spectralBand T) (spectralBandMoment T)
    (spectralBandMoment_eq T) u
  rw [surfaceBorelCalculus_band] at hg
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he := ((LinearPMap.image_iff hd).mpr hg).symm
  have hc := (surfaceEnergyEmbedding hN).operator_coordinates ⟨_, hd⟩
  change surfaceResolvent hN (surfaceLaplacian hN ⟨_, hd⟩ +
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) = _ at hc
  rw [he] at hc
  exact hc

def allCuspBoundedSpectralSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  allCuspSurfaceSpace hN ⊓
    (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc -
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (quotientArea N))).ker

lemma allCuspBoundedSpectralSpace_isClosed {N : ℕ} (hN : 0 < N) (T : ℝ) :
    IsClosed (allCuspBoundedSpectralSpace hN T : Set (Lp ℂ 2 (quotientArea N))) :=
  (allCuspSurfaceSpace_isClosed hN).inter (ContinuousLinearMap.isClosed_ker _)

theorem finiteDimensional_allCuspBoundedSpectralSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    FiniteDimensional ℂ (allCuspBoundedSpectralSpace hN T) := by
  let S := allCuspBoundedSpectralSpace hN T
  have hfix (u : S) : surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val = u.val := by
    have hu := u.property.2
    change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u.val - u.val = 0 at hu
    exact sub_eq_zero.mp hu
  let L : S →L[ℂ] allCuspFormSpace hN :=
    ((surfaceBandFormLift hN T).domRestrict S).codRestrict (allCuspFormSpace hN) (fun u => by
      change (surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T u.val) ∈ allCuspSurfaceSpace hN
      rw [surfaceBandFormLift_value, hfix]
      exact u.property.1)
  have hcompact : IsCompactOperator (fun u : S => u.val) := by
    have ht := (allCuspFormInclusion_isCompactOperator hN).comp_clm L
    convert ht using 1
    funext u
    exact (surfaceBandFormLift_value hN T u.val).trans (hfix u) |>.symm
  have hi := hcompact.codRestrict (fun u : S => u.property)
    (allCuspBoundedSpectralSpace_isClosed hN T)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  exact hi

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/TauCetiPort/Smooth/InverseMoment/BandEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution SpectralGap


lemma surfaceBandFormLift_energy {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    ‖surfaceBandFormLift hN T x‖ ^ 2 -
      ‖(surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T x)‖ ^ 2 =
      (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  let D := surfaceEnergyEmbedding hN
  let P := surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
  let M := surfaceBorelCalculus hN (spectralBandMoment T)
  let v := surfaceBandFormLift hN T x
  have hv : D.j v = P x := surfaceBandFormLift_value hN T x
  have hi := D.j.adjoint_inner_left v (M x + P x)
  change inner ℂ v v = inner ℂ (M x + P x) (D.j v) at hi
  rw [hv, inner_add_left] at hi
  have hp := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
    measurableSet_Icc).isSelfAdjoint.isSymmetric x (M x)
  change inner ℂ (P x) (M x) = inner ℂ x (P (M x)) at hp
  rw [show P (M x) = M x from surface_band_firstMoment_projection hN T x] at hp
  have hr : (inner ℂ (M x) (P x)).re = (inner ℂ x (M x)).re := by
    rw [show (inner ℂ (M x) (P x)).re = (inner ℂ (P x) (M x)).re from
      (by simpa only [RCLike.re_eq_complex_re] using (inner_re_symm (𝕜 := ℂ) (M x) (P x))), hp]
  change ‖v‖ ^ 2 - ‖D.j v‖ ^ 2 = _
  rw [hv, norm_sq_eq_re_inner (𝕜 := ℂ) v,
    norm_sq_eq_re_inner (𝕜 := ℂ) (P x), hi, RCLike.re_eq_complex_re, Complex.add_re, hr]
  ring

lemma surfaceBandMoment_energy_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    0 ≤ (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  rw [← surfaceBandFormLift_energy]
  have h := (surfaceEnergyEmbedding hN).norm_le (surfaceBandFormLift hN T x)
  nlinarith [norm_nonneg ((surfaceEnergyEmbedding hN).j (surfaceBandFormLift hN T x)),
    norm_nonneg (surfaceBandFormLift hN T x)]

lemma surfaceBandMoment_spectrum_nonneg {N : ℕ} (hN : 0 < N) (T : ℝ) :
    ∀ t ∈ spectrum ℝ (surfaceBorelCalculus hN (spectralBandMoment T)), 0 ≤ t := by
  have hp : (surfaceBorelCalculus hN (spectralBandMoment T)).IsPositive := by
    apply ContinuousLinearMap.isPositive_def'.mpr
    refine ⟨boundedBorelCalculus_isSelfAdjoint _ _ _, fun x => ?_⟩
    change 0 ≤ RCLike.re (inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) x) x)
    rw [RCLike.re_eq_complex_re]
    rw [show (inner ℂ (surfaceBorelCalculus hN (spectralBandMoment T) x) x).re =
      (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re from (by simpa only [RCLike.re_eq_complex_re] using (inner_re_symm (𝕜 := ℂ) (surfaceBorelCalculus hN (spectralBandMoment T) x) x))]
    exact surfaceBandMoment_energy_nonneg hN T x
  exact SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts

theorem exists_band_poincare_energy_bound {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : n ≠ 0)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T (x : Lp ℂ 2 (quotientArea N)),
      ‖inner ℂ x (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (poincareL2 hN n hφ hb hcut))‖ ^ 2 ≤
      C * (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re := by
  obtain ⟨C, hC, hc⟩ := exists_form_poincare_pairing_bound hN hn hφ hb hbB hcut
  refine ⟨C, hC, fun T x => ?_⟩
  have h := hc (surfaceBandFormLift hN T x)
  rw [surfaceBandFormLift_energy, surfaceBandFormLift_value] at h
  have hp := (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
    measurableSet_Icc).isSelfAdjoint.isSymmetric x (poincareL2 hN n hφ hb hcut)
  change inner ℂ (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x) _ = _ at hp
  rwa [hp] at h

end Erdos287.TauCetiPort.Smooth
end
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/Band.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap KuznetsovRadial TauCetiPort.Smooth

noncomputable section


def surfaceBandSpace {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc -
    ContinuousLinearMap.id ℂ (Lp ℂ 2 (quotientArea N))).ker

lemma mem_surfaceBandSpace_iff {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    x ∈ surfaceBandSpace hN T ↔
      surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x = x := by
  change _ - x = 0 ↔ _
  exact sub_eq_zero

lemma surfaceBandSpace_isClosed {N : ℕ} (hN : 0 < N) (T : ℝ) :
    IsClosed (surfaceBandSpace hN T : Set (Lp ℂ 2 (quotientArea N))) :=
  ContinuousLinearMap.isClosed_ker _

lemma surfaceSpectralProjection_mem_bandSpace {N : ℕ} (hN : 0 < N) (T : ℝ)
    (x : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc x ∈ surfaceBandSpace hN T := by
  apply (mem_surfaceBandSpace_iff hN T _).mpr
  exact congrArg (fun A : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => A x)
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T)
      measurableSet_Icc).isIdempotentElem

lemma surfaceBandMoment_energy_le {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : Lp ℂ 2 (quotientArea N)) :
    (inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)).re ≤ T * ‖x‖ ^ 2 := by
  have hM : ‖surfaceBorelCalculus hN (spectralBandMoment T) x‖ ≤ T * ‖x‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs, abs_of_nonneg hT] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) x
  calc
    _ ≤ ‖inner ℂ x (surfaceBorelCalculus hN (spectralBandMoment T) x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖surfaceBorelCalculus hN (spectralBandMoment T) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (T * ‖x‖) := mul_le_mul_of_nonneg_left hM (norm_nonneg _)
    _ = T * ‖x‖ ^ 2 := by ring

lemma surfaceBandFormLift_energy_le {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : surfaceBandSpace hN T) :
    ‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2 ≤ T * ‖x.val‖ ^ 2 := by
  have hfix := (mem_surfaceBandSpace_iff hN T x.val).mp x.property
  simpa only [surfaceBandFormLift_value, hfix] using
    (surfaceBandFormLift_energy hN T x.val).trans_le (surfaceBandMoment_energy_le hN hT x.val)

lemma surfaceBandFormLift_absorb {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    (x : surfaceBandSpace hN T) {C m : ℝ}
    (hcoercive : ‖x.val‖ ^ 2 ≤
      4 * (‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2) + C * m) :
    (1 - 4 * T) * ‖x.val‖ ^ 2 ≤ C * m := by
  have he := surfaceBandFormLift_energy_le hN hT x
  nlinarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/Finite.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section


theorem finiteDimensional_surfaceBandSpace {N : ℕ} (hN : 0 < N) {T : ℝ}
    (hT0 : 0 ≤ T) (hT : T < 1 / 4) : FiniteDimensional ℂ (surfaceBandSpace hN T) := by
  let S := surfaceBandSpace hN T
  letI : CompleteSpace S := (surfaceBandSpace_isClosed hN T).completeSpace_coe
  let K := congruenceCore N (4 : ℝ)
  let L : S →L[ℂ] SurfaceFormDomain hN := (surfaceBandFormLift hN T).domRestrict S
  let R := (surfaceFormCoreRestriction hN K (isCompact_congruenceCore hN 4).measurableSet).comp L
  have hR : IsCompactOperator R :=
    (surfaceFormCoreRestriction_isCompactOperator hN (isCompact_congruenceCore hN 4)).comp_clm L
  have hδ : 0 < 1 - 4 * T := by linarith
  let A := Real.sqrt (6 / (1 - 4 * T))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = 6 / (1 - 4 * T) := Real.sq_sqrt (by positivity)
  apply finiteDimensional_of_compact_control R hR hA
  intro x
  have hfix := (mem_surfaceBandSpace_iff hN T x.val).mp x.property
  have hh := surfaceForm_hardy hN (surfaceBandFormLift hN T x.val)
  rw [surfaceBandFormLift_value, hfix] at hh
  have hcoercive : ‖x.val‖ ^ 2 ≤
      4 * (‖surfaceBandFormLift hN T x.val‖ ^ 2 - ‖x.val‖ ^ 2) + 6 * ‖R x‖ ^ 2 := hh
  have habsorb := surfaceBandFormLift_absorb hN hT0 x hcoercive
  have hsq : ‖x‖ ^ 2 ≤ (A * ‖R x‖) ^ 2 := by
    calc
      _ ≤ (6 * ‖R x‖ ^ 2) / (1 - 4 * T) := (le_div_iff₀ hδ).mpr (by
        simpa only [Submodule.norm_coe, mul_comm] using habsorb)
      _ = _ := by rw [mul_pow, hAsq]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp hsq

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section
end
end

-- Source: Erdos287/SpectralGap/CuspTestGraph.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section


lemma coreSmooth_laplacian_representative {N : ℕ} (hN : 0 < N)
    (w : (surfacePositiveCore hN).FormCore) :
    ∃ H : smoothL2Domain N, (surfacePositiveCore hN).coreOperator w = smoothL2Embedding N H ∧
      H.val = hyperbolicLaplacian (FormJet.coreSmooth hN w).val := by
  have ha := poincareCoreGraph_le_actual hN (poincareCoreOperator_mem_graph hN w)
  obtain ⟨F, H, he, hH⟩ := ha
  have hF : F = FormJet.coreSmooth hN w := by
    apply smoothL2Embedding_injective N
    exact (congrArg Prod.fst he).symm.trans (FormJet.coreSmooth_embedding hN w).symm
  refine ⟨H, congrArg Prod.snd he, ?_⟩
  simpa only [hF] using hH

set_option maxHeartbeats 400000 in

theorem compactCuspHeightTest_laplacian_graph {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a) :
    (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b),
      cuspHeightTest hN g hb (laplacianHeight 0 φ)
        (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
          (fun y hy => laplacianHeight_support 0 φ hcut hy) b)) ∈ (surfaceLaplacian hN).graph := by
  obtain ⟨P, hE, v, heP, hv, hjet⟩ := compactCuspHeightTest_exists_smoothForm hN g hφ ha hcut hb hba
  rw [← heP]
  apply surface_graph_of_smoothForm_core_pairing hN P hE v (hv.trans heP.symm) hjet
  intro w
  obtain ⟨H, heH, hH⟩ := coreSmooth_laplacian_representative hN w
  rw [heP, heH, inner_compactCuspHeightTest_smooth hN g hφ ha hcut hb hba H]
  rw [← FormJet.coreSmooth_embedding hN w,
    inner_compactCuspHeightTest_smooth hN g (laplacianHeight_contDiff 0 hφ) ha
      (fun y hy => laplacianHeight_support 0 φ hcut hy) hb hba]
  have he : modularCuspChart hN H g = hyperbolicLaplacian
      (modularCuspChart hN (FormJet.coreSmooth hN w) g) := by
    funext z
    rw [modularCuspChart_laplacian]
    exact congrFun hH (g • (widthDilation hN • z))
  rw [he]
  exact (periodic_zeroMode_height_green
    (modularCuspChart_coordinateSmooth hN (FormJet.coreSmooth hN w) g)
    (modularCuspChart_periodic hN (FormJet.coreSmooth hN w) g) hφ ha hcut).symm

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspShiftedTests.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section


lemma inner_compactCuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a)
    (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  rw [inner_cuspHeightTest]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun y hy => hb.trans_le hy)
  intro y hy
  have hφ0 : φ y = 0 := by
    by_contra hn
    exact hy.2 (hba.trans (hcut y hn).1)
  simp only [hφ0, zero_mul, smul_zero]

def CuspShiftedTestEquation {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) : Prop :=
  ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (a A : ℝ) (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A),
    inner ℂ u (cuspHeightTest hN g (half_pos ha) (laplacianHeight 0 φ)
      (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
        (fun y hy => laplacianHeight_support 0 φ hcut hy) (a / 2))) =
      -inner ℂ u (cuspHeightTest hN g (half_pos ha) φ
        (compactHeight_memLp_strip hφ.continuous ha hcut (a / 2)))

theorem surfaceResolvent_cuspShiftedTest {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ allCuspSurfaceSpace hN) (g : SL(2, ℤ)) :
    CuspShiftedTestEquation hN g (surfaceResolvent hN f) := by
  intro φ hφ a A ha hcut
  have hba : a / 2 ≤ a := by linarith
  let Q := cuspHeightTest hN g (half_pos ha) φ (compactHeight_memLp_strip hφ.continuous ha hcut (a / 2))
  let QL := cuspHeightTest hN g (half_pos ha) (laplacianHeight 0 φ)
    (compactHeight_memLp_strip (laplacianHeight_contDiff 0 hφ).continuous ha
      (fun y hy => laplacianHeight_support 0 φ hcut hy) (a / 2))
  have hg : (Q, QL) ∈ (surfaceLaplacian hN).graph :=
    compactCuspHeightTest_laplacian_graph hN g hφ ha hcut (half_pos ha) hba
  have hp := LinearPMap.mem_domain_of_mem_graph hg
  let p : (surfaceLaplacian hN).domain := ⟨Q, hp⟩
  let u : (surfaceLaplacian hN).domain := ⟨surfaceResolvent hN f, ⟨f, rfl⟩⟩
  have hAu : surfaceLaplacian hN u = f - surfaceResolvent hN f :=
    (surfaceEnergyEmbedding hN).operator_resolvent f
  have hAp : surfaceLaplacian hN p = QL := ((LinearPMap.image_iff hp).mpr hg).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint u p
  change inner ℂ (surfaceLaplacian hN u) Q = inner ℂ (surfaceResolvent hN f) (surfaceLaplacian hN p) at hh
  rw [hAu, hAp, inner_sub_left] at hh
  have hfQ : inner ℂ f Q = 0 := by
    rw [allCuspSurfaceSpace_eq_heightTests_orthogonal] at hf
    exact (Submodule.mem_orthogonal' _ _).mp hf _
      (Submodule.subset_span ⟨g, a / 2, half_pos ha, φ, hφ.continuous.measurable, _, rfl⟩)
  rw [hfQ, zero_sub] at hh
  exact hh.symm

lemma cusp_weakODE_conj_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
      conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  have hh := htest φ hφ b B hb hcut
  rw [inner_compactCuspHeightTest hN g (laplacianHeight_contDiff 0 hφ) hb
      (fun y hy => laplacianHeight_support 0 φ hcut hy) (half_pos hb) (by linarith),
    inner_compactCuspHeightTest hN g hφ hb hcut (half_pos hb) (by linarith)] at hh
  have hleft : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y))) =
      -(∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y *
        conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [laplacianHeight, Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, zero_sub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hy)]
  rw [hleft] at hh
  exact neg_injective hh

lemma cusp_weakODE_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y • heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) =
      ∫ y : ℝ, φ y • (((1 / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) := by
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ => (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hΦcut : ∀ y, (φ y : ℂ) ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hh := cusp_weakODE_conj_of_shifted_test hN g u htest hΦ hb hΦcut
  simp_rw [iteratedDeriv_two_ofReal hφ] at hh
  have hc := congrArg (starRingEnd ℂ) hh
  rw [← integral_conj, ← integral_conj] at hc
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  have hp : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y •
      heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) =
      ∫ y in Ioi (0 : ℝ), φ y • (((1 / y ^ 2 : ℝ) : ℂ) *
        heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y) := by
    simp only [Complex.real_smul]
    exact hc.trans (setIntegral_congr_fun measurableSet_Ioi (fun y _ => by ring))
  have hdercut : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy
    exact real_deriv_support_height_interval (deriv φ)
      (fun _ h => real_deriv_support_height_interval φ hcut h) hy
  rw [setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hdercut y (left_ne_zero_of_smul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => hcut y (left_ne_zero_of_smul hy))] at hp
  exact hp

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspShiftedClassification.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section

lemma exists_regular_of_cuspShifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y = (((1 / y ^ 2 : ℝ) : ℂ)) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  have hV : ContinuousOn (fun y : ℝ => ((1 / y ^ 2 : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuous_id.pow 2).continuousOn
        (fun y hy => pow_ne_zero _ (ne_of_gt hy)))
  obtain ⟨c, hc, hae, hode⟩ := exists_contDiff_two_rep_of_weak_ode
    (normalizedL2Cusp_fourier_locallyIntegrable hN g u 0) hV (fun φ hφ hcut => by
      obtain ⟨b, B, hb, hcut⟩ := hcut
      exact cusp_weakODE_of_shifted_test hN g u htest hφ hb hcut)
  refine ⟨c, hc, hae, hode, fun b hb => ?_⟩
  apply (normalizedL2Cusp_fourier_tail hN g u 0 hb).1.congr
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  rw [hy (hb.trans_le hyb)]

lemma normalizedCusp_coefficient_eq_zero_of_negative_power {N : ℕ} (hN : 0 < N)
    (g : SL(2, ℤ)) (u : Lp ℂ 2 (quotientArea N)) {a : ℝ} (ha : a < 0) (ρ : ℂ)
    (hρ : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y =
      ρ * ZeroMode.power a y) : ρ = 0 := by
  apply ZeroMode.coefficient_eq_zero_of_small_height_mass_bound ha ρ (Real.pi / N)
    ((N : ℝ) * ‖u‖ ^ 2)
  intro b hb
  have heq : (fun y : ℝ => ‖heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y / (y : ℂ)‖ ^ 2)
      =ᵐ[volume.restrict (Ici b)] (fun y => ‖ρ * ZeroMode.power a y / (y : ℂ)‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem measurableSet_Ici] with y hy hyb
    rw [hy (hb.trans_le hyb)]
  rw [← integral_congr_ae heq]
  convert (normalizedL2Cusp_fourier_tail hN g u 0 hb).2 using 1
  field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne', hb.ne']

theorem normalizedCusp_zeroMode_of_shifted_test {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    (u : Lp ℂ 2 (quotientArea N)) (htest : CuspShiftedTestEquation hN g u) :
    ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y = 0 := by
  obtain ⟨c, hc, hae, hode, htail⟩ := exists_regular_of_cuspShifted_test hN g u htest
  let s : ℝ := Real.sqrt (5 / 4)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 5 / 4 := Real.sq_sqrt (by norm_num)
  have hs : 1 / 2 < s := by nlinarith
  have hEuler : ∀ y, 0 < y → iteratedDeriv 2 c y =
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * c y) := by
    intro y hy
    rw [hode y hy, hs2]
    norm_num
  obtain ⟨ρ, hρ⟩ := ZeroMode.exists_decaying_power_of_contDiff hspos hc hEuler (htail 1 (by norm_num))
  have hmodel : ∀ᵐ y : ℝ, 0 < y → heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y =
      ρ * ZeroMode.power (1 / 2 - s) y := by
    filter_upwards [hae] with y hy hypos
    exact (hy hypos).trans (hρ y hypos)
  have hρ0 := normalizedCusp_coefficient_eq_zero_of_negative_power hN g u
    (by linarith : 1 / 2 - s < 0) ρ hmodel
  simpa only [hρ0, zero_mul] using hmodel

theorem surfaceResolvent_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ allCuspSurfaceSpace hN) :
    surfaceResolvent hN f ∈ allCuspSurfaceSpace hN := by
  rw [mem_allCuspSurfaceSpace_iff]
  intro g b
  apply stripLp_mem_cusp_of_zeroMean b.property
    (normalizedL2CuspLift_memLp hN g (surfaceResolvent hN f) b.property)
  have hz := normalizedCusp_zeroMode_of_shifted_test hN g (surfaceResolvent hN f)
    (surfaceResolvent_cuspShiftedTest hN f hf g)
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem measurableSet_Ici] with y hy hyb
  exact hy (b.property.trans_le hyb)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/AllCuspResolvent.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section


instance allCuspSurfaceSpace_completeSpace {N : ℕ} (hN : 0 < N) :
    CompleteSpace (allCuspSurfaceSpace hN) := (allCuspSurfaceSpace_isClosed hN).completeSpace_coe

lemma surfaceResolvent_mem_allCuspSurfaceSpace_orthogonal {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) (hf : f ∈ (allCuspSurfaceSpace hN)ᗮ) :
    surfaceResolvent hN f ∈ (allCuspSurfaceSpace hN)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change inner ℂ v ((surfaceEnergyEmbedding hN).resolvent f) = 0
  rw [← (surfaceEnergyEmbedding hN).resolvent_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (surfaceResolvent_mem_allCuspSurfaceSpace hN v hv) hf

def allCuspProjection {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (allCuspSurfaceSpace hN).starProjection

theorem allCuspProjection_surfaceResolvent {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) :
    allCuspProjection hN (surfaceResolvent hN f) = surfaceResolvent hN (allCuspProjection hN f) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (surfaceResolvent_mem_allCuspSurfaceSpace hN _ ((allCuspSurfaceSpace hN).starProjection_apply_mem f))
  simpa only [map_sub] using surfaceResolvent_mem_allCuspSurfaceSpace_orthogonal hN _
    ((allCuspSurfaceSpace hN).sub_starProjection_mem_orthogonal f)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspBandPackets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma surface_band_projection_idempotent {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
      (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u) =
        surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u := by
  have he := congrArg (fun S : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) => S u)
    (surfaceSpectralProjection_isStarProjection hN (Icc 0 T) measurableSet_Icc).isIdempotentElem.eq
  exact he

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspDiscreteSpectrum.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section


end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspFiniteBasis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare KuznetsovRadial SpectralResolution

noncomputable section


lemma surfaceBorelCalculus_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (f : BoundedBorelFunction ℝ) (u : Lp ℂ 2 (quotientArea N))
    (hu : u ∈ allCuspSurfaceSpace hN) : surfaceBorelCalculus hN f u ∈ allCuspSurfaceSpace hN := by
  have hcomm : Commute (surfaceResolvent hN) (allCuspProjection hN) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (allCuspProjection_surfaceResolvent hN v).symm
  have he := surfaceBorelCalculus_commuting hN (allCuspProjection hN) hcomm f u
  have hfix : allCuspProjection hN u = u := (allCuspSurfaceSpace hN).starProjection_eq_self_iff.mpr hu
  rw [hfix] at he
  rw [he]
  exact (allCuspSurfaceSpace hN).starProjection_apply_mem _

instance allCuspBoundedSpectralSpace_finiteDimensional {N : ℕ} (hN : 0 < N) (T : ℝ) :
    FiniteDimensional ℂ (allCuspBoundedSpectralSpace hN T) :=
  finiteDimensional_allCuspBoundedSpectralSpace hN T

def allCuspBandLaplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    allCuspBoundedSpectralSpace hN T →L[ℂ] allCuspBoundedSpectralSpace hN T :=
  ((surfaceBorelCalculus hN (spectralBandMoment T)).domRestrict
    (allCuspBoundedSpectralSpace hN T)).codRestrict (allCuspBoundedSpectralSpace hN T) (fun u => by
      refine ⟨surfaceBorelCalculus_mem_allCuspSurfaceSpace hN _ u.val u.property.1, ?_⟩
      change surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc
        (surfaceBorelCalculus hN (spectralBandMoment T) u.val) -
          surfaceBorelCalculus hN (spectralBandMoment T) u.val = 0
      rw [surface_band_firstMoment_projection, sub_self])

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FullBand/Basis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.FullBand

open MeasureTheory Set MaassPoincare MaassPoincare.SmallBandCompactness
open KuznetsovRadial SpectralResolution

noncomputable section


def packet {N : ℕ} (hN : 0 < N) (T : ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] surfaceBandSpace hN T :=
  (surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc).codRestrict
    (surfaceBandSpace hN T) (surfaceSpectralProjection_mem_bandSpace hN T)

def laplacian {N : ℕ} (hN : 0 < N) (T : ℝ) :
    surfaceBandSpace hN T →L[ℂ] surfaceBandSpace hN T :=
  ((surfaceBorelCalculus hN (spectralBandMoment T)).domRestrict
    (surfaceBandSpace hN T)).codRestrict (surfaceBandSpace hN T) (fun u => by
      apply (mem_surfaceBandSpace_iff hN T _).mpr
      exact surface_band_firstMoment_projection hN T u.val)

lemma laplacian_graph {N : ℕ} (hN : 0 < N) (T : ℝ) (u : surfaceBandSpace hN T) :
    (u.val, (laplacian hN T u).val) ∈ (surfaceLaplacian hN).graph := by
  have hg := surface_band_graph hN T u.val
  rw [(mem_surfaceBandSpace_iff hN T u.val).mp u.property] at hg
  exact hg

lemma laplacian_isSymmetric {N : ℕ} (hN : 0 < N) (T : ℝ) :
    (laplacian hN T).toLinearMap.IsSymmetric := by
  intro u v
  have hu := laplacian_graph hN T u
  have hv := laplacian_graph hN T v
  have hdu := LinearPMap.mem_domain_of_mem_graph hu
  have hdv := LinearPMap.mem_domain_of_mem_graph hv
  have hAu := ((LinearPMap.image_iff hdu).mpr hu).symm
  have hAv := ((LinearPMap.image_iff hdv).mpr hv).symm
  have hh := (surfaceEnergyEmbedding hN).operator_isFormalAdjoint ⟨u.val, hdu⟩ ⟨v.val, hdv⟩
  change inner ℂ (surfaceLaplacian hN ⟨u.val, hdu⟩) v.val =
    inner ℂ u.val (surfaceLaplacian hN ⟨v.val, hdv⟩) at hh
  rw [hAu, hAv] at hh
  exact hh

def eigenbasis {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4) :
    OrthonormalBasis (Fin (Module.finrank ℂ (surfaceBandSpace hN T))) ℂ
      (surfaceBandSpace hN T) := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  exact (laplacian_isSymmetric hN T).eigenvectorBasis rfl

def eigenvalues {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4) :
    Fin (Module.finrank ℂ (surfaceBandSpace hN T)) → ℝ := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  exact (laplacian_isSymmetric hN T).eigenvalues rfl

lemma eigenbasis_graph {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
    ((eigenbasis hN hT0 hT i).val,
      (eigenvalues hN hT0 hT i : ℂ) • (eigenbasis hN hT0 hT i).val) ∈
        (surfaceLaplacian hN).graph := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  have he := (laplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he.1)
  change (laplacian hN T (eigenbasis hN hT0 hT i)).val =
    (eigenvalues hN hT0 hT i : ℂ) • (eigenbasis hN hT0 hT i).val at hscalar
  have hg := laplacian_graph hN T (eigenbasis hN hT0 hT i)
  rw [hscalar] at hg
  exact hg

lemma eigenvalues_mem_Icc {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (i : Fin (Module.finrank ℂ (surfaceBandSpace hN T))) :
    eigenvalues hN hT0 hT i ∈ Icc 0 T := by
  letI := finiteDimensional_surfaceBandSpace hN hT0 hT
  let w := (eigenbasis hN hT0 hT i).val
  let lam := eigenvalues hN hT0 hT i
  have hn : ‖w‖ = 1 := (eigenbasis hN hT0 hT).norm_eq_one i
  have hg := eigenbasis_graph hN hT0 hT i
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨w, hd⟩ = (lam : ℂ) • w :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  have hnonneg := surfaceLaplacian_nonnegative hN ⟨w, hd⟩
  rw [he, inner_smul_left, inner_self_eq_norm_sq_to_K, hn] at hnonneg
  have h0 : 0 ≤ lam := by simpa using hnonneg
  have heB := (laplacian_isSymmetric hN T).hasEigenvector_eigenvectorBasis rfl i
  have hscalar := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp heB.1)
  change surfaceBorelCalculus hN (spectralBandMoment T) w = (lam : ℂ) • w at hscalar
  have hbound : ‖surfaceBorelCalculus hN (spectralBandMoment T) w‖ ≤ |T| * ‖w‖ := by
    simpa only [spectralBandMoment, Real.coe_nnabs] using
      surfaceBorelCalculus_norm_le hN (spectralBandMoment T) w
  rw [hscalar, norm_smul, Complex.norm_real, Real.norm_eq_abs, hn, mul_one, mul_one,
    abs_of_nonneg h0, abs_of_nonneg hT0] at hbound
  exact ⟨h0, hbound⟩

theorem finite_expansion {N : ℕ} (hN : 0 < N) {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1 / 4)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Icc 0 T) measurableSet_Icc u =
      ∑ i, ((eigenbasis hN hT0 hT).repr (packet hN T u) i) •
        (eigenbasis hN hT0 hT i).val := by
  have he := congrArg ((surfaceBandSpace hN T).subtype : _ →ₗ[ℂ] Lp ℂ 2 (quotientArea N))
    ((eigenbasis hN hT0 hT).sum_repr (packet hN T u))
  simp only [map_sum, map_smul] at he
  exact he.symm

end

end Erdos287.SpectralGap.FullBand
end
end

-- Source: Erdos287/SpectralGap/FullBand/SpectralAction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.FullBand

open MeasureTheory Set MaassPoincare SpectralResolution

noncomputable section

open scoped Classical

lemma resolvent_eigen_ae {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) (c : ℝ)
    (hu : R u = (c : ℂ) • u) :
    ∀ᵐ t : spectrum ℝ R ∂scalarMeasure R hR u, (t : ℝ) = c := by
  let idf : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  let cf : C(spectrum ℝ R, ℝ) := c • (1 : C(spectrum ℝ R, ℝ))
  have he : ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ idf =
      ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ cf := by
    apply (cyclicIsometry R hR u).injective
    rw [cyclicIsometry_continuous, cyclicIsometry_continuous]
    change cfcHom hR idf u = cfcHom hR (c • (1 : C(spectrum ℝ R, ℝ))) u
    rw [show cfcHom hR idf = R from cfcHom_id hR, map_smul, map_one]
    change R u = (c : ℂ) • u
    exact hu
  have heae := (Lp.ext_iff.mp he)
  filter_upwards [heae,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) idf,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) cf] with t ht hi hc
  rw [hi, hc] at ht
  simpa only [idf, cf, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using ht

lemma spectralProjection_eq_self_of_ae_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hae : ∀ᵐ t ∂scalarMeasure R hR u, t ∈ s) :
    spectralProjection R hR s hs u = u := by
  have hind : indicatorConstLp (μ := scalarMeasure R hR u)
      2 hs (measure_ne_top _ _) (1 : ℝ) =
      ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ)) := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
        (scalarMeasure R hR u) (1 : C(spectrum ℝ R, ℝ)), hae] with t hi hc ht
    rw [hi, hc]
    exact indicator_of_mem ht _
  change cyclicIsometry R hR u _ = u
  rw [hind, cyclicIsometry_continuous, map_one]
  rfl

lemma spectralProjection_eq_zero_of_ae_notMem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H)
    (hae : ∀ᵐ t ∂scalarMeasure R hR u, t ∉ s) :
    spectralProjection R hR s hs u = 0 := by
  have hind : indicatorConstLp (μ := scalarMeasure R hR u)
      2 hs (measure_ne_top _ _) (1 : ℝ) = 0 := by
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      Lp.coeFn_zero ℝ 2 (scalarMeasure R hR u), hae] with t hi hz ht
    rw [hi, hz]
    exact indicator_of_notMem ht _
  change cyclicIsometry R hR u _ = 0
  rw [hind, map_zero]

theorem projection_eigengraph {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : Lp ℂ 2 (quotientArea N))
    (hg : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph)
    (B : Set ℝ) (hB : MeasurableSet B) :
    surfaceSpectralProjection hN B hB u = if lam ∈ B then u else 0 := by
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  have hne : (lam : ℂ) + 1 ≠ 0 := by
    intro hh
    have hr := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  have heR := surfaceEigenvector_resolvent hN hne ⟨u, hd⟩ he
  have heRc : surfaceResolvent hN u = (((lam + 1)⁻¹ : ℝ) : ℂ) • u := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one] using heR
  have hae : ∀ᵐ t : spectrum ℝ (surfaceResolvent hN)
      ∂scalarMeasure (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN) u,
      operatorParameter (t : ℝ) = lam := by
    filter_upwards [resolvent_eigen_ae (surfaceResolvent hN)
      (surfaceResolvent_isSelfAdjoint hN) u (lam + 1)⁻¹ heRc] with t ht
    have ht' : (t : ℝ) = (lam + 1)⁻¹ := ht
    simp only [operatorParameter, ht', inv_inv, add_sub_cancel_right]
  change spectralProjection (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    {t | operatorParameter (t : ℝ) ∈ B} _ u = _
  split_ifs with hm
  · apply spectralProjection_eq_self_of_ae_mem
    filter_upwards [hae] with t ht
    rwa [ht]
  · apply spectralProjection_eq_zero_of_ae_notMem
    filter_upwards [hae] with t ht
    rwa [ht]

end

end Erdos287.SpectralGap.FullBand
end
end

-- Source: Erdos287/TauCetiPort/Hecke/Pairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory Set MaassPoincare SpectralGap
open scoped ComplexConjugate

noncomputable section

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/IntegerTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare SpectralGap
open scoped MatrixGroups ComplexConjugate

noncomputable section

lemma inverse_value_eq_of_class_eq {N M : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    {a b : effectiveGamma0 N}
    (he : (QuotientGroup.mk a : EffectiveLevelIndex N M) = QuotientGroup.mk b)
    (z : UpperHalfPlane) :
    F ((a : effectiveModular)⁻¹ • z) = F ((b : effectiveModular)⁻¹ • z) := by
  have hi : a⁻¹ * b ∈ (effectiveGamma0 M).subgroupOf (effectiveGamma0 N) := QuotientGroup.eq.mp he
  have hh := hinv ⟨(a⁻¹ * b : effectiveGamma0 N).val, hi⟩ ((b : effectiveModular)⁻¹ • z)
  simpa only [Subgroup.mk_smul, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul,
    smul_inv_smul] using hh

lemma integer_trace_term {N p : ℕ} (F : UpperHalfPlane → ℂ)
    (hinv : ∀ (h : effectiveGamma0 (N * p)) z, F (h • z) = F z)
    (q : LevelIndex N p) (z : UpperHalfPlane) :
    F ((((levelIndexEquiv N p q).out : effectiveGamma0 N) : effectiveModular)⁻¹ • z) =
      F ((q.out : SL(2, ℤ))⁻¹ • z) := by
  have he : (QuotientGroup.mk (gammaEffectiveProjection N q.out) :
      EffectiveLevelIndex N (N * p)) = QuotientGroup.mk (levelIndexEquiv N p q).out := by
    calc
      _ = levelIndexEquiv N p (QuotientGroup.mk q.out) := (levelIndexEquiv_mk N p q.out).symm
      _ = levelIndexEquiv N p q := congrArg _ (Quotient.out_eq q)
      _ = _ := (Quotient.out_eq _).symm
  calc
    _ = F (((gammaEffectiveProjection N q.out)⁻¹ : effectiveGamma0 N) • z) :=
      (inverse_value_eq_of_class_eq F hinv he z).symm
    _ = _ := congrArg F (by
      rw [← map_inv]
      exact gammaEffectiveProjection_smul q.out⁻¹ z)

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/PrimeCosets.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The integral comparison follows TauCeti's Gamma1.UpperTriCosets and
Gamma1.CoprimeCosets at eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap DoubleCoset
open scoped MatrixGroups Pointwise

noncomputable section

lemma integral_matrix_of_real_left_eq {p : ℕ} (hp : 0 < p)
    (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (p : ℤ)) (hB : B.det = (p : ℤ))
    (δ : SL(2, ℤ)) (he : realEmbedding δ * integralSL hp A hA = integralSL hp B hB) :
    (δ : Matrix (Fin 2) (Fin 2) ℤ) * A = B := by
  have hm := integralSL_matrix_eq hp B A hB hA 1 δ (by simpa using he.symm)
  simpa using hm.symm

lemma upperReal_coset_injective {N p : ℕ} (hp : 0 < p) :
    Function.Injective fun j : Fin p =>
      MulOpposite.op (upperReal hp (j : ℕ)) • (realGamma0 N : Set SL(2, ℝ)) := by
  letI : NeZero p := ⟨hp.ne'⟩
  intro j k h
  obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff (realGamma0 N)).mp h)
  have he : realEmbedding δ * upperReal hp (j : ℕ) = upperReal hp (k : ℕ) := by
    rw [hδ]
    group
  have hm := integral_matrix_of_real_left_eq hp (upperMatrix p (j : ℕ)) (upperMatrix p (k : ℕ))
    (det_upperMatrix p _) (det_upperMatrix p _) δ he
  have h00 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 0 0) hm
  have h01 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 0 1) hm
  simp [upperMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [h00, one_mul] at h01
  have hdvd : (p : ℤ) ∣ (k : ℕ) - (j : ℕ) :=
    ⟨δ 0 1, by linear_combination -h01⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hz
  have hval := congrArg ZMod.val (sub_eq_zero.mp hz)
  apply Fin.val_injective
  simpa only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt k.isLt] using hval.symm

lemma upperReal_coset_ne_dilation {N p : ℕ} (hp : 1 < p) (j : Fin p) :
    MulOpposite.op (upperReal (by omega : 0 < p) (j : ℕ)) • (realGamma0 N : Set SL(2, ℝ)) ≠
      MulOpposite.op (widthDilation (by omega : 0 < p)) • (realGamma0 N : Set SL(2, ℝ)) := by
  intro h
  have hp0 : 0 < p := by omega
  obtain ⟨δ, -, hδ⟩ := Subgroup.mem_map.mp ((rightCoset_eq_iff (realGamma0 N)).mp h)
  have he : realEmbedding δ * upperReal hp0 (j : ℕ) = widthDilation hp0 := by
    rw [hδ]
    group
  rw [← integralSL_diagMatrix hp0] at he
  have hm := integral_matrix_of_real_left_eq hp0 (upperMatrix p (j : ℕ)) (diagMatrix p)
    (det_upperMatrix p _) (det_diagMatrix p) δ he
  have h10 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 1 0) hm
  have h11 := congrArg (fun C : Matrix (Fin 2) (Fin 2) ℤ => C 1 1) hm
  simp [upperMatrix, diagMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h10 h11
  rw [h10, zero_mul, zero_add] at h11
  have hdvd : (p : ℤ) ∣ 1 := ⟨δ 1 1, by simpa [mul_comm] using h11.symm⟩
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) hdvd
  omega

theorem primeReal_coset_injective {N p : ℕ} (hp : p.Prime) :
    Function.Injective fun i : Option (Fin p) =>
      MulOpposite.op (primeReal hp.pos i) • (realGamma0 N : Set SL(2, ℝ)) := by
  rintro (_ | j) (_ | k) h
  · rfl
  · exact (upperReal_coset_ne_dilation hp.one_lt k h.symm).elim
  · exact (upperReal_coset_ne_dilation hp.one_lt j h).elim
  · exact congrArg some (upperReal_coset_injective hp.pos h)

theorem dilation_tsum_eq_prime_sum {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) (z : UpperHalfPlane) :
    ∑' q : LevelIndex N p, f (dilationRep hp.pos q • z) =
      f (widthDilation hp.pos • z) + ∑ j : Fin p, f (upperReal hp.pos (j : ℕ) • z) := by
  rw [dilation_tsum_eq_of_rightCosets hN hp.pos (primeReal hp.pos)
    (prime_doubleCoset_eq_iUnion hp hpN) (primeReal_coset_injective hp) f hf z]
  simp [primeReal, Fintype.sum_option]

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/PrimeAction.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

The residue permutation is adapted from TauCeti.Data.ZMod.FinEquiv at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open Matrix Matrix.SpecialLinearGroup CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

lemma coe_upperReal_smul {p : ℕ} (hp : 0 < p) (j : ℤ) (z : UpperHalfPlane) :
    ((upperReal hp j • z : UpperHalfPlane) : ℂ) = (z + j) / (p : ℂ) := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < p by exact_mod_cast hp)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [upperReal, integralSL_apply]
  norm_num [upperMatrix]
  push_cast
  field_simp [hs, hp0]

theorem upperReal_comp {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (i j : ℤ) (z : UpperHalfPlane) :
    upperReal hp i • (upperReal hq j • z) =
      upperReal (Nat.mul_pos hp hq) (j + (q : ℤ) * i) • z := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  apply UpperHalfPlane.ext
  simp only [coe_upperReal_smul, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp [hp0, hq0]
  ring

theorem dilation_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (z : UpperHalfPlane) :
    widthDilation hp • (widthDilation hq • z) = widthDilation hq • (widthDilation hp • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul]
  ring

lemma dilation_upper_translate {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (j k t : ℤ) (he : (p : ℤ) * j = k + (q : ℤ) * t) (z : UpperHalfPlane) :
    widthDilation hp • (upperReal hq j • z) =
      realEmbedding (ModularGroup.T ^ t) • (upperReal hq k • (widthDilation hp • z)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hc : (p : ℂ) * j = k + (q : ℂ) * t := by exact_mod_cast he
  apply UpperHalfPlane.ext
  simp only [coe_widthDilation_smul, coe_upperReal_smul, realEmbedding_smul,
    ModularGroup.coe_T_zpow_smul_eq]
  field_simp [hq0]
  linear_combination hc

open Fin.CommRing in
lemma finZModEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
  rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]

lemma finZModEquiv_symm_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (((ZMod.finEquiv n).symm z : Fin n) : ℕ) = z.val := by
  rw [← ZMod.val_natCast_of_lt ((ZMod.finEquiv n).symm z).isLt,
    ← finZModEquiv_apply, RingEquiv.apply_symm_apply]

def residueMulEquiv (q : ℕ) {p : ℕ} [NeZero q] (hpq : p.Coprime q) : Fin q ≃ Fin q :=
  (ZMod.finEquiv q).toEquiv.trans <|
    (Units.mulLeft (ZMod.unitOfCoprime p hpq)).trans (ZMod.finEquiv q).toEquiv.symm

lemma residueMulEquiv_val (q : ℕ) {p : ℕ} [NeZero q] (hpq : p.Coprime q) (j : Fin q) :
    (residueMulEquiv q hpq j : ℕ) = p * (j : ℕ) % q := by
  change (((ZMod.finEquiv q).symm ((ZMod.unitOfCoprime p hpq : ZMod q) *
    (ZMod.finEquiv q j)) : Fin q) : ℕ) = _
  rw [finZModEquiv_symm_val, finZModEquiv_apply, ZMod.coe_unitOfCoprime,
    ← Nat.cast_mul, ZMod.val_natCast]

def upperSum {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ j : Fin p, f (upperReal hp (j : ℕ) • z)

def dilationFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  f (widthDilation hp • z)

theorem upperSum_dilationFunction {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    upperSum hq (dilationFunction hp f) = dilationFunction hp (upperSum hq f) := by
  letI : NeZero q := ⟨hq.ne'⟩
  funext z
  change (∑ j : Fin q, f (widthDilation hp • (upperReal hq (j : ℕ) • z))) =
    ∑ j : Fin q, f (upperReal hq (j : ℕ) • (widthDilation hp • z))
  calc
    _ = ∑ j : Fin q, f (upperReal hq (residueMulEquiv q hpq j : ℕ) •
        (widthDilation hp • z)) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (p : ℤ) * (j : ℕ) = (residueMulEquiv q hpq j : ℕ) +
          (q : ℤ) * ((p * (j : ℕ)) / q : ℕ) := by
        rw [residueMulEquiv_val]
        exact_mod_cast (Nat.mod_add_div (p * (j : ℕ)) q).symm
      rw [dilation_upper_translate hp hq (j : ℕ) (residueMulEquiv q hpq j : ℕ)
        ((p * (j : ℕ)) / q : ℕ) he z]
      exact hf _ _
    _ = _ := (residueMulEquiv q hpq).sum_comp (fun j : Fin q =>
      f (upperReal hq (j : ℕ) • (widthDilation hp • z)))

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/PrimeCommutativity.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

theorem upperSum_comp_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : UpperHalfPlane → ℂ) :
    upperSum hq (upperSum hp f) = fun z =>
      ∑ k : Fin (p * q), f (upperReal (Nat.mul_pos hp hq) (k : ℕ) • z) := by
  funext z
  calc
    _ = ∑ i : Fin p, ∑ j : Fin q, f (upperReal hp (i : ℕ) • (upperReal hq (j : ℕ) • z)) := by
      simp only [upperSum]
      exact Finset.sum_comm
    _ = ∑ t : Fin p × Fin q,
        f (upperReal (Nat.mul_pos hp hq) (finProdFinEquiv t : ℕ) • z) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [upperReal_comp hp hq]
      change f (upperReal (Nat.mul_pos hp hq) ((j : ℕ) + (q : ℤ) * (i : ℕ)) • z) =
        f (upperReal (Nat.mul_pos hp hq) (((j : ℕ) + q * (i : ℕ) : ℕ) : ℤ) • z)
      push_cast
      rfl
    _ = _ := finProdFinEquiv.sum_comp (fun k : Fin (p * q) =>
      f (upperReal (Nat.mul_pos hp hq) (k : ℕ) • z))

theorem upperSum_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (f : UpperHalfPlane → ℂ) :
    upperSum hp (upperSum hq f) = upperSum hq (upperSum hp f) := by
  have hcongr {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : m = n) :
      upperSum hm f = upperSum hn f := by
    subst n
    rfl
  have h1 : upperSum hp (upperSum hq f) = upperSum (Nat.mul_pos hq hp) f :=
    upperSum_comp_eq hq hp f
  have h2 : upperSum hq (upperSum hp f) = upperSum (Nat.mul_pos hp hq) f :=
    upperSum_comp_eq hp hq f
  exact h1.trans ((hcongr _ _ (Nat.mul_comm q p)).trans h2.symm)

def primeFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  dilationFunction hp f z + upperSum hp f z

theorem primeFunction_const_mul {p : ℕ} (hp : 0 < p) (c : ℂ) (f : UpperHalfPlane → ℂ) :
    primeFunction hp (fun z => c * f z) = fun z => c * primeFunction hp f z := by
  funext z
  simp [primeFunction, dilationFunction, upperSum, Finset.mul_sum, mul_add]

theorem primeFunction_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    primeFunction hp (primeFunction hq f) = primeFunction hq (primeFunction hp f) := by
  funext z
  have hc1 := congrFun (upperSum_dilationFunction hp hq hpq f hf) z
  have hc2 := congrFun (upperSum_dilationFunction hq hp hpq.symm f hf) z
  have huu := congrFun (upperSum_comm hp hq f) z
  simp only [upperSum, dilationFunction] at hc1 hc2 huu
  simp only [primeFunction, dilationFunction, upperSum, Finset.sum_add_distrib]
  rw [dilation_comm hq hp z, ← hc1, hc2, huu]
  ring

def normalisedPrimeFunction {p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ)⁻¹ * primeFunction hp f z

theorem normalisedPrimeFunction_comm {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (f : UpperHalfPlane → ℂ)
    (hf : ∀ (t : ℤ) (z : UpperHalfPlane), f (realEmbedding (ModularGroup.T ^ t) • z) = f z) :
    normalisedPrimeFunction hp (normalisedPrimeFunction hq f) =
      normalisedPrimeFunction hq (normalisedPrimeFunction hp f) := by
  funext z
  unfold normalisedPrimeFunction
  rw [primeFunction_const_mul, primeFunction_const_mul]
  change (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ((Real.sqrt (q : ℝ) : ℂ)⁻¹ *
    primeFunction hp (primeFunction hq f) z) = _
  rw [primeFunction_comm hp hq hpq f hf]
  ring

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/PrimeTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare CuspNormalizer SpectralGap
open scoped MatrixGroups

noncomputable section

theorem dilationFunction_invariant {N p : ℕ} (hp : 0 < p) (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z)
    (h : effectiveGamma0 (N * p)) (z : UpperHalfPlane) :
    dilationFunction hp f (h • z) = dilationFunction hp f z := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective (N * p) h
  rw [gammaEffectiveProjection_smul]
  have hm := (dilation_conjugate_mem_iff hp γ.val).mpr γ.property
  have hh := hf _ hm (widthDilation hp • z)
  simpa only [dilationFunction, mul_smul, inv_smul_smul, realEmbedding_smul] using hh

theorem relativeTrace_dilationFunction_eq_primeFunction {N p : ℕ}
    (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N) (f : UpperHalfPlane → ℂ)
    (hf : ∀ h ∈ realGamma0 N, ∀ z, f (h • z) = f z) :
    relativeTrace N (N * p) (dilationFunction hp.pos f) = primeFunction hp.pos f := by
  funext z
  calc
    _ = ∑' q : LevelIndex N p,
        dilationFunction hp.pos f (((levelIndexEquiv N p q).out : effectiveModular)⁻¹ • z) :=
      ((levelIndexEquiv N p).tsum_eq (fun q : EffectiveLevelIndex N (N * p) =>
        dilationFunction hp.pos f ((q.out : effectiveModular)⁻¹ • z))).symm
    _ = ∑' q : LevelIndex N p, f (dilationRep hp.pos q • z) := by
      apply tsum_congr
      intro q
      rw [integer_trace_term _ (dilationFunction_invariant hp.pos f hf) q z]
      simp only [dilationFunction, dilationRep, mul_smul, realEmbedding_smul]
    _ = _ := dilation_tsum_eq_prime_sum hN hp hpN f hf z

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/FourierHeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MaassPoincare SpectralGap

noncomputable section

lemma dilation_horocyclePoint {p : ℕ} (hp : 0 < p) (x y : ℝ) (hy : 0 < y) :
    widthDilation hp • horocyclePoint x y hy =
      horocyclePoint ((p : ℝ) * x) ((p : ℝ) * y) (mul_pos (by exact_mod_cast hp) hy) := by
  apply UpperHalfPlane.ext
  rw [coe_widthDilation_smul]
  apply Complex.ext <;> simp [horocyclePoint]

lemma horocycleRow_periodic (F : UpperHalfPlane → ℂ)
    (hper : ∀ z, F ((1 : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => F (horocyclePoint x y hy)) 1 := by
  intro x
  change F (horocyclePoint (x + 1) y hy) = F (horocyclePoint x y hy)
  have he : horocyclePoint (x + 1) y hy = (1 : ℝ) +ᵥ horocyclePoint x y hy := by
    simpa only [Int.cast_one] using horocyclePoint_add_int 1 x y hy
  rw [he]
  exact hper _

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Smooth/FiniteBand/Range.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap KuznetsovRadial

noncomputable section


end

end Erdos287.TauCetiPort.Smooth
end
end

