import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack18
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack22
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 26 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/SpectralProbe/MeasureDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

def lowRegularWindow (U : ℝ) : Set ℝ := Icc (1 / 4) U ∩ {r | Real.sqrt (r - 1 / 4) ≤ 10}
def highRegularWindow (U : ℝ) (j : ℕ) : Set ℝ := Icc (1 / 4) U ∩
  {r | 10 < Real.sqrt (r - 1 / 4) ∧ (j : ℝ) ≤ Real.sqrt (r - 1 / 4) ∧ Real.sqrt (r - 1 / 4) < j + 1}

lemma measurableSet_lowRegularWindow (U : ℝ) : MeasurableSet (lowRegularWindow U) :=
  measurableSet_Icc.inter (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma measurableSet_highRegularWindow (U : ℝ) (j : ℕ) : MeasurableSet (highRegularWindow U j) := by
  have hc : Continuous (fun r : ℝ => Real.sqrt (r - 1 / 4)) := by fun_prop
  exact measurableSet_Icc.inter ((isOpen_lt continuous_const hc).measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter (isOpen_lt hc continuous_const).measurableSet))

lemma lowRegularWindow_disjoint_high (U : ℝ) (j : ℕ) :
    Disjoint (lowRegularWindow U) (highRegularWindow U j) := by
  apply Set.disjoint_left.mpr
  intro r hl hh
  exact not_lt_of_ge hl.2 hh.2.1

lemma highRegularWindow_pairwiseDisjoint (U : ℝ) : Pairwise (fun i j =>
    Disjoint (highRegularWindow U i) (highRegularWindow U j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro r hi hj
  have hfi := (Nat.floor_eq_iff (Real.sqrt_nonneg (r - 1 / 4))).mpr hi.2.2
  have hfj := (Nat.floor_eq_iff (Real.sqrt_nonneg (r - 1 / 4))).mpr hj.2.2
  exact hij (hfi.symm.trans hfj)

lemma regularWindow_cover (U : ℝ) : Icc (1 / 4) U = lowRegularWindow U ∪
    ⋃ j ∈ Finset.range (Nat.floor (Real.sqrt (max U 0)) + 1), highRegularWindow U j := by
  ext r
  constructor
  · intro hr
    by_cases hl : Real.sqrt (r - 1 / 4) ≤ 10
    · exact Or.inl ⟨hr, hl⟩
    · apply Or.inr
      have hfreq : Real.sqrt (r - 1 / 4) ≤ Real.sqrt (max U 0) := by
        apply Real.sqrt_le_sqrt
        have hh := hr.2
        have hm := le_max_left U 0
        linarith
      refine mem_iUnion.mpr ⟨Nat.floor (Real.sqrt (r - 1 / 4)), mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hfreq))
      · exact ⟨hr, lt_of_not_ge hl, Nat.floor_le (Real.sqrt_nonneg _), Nat.lt_floor_add_one _⟩
  · rintro (hl | hh)
    · exact hl.1
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      obtain ⟨_, hr⟩ := mem_iUnion.mp hj
      exact hr.1

theorem decaying_regular_integral_of_windows (μ : Measure ℝ) [IsFiniteMeasure μ] (U : ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hlow : (∫ r in lowRegularWindow U, regularSurfaceWeight r ∂μ) ≤ Real.exp 300000 * E)
    (hhigh : ∀ j : ℕ, (∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ) ≤
      1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :
    (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂μ) ≤ (Real.exp 300000 + 4000000) * E := by
  have hiW := integrable_regularSurfaceWeight μ
  have hiD := integrable_decayingRegularSurfaceWeight μ
  have hlowD : (∫ r in lowRegularWindow U, decayingRegularSurfaceWeight r ∂μ) ≤ Real.exp 300000 * E :=
    (integral_mono hiD.integrableOn hiW.integrableOn decayingRegularSurfaceWeight_le).trans hlow
  have hhighD (j : ℕ) : (∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ) ≤
      4000000 * unitWindowBudget j * E := by
    have hα : 0 ≤ 1 / (1 + (j : ℝ)) ^ 4 := by positivity
    calc
      _ ≤ (1 / (1 + (j : ℝ)) ^ 4) * ∫ r in highRegularWindow U j, regularSurfaceWeight r ∂μ := by
        rw [← integral_const_mul]
        apply integral_mono_ae hiD.integrableOn (hiW.const_mul _).integrableOn
        filter_upwards [ae_restrict_mem (measurableSet_highRegularWindow U j)] with r hr
        exact decayingRegularSurfaceWeight_high j hr.2.2.1
      _ ≤ (1 / (1 + (j : ℝ)) ^ 4) * (1000000 * (1 + ((j : ℝ) + 1 / 2)) * E) :=
        mul_le_mul_of_nonneg_left (hhigh j) hα
      _ = (1000000 * E) * ((1 / (1 + (j : ℝ)) ^ 4) * (1 + ((j : ℝ) + 1 / 2))) := by ring
      _ ≤ (1000000 * E) * (4 * unitWindowBudget j) :=
        mul_le_mul_of_nonneg_left (unitWindowBudget_coefficient j) (by positivity)
      _ = _ := by ring
  let K := Nat.floor (Real.sqrt (max U 0)) + 1
  have hsplit : (∫ r in Icc (1 / 4) U, decayingRegularSurfaceWeight r ∂μ) =
      (∫ r in lowRegularWindow U, decayingRegularSurfaceWeight r ∂μ) +
        ∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ := by
    rw [regularWindow_cover, setIntegral_union (by
      simp only [disjoint_iUnion_right]
      intro j hj
      exact lowRegularWindow_disjoint_high U j)
      (Finset.measurableSet_biUnion _ (fun j _ => measurableSet_highRegularWindow U j)) hiD.integrableOn hiD.integrableOn]
    rw [integral_biUnion_finset _ (fun j _ => measurableSet_highRegularWindow U j)
      (fun i _ j _ hij => highRegularWindow_pairwiseDisjoint U hij) (fun _ _ => hiD.integrableOn)]
  have hsum : (∑ j ∈ Finset.range K, ∫ r in highRegularWindow U j, decayingRegularSurfaceWeight r ∂μ) ≤ 4000000 * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range K, 4000000 * unitWindowBudget j * E := Finset.sum_le_sum (fun j _ => hhighD j)
      _ = (4000000 * E) * ∑ j ∈ Finset.range K, unitWindowBudget j := by rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (sum_unitWindowBudget_le_one K) (by positivity : 0 ≤ 4000000 * E)
  rw [hsplit]
  have hh := add_le_add hlowD hsum
  nlinarith

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralGap/SurfaceRellich.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

def surfaceDomainInclusion (N : ℕ) :
    Lp ℂ 2 (quotientArea N) →ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (surfaceProjection N) (surfaceProjection_measurePreserving N)

lemma surfaceDomainInclusion_smooth {N : ℕ} (F : smoothL2Domain N) :
    surfaceDomainInclusion N (smoothL2Embedding N F) = domainValue F := by
  apply Lp.ext
  have hrep := (surfaceProjection_measurePreserving N).quasiMeasurePreserving.ae
    (smoothSurfaceFunction_memLp F).coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving (smoothL2Embedding N F)
    (surfaceProjection_measurePreserving N), hrep, F.property.2.2.coeFn_toLp] with z hz hF hd
  change domainValue F z = F.val z at hd
  change smoothL2Embedding N F (surfaceProjection N z) = smoothSurfaceFunction F (surfaceProjection N z) at hF
  change surfaceDomainInclusion N (smoothL2Embedding N F) z = smoothL2Embedding N F (surfaceProjection N z) at hz
  rw [hz, hF, smoothSurfaceFunction_projection, hd]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FormRellich.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare

noncomputable section

lemma smoothL2Embedding_norm_sq_integral {N : ℕ} (F : smoothL2Domain N) :
    ‖smoothL2Embedding N F‖ ^ 2 = ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hn := (surfaceDomainInclusion N).norm_map (smoothL2Embedding N F)
  rw [surfaceDomainInclusion_smooth] at hn
  rw [← hn, PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [F.property.2.2.coeFn_toLp] with z hz
  change domainValue F z = F.val z at hz
  rw [hz]

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/SmoothCuspKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


lemma stripLp_mem_cusp_of_zeroMean {F : UpperHalfPlane → ℂ} {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hz : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F 0 y = 0) :
    hLp.toLp F ∈ stripCuspSpace b := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  have hs : Submodule.span ℂ (stripHeightGenerators b) ≤ (innerSL ℂ (hLp.toLp F)).ker := by
    apply Submodule.span_le.mpr
    rintro p ⟨φ, hφ, hφLp, rfl⟩
    change inner ℂ (hLp.toLp F) (hφLp.toLp (fun z => φ z.im)) = 0
    rw [stripLp_inner_height hb hLp hφLp]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with y hy
    simp only [hy, map_zero, mul_zero, smul_zero, Pi.zero_apply]
  exact fun p hp => hs hp

lemma surfaceL2Lift_smooth_ae {N : ℕ} (F : smoothL2Domain N) :
    surfaceL2Lift (smoothL2Embedding N F) =ᵐ[volume] F.val := by
  have hq : surfaceL2MeasurableRep (smoothL2Embedding N F) =ᵐ[quotientArea N]
      smoothSurfaceFunction F := by
    filter_upwards [surfaceL2MeasurableRep_ae (smoothL2Embedding N F),
      (smoothSurfaceFunction_memLp F).coeFn_toLp] with q hq hF
    change smoothL2Embedding N F q = smoothSurfaceFunction F q at hF
    exact hq.symm.trans hF
  filter_upwards [(surfaceProjection_quasiMeasurePreserving N).ae hq] with z hz
  exact hz

lemma normalizedCuspLift_smooth_ae {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) : normalizedL2CuspLift hN g (smoothL2Embedding N F) =ᵐ[volume]
      modularCuspChart hN F g := by
  filter_upwards [(normalizedCuspAction_measurePreserving hN g).quasiMeasurePreserving.ae
    (surfaceL2Lift_smooth_ae F)] with z hz
  exact hz

lemma smoothCusp_memLp {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    MemLp (modularCuspChart hN F g) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm
    (modularCuspChart_coordinateSmooth hN F g).continuous.measurable.aestronglyMeasurable).mpr
      (normalized_cusp_square_mass_bound hN F g hb).1

lemma cuspLpPullback_smooth {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    cuspLpPullback hN g hb (smoothL2Embedding N F) =
      (smoothCusp_memLp hN F g hb).toLp (modularCuspChart hN F g) := by
  apply Lp.ext
  have hae := ae_restrict_of_ae (s := highStrip b) (normalizedCuspLift_smooth_ae hN F g)
  filter_upwards [(normalizedL2CuspLift_memLp hN g (smoothL2Embedding N F) hb).coeFn_toLp,
    (smoothCusp_memLp hN F g hb).coeFn_toLp, hae] with z hu hF he
  exact hu.trans (he.trans hF.symm)

lemma smooth_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hcusp : IsAllCuspidal hN F) : smoothL2Embedding N F ∈ allCuspSurfaceSpace hN := by
  rw [mem_allCuspSurfaceSpace_iff]
  intro g b
  rw [cuspLpPullback_smooth]
  apply stripLp_mem_cusp_of_zeroMean b.property
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  exact hcusp g y (b.property.trans_le hy)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspDefectTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


theorem periodic_cusp_tail_le_dist_add_energy {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b) (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hEnergy : IntegrableOn (PeriodizationEnergy.energy F) (highStrip b))
    {u : Lp ℂ 2 (volume.restrict (highStrip b))} (hu : u ∈ stripCuspSpace b) :
    (∫ z in highStrip b, ‖F z‖ ^ 2) ≤ ‖hLp.toLp F - u‖ ^ 2 +
      (1 / b ^ 2) * ∫ z in highStrip b, PeriodizationEnergy.energy F z := by
  have hMass : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp
  let hp := stripMean_memLp hF hper hb hMass
  have he : ‖hp.toLp (stripMean F)‖ ^ 2 = ∫ z in highStrip b, ‖stripMean F z‖ ^ 2 := by
    rw [PoincareBound.l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with z hz
    rw [hz]
  have hn := stripMean_norm_le_dist_cusp hF hper hb hLp hu
  change ‖hp.toLp (stripMean F)‖ ≤ ‖hLp.toLp F - u‖ at hn
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [he] at hs
  exact (periodic_cusp_tail_le_mean_add_energy hF hper hb hMass hEnergy).trans
    (add_le_add hs le_rfl)

theorem normalized_cusp_tail_le_defect_add_energy {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {u : Lp ℂ 2 (quotientArea N)} (hu : u ∈ allCuspSurfaceSpace hN)
    (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖modularCuspChart hN F g z‖ ^ 2) ≤
      ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) * ‖smoothL2Embedding N F - u‖ ^ 2 +
        (1 / b ^ 2) * ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * b))) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  have hzero := (mem_allCuspSurfaceSpace_iff hN u).mp hu g ⟨b, hb⟩
  have he := normalized_cusp_energy_bound hN F hE g hb
  have ht := periodic_cusp_tail_le_dist_add_energy (modularCuspChart_coordinateSmooth hN F g)
    (modularCuspChart_periodic hN F g) hb (smoothCusp_memLp hN F g hb) he.1 hzero
  rw [← cuspLpPullback_smooth hN F g hb, ← map_sub] at ht
  have hd := cuspLpValue_norm_sq_le hN g hb (smoothL2Embedding N F - u)
  change ‖cuspLpPullback hN g hb (smoothL2Embedding N F - u)‖ ^ 2 ≤ _ at hd
  apply ht.trans
  have henergy := mul_le_mul_of_nonneg_left he.2 (one_div_nonneg.mpr (sq_nonneg b))
  simpa only [mul_assoc] using add_le_add hd henergy

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/GlobalDefectTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal MatrixGroups

noncomputable section

theorem modular_tail_lintegral_le_of_chart_mass {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {H R : ℝ} (hH : 0 < H)
    (hmass : ∀ g : SL(2, ℤ),
      (∫ z in highStrip (H / (N : ℝ)), ‖modularCuspChart hN F g z‖ ^ 2) ≤ R)
    (g : effectiveModular) :
    (∫⁻ z in g • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤ ENNReal.ofReal R := by
  have hb : 0 < H / (N : ℝ) := div_pos hH (by exact_mod_cast hN)
  have hm := (normalized_cusp_square_mass_bound hN F (effectiveRepresentative g) hb).1
  calc
    _ = ∫⁻ z in highStrip H, ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) := by
      have hh := (effective_measurePreserving g).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => ENNReal.ofReal (‖F.val z‖ ^ 2)) (highStrip H)
      rw [Set.image_smul] at hh
      exact hh.symm
    _ ≤ ∫⁻ z in widthDilation hN • highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖F.val (g • z)‖ ^ 2) :=
      lintegral_mono_set (highStrip_subset_widthDilation hN H)
    _ = ∫⁻ z in highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖F.val (g • (widthDilation hN • z))‖ ^ 2) := by
      have hh := (widthDilation_measurePreserving hN).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) (fun z => ENNReal.ofReal (‖F.val (g • z)‖ ^ 2))
        (highStrip (H / (N : ℝ)))
      rw [Set.image_smul] at hh
      exact hh.symm
    _ = ∫⁻ z in highStrip (H / (N : ℝ)),
        ENNReal.ofReal (‖modularCuspChart hN F (effectiveRepresentative g) z‖ ^ 2) := by
      apply lintegral_congr
      intro z
      rw [modularCuspChart, effectiveRepresentative_smul]
    _ = ENNReal.ofReal (∫ z in highStrip (H / (N : ℝ)),
        ‖modularCuspChart hN F (effectiveRepresentative g) z‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hmass (effectiveRepresentative g))

theorem global_tail_integral_le_of_chart_mass {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {H R : ℝ} (hH : 0 < H) (hR : 0 ≤ R)
    (hmass : ∀ g : SL(2, ℤ),
      (∫ z in highStrip (H / (N : ℝ)), ‖modularCuspChart hN F g z‖ ^ 2) ≤ R) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      2 * (Nat.card (CongruenceCoset N) : ℝ) * R := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hsub : congruenceDomain N \ congruenceCore N H ⊆ congruenceCuspTail N H := by
    intro z hz
    exact (congruenceDomain_subset_core_union_tail N H hz.1).resolve_left hz.2
  have hbound : (∫⁻ z in congruenceDomain N \ congruenceCore N H,
      ENNReal.ofReal (‖F.val z‖ ^ 2)) ≤ (Nat.card (CongruenceCoset N) : ℝ≥0∞) *
        (ENNReal.ofReal R + ENNReal.ofReal R) := by
    apply (lintegral_mono_set hsub).trans
    unfold congruenceCuspTail
    apply (lintegral_iUnion_le _ _).trans
    calc
      _ ≤ ∑' q : CongruenceCoset N,
          ((∫⁻ z in q.out • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) +
            ∫⁻ z in (q.out * leftStripShift) • highStrip H, ENNReal.ofReal (‖F.val z‖ ^ 2)) :=
        ENNReal.tsum_le_tsum (fun q => lintegral_union_le _ _ _)
      _ ≤ ∑' _q : CongruenceCoset N, (ENNReal.ofReal R + ENNReal.ofReal R) :=
        ENNReal.tsum_le_tsum (fun q => add_le_add
          (modular_tail_lintegral_le_of_chart_mass hN F hH hmass q.out)
          (modular_tail_lintegral_le_of_chart_mass hN F hH hmass (q.out * leftStripShift)))
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hMass : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hm := hMass.mono_set (sdiff_subset : congruenceDomain N \ congruenceCore N H ⊆ congruenceDomain N)
  rw [← ofReal_integral_eq_lintegral_ofReal hm (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    ← ENNReal.ofReal_add hR hR, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hbound
  have hh := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hR hR))).mp hbound
  nlinarith

theorem global_tail_integral_le_defect_inverse_square {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    {u : Lp ℂ 2 (quotientArea N)} (hu : u ∈ allCuspSurfaceSpace hN)
    {H : ℝ} (hH : 1 ≤ H) :
    (∫ z in congruenceDomain N \ congruenceCore N H, ‖F.val z‖ ^ 2) ≤
      (2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) * (1 + Real.pi)) *
          ‖smoothL2Embedding N F - u‖ ^ 2 +
        (2 * (Nat.card (CongruenceCoset N) : ℝ) * (N : ℝ) ^ 3 * (1 + Real.pi) / H ^ 2) *
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  let E := ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z
  let d := ‖smoothL2Embedding N F - u‖ ^ 2
  let R := (N : ℝ) * (1 + Real.pi) * d + ((N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi)) * E
  have hE0 : 0 ≤ E := integral_nonneg (PeriodizationEnergy.energy_nonneg _)
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hR : 0 ≤ R := by dsimp [R, d]; positivity
  have htail := global_tail_integral_le_of_chart_mass hN F hHpos hR (fun g => by
    have hb : 0 < H / (N : ℝ) := div_pos hHpos (by exact_mod_cast hN)
    have ht := normalized_cusp_tail_le_defect_add_energy hN F hE hu g hb
    change _ ≤ ((N : ℝ) * (1 + Real.pi / ((N : ℝ) * (H / (N : ℝ))))) * d +
      cuspTailFactor N H * E at ht
    have hm : (N : ℝ) * (H / (N : ℝ)) = H := by
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne']
    rw [hm] at ht
    apply ht.trans
    have hp : Real.pi / H ≤ Real.pi := div_le_self Real.pi_pos.le hH
    have hc : (N : ℝ) * (1 + Real.pi / H) ≤ (N : ℝ) * (1 + Real.pi) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hf : cuspTailFactor N H ≤ (N : ℝ) ^ 3 / H ^ 2 * (1 + Real.pi) := by
      rw [cuspTailFactor_eq hN hHpos]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hf hE0))
  convert htail using 1 <;> dsimp [R, d, E] <;> ring

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspHeightTests.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ComplexConjugate

noncomputable section


def cuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))) :
    Lp ℂ 2 (quotientArea N) :=
  (cuspLpPullback hN g hb).adjoint (hφ.toLp (fun z => φ z.im))

theorem inner_cuspHeightTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)))
    (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (cuspHeightTest hN g hb φ hφ) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (normalizedL2CuspLift hN g u) 0 y)) := by
  rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right]
  exact stripLp_inner_height hb (normalizedL2CuspLift_memLp hN g u hb) hφ

theorem inner_cuspHeightTest_smooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) {b : ℝ} (hb : 0 < b)
    (φ : ℝ → ℂ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)))
    (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F) (cuspHeightTest hN g hb φ hφ) =
      ∫ y in Ici b, (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right, cuspLpPullback_smooth]
  exact stripLp_inner_height hb (smoothCusp_memLp hN F g hb) hφ

def allCuspHeightTests {N : ℕ} (hN : 0 < N) : Set (Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (g : SL(2, ℤ)) (b : ℝ) (hb : 0 < b) (φ : ℝ → ℂ) (_hφm : Measurable φ)
    (hφ : MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b))),
    p = cuspHeightTest hN g hb φ hφ}

theorem allCuspSurfaceSpace_eq_heightTests_orthogonal {N : ℕ} (hN : 0 < N) :
    allCuspSurfaceSpace hN = (Submodule.span ℂ (allCuspHeightTests hN))ᗮ := by
  ext u
  rw [mem_allCuspSurfaceSpace_iff]
  constructor
  · intro hu
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : Submodule.span ℂ (allCuspHeightTests hN) ≤ (innerSL ℂ u).ker := by
      apply Submodule.span_le.mpr
      rintro p ⟨g, b, hb, φ, hφm, hφ, rfl⟩
      change inner ℂ u (cuspHeightTest hN g hb φ hφ) = 0
      rw [cuspHeightTest, ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal' _ _).mp (hu g ⟨b, hb⟩) _
        (Submodule.subset_span ⟨φ, hφm, hφ, rfl⟩)
    exact fun p hp => hs hp
  · intro hu g b
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hs : Submodule.span ℂ (stripHeightGenerators b.val) ≤
        (innerSL ℂ (cuspLpPullback hN g b.property u)).ker := by
      apply Submodule.span_le.mpr
      rintro p ⟨φ, hφm, hφ, rfl⟩
      change inner ℂ (cuspLpPullback hN g b.property u) (hφ.toLp (fun z => φ z.im)) = 0
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal' _ _).mp hu _
        (Submodule.subset_span ⟨g, b.val, b.property, φ, hφm, hφ, rfl⟩)
    exact fun p hp => hs hp

lemma compactHeight_memLp_strip {φ : ℝ → ℂ} (hφ : Continuous φ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (b : ℝ) :
    MemLp (fun z : UpperHalfPlane => φ z.im) 2 (volume.restrict (highStrip b)) := by
  have hc : Continuous (fun z : UpperHalfPlane => ((‖φ z.im‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hI := integrableOn_standardStrip_of_height_support hc ha (fun z hz => by
    apply hcut z.im
    intro hzero
    apply hz
    simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero])
  apply (memLp_two_iff_integrable_sq_norm (hφ.measurable.comp UpperHalfPlane.continuous_im.measurable).aestronglyMeasurable).mpr
  have hr : IntegrableOn (fun z : UpperHalfPlane => ‖φ z.im‖ ^ 2) standardStrip := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hI.re
  exact hr.mono_set inter_subset_left

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspOrbitTests.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise MatrixGroups ContDiff ComplexConjugate

noncomputable section


lemma compact_support_coordinate_bounds {F : UpperHalfPlane → ℂ} (hc : HasCompactSupport F) :
    ∃ A b B : ℝ, 0 < b ∧ (∀ z, F z ≠ 0 → |z.re| ≤ A) ∧
      (∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) := by
  by_cases hne : (tsupport F).Nonempty
  · obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨A, hA⟩ := hc.bddAbove_image UpperHalfPlane.continuous_re.abs.continuousOn
    obtain ⟨B, hB⟩ := hc.bddAbove_image UpperHalfPlane.continuous_im.continuousOn
    refine ⟨A, u.im, B, u.im_pos, ?_, ?_⟩
    · intro z hz
      exact hA ⟨z, subset_tsupport F hz, rfl⟩
    · intro z hz
      exact ⟨hmin (subset_tsupport F hz), hB ⟨z, subset_tsupport F hz, rfl⟩⟩
  · refine ⟨0, 1, 1, by norm_num, ?_, ?_⟩ <;> intro z hz <;>
      exact False.elim (hne ⟨z, subset_tsupport F hz⟩)

def cuspOrbitSeed {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) (φ : ℝ → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  windowHeightSeed φ ((widthDilation hN)⁻¹ • (g⁻¹ • z))

lemma cuspOrbitSeed_coordinateSmooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) : CoordinateSmooth (cuspOrbitSeed hN g φ) :=
  (coordinateSmooth_realMobius (windowHeightSeed_coordinateSmooth hφ)
    (widthDilation hN)⁻¹).mobius g⁻¹

lemma cuspOrbitSeed_hasCompactSupport {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) : HasCompactSupport (cuspOrbitSeed hN g φ) := by
  let K := g • (widthDilation hN • coordinateBox 2 a A)
  have hK : IsCompact K := ((isCompact_coordinateBox 2 ha A).smul (widthDilation hN)).image
    (continuous_const_smul (g : GL (Fin 2) ℝ))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro z hz
    let w := (widthDilation hN)⁻¹ • (g⁻¹ • z)
    have hn : windowHeightSeed φ w ≠ 0 := hz
    have hw : w ∈ coordinateBox 2 a A :=
      ⟨abs_le.mp (windowHeightSeed_horizontalSupport φ w hn), windowHeightSeed_heightSupport hcut w hn⟩
    refine ⟨widthDilation hN • w, ⟨w, hw, rfl⟩, ?_⟩
    dsimp only [w]
    rw [smul_inv_smul, smul_inv_smul]
  · exact hK.isClosed

set_option maxHeartbeats 400000 in

theorem exists_nAtive_cuspOrbitTest {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) :
    ∃ (P : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N P ∧
      FormJet.completionJet hN v = FormJet.jet P hE ∧
      (∀ z, P.val z = ∑' h : effectiveGamma0 N, cuspOrbitSeed hN g φ (h • z)) ∧
      ∀ F : smoothL2Domain N, inner ℂ (smoothL2Embedding N F) (smoothL2Embedding N P) =
        ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
          (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  have hseed := cuspOrbitSeed_coordinateSmooth hN g hφ
  obtain ⟨x, b, B, hb, hx, hc⟩ := compact_support_coordinate_bounds
    (cuspOrbitSeed_hasCompactSupport hN g ha hcut)
  let P := compactOrbitSmooth hN hseed hb hx hc
  obtain ⟨hE, v, hv, hjet⟩ := compactOrbitSmooth_mem_formDomain hN hseed hb hx hc
  refine ⟨P, hE, v, hv, hjet, fun z => compactOrbitSmooth_eq_fullOrbit hN hseed hb hx hc z, ?_⟩
  intro F
  rw [smoothL2Embedding_inner]
  have hunfold := integral_compactOrbit_mul hN hseed hb hx hc
    (Complex.continuous_conj.comp F.property.2.1.continuous)
    (fun h z => congrArg conj (F.property.1 h z))
  change (∫ z in congruenceDomain N, P.val z * conj (F.val z)) = _ at hunfold
  rw [hunfold]
  have hchange := (normalizedCuspAction_measurePreserving hN g).integral_comp
    ((measurableEmbedding_const_smul (g : GL (Fin 2) ℝ)).comp
      (measurableEmbedding_const_smul (widthDilation hN)))
    (fun z => cuspOrbitSeed hN g φ z * conj (F.val z))
  apply Eq.trans hchange.symm
  have he : (fun z => cuspOrbitSeed hN g φ (g • (widthDilation hN • z)) *
      conj (F.val (g • (widthDilation hN • z)))) =
      (fun z => windowHeightSeed φ z * conj (modularCuspChart hN F g z)) := by
    funext z
    simp only [cuspOrbitSeed, inv_smul_smul, modularCuspChart]
  rw [he]
  exact integral_windowHeightSeed_pairing hφ ha hcut
    (modularCuspChart_coordinateSmooth hN F g).continuous (modularCuspChart_periodic hN F g)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/CuspTestForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section


lemma inner_compactCuspHeightTest_smooth {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a)
    (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F)
      (cuspHeightTest hN g hb φ (compactHeight_memLp_strip hφ.continuous ha hcut b)) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (modularCuspChart hN F g) 0 y)) := by
  rw [inner_cuspHeightTest_smooth]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun y hy => hb.trans_le hy)
  intro y hy
  have hφ0 : φ y = 0 := by
    by_contra hn
    exact hy.2 (hba.trans (hcut y hn).1)
  simp only [hφ0, zero_mul, smul_zero]

theorem compactCuspHeightTest_exists_smoothForm {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ))
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {a A b : ℝ} (ha : 0 < a)
    (hcut : ∀ y, φ y ≠ 0 → a ≤ y ∧ y ≤ A) (hb : 0 < b) (hba : b ≤ a) :
    ∃ (P : smoothL2Domain N)
      (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
      (v : SurfaceFormDomain hN),
      smoothL2Embedding N P = cuspHeightTest hN g hb φ
        (compactHeight_memLp_strip hφ.continuous ha hcut b) ∧
      (surfaceEnergyEmbedding hN).j v = cuspHeightTest hN g hb φ
        (compactHeight_memLp_strip hφ.continuous ha hcut b) ∧
      FormJet.completionJet hN v = FormJet.jet P hE := by
  obtain ⟨P, hE, v, hv, hjet, _horbit, hpair⟩ := exists_nAtive_cuspOrbitTest hN g hφ ha hcut
  have he : smoothL2Embedding N P = cuspHeightTest hN g hb φ
      (compactHeight_memLp_strip hφ.continuous ha hcut b) := by
    apply sub_eq_zero.mp
    apply (smoothL2Embedding_denseRange hN).eq_zero_of_inner_right ℂ
    intro F
    rw [inner_sub_right, hpair,
      inner_compactCuspHeightTest_smooth hN g hφ ha hcut hb hba F, sub_self]
  exact ⟨P, hE, v, he, hv.trans he, hjet⟩

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/FormJetGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ComplexConjugate

noncomputable section


lemma jet_inner {N : ℕ} (F G : smoothL2Domain N)
    (hF : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N))
    (hG : IntegrableOn (PeriodizationEnergy.energy G.val) (congruenceDomain N)) :
    inner ℂ (FormJet.jet F hF) (FormJet.jet G hG) =
      inner ℂ (smoothL2Embedding N F) (smoothL2Embedding N G) +
        ∫ z in congruenceDomain N, dirichletDensity G.val F.val z := by
  have hi (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      IntegrableOn (fun z => FormJet.weightedDerivative G.val d z *
        conj (FormJet.weightedDerivative F.val d z)) (congruenceDomain N) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (FormJet.gradientLp F hF d hd)
      (FormJet.gradientLp G hG d hd)).congr
    filter_upwards [FormJet.gradientLp_coe_ae F hF d hd,
      FormJet.gradientLp_coe_ae G hG d hd] with z hzF hzG
    rw [RCLike.inner_apply, hzF, hzG]
  have he (d : ℂ) (hd : d = 1 ∨ d = Complex.I) :
      inner ℂ (FormJet.gradientLp F hF d hd) (FormJet.gradientLp G hG d hd) =
      ∫ z in congruenceDomain N, FormJet.weightedDerivative G.val d z *
        conj (FormJet.weightedDerivative F.val d z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FormJet.gradientLp_coe_ae F hF d hd,
      FormJet.gradientLp_coe_ae G hG d hd] with z hzF hzG
    rw [RCLike.inner_apply, hzF, hzG]
  simp only [FormJet.jet, WithLp.prod_inner_apply]
  rw [he 1 (Or.inl rfl), he Complex.I (Or.inr rfl), ← integral_add (hi 1 (Or.inl rfl))
    (hi Complex.I (Or.inr rfl))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [FormJet.weightedDerivative, dirichletDensity, Complex.real_smul, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

lemma form_inner_core_smoothJet {N : ℕ} (hN : 0 < N) (P : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
    (v : SurfaceFormDomain hN) (hjet : FormJet.completionJet hN v = FormJet.jet P hE)
    (w : (surfacePositiveCore hN).FormCore) :
    inner ℂ (w : SurfaceFormDomain hN) v =
      inner ℂ ((surfacePositiveCore hN).coreInclusion w) (smoothL2Embedding N P) +
        inner ℂ ((surfacePositiveCore hN).coreOperator w) (smoothL2Embedding N P) := by
  rw [← (FormJet.completionJet hN).inner_map_map, FormJet.completionJet_coe, hjet]
  change inner ℂ (FormJet.jet (FormJet.coreSmooth hN w) (FormJet.coreSmooth_energy hN w))
    (FormJet.jet P hE) = _
  rw [jet_inner, FormJet.coreSmooth_embedding]
  congr 1
  have hg := (FormJet.coreSmooth_spec hN w).2 P
  calc
    _ = conj (∫ z in congruenceDomain N, dirichletDensity (FormJet.coreSmooth hN w).val P.val z) := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with z
      exact (dirichletDensity_conj (FormJet.coreSmooth hN w).val P.val z).symm
    _ = conj (inner ℂ (smoothL2Embedding N P) ((surfacePositiveCore hN).coreOperator w)) :=
      congrArg conj hg.2.symm
    _ = _ := inner_conj_symm _ _

set_option maxHeartbeats 600000 in

theorem surface_graph_of_smoothForm_core_pairing {N : ℕ} (hN : 0 < N) (P : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy P.val) (congruenceDomain N))
    (v : SurfaceFormDomain hN)
    (hv : (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N P)
    (hjet : FormJet.completionJet hN v = FormJet.jet P hE)
    (Q : Lp ℂ 2 (quotientArea N))
    (hpair : ∀ w : (surfacePositiveCore hN).FormCore,
      inner ℂ ((surfacePositiveCore hN).coreOperator w) (smoothL2Embedding N P) =
        inner ℂ ((surfacePositiveCore hN).coreInclusion w) Q) :
    (smoothL2Embedding N P, Q) ∈ (surfaceLaplacian hN).graph := by
  have he : v = (surfaceEnergyEmbedding hN).j.adjoint (smoothL2Embedding N P + Q) := by
    apply sub_eq_zero.mp
    apply UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_right ℂ
    intro w
    rw [inner_sub_right, form_inner_core_smoothJet hN P hE v hjet,
      ContinuousLinearMap.adjoint_inner_right]
    change _ - inner ℂ ((surfacePositiveCore hN).inclusion (w : SurfaceFormDomain hN))
      (smoothL2Embedding N P + Q) = 0
    rw [HilbertResolvent.PositiveCore.inclusion_coe, inner_add_right, hpair, sub_self]
  have hr : surfaceResolvent hN (smoothL2Embedding N P + Q) = smoothL2Embedding N P := by
    change (surfaceEnergyEmbedding hN).j
      ((surfaceEnergyEmbedding hN).j.adjoint (smoothL2Embedding N P + Q)) = _
    rw [← he, hv]
  have hd : smoothL2Embedding N P ∈ (surfaceLaplacian hN).domain := ⟨_, hr⟩
  apply (LinearPMap.image_iff hd).mp
  apply surfaceResolvent_injective hN
  have ho := (surfaceEnergyEmbedding hN).operator_coordinates ⟨smoothL2Embedding N P, hd⟩
  change surfaceResolvent hN (surfaceLaplacian hN ⟨smoothL2Embedding N P, hd⟩ +
    smoothL2Embedding N P) = smoothL2Embedding N P at ho
  rw [map_add] at hr ho
  exact (add_right_cancel (ho.trans ((add_comm _ _).trans hr).symm)).symm

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/CoreRestriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap
open scoped ENNReal

noncomputable section


def domainCoreCut {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    Lp ℂ 2 (volume.restrict (congruenceDomain N)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (congruenceDomain N)) := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  exact (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (congruenceDomain N)) ∞ 2 2 c

lemma domainCoreCut_coe {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane) (hK : MeasurableSet K)
    (u : Lp ℂ 2 (volume.restrict (congruenceDomain N))) :
    domainCoreCut hN K hK u =ᵐ[volume.restrict (congruenceDomain N)] K.indicator u := by
  letI := domainMeasure_isFinite hN
  let c := indicatorConstLp (μ := volume.restrict (congruenceDomain N)) ∞ hK (measure_ne_top _ _) (1 : ℂ)
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) c u
  filter_upwards [hh, indicatorConstLp_coeFn (p := ∞) (hs := hK)
    (hμs := measure_ne_top (volume.restrict (congruenceDomain N)) K) (c := (1 : ℂ))] with z hz hc
  change ((ContinuousLinearMap.mul ℂ ℂ).holder 2 c u) z = _
  rw [hz, hc, ContinuousLinearMap.mul_apply']
  by_cases h : z ∈ K <;> simp [Set.indicator, h]

lemma domainCoreCut_smooth_error_le {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {K : Set UpperHalfPlane} (hK : IsCompact K)
    (g : BoundedContinuousFunction UpperHalfPlane ℂ) :
    ‖domainCoreCut hN K hK.measurableSet (domainValue F) -
      domainCoreApproximation hN K hK.measurableSet g‖ ^ 2 ≤
        ∫ z in K, ‖F.val z - g z‖ ^ 2 := by
  let u := domainCoreCut hN K hK.measurableSet (domainValue F) -
    domainCoreApproximation hN K hK.measurableSet g
  have hu : u =ᵐ[volume.restrict (congruenceDomain N)] K.indicator (fun z => F.val z - g z) := by
    filter_upwards [Lp.coeFn_sub (domainCoreCut hN K hK.measurableSet (domainValue F))
      (domainCoreApproximation hN K hK.measurableSet g),
      domainCoreCut_coe hN K hK.measurableSet (domainValue F), F.property.2.2.coeFn_toLp,
      domainCoreApproximation_coe hN K hK.measurableSet g] with z hz hc hF hg
    change domainValue F z = F.val z at hF
    rw [hz, Pi.sub_apply, hc, hg]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk, hF]
  have hn : (fun z => ‖u z‖ ^ 2) =ᵐ[volume.restrict (congruenceDomain N)]
      K.indicator (fun z => ‖F.val z - g z‖ ^ 2) := by
    filter_upwards [hu] with z hz
    rw [hz]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk]
  change ‖u‖ ^ 2 ≤ _
  rw [PoincareBound.l2_norm_sq_eq_integral, integral_congr_ae hn,
    integral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet]
  exact setIntegral_mono_set
    (((F.property.2.1.continuous.sub g.continuous).norm.pow 2).continuousOn.integrableOn_compact hK)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall (fun z (hz : z ∈ K ∩ congruenceDomain N) => hz.1))

lemma domainCoreCut_smooth_norm_sq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (K : Set UpperHalfPlane) (hK : MeasurableSet K) :
    ‖domainCoreCut hN K hK (domainValue F)‖ ^ 2 =
      ∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hn : (fun z => ‖domainCoreCut hN K hK (domainValue F) z‖ ^ 2) =ᵐ[
      volume.restrict (congruenceDomain N)] K.indicator (fun z => ‖F.val z‖ ^ 2) := by
    filter_upwards [domainCoreCut_coe hN K hK (domainValue F), F.property.2.2.coeFn_toLp] with z hc hF
    change domainValue F z = F.val z at hF
    rw [hc]
    by_cases hk : z ∈ K <;> simp [Set.indicator, hk, hF]
  rw [PoincareBound.l2_norm_sq_eq_integral, integral_congr_ae hn,
    integral_indicator hK, Measure.restrict_restrict hK]

def surfaceFormCoreRestriction {N : ℕ} (hN : 0 < N) (K : Set UpperHalfPlane)
    (hK : MeasurableSet K) :
    SurfaceFormDomain hN →L[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  (domainCoreCut hN K hK).comp ((surfaceDomainInclusion N).toContinuousLinearMap.comp
    (surfaceEnergyEmbedding hN).j)

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/GlobalHardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap
open scoped Pointwise

noncomputable section


theorem smooth_global_hardy {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (henergy : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤
      4 * (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) +
      6 * (∫ z in congruenceCore N 4 ∩ congruenceDomain N, ‖F.val z‖ ^ 2) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hmass : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (congruenceDomain N) :=
    (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hcellsub (q : CongruenceCoset N) : q.out • ModularGroup.fdo ⊆ congruenceDomain N :=
    subset_iUnion (fun p : CongruenceCoset N => p.out • ModularGroup.fdo) q
  have hcell (q : CongruenceCoset N) :
      (∫ z in ModularGroup.fdo, ‖F.val (q.out • z)‖ ^ 2) ≤
        4 * (∫ z in ModularGroup.fdo, PeriodizationEnergy.energy F.val (q.out • z)) +
        6 * (∫ z in modularTruncation, ‖F.val (q.out • z)‖ ^ 2) := by
    have hc := Hecke.effective_coordinateSmooth F.property.2.1 q.out
    have hm := (integrable_cell_pullback_iff q.out ModularGroup.fdo (fun z => ‖F.val z‖ ^ 2)).mpr
      (hmass.mono_set (hcellsub q))
    have he := (integrable_cell_pullback_iff q.out ModularGroup.fdo
      (PeriodizationEnergy.energy F.val)).mpr (henergy.mono_set (hcellsub q))
    have hfn : PeriodizationEnergy.energy (fun z => F.val (q.out • z)) =
        (fun z => PeriodizationEnergy.energy F.val (q.out • z)) :=
      funext (Hecke.energy_effective F.property.2.1 q.out)
    have he' : IntegrableOn (PeriodizationEnergy.energy (fun z => F.val (q.out • z)))
        ModularGroup.fdo := by
      rwa [hfn]
    have hh := modular_cell_hardy hc hm he'
    rwa [hfn] at hh
  let D : CongruenceCoset N → Set UpperHalfPlane := fun q => q.out • modularTruncation
  have hDsub (q : CongruenceCoset N) : D q ⊆ q.out • ModularGroup.fdo :=
    Set.smul_set_mono inter_subset_left
  have hDcore (q : CongruenceCoset N) : D q ⊆ congruenceCore N 4 := by
    rintro z ⟨w, hw, rfl⟩
    exact mem_iUnion.mpr ⟨q, w, ⟨ModularGroup.fdo_subset_fd hw.1, hw.2⟩, rfl⟩
  have hDall : (⋃ q, D q) ⊆ congruenceCore N 4 ∩ congruenceDomain N := by
    intro z hz
    obtain ⟨q, hq⟩ := mem_iUnion.mp hz
    exact ⟨hDcore q hq, hcellsub q (hDsub q hq)⟩
  have hDmeas (q : CongruenceCoset N) : MeasurableSet (D q) := by
    change MeasurableSet ((fun z => q.out • z) '' modularTruncation)
    exact (measurableEmbedding_const_smul q.out).measurableSet_image.mpr
      (ModularGroup.isOpen_fdo.measurableSet.inter
        (isClosed_le UpperHalfPlane.continuous_im continuous_const).measurableSet)
  have hDdisj : Pairwise (fun p q => Disjoint (D p) (D q)) := fun p q hpq =>
    (congruenceCells_pairwiseDisjoint N hpq).mono (hDsub p) (hDsub q)
  have hDint (q : CongruenceCoset N) : IntegrableOn (fun z => ‖F.val z‖ ^ 2) (D q) :=
    hmass.mono_set ((hDsub q).trans (hcellsub q))
  have hsumcore : (∑ q : CongruenceCoset N, ∫ z in modularTruncation, ‖F.val (q.out • z)‖ ^ 2) ≤
      ∫ z in congruenceCore N 4 ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
    calc
      _ = ∫ z in ⋃ q, D q, ‖F.val z‖ ^ 2 := by
        rw [integral_iUnion_fintype hDmeas hDdisj hDint]
        exact Finset.sum_congr rfl (fun q _ => integral_cell_pullback q.out modularTruncation
          (fun z => ‖F.val z‖ ^ 2))
      _ ≤ _ := setIntegral_mono_set (hmass.mono_set inter_subset_right)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hDall)
  have hM := integral_congruenceDomain_eq_tsum hmass
  have hE := integral_congruenceDomain_eq_tsum henergy
  rw [tsum_fintype] at hM hE
  have hh := Finset.sum_le_sum (fun q (_ : q ∈ (Finset.univ : Finset (CongruenceCoset N))) => hcell q)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hM, ← hE] at hh
  linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/FormHardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section


theorem surfaceForm_hardy {N : ℕ} (hN : 0 < N) (v : SurfaceFormDomain hN) :
    ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤
      4 * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) +
      6 * ‖surfaceFormCoreRestriction hN (congruenceCore N 4)
        (isCompact_congruenceCore hN 4).measurableSet v‖ ^ 2 := by
  let K := congruenceCore N (4 : ℝ)
  let R := surfaceFormCoreRestriction hN K (isCompact_congruenceCore hN 4).measurableSet
  change ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2 ≤
    4 * (‖v‖ ^ 2 - ‖(surfaceEnergyEmbedding hN).j v‖ ^ 2) + 6 * ‖R v‖ ^ 2
  refine UniformSpace.Completion.denseRange_coe.induction_on v ?_ ?_
  · apply isClosed_le <;> fun_prop
  · intro w
    let F := FormJet.coreSmooth hN w
    have hE := FormJet.coreSmooth_energy hN w
    have hvalue : smoothL2Embedding N F =
        (surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN) := by
      rw [FormJet.coreSmooth_embedding]
      exact ((surfacePositiveCore hN).inclusion_coe w).symm
    have hmass : ‖(surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN)‖ ^ 2 =
        ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
      rw [← hvalue, smoothL2Embedding_norm_sq_integral]
    have hform : ‖(w : SurfaceFormDomain hN)‖ ^ 2 =
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) +
          ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
      have hh := FormJet.coreSmooth_norm_sq hN w
      rw [smoothL2Embedding_norm_sq_integral] at hh
      simpa only [UniformSpace.Completion.norm_coe] using hh
    have hlocal : ‖R (w : SurfaceFormDomain hN)‖ ^ 2 =
        ∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2 := by
      change ‖domainCoreCut hN K _ (surfaceDomainInclusion N
        ((surfaceEnergyEmbedding hN).j (w : SurfaceFormDomain hN)))‖ ^ 2 = _
      rw [← hvalue, surfaceDomainInclusion_smooth]
      exact domainCoreCut_smooth_norm_sq hN F K _
    have hh := smooth_global_hardy hN F hE
    change _ ≤ _ + 6 * (∫ z in K ∩ congruenceDomain N, ‖F.val z‖ ^ 2) at hh
    rw [← hmass, ← hlocal] at hh
    linarith

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/LocalRellich.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set SpectralGap

noncomputable section


set_option maxHeartbeats 800000 in

theorem surfaceFormCoreRestriction_isCompactOperator {N : ℕ} (hN : 0 < N)
    {K : Set UpperHalfPlane} (hK : IsCompact K) :
    IsCompactOperator (surfaceFormCoreRestriction hN K hK.measurableSet) := by
  let R := surfaceFormCoreRestriction hN K hK.measurableSet
  let C := domainCoreCut hN K hK.measurableSet
  have ht : TotallyBounded (R '' Metric.closedBall 0 1) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    let η := min 1 (ε / (4 * (‖C‖ + 1)))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hηε : ‖C‖ * η < ε / 2 := by
      have hh := mul_le_mul_of_nonneg_right
        (min_le_right (1 : ℝ) (ε / (4 * (‖C‖ + 1))))
        (show 0 ≤ 4 * (‖C‖ + 1) by positivity)
      rw [div_mul_cancel₀ _ (show 4 * (‖C‖ + 1) ≠ 0 by positivity)] at hh
      change η * (4 * (‖C‖ + 1)) ≤ ε at hh
      nlinarith [norm_nonneg C]
    obtain ⟨b, B, hb, hbB, J, hcover⟩ := compact_subset_finite_cuspBoxes hK
    let S := (J.card : ℝ) * ((1 / b ^ 2) * (1 + Real.pi / ((N : ℝ) * b))) * 4
    have hS : 0 ≤ S := by dsimp [S]; positivity
    obtain ⟨L, hL1, hLε⟩ := exists_nat_inverse_square_lt hS
      (show 0 < ε ^ 2 / 16 by positivity)
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
    let Q : Set (BoundedContinuousFunction UpperHalfPlane ℂ) := closure {g |
      ∃ F : smoothL2Domain N, g = clippedPartialSum F (horizontalCutoff L) hb hbB.le ∧
        (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 ∧
        IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N) ∧
        (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4}
    have hQ : IsCompact Q := isCompact_closure_clippedPartialSum hN
      (horizontalCutoff L) hb hbB (by norm_num) (by norm_num)
    let A := domainCoreApproximation hN K hK.measurableSet
    refine ⟨A '' Q, hQ.image A.continuous, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hvnorm : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v hη
    have hwnorm : ‖w‖ < 2 := by
      have hh := dist_triangle (w : SurfaceFormDomain hN) v 0
      rw [dist_zero_right, dist_zero_right, dist_comm (w : SurfaceFormDomain hN) v,
        UniformSpace.Completion.norm_coe] at hh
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
    change ‖w‖ ^ 2 = _ + _ at hn
    have hm0 : 0 ≤ ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 :=
      integral_nonneg (fun _ => sq_nonneg _)
    have he0 : 0 ≤ ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      integral_nonneg (PeriodizationEnergy.energy_nonneg _)
    have hmass : (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) ≤ 4 := by nlinarith [norm_nonneg w]
    have henergy : (∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z) ≤ 4 := by
      nlinarith [norm_nonneg w]
    let g := clippedPartialSum F (horizontalCutoff L) hb hbB.le
    refine ⟨A g, ⟨g, subset_closure ⟨F, rfl, hmass, hE, henergy⟩, rfl⟩, ?_⟩
    have hlocal : (L : ℝ) ^ 2 * (∫ z in K, ‖F.val z - g z‖ ^ 2) ≤ S :=
      (smooth_compact_fourier_tail_le hN F hE hK hb hbB.le J hcover L).trans
        (mul_le_mul_of_nonneg_left henergy (by positivity))
    have hlocal' : (∫ z in K, ‖F.val z - g z‖ ^ 2) ≤ S / (L : ℝ) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hLpos)).mpr
      nlinarith
    have herr := (domainCoreCut_smooth_error_le hN F hK g).trans hlocal'
    change ‖C (domainValue F) - A g‖ ^ 2 ≤ _ at herr
    have herr' : ‖C (domainValue F) - A g‖ < ε / 4 := by
      nlinarith [norm_nonneg (C (domainValue F) - A g)]
    have hdf : ‖surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v) - domainValue F‖ < η := by
      rw [← surfaceDomainInclusion_smooth, ← map_sub, (surfaceDomainInclusion N).norm_map,
        norm_sub_rev]
      exact hd
    have hcut : ‖R v - C (domainValue F)‖ ≤ ‖C‖ * η := by
      change ‖C (surfaceDomainInclusion N ((surfaceEnergyEmbedding hN).j v)) - C (domainValue F)‖ ≤ _
      rw [← map_sub]
      exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdf.le (norm_nonneg _))
    have htriangle := norm_add_le (R v - C (domainValue F)) (C (domainValue F) - A g)
    rw [sub_add_sub_cancel] at htriangle
    rw [dist_eq_norm]
    linarith
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall R.toLinearMap
    (by norm_num : (0 : ℝ) < 1)).mpr
  exact ht.closure.isCompact_of_isClosed isClosed_closure

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/SpectralGap/CuspSmoothFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff ComplexConjugate

noncomputable section

lemma periodic_heightFourierCoefficient_horizontalSecond {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (horizontalSecond F) n y =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * heightFourierCoefficient F n y := by
  have hp (x : ℝ) : F (UpperHalfPlane.ofComplex (⟨x + 1, y⟩ : ℂ)) =
      F (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) := by
    have hh := hper 1 (horocyclePoint x y hy)
    rw [← horocyclePoint_add_int] at hh
    simpa only [horocyclePoint, Int.cast_one, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x + 1, y⟩ : ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy] using hh
  have hh := integral_second_mul_phase (hF.horizontal y hy) hp (-n)
  unfold heightFourierCoefficient
  convert hh using 1
  · apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  · simp only [Int.cast_neg, mul_neg, neg_sq]

lemma periodic_heightFourierCoefficient_laplacian {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (hyperbolicLaplacian F) n y =
      (y ^ 2 : ℝ) • ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) •
        heightFourierCoefficient F n y) - iteratedDeriv 2 (heightFourierCoefficient F n) y) := by
  have hiH := (horizontalSecond_integrand_continuous hF n hy).intervalIntegrable (μ := volume) 0 1
  have hiV := (heightFourierIntegrand_continuous hF.verticalSecond_continuous n hy).intervalIntegrable (μ := volume) 0 1
  have he (x : ℝ) : hyperbolicLaplacian F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x =
      (-(y ^ 2) : ℝ) • (horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x +
        verticalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    rw [hyperbolicLaplacian, UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    change (-(y ^ 2) : ℝ) • (_ + _) * phase (-n) x = (-(y ^ 2) : ℝ) • (_ + _)
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  change (∫ x in (0 : ℝ)..1, hyperbolicLaplacian F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = _
  simp_rw [he]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_add hiH hiV]
  change (-(y ^ 2) : ℝ) • (heightFourierCoefficient (horizontalSecond F) n y +
    heightFourierCoefficient (verticalSecond F) n y) = _
  rw [periodic_heightFourierCoefficient_horizontalSecond hF hper n hy,
    ← heightFourierCoefficient_secondDeriv hF n hy]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring

lemma modularCuspChart_laplacian {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    hyperbolicLaplacian (modularCuspChart hN F g) z =
      hyperbolicLaplacian F.val (g • (widthDilation hN • z)) := by
  have hG := F.property.2.1.mobius g
  have hd := hyperbolicLaplacian_realMobius (f := fun w => F.val (g • w)) (widthDilation hN) z
    ((hG (widthDilation hN • z)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  have hg := hyperbolicLaplacian_mobius g (widthDilation hN • z)
    ((F.property.2.1 _).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  exact hd.trans hg

theorem periodic_zeroMode_height_green {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient F 0 y))) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (hyperbolicLaplacian F) 0 y)) := by
  have hl (y : ℝ) (hy : 0 < y) : (1 / y ^ 2 : ℝ) •
      (laplacianHeight 0 φ y * conj (heightFourierCoefficient F 0 y)) =
      -(iteratedDeriv 2 φ y * conj (heightFourierCoefficient F 0 y)) := by
    simp only [laplacianHeight, Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_smul, zero_sub, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  have hr (y : ℝ) (hy : 0 < y) : (1 / y ^ 2 : ℝ) •
      (φ y * conj (heightFourierCoefficient (hyperbolicLaplacian F) 0 y)) =
      -(φ y * conj (iteratedDeriv 2 (heightFourierCoefficient F 0) y)) := by
    rw [periodic_heightFourierCoefficient_laplacian hF hper 0 hy]
    simp only [Int.cast_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_smul, zero_sub,
      Complex.real_smul, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_neg, integral_neg]
  congr 1
  rw [setIntegral_Ioi_eq_integral_of_height_support hb (fun y hy =>
      secondDeriv_support_height_interval φ hcut (left_ne_zero_of_mul hy)),
    setIntegral_Ioi_eq_integral_of_height_support hb (fun y hy => hcut y (left_ne_zero_of_mul hy))]
  exact integral_second_mul_conj_eq_mul_second_of_positive hφ
    (fun y hy => (heightFourierCoefficient_contDiffOn hF 0).contDiffAt (isOpen_Ioi.mem_nhds hy)) hb hcut

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/Hecke/LevelEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal

noncomputable section


theorem invariant_integrable_level_and_integral_le {N M : ℕ} (hM : 0 < M)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hpos : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) :
    IntegrableOn F (congruenceDomain M) ∧ (∫ z in congruenceDomain M, F z) ≤
      (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, F z := by
  have hb := invariant_lintegral_level_le_card hM (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z))
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos)] at hb
  have hJ : IntegrableOn F (congruenceDomain M) := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain M, ‖F z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hpos _)] using hb.trans_lt
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hpos),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg hpos))).mp hb

lemma effectiveGamma0_level_mono {N M : ℕ} (hNM : N ∣ M) : effectiveGamma0 M ≤ effectiveGamma0 N :=
  Subgroup.map_mono (gamma0_level_mono hNM)

def smoothLevelPullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    smoothL2Domain M := by
  have hMass := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hbound := invariant_integrable_level_and_integral_le hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hMass
  refine ⟨F.val, ?_, F.property.2.1, ?_⟩
  · intro h z
    exact F.property.1 ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z
  · exact (memLp_two_iff_integrable_sq_norm F.property.2.1.continuous.measurable.aestronglyMeasurable).mpr hbound.1

lemma smoothLevelPullback_mass_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    (∫ z in congruenceDomain M, ‖(smoothLevelPullback hNM hM F).val z‖ ^ 2) ≤
      (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, ‖F.val z‖ ^ 2 := by
  have hMass := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  exact (invariant_integrable_level_and_integral_le hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hMass).2

theorem smoothLevelPullback_energy_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain N)) :
    IntegrableOn (PeriodizationEnergy.energy (smoothLevelPullback hNM hM F).val) (congruenceDomain M) ∧
      (∫ z in congruenceDomain M, PeriodizationEnergy.energy (smoothLevelPullback hNM hM F).val z) ≤
        (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  exact invariant_integrable_level_and_integral_le hM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z)) hE

lemma levelPullback_smooth {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain N) :
    levelPullback hNM hM (smoothL2Embedding N F) = smoothL2Embedding M (smoothLevelPullback hNM hM F) := by
  let G := smoothLevelPullback hNM hM F
  have hGm : Measurable (smoothSurfaceFunction G) :=
    measurable_from_quotient.mpr G.property.2.1.continuous.measurable
  have hq : levelRep hNM (smoothL2Embedding N F) =ᵐ[quotientArea M] smoothSurfaceFunction G := by
    change ∀ᵐ q ∂quotientArea M, levelRep hNM (smoothL2Embedding N F) q = smoothSurfaceFunction G q
    apply (ae_map_iff (show Measurable (surfaceProjection M) from measurable_quotient_mk'').aemeasurable
      (measurableSet_eq_fun (levelRep_measurable hNM (smoothL2Embedding N F)) hGm)).mpr
    exact ae_restrict_of_ae (surfaceL2Lift_smooth_ae F)
  apply Lp.ext
  filter_upwards [levelPullback_coe_ae hNM hM (smoothL2Embedding N F), hq,
    (smoothSurfaceFunction_memLp G).coeFn_toLp] with q hu hq hG
  change smoothL2Embedding M G q = smoothSurfaceFunction G q at hG
  exact hu.trans (hq.trans hG.symm)

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/LevelDegree.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare
open scoped ENNReal ComplexConjugate

noncomputable section


def levelDegree (N M : ℕ) : ℕ := Nat.card (TauCetiPort.Hecke.EffectiveLevelIndex N M)

lemma levelDegree_pos (N M : ℕ) (hM : 0 < M) : 0 < levelDegree N M := by
  letI : NeZero M := ⟨hM.ne'⟩
  exact Nat.card_pos

theorem invariant_lintegral_level_eq_degree {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z) :
    (∫⁻ z in congruenceDomain M, F z) =
      (levelDegree N M : ℝ≥0∞) * ∫⁻ z in congruenceDomain N, F z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (TauCetiPort.Hecke.EffectiveLevelIndex N M)
  rw [← TauCetiPort.Hecke.lintegral_relative_trace hNM F hF
    (fun h z => hinv ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z)]
  have he (q : TauCetiPort.Hecke.EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      F ((q.out : effectiveModular)⁻¹ • z) = F z := hinv q.out⁻¹ z
  simp_rw [he]
  simp_rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lintegral_const_mul' _ _ (by simp)]
  simp only [levelDegree, Nat.card_eq_fintype_card]

theorem invariant_integral_level_eq_degree {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (F : UpperHalfPlane → ℝ) (hF : Measurable F) (hpos : ∀ z, 0 ≤ F z)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (hI : IntegrableOn F (congruenceDomain N)) :
    (∫ z in congruenceDomain M, F z) =
      (levelDegree N M : ℝ) * ∫ z in congruenceDomain N, F z := by
  have hJ := (invariant_integrable_level_and_integral_le hM F hF hpos hinv hI).1
  have he := invariant_lintegral_level_eq_degree hNM hM (fun z => ENNReal.ofReal (F z))
    hF.ennreal_ofReal (fun h z => congrArg ENNReal.ofReal (hinv h z))
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hpos),
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hpos),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hpos)
    (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hpos))).mp he

theorem levelPullback_norm_sq_eq {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    ‖levelPullback hNM hM u‖ ^ 2 = (levelDegree N M : ℝ) * ‖u‖ ^ 2 := by
  rw [← surfaceL2Lift_square_mass (levelPullback hNM hM u)]
  have he : (∫ z in congruenceDomain M, ‖surfaceL2Lift (levelPullback hNM hM u) z‖ ^ 2) =
      ∫ z in congruenceDomain M, ‖surfaceL2Lift u z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u)] with z hz
    rw [hz]
  rw [he]
  have hI := (memLp_two_iff_integrable_sq_norm
    (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
      (surfaceL2Lift_memLp_fundamentalDomain u)
  rw [invariant_integral_level_eq_degree hNM hM (fun z => ‖surfaceL2Lift u z‖ ^ 2)
    ((surfaceL2Lift_measurable u).norm.pow_const 2) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (surfaceL2Lift_invariant u h z)) hI,
    surfaceL2Lift_square_mass]

lemma surface_inner_eq_lift_integral {N : ℕ} (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u v = ∫ z in congruenceDomain N, surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
  rw [L2.inner_def]
  have he : (∫ q : CongruenceSurface N, inner ℂ (u q) (v q) ∂quotientArea N) =
      ∫ q : CongruenceSurface N, surfaceL2MeasurableRep v q * conj (surfaceL2MeasurableRep u q)
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [surfaceL2MeasurableRep_ae u, surfaceL2MeasurableRep_ae v] with q hu hv
    rw [RCLike.inner_apply, hu, hv]
  rw [he, quotientArea]
  have hm : AEStronglyMeasurable (fun q : CongruenceSurface N =>
      surfaceL2MeasurableRep v q * conj (surfaceL2MeasurableRep u q)) (quotientArea N) :=
    ((surfaceL2MeasurableRep_measurable v).mul
      (Complex.continuous_conj.measurable.comp (surfaceL2MeasurableRep_measurable u))).aestronglyMeasurable
  exact integral_map (show Measurable (surfaceProjection N) from measurable_quotient_mk'').aemeasurable hm

theorem levelPullback_inner {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (levelPullback hNM hM u) (levelPullback hNM hM v) =
      (levelDegree N M : ℂ) * inner ℂ u v := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (TauCetiPort.Hecke.EffectiveLevelIndex N M)
  rw [surface_inner_eq_lift_integral]
  have he : (∫ z in congruenceDomain M, surfaceL2Lift (levelPullback hNM hM v) z *
      conj (surfaceL2Lift (levelPullback hNM hM u) z)) =
      ∫ z in congruenceDomain M, surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u),
      ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM v)] with z hu hv
    rw [hu, hv]
  rw [he]
  have hU : MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM u).1
  have hV : MemLp (surfaceL2Lift v) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable v).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM v).1
  have hi : IntegrableOn (fun z => surfaceL2Lift v z * conj (surfaceL2Lift u z)) (congruenceDomain M) :=
    hV.integrable_mul hU.star
  rw [TauCetiPort.Hecke.integral_relative_trace hNM _ hi
    (fun h z => by
      change surfaceL2Lift v ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z) *
        conj (surfaceL2Lift u ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z)) = _
      rw [surfaceL2Lift_invariant v ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z,
        surfaceL2Lift_invariant u ⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ z])]
  have ht (q : TauCetiPort.Hecke.EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      surfaceL2Lift v ((q.out : effectiveModular)⁻¹ • z) *
        conj (surfaceL2Lift u ((q.out : effectiveModular)⁻¹ • z)) = surfaceL2Lift v z * conj (surfaceL2Lift u z) := by
    change surfaceL2Lift v (q.out⁻¹ • z) * conj (surfaceL2Lift u (q.out⁻¹ • z)) = _
    rw [surfaceL2Lift_invariant v q.out⁻¹ z, surfaceL2Lift_invariant u q.out⁻¹ z]
  simp_rw [ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← surface_inner_eq_lift_integral]
  simp only [levelDegree, Nat.card_eq_fintype_card]

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/TraceEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare TauCetiPort.Hecke
open scoped ENNReal

noncomputable section


lemma relative_density_integrable_bound {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (H G : UpperHalfPlane → ℝ)
    (hH : Measurable H) (hG : Measurable G) (hH0 : ∀ z, 0 ≤ H z) (hG0 : ∀ z, 0 ≤ G z)
    (hinv : ∀ (h : effectiveGamma0 M) z, H (h • z) = H z)
    (hI : IntegrableOn H (congruenceDomain M)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z, G z ≤ C * ∑ q : EffectiveLevelIndex N M, H ((q.out : effectiveModular)⁻¹ • z)) :
    IntegrableOn G (congruenceDomain N) ∧ (∫ z in congruenceDomain N, G z) ≤
      C * ∫ z in congruenceDomain M, H z := by
  have hp (z : UpperHalfPlane) : ENNReal.ofReal (G z) ≤ ENNReal.ofReal C *
      ∑' q : EffectiveLevelIndex N M, ENNReal.ofReal (H ((q.out : effectiveModular)⁻¹ • z)) := by
    apply (ENNReal.ofReal_le_ofReal (hbound z)).trans_eq
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hH0 _), tsum_fintype]
  have hb : (∫⁻ z in congruenceDomain N, ENNReal.ofReal (G z)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ z in congruenceDomain M, H z) := by
    calc
      _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal C *
          ∑' q : EffectiveLevelIndex N M, ENNReal.ofReal (H ((q.out : effectiveModular)⁻¹ • z)) := lintegral_mono hp
      _ = ENNReal.ofReal C * ∫⁻ z in congruenceDomain M, ENNReal.ofReal (H z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_relative_trace hNM _ hH.ennreal_ofReal
            (fun h z => congrArg ENNReal.ofReal (hinv h z))]
      _ = _ := by rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hH0)]
  have hJ : IntegrableOn G (congruenceDomain N) := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖G z‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (hG0 _)] using hb.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  refine ⟨hJ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hJ (Filter.Eventually.of_forall hG0),
    ← ENNReal.ofReal_mul hC] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg hH0))).mp hb

lemma relativeTrace_coordinateSmooth {N M : ℕ} [Fintype (EffectiveLevelIndex N M)]
    {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) : CoordinateSmooth (relativeTrace N M F) := by
  have he : relativeTrace N M F = fun z => ∑ q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z) := by
    funext z
    exact tsum_fintype _
  rw [he]
  intro z
  exact ContDiffAt.sum (fun q _ => effective_coordinateSmooth hF ((q.out : effectiveModular)⁻¹) z)

theorem relativeTrace_mass_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) :
    IntegrableOn (fun z => ‖relativeTrace N M F.val z‖ ^ 2) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, ‖relativeTrace N M F.val z‖ ^ 2) ≤
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, ‖F.val z‖ ^ 2 := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply relative_density_integrable_bound hNM
    (fun z => ‖F.val z‖ ^ 2) (fun z => ‖relativeTrace N M F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable
    ((relativeTrace_coordinateSmooth F.property.2.1).continuous.norm.pow 2).measurable
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z))
    ((memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2)
    (Nat.cast_nonneg _)
  intro z
  have hh := PeriodizationEnergy.norm_sum_sq_le_card_sum_sq Finset.univ
    (fun q : EffectiveLevelIndex N M => F.val ((q.out : effectiveModular)⁻¹ • z))
  simpa only [relativeTrace, tsum_fintype, Finset.card_univ, levelDegree, Nat.card_eq_fintype_card] using hh

def smoothLevelTrace {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) : smoothL2Domain N := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  exact ⟨relativeTrace N M F.val, relativeTrace_invariant F.val F.property.1,
    relativeTrace_coordinateSmooth F.property.2.1,
    (memLp_two_iff_integrable_sq_norm (relativeTrace_coordinateSmooth F.property.2.1).continuous.measurable.aestronglyMeasurable).mpr
      (relativeTrace_mass_bound hNM hM F).1⟩

theorem smoothLevelTrace_energy_bound {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M)
    (hE : IntegrableOn (PeriodizationEnergy.energy F.val) (congruenceDomain M)) :
    IntegrableOn (PeriodizationEnergy.energy (smoothLevelTrace hNM hM F).val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, PeriodizationEnergy.energy (smoothLevelTrace hNM hM F).val z) ≤
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply relative_density_integrable_bound hNM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy (relativeTrace N M F.val))
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable
    (PeriodizationEnergy.energy_continuous (relativeTrace_coordinateSmooth F.property.2.1)).measurable
    (PeriodizationEnergy.energy_nonneg _) (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z)) hE (Nat.cast_nonneg _)
  intro z
  have hh := energy_finset_sum_le Finset.univ
    (fun q : EffectiveLevelIndex N M => fun w => F.val ((q.out : effectiveModular)⁻¹ • w))
    (fun q _ => effective_coordinateSmooth F.property.2.1 ((q.out : effectiveModular)⁻¹)) z
  simp_rw [energy_effective F.property.2.1] at hh
  have he : relativeTrace N M F.val = fun w => ∑ q : EffectiveLevelIndex N M,
      F.val ((q.out : effectiveModular)⁻¹ • w) := by
    funext w
    exact tsum_fintype _
  rw [he]
  simpa only [Finset.card_univ, levelDegree, Nat.card_eq_fintype_card] using hh

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/TracePairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare TauCetiPort.Hecke
open scoped Pointwise ComplexConjugate

noncomputable section


lemma relative_summand_integrable {N M : ℕ} (hNM : N ∣ M) (F : UpperHalfPlane → ℂ)
    (hI : IntegrableOn F (congruenceDomain M))
    (hinv : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z) (q : EffectiveLevelIndex N M) :
    IntegrableOn (fun z => F ((q.out : effectiveModular)⁻¹ • z)) (congruenceDomain N) := by
  have hrel : IntegrableOn F (relativeDomain N M) :=
    ((relativeDomain_isFundamentalDomain hNM).integrableOn_iff
      (isFundamentalDomain_congruenceDomain M) hinv).mpr hI
  have hsub : (q.out : effectiveModular)⁻¹ • congruenceDomain N ⊆ relativeDomain N M :=
    Set.subset_iUnion (fun r : EffectiveLevelIndex N M => (r.out : effectiveModular)⁻¹ • congruenceDomain N) q
  have hm := (effective_measurePreserving ((q.out : effectiveModular)⁻¹)).restrict_image_emb
    (measurableEmbedding_const_smul _) (congruenceDomain N)
  rw [Set.image_smul] at hm
  exact (hm.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr (hrel.mono_set hsub)

theorem integral_relativeTrace_mul {N M : ℕ} (hNM : N ∣ M)
    [Fintype (EffectiveLevelIndex N M)] (F G : UpperHalfPlane → ℂ)
    (hF : ∀ (h : effectiveGamma0 M) z, F (h • z) = F z)
    (hG : ∀ (g : effectiveGamma0 N) z, G (g • z) = G z)
    (hI : IntegrableOn (fun z => F z * G z) (congruenceDomain M)) :
    (∫ z in congruenceDomain M, F z * G z) =
      ∫ z in congruenceDomain N, relativeTrace N M F z * G z := by
  have hinv (h : effectiveGamma0 M) (z : UpperHalfPlane) : F (h • z) * G (h • z) = F z * G z := by
    change F (h • z) * G ((⟨h.val, effectiveGamma0_level_mono hNM h.property⟩ : effectiveGamma0 N) • z) = _
    rw [hF, hG]
  have hq (q : EffectiveLevelIndex N M) (z : UpperHalfPlane) :
      F ((q.out : effectiveModular)⁻¹ • z) * G ((q.out : effectiveModular)⁻¹ • z) =
        F ((q.out : effectiveModular)⁻¹ • z) * G z := by
    change F ((q.out : effectiveModular)⁻¹ • z) * G (q.out⁻¹ • z) = _
    rw [hG]
  have hi (q : EffectiveLevelIndex N M) :
      IntegrableOn (fun z => F ((q.out : effectiveModular)⁻¹ • z) * G z) (congruenceDomain N) := by
    apply (relative_summand_integrable hNM (fun z => F z * G z) hI hinv q).congr
    filter_upwards [] with z
    exact hq q z
  rw [integral_relative_trace hNM _ hI hinv]
  simp_rw [hq]
  rw [← integral_finsetSum Finset.univ (fun q _ => hi q)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [relativeTrace, tsum_fintype, Finset.sum_mul]

theorem levelPullback_adjoint_smooth {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M) (F : smoothL2Domain M) :
    (levelPullback hNM hM).adjoint (smoothL2Embedding M F) =
      smoothL2Embedding N (smoothLevelTrace hNM hM F) := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI := Fintype.ofFinite (EffectiveLevelIndex N M)
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have huM : MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain M)) :=
    (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
      (surfaceL2Lift_level_integrable_and_mass_le hM u).1
  have hI : IntegrableOn (fun z => F.val z * conj (surfaceL2Lift u z)) (congruenceDomain M) :=
    F.property.2.2.integrable_mul huM.star
  calc
    _ = ∫ z in congruenceDomain M, F.val z * conj (surfaceL2Lift u z) := by
      rw [surface_inner_eq_lift_integral]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (surfaceL2Lift_levelPullback_ae hNM hM u),
        ae_restrict_of_ae (surfaceL2Lift_smooth_ae F)] with z hu hF
      rw [hu, hF]
    _ = ∫ z in congruenceDomain N, relativeTrace N M F.val z * conj (surfaceL2Lift u z) :=
      integral_relativeTrace_mul hNM F.val (fun z => conj (surfaceL2Lift u z)) F.property.1
        (fun g z => congrArg conj (surfaceL2Lift_invariant u g z)) hI
    _ = _ := by
      rw [surface_inner_eq_lift_integral]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (surfaceL2Lift_smooth_ae (smoothLevelTrace hNM hM F))] with z hF
      rw [hF]
      rfl

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/SmoothCuspCharacterization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


lemma stripMean_continuous {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F) :
    Continuous (stripMean F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ((heightFourierCoefficient_contDiffOn hF 0).continuousOn.continuousAt
    (isOpen_Ioi.mem_nhds z.im_pos)).comp UpperHalfPlane.continuous_im.continuousAt

lemma zeroMean_of_stripLp_mem_cusp {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {b : ℝ} (hb : 0 < b)
    (hLp : MemLp F 2 (volume.restrict (highStrip b)))
    (hc : hLp.toLp F ∈ stripCuspSpace b) :
    ∀ y, b < y → heightFourierCoefficient F 0 y = 0 := by
  let hp := stripMean_memLp hF hper hb
    ((memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).mp hLp)
  let p := hp.toLp (stripMean F)
  have hgen : p ∈ Submodule.span ℂ (stripHeightGenerators b) :=
    Submodule.subset_span ⟨heightFourierCoefficient F 0,
      heightFourierCoefficient_measurable hF.continuous.measurable 0, hp, rfl⟩
  have hi : inner ℂ (hLp.toLp F) p = 0 := (Submodule.mem_orthogonal' _ _).mp hc p hgen
  have he := stripMean_inner_eq_self hF hper hb hLp
  change inner ℂ (hLp.toLp F) p = inner ℂ p p at he
  have hz : p = 0 := inner_self_eq_zero.mp (he.symm.trans hi)
  have hae : stripMean F =ᵐ[volume.restrict (highStrip b)] 0 := by
    have hpAE := hp.coeFn_toLp
    change p =ᵐ[volume.restrict (highStrip b)] stripMean F at hpAE
    rw [hz] at hpAE
    exact hpAE.symm.trans (Lp.coeFn_zero _ _ _)
  let U : Set UpperHalfPlane := {z | 0 < z.re ∧ z.re < 1 ∧ b < z.im}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
      ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hsub : U ⊆ highStrip b := by rintro z ⟨hx, hx', hy⟩; exact ⟨⟨hx.le, hx'⟩, hy.le⟩
  have hpoint := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
    hU (stripMean_continuous hF).continuousOn continuousOn_const
  intro y hy
  let z := horocyclePoint (1 / 2) y (hb.trans hy)
  exact @hpoint z ⟨by norm_num [z, horocyclePoint], by norm_num [z, horocyclePoint], hy⟩

theorem smooth_mem_allCuspSurfaceSpace_iff {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N) :
    smoothL2Embedding N F ∈ allCuspSurfaceSpace hN ↔ IsAllCuspidal hN F := by
  refine ⟨fun hc g y hy => ?_, smooth_mem_allCuspSurfaceSpace hN F⟩
  have hh := (mem_allCuspSurfaceSpace_iff hN _).mp hc g ⟨y / 2, half_pos hy⟩
  rw [cuspLpPullback_smooth] at hh
  exact zeroMean_of_stripLp_mem_cusp (modularCuspChart_coordinateSmooth hN F g)
    (modularCuspChart_periodic hN F g) (half_pos hy) (smoothCusp_memLp hN F g (half_pos hy)) hh
    y (half_lt_self hy)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/SpectralGap/Hecke/CuspPeriodic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare
open scoped MatrixGroups

noncomputable section

lemma periodic_integral_affine_eq_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) (hz : (∫ x in (0 : ℝ)..1, f x) = 0)
    {a : ℝ} (ha : a ≠ 0) (t : ℝ) (L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L, f (a * x + t)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_add f ha t, mul_zero, zero_add, hk]
  have he := hp.intervalIntegral_add_zsmul_eq (k : ℤ) t (fun u v => hf.intervalIntegrable u v)
  have hs := hp.intervalIntegral_add_eq t 0
  simp only [zero_add] at hs
  rw [hs, hz, smul_zero] at he
  have ht : t + (k : ℤ) • (1 : ℝ) = (k : ℝ) + t := by simp [add_comm]
  rw [ht] at he
  rw [he, smul_zero]

lemma periodic_integral_eq_zero_of_nat_multiple {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1) {p : ℕ} (hp : 0 < p)
    (hz : (∫ x in (0 : ℝ)..(p : ℝ), f x) = 0) :
    (∫ x in (0 : ℝ)..1, f x) = 0 := by
  have he := hper.intervalIntegral_add_zsmul_eq (p : ℤ) 0 (fun u v => hf.intervalIntegrable u v)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at he
  rw [hz] at he
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (mul_eq_zero.mp he.symm).resolve_left hc

theorem allCuspidal_affine_row_integral_eq_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) (hc : IsAllCuspidal hN F) (g : SL(2, ℤ))
    {y a : ℝ} (hy : 0 < y) (ha : 0 < a) (t L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L,
      modularCuspChart hN F g (horocyclePoint (a * x + t) (a * y) (mul_pos ha hy))) = 0 := by
  let f : ℝ → ℂ := fun x => modularCuspChart hN F g (horocyclePoint x (a * y) (mul_pos ha hy))
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, a * y⟩ : ℂ) =
      horocyclePoint x (a * y) (mul_pos ha hy) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mul_pos ha hy)]
    rfl
  have hsm := (modularCuspChart_coordinateSmooth hN F g).horizontal (a * y) (mul_pos ha hy)
  have hf : Continuous f := by simpa only [hcoord] using hsm.continuous
  have hp : Function.Periodic f 1 := by
    intro x
    have he := modularCuspChart_periodic hN F g 1 (horocyclePoint x (a * y) (mul_pos ha hy))
    have hh : (1 : ℝ) +ᵥ horocyclePoint x (a * y) (mul_pos ha hy) =
        horocyclePoint (x + 1) (a * y) (mul_pos ha hy) := by
      simpa only [Int.cast_one] using
        (horocyclePoint_add_int 1 x (a * y) (mul_pos ha hy)).symm
    simpa only [Int.cast_one, hh] using he
  have hz : (∫ x in (0 : ℝ)..1, f x) = 0 := by
    have hh := hc g (a * y) (mul_pos ha hy)
    simpa only [heightFourierCoefficient, phase, neg_zero, Int.cast_zero, zero_mul,
      Complex.exp_zero, mul_one, hcoord] using hh
  exact periodic_integral_affine_eq_zero hf hp hz ha.ne' t L k hk

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/LevelForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport

noncomputable section


theorem exists_coreLevelFormPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    ∃ v : SurfaceFormDomain hM,
      (surfaceEnergyEmbedding hM).j v = levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) ∧
      ‖v‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hN x
  let G := smoothLevelPullback hNM hM F
  have hcover : HasHeightCover M G.val := heightCover_change_level hM (coreSmooth_heightCover hN x)
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ :=
    exists_denominator_of_heightCover hM G hcover
  obtain ⟨hE, v, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hM G hχ ha hχcut hχcover
  have hvalue : (surfaceEnergyEmbedding hM).j v =
      levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) := by
    rw [hj, ← levelPullback_smooth hNM hM F, FormJet.coreSmooth_embedding]
  refine ⟨v, hvalue, ?_⟩
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hmass := smoothLevelPullback_mass_bound hNM hM F
  have henergy := (smoothLevelPullback_energy_bound hNM hM F (FormJet.coreSmooth_energy hN x)).2
  have hx := FormJet.coreSmooth_norm_sq hN x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  calc
    _ = (∫ z in congruenceDomain M, ‖G.val z‖ ^ 2) +
        ∫ z in congruenceDomain M, PeriodizationEnergy.energy G.val z := hn
    _ ≤ (Nat.card (CongruenceCoset M) : ℝ) * (∫ z in congruenceDomain N, ‖F.val z‖ ^ 2) +
        (Nat.card (CongruenceCoset M) : ℝ) * ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z :=
      (add_le_add) hmass henergy
    _ = _ := by rw [hx]; ring

def coreLevelFormValue {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) : SurfaceFormDomain hM :=
  (exists_coreLevelFormPullback hN hM hNM x).choose

lemma coreLevelFormValue_spec {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    (surfaceEnergyEmbedding hM).j (coreLevelFormValue hN hM hNM x) =
      levelPullback hNM hM ((surfacePositiveCore hN).coreInclusion x) ∧
      ‖coreLevelFormValue hN hM hNM x‖ ^ 2 ≤ (Nat.card (CongruenceCoset M) : ℝ) * ‖x‖ ^ 2 :=
  (exists_coreLevelFormPullback hN hM hNM x).choose_spec

def coreLevelFormLinear {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hN).FormCore →ₗ[ℂ] SurfaceFormDomain hM where
  toFun := coreLevelFormValue hN hM hNM
  map_add' x y := by
    apply (surfaceEnergyEmbedding hM).injective
    simp only [map_add, (coreLevelFormValue_spec hN hM hNM _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding hM).injective
    simp only [map_smul, RingHom.id_apply, (coreLevelFormValue_spec hN hM hNM _).1]

def coreLevelForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hN).FormCore →L[ℂ] SurfaceFormDomain hM := by
  let C := (Nat.card (CongruenceCoset M) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact (coreLevelFormLinear hN hM hNM).mkContinuous (Real.sqrt C) (fun x => by
    change ‖coreLevelFormValue hN hM hNM x‖ ≤ Real.sqrt C * ‖x‖
    have hs := (coreLevelFormValue_spec hN hM hNM x).2
    have hsq := Real.sq_sqrt hC
    have hp : (Real.sqrt C * ‖x‖) ^ 2 = C * ‖x‖ ^ 2 := by rw [mul_pow, hsq]
    nlinarith [norm_nonneg (coreLevelFormValue hN hM hNM x),
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)])

def levelFormPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    SurfaceFormDomain hN →L[ℂ] SurfaceFormDomain hM :=
  (coreLevelForm hN hM hNM).fromCompletion

theorem levelFormPullback_value {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hM).j (levelFormPullback hN hM hNM v) =
      levelPullback hNM hM ((surfaceEnergyEmbedding hN).j v) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hM).j.continuous.comp
      (levelFormPullback hN hM hNM).continuous)
      ((levelPullback hNM hM).continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding hM).j
      ((coreLevelForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hN)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding hM).j (coreLevelFormValue hN hM hNM x) =
      levelPullback hNM hM ((surfacePositiveCore hN).inclusion (x : SurfaceFormDomain hN))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreLevelFormValue_spec hN hM hNM x).1

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/LevelFormDegree.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport

noncomputable section


lemma formLift_norm_sq_of_heightCover {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (hc : HasHeightCover N F.val) (v : SurfaceFormDomain hN)
    (hv : (surfaceEnergyEmbedding hN).j v = smoothL2Embedding N F) :
    ‖v‖ ^ 2 = ‖smoothL2Embedding N F‖ ^ 2 +
      ∫ z in congruenceDomain N, PeriodizationEnergy.energy F.val z := by
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ := exists_denominator_of_heightCover hN F hc
  obtain ⟨_hE, w, hw, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hN F hχ ha hχcut hχcover
  have he : v = w := (surfaceEnergyEmbedding hN).injective (hv.trans hw.symm)
  rwa [he]

lemma coreLevelFormValue_norm_sq_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hN).FormCore) :
    ‖coreLevelFormValue hN hM hNM x‖ ^ 2 = (levelDegree N M : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hN x
  let G := smoothLevelPullback hNM hM F
  have hcover : HasHeightCover M G.val := heightCover_change_level hM (coreSmooth_heightCover hN x)
  have hv := (coreLevelFormValue_spec hN hM hNM x).1
  rw [← FormJet.coreSmooth_embedding hN x, levelPullback_smooth hNM hM F] at hv
  have hn := formLift_norm_sq_of_heightCover hM G hcover (coreLevelFormValue hN hM hNM x) hv
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hmassN := (memLp_two_iff_integrable_sq_norm F.property.2.2.aestronglyMeasurable).mp F.property.2.2
  have hm := invariant_integral_level_eq_degree hNM hM (fun z => ‖F.val z‖ ^ 2)
    (F.property.2.1.continuous.norm.pow 2).measurable (fun _ => sq_nonneg _)
    (fun h z => congrArg (fun c : ℂ => ‖c‖ ^ 2) (F.property.1 h z)) hmassN
  have he := invariant_integral_level_eq_degree hNM hM (PeriodizationEnergy.energy F.val)
    (PeriodizationEnergy.energy_continuous F.property.2.1).measurable (PeriodizationEnergy.energy_nonneg _)
    (fun h z => congrArg Complex.re (dirichletDensity_smooth_invariant F F h z))
    (FormJet.coreSmooth_energy hN x)
  have hx := FormJet.coreSmooth_norm_sq hN x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  change ‖coreLevelFormValue hN hM hNM x‖ ^ 2 =
    (∫ z in congruenceDomain M, ‖F.val z‖ ^ 2) +
      ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z at hn
  rw [hn, hm, he, hx]
  ring

theorem levelFormPullback_norm_sq_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    ‖levelFormPullback hN hM hNM v‖ ^ 2 = (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((levelFormPullback hN hM hNM).continuous.norm.pow 2)
      ((continuous_norm.pow 2).const_mul (levelDegree N M : ℝ))
  · intro x
    change ‖(coreLevelForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hN)‖ ^ 2 = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact coreLevelFormValue_norm_sq_eq hN hM hNM x

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/TraceForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspTransport TauCetiPort.Hecke

noncomputable section


set_option maxHeartbeats 600000 in
lemma trace_heightCover {N M : ℕ} (hNM : N ∣ M) {F : UpperHalfPlane → ℂ}
    (hF : HasHeightCover M F) : HasHeightCover N (relativeTrace N M F) := by
  obtain ⟨a, A, ha, hc⟩ := hF
  refine ⟨a, A, ha, fun z hz => ?_⟩
  have hex : ∃ q : EffectiveLevelIndex N M, F ((q.out : effectiveModular)⁻¹ • z) ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz
    simp only [relativeTrace, hn, tsum_zero]
  obtain ⟨q, hq⟩ := hex
  obtain ⟨δ, hδ⟩ := hc _ hq
  let δM := gammaEffectiveProjection M δ
  let δN : effectiveGamma0 N := ⟨δM.val, effectiveGamma0_level_mono hNM δM.property⟩
  let g : effectiveGamma0 N := δN * q.out⁻¹
  obtain ⟨η, hη⟩ := gammaEffectiveProjection_surjective N g
  have he : η.val • z = δ.val • ((q.out : effectiveModular)⁻¹ • z) := by
    calc
      _ = (gammaEffectiveProjection N η) • z := (gammaEffectiveProjection_smul η z).symm
      _ = g • z := congrArg (fun h : effectiveGamma0 N => h • z) hη
      _ = δM • ((q.out : effectiveModular)⁻¹ • z) := by
        change (δM.val * (q.out : effectiveModular)⁻¹) • z = _
        rw [mul_smul]
        rfl
      _ = _ := gammaEffectiveProjection_smul δ _
  exact ⟨η, he ▸ hδ⟩

set_option maxHeartbeats 600000 in
theorem exists_coreTraceForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) :
    ∃ v : SurfaceFormDomain hN,
      (surfaceEnergyEmbedding hN).j v = (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) ∧
      ‖v‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖x‖ ^ 2 := by
  let F := FormJet.coreSmooth hM x
  let G := smoothLevelTrace hNM hM F
  have hc : HasHeightCover N G.val := trace_heightCover hNM (coreSmooth_heightCover hM x)
  obtain ⟨χ, a, A, hχ, _hχpos, ha, hχcut, hχcover⟩ := exists_denominator_of_heightCover hN G hc
  obtain ⟨hE, v, hj, _hjet, hn⟩ := exists_formLift_of_periodic_denominator hN G hχ ha hχcut hχcover
  have hv : (surfaceEnergyEmbedding hN).j v =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) := by
    exact hj.trans ((levelPullback_adjoint_smooth hNM hM F).symm.trans
      (congrArg (levelPullback hNM hM).adjoint (FormJet.coreSmooth_embedding hM x)))
  refine ⟨v, hv, ?_⟩
  rw [smoothL2Embedding_norm_sq_integral] at hn
  have hm := (relativeTrace_mass_bound hNM hM F).2
  have he := (smoothLevelTrace_energy_bound hNM hM F (FormJet.coreSmooth_energy hM x)).2
  have hx := FormJet.coreSmooth_norm_sq hM x
  rw [smoothL2Embedding_norm_sq_integral] at hx
  calc
    _ = (∫ z in congruenceDomain N, ‖G.val z‖ ^ 2) +
        ∫ z in congruenceDomain N, PeriodizationEnergy.energy G.val z := hn
    _ ≤ (levelDegree N M : ℝ) * (∫ z in congruenceDomain M, ‖F.val z‖ ^ 2) +
        (levelDegree N M : ℝ) * ∫ z in congruenceDomain M, PeriodizationEnergy.energy F.val z :=
      (add_le_add) hm he
    _ = _ := by rw [hx]; ring

set_option maxHeartbeats 600000 in
def coreTraceFormValue {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) : SurfaceFormDomain hN :=
  (exists_coreTraceForm hN hM hNM x).choose

set_option maxHeartbeats 600000 in
lemma coreTraceFormValue_spec {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (x : (surfacePositiveCore hM).FormCore) :
    (surfaceEnergyEmbedding hN).j (coreTraceFormValue hN hM hNM x) =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).coreInclusion x) ∧
      ‖coreTraceFormValue hN hM hNM x‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖x‖ ^ 2 :=
  (exists_coreTraceForm hN hM hNM x).choose_spec

set_option maxHeartbeats 600000 in
def coreTraceFormLinear {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hM).FormCore →ₗ[ℂ] SurfaceFormDomain hN where
  toFun := coreTraceFormValue hN hM hNM
  map_add' x y := by
    apply (surfaceEnergyEmbedding hN).injective
    simp only [map_add, (coreTraceFormValue_spec hN hM hNM _).1]
  map_smul' c x := by
    apply (surfaceEnergyEmbedding hN).injective
    simp only [map_smul, RingHom.id_apply, (coreTraceFormValue_spec hN hM hNM _).1]

set_option maxHeartbeats 600000 in
def coreTraceForm {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (surfacePositiveCore hM).FormCore →L[ℂ] SurfaceFormDomain hN := by
  let C := (levelDegree N M : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  exact (coreTraceFormLinear hN hM hNM).mkContinuous (Real.sqrt C) (fun x => by
    change ‖coreTraceFormValue hN hM hNM x‖ ≤ Real.sqrt C * ‖x‖
    have hs := (coreTraceFormValue_spec hN hM hNM x).2
    have hsq := Real.sq_sqrt hC
    have hp : (Real.sqrt C * ‖x‖) ^ 2 = C * ‖x‖ ^ 2 := by rw [mul_pow, hsq]
    nlinarith [norm_nonneg (coreTraceFormValue hN hM hNM x),
      mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)])

set_option maxHeartbeats 600000 in
def levelFormTrace {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    SurfaceFormDomain hM →L[ℂ] SurfaceFormDomain hN := (coreTraceForm hN hM hNM).fromCompletion

set_option maxHeartbeats 600000 in
theorem levelFormTrace_value {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hM) :
    (surfaceEnergyEmbedding hN).j (levelFormTrace hN hM hNM v) =
      (levelPullback hNM hM).adjoint ((surfaceEnergyEmbedding hM).j v) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (levelFormTrace hN hM hNM).continuous)
      ((levelPullback hNM hM).adjoint.continuous.comp (surfaceEnergyEmbedding hM).j.continuous)
  · intro x
    change (surfaceEnergyEmbedding hN).j ((coreTraceForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hM)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change (surfaceEnergyEmbedding hN).j (coreTraceFormValue hN hM hNM x) =
      (levelPullback hNM hM).adjoint ((surfacePositiveCore hM).inclusion (x : SurfaceFormDomain hM))
    rw [HilbertResolvent.PositiveCore.inclusion_coe]
    exact (coreTraceFormValue_spec hN hM hNM x).1

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/FormAdjoint.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


set_option maxHeartbeats 600000 in
lemma levelPullback_adjoint_pullback {N M : ℕ} (hNM : N ∣ M) (hM : 0 < M)
    (u : Lp ℂ 2 (quotientArea N)) :
    (levelPullback hNM hM).adjoint (levelPullback hNM hM u) = (levelDegree N M : ℂ) • u := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, levelPullback_inner, inner_smul_right]

set_option maxHeartbeats 600000 in
theorem levelFormTrace_norm_sq_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hM) :
    ‖levelFormTrace hN hM hNM v‖ ^ 2 ≤ (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le ((levelFormTrace hN hM hNM).continuous.norm.pow 2)
      ((continuous_norm.pow 2).const_mul (levelDegree N M : ℝ))
  · intro x
    change ‖(coreTraceForm hN hM hNM).fromCompletion (x : SurfaceFormDomain hM)‖ ^ 2 ≤ _
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact (coreTraceFormValue_spec hN hM hNM x).2

set_option maxHeartbeats 600000 in
lemma levelFormTrace_opNorm_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    ‖levelFormTrace hN hM hNM‖ ≤ Real.sqrt (levelDegree N M : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hs := levelFormTrace_norm_sq_le hN hM hNM v
  have hd := Real.sq_sqrt (show (0 : ℝ) ≤ levelDegree N M from Nat.cast_nonneg _)
  have he : (Real.sqrt (levelDegree N M : ℝ) * ‖v‖) ^ 2 =
      (levelDegree N M : ℝ) * ‖v‖ ^ 2 := by rw [mul_pow, hd]
  nlinarith [norm_nonneg (levelFormTrace hN hM hNM v),
    mul_nonneg (Real.sqrt_nonneg (levelDegree N M : ℝ)) (norm_nonneg v)]

set_option maxHeartbeats 600000 in
lemma levelFormTrace_pullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (v : SurfaceFormDomain hN) :
    levelFormTrace hN hM hNM (levelFormPullback hN hM hNM v) = (levelDegree N M : ℂ) • v := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [levelFormTrace_value, levelFormPullback_value, levelPullback_adjoint_pullback, map_smul]

set_option maxHeartbeats 600000 in
theorem levelFormTrace_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (levelFormTrace hN hM hNM).adjoint = levelFormPullback hN hM hNM := by
  apply adjoint_eq_of_sharp_leftInverse _ _ (levelDegree N M : ℝ) (Nat.cast_nonneg _)
  · exact levelFormPullback_norm_sq_eq hN hM hNM
  · exact levelFormTrace_opNorm_le hN hM hNM
  · intro v
    simpa only [Complex.ofReal_natCast] using levelFormTrace_pullback hN hM hNM v

set_option maxHeartbeats 600000 in
theorem levelFormPullback_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) :
    (levelFormPullback hN hM hNM).adjoint = levelFormTrace hN hM hNM := by
  rw [← levelFormTrace_adjoint hN hM hNM, ContinuousLinearMap.adjoint_adjoint]

set_option maxHeartbeats 600000 in
lemma inclusion_adjoint_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea N)) :
    (surfaceEnergyEmbedding hM).j.adjoint (levelPullback hNM hM u) =
      levelFormPullback hN hM hNM ((surfaceEnergyEmbedding hN).j.adjoint u) := by
  apply ext_inner_right ℂ
  intro v
  calc
    _ = inner ℂ (levelPullback hNM hM u) ((surfaceEnergyEmbedding hM).j v) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ u ((levelPullback hNM hM).adjoint ((surfaceEnergyEmbedding hM).j v)) :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℂ u ((surfaceEnergyEmbedding hN).j (levelFormTrace hN hM hNM v)) :=
      congrArg (fun w : Lp ℂ 2 (quotientArea N) => inner ℂ u w)
        (levelFormTrace_value hN hM hNM v).symm
    _ = inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint u) (levelFormTrace hN hM hNM v) :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = _ := by
      have hv : (levelFormPullback hN hM hNM).adjoint v = levelFormTrace hN hM hNM v :=
        congrArg (fun A : SurfaceFormDomain hM →L[ℂ] SurfaceFormDomain hN => A v)
          (levelFormPullback_adjoint hN hM hNM)
      exact (congrArg (fun w : SurfaceFormDomain hN =>
        inner ℂ ((surfaceEnergyEmbedding hN).j.adjoint u) w) hv.symm).trans
          (ContinuousLinearMap.adjoint_inner_right (levelFormPullback hN hM hNM)
            ((surfaceEnergyEmbedding hN).j.adjoint u) v)

set_option maxHeartbeats 600000 in
theorem surfaceResolvent_levelPullback {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hM (levelPullback hNM hM u) = levelPullback hNM hM (surfaceResolvent hN u) := by
  change (surfaceEnergyEmbedding hM).j ((surfaceEnergyEmbedding hM).j.adjoint (levelPullback hNM hM u)) = _
  rw [inclusion_adjoint_levelPullback, levelFormPullback_value]
  rfl

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/Resolvent.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare CuspNormalizer

noncomputable section


set_option maxHeartbeats 600000 in
lemma surfaceResolvent_normalizerUnitary {a b L : ℕ} (w : Data a b) (ha : 0 < a) (hb : 0 < b)
    (hL : a * b = L) (hLp : 0 < L) (u : Lp ℂ 2 (quotientArea L)) :
    surfaceResolvent hLp (normalizerUnitary w ha hL u) =
      normalizerUnitary w ha hL (surfaceResolvent hLp u) := by
  subst L
  exact CuspTransport.surfaceResolvent_unitary w ha hb u

set_option maxHeartbeats 600000 in
theorem surfaceResolvent_levelPullback_adjoint {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M)
    (u : Lp ℂ 2 (quotientArea M)) :
    surfaceResolvent hN ((levelPullback hNM hM).adjoint u) =
      (levelPullback hNM hM).adjoint (surfaceResolvent hM u) := by
  apply ext_inner_left ℂ
  intro v
  calc
    _ = inner ℂ (surfaceResolvent hN v) ((levelPullback hNM hM).adjoint u) :=
      ((surfaceResolvent_isSelfAdjoint hN).isSymmetric v _).symm
    _ = inner ℂ (levelPullback hNM hM (surfaceResolvent hN v)) u :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℂ (surfaceResolvent hM (levelPullback hNM hM v)) u :=
      congrArg (fun w : Lp ℂ 2 (quotientArea M) => inner ℂ w u)
        (surfaceResolvent_levelPullback hN hM hNM v).symm
    _ = inner ℂ (levelPullback hNM hM v) (surfaceResolvent hM u) :=
      (surfaceResolvent_isSelfAdjoint hM).isSymmetric _ _
    _ = _ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

set_option maxHeartbeats 600000 in
theorem surfaceResolvent_dilationPullback {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent (Nat.mul_pos hN hp) (dilationPullback hN hp u) =
      dilationPullback hN hp (surfaceResolvent hN u) := by
  change surfaceResolvent (Nat.mul_pos hN hp) (normalizerUnitary (frickeData (N * p))
      (Nat.mul_pos hN hp) (Nat.mul_one (N * p))
      (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)
        (normalizerUnitary (frickeData N).inverse hN (Nat.mul_one N) u))) = _
  rw [surfaceResolvent_normalizerUnitary _ _ zero_lt_one _ (Nat.mul_pos hN hp),
    surfaceResolvent_levelPullback hN (Nat.mul_pos hN hp) (dvd_mul_right N p),
    surfaceResolvent_normalizerUnitary _ _ zero_lt_one _ hN]
  rfl

set_option maxHeartbeats 600000 in
theorem surfaceResolvent_heckeCorrespondence {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : Lp ℂ 2 (quotientArea N)) :
    surfaceResolvent hN (heckeCorrespondence hN hp u) =
      heckeCorrespondence hN hp (surfaceResolvent hN u) := by
  change surfaceResolvent hN ((Real.sqrt (p : ℝ) : ℂ)⁻¹ •
    (levelPullback (dvd_mul_right N p) (Nat.mul_pos hN hp)).adjoint (dilationPullback hN hp u)) = _
  rw [map_smul, surfaceResolvent_levelPullback_adjoint hN (Nat.mul_pos hN hp) (dvd_mul_right N p),
    surfaceResolvent_dilationPullback]
  rfl

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/Spectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory MaassPoincare

noncomputable section


set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_mem_surfaceLaplacian_domain {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : (surfaceLaplacian hN).domain) :
    heckeCorrespondence hN hp u.val ∈ (surfaceLaplacian hN).domain := by
  obtain ⟨g, hg⟩ := u.property
  refine ⟨heckeCorrespondence hN hp g, ?_⟩
  exact (surfaceResolvent_heckeCorrespondence hN hp g).trans (congrArg (heckeCorrespondence hN hp) hg)

set_option maxHeartbeats 600000 in
theorem heckeCorrespondence_surfaceLaplacian {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (u : (surfaceLaplacian hN).domain) :
    surfaceLaplacian hN ⟨heckeCorrespondence hN hp u.val,
      heckeCorrespondence_mem_surfaceLaplacian_domain hN hp u⟩ =
        heckeCorrespondence hN hp (surfaceLaplacian hN u) := by
  let D := surfaceEnergyEmbedding hN
  have hc := D.operator_coordinates u
  change surfaceResolvent hN (surfaceLaplacian hN u + u.val) = u.val at hc
  have ht : surfaceResolvent hN (heckeCorrespondence hN hp (surfaceLaplacian hN u) +
      heckeCorrespondence hN hp u.val) = heckeCorrespondence hN hp u.val := by
    rw [← map_add, surfaceResolvent_heckeCorrespondence, hc]
  have hd := D.operator_coordinates
    (⟨heckeCorrespondence hN hp u.val, heckeCorrespondence_mem_surfaceLaplacian_domain hN hp u⟩ :
      (surfaceLaplacian hN).domain)
  exact add_right_cancel ((surfaceResolvent_injective hN) (hd.trans ht.symm))

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/DilationForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare CuspNormalizer

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Smooth/CuspInfinity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open MeasureTheory Set MaassPoincare SpectralGap
open scoped MatrixGroups ComplexConjugate

noncomputable section


end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/KernelIntegrals/Corrections.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

end

end Erdos287.KernelIntegrals
end

-- Source: Erdos287/KernelIntegrals/Bounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KernelIntegrals

noncomputable section

end

end Erdos287.KernelIntegrals
end

