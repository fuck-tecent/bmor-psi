import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.NumberTheory.ModularForms.Cusps
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack05
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 8 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/InteriorSmoothL2.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

lemma memLp_interior_coordinate_function {N : ℕ} {g : ℂ → ℂ} (hg : Continuous g)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N)) :
    MemLp (fun z : UpperHalfPlane => g (z : ℂ)) 2 (volume.restrict (congruenceDomain N)) := by
  have hmp := fdCoordinateInclusion_measurePreserving N
  have hmeas : AEStronglyMeasurable (fun z : UpperHalfPlane => g (z : ℂ))
      (Measure.map (fdCoordinateInclusion N) (coordinateDomainArea N)) := by
    rw [hmp.map_eq]
    exact (hg.comp UpperHalfPlane.continuous_coe).aestronglyMeasurable
  have hm := (memLp_map_measure_iff hmeas hmp.aemeasurable).mpr
    (show MemLp ((fun z : UpperHalfPlane => g (z : ℂ)) ∘ fdCoordinateInclusion N)
      2 (coordinateDomainArea N) from hgm)
  rwa [hmp.map_eq] at hm

def interiorSmoothL2 {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N)) :
    smoothL2Domain N := by
  obtain ⟨hs, hi, he⟩ := interiorPeriodization_properties hN hgc hg hgs
  refine ⟨PoincareBound.periodization N (interiorPeriodicSeed g), hi, hs, ?_⟩
  have hm := memLp_interior_coordinate_function hg.continuous hgm
  apply hm.ae_eq
  filter_upwards [ae_restrict_mem (isOpen_congruenceDomain N).measurableSet] with z hz
  exact (he z hz).symm

@[simp] lemma interiorSmoothL2_on_domain {N : ℕ} (hN : 0 < N) {g : ℂ → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g)
    (hgs : tsupport g ⊆ complexCongruenceDomain N)
    (hgm : MemLp (fun w : complexCongruenceDomain N => g w.val) 2 (coordinateDomainArea N))
    {z : UpperHalfPlane} (hz : z ∈ congruenceDomain N) :
    (interiorSmoothL2 hN hgc hg hgs hgm).val z = g (z : ℂ) :=
  (interiorPeriodization_properties hN hgc hg hgs).2.2 z hz

lemma edist_smoothL2Embedding_eq_coordinate {N : ℕ} (f : Lp ℂ 2 (quotientArea N)) (h : smoothL2Domain N) :
    edist f (smoothL2Embedding N h) =
      eLpNorm (fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w)) - h.val (fdCoordinateInclusion N w))
        2 (coordinateDomainArea N) := by
  rw [Lp.edist_def]
  have he : eLpNorm (⇑f - ⇑(smoothL2Embedding N h)) 2 (quotientArea N) =
      eLpNorm (fun u => f u - smoothSurfaceFunction h u) 2 (quotientArea N) := by
    apply eLpNorm_congr_ae
    filter_upwards [(smoothSurfaceFunction_memLp h).coeFn_toLp] with u hu
    change (smoothL2Embedding N h) u = smoothSurfaceFunction h u at hu
    exact congrArg (fun v => f u - v) hu
  rw [he]
  have hm := (Lp.memLp f).aestronglyMeasurable.sub (smoothSurfaceFunction_memLp h).aestronglyMeasurable
  have hh := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hm
    ((surfaceProjection_measurePreserving N).comp (fdCoordinateInclusion_measurePreserving N))
  exact hh.symm

lemma exists_interiorSmoothL2_edist_le {N : ℕ} (hN : 0 < N) (f : Lp ℂ 2 (quotientArea N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : smoothL2Domain N, edist f (smoothL2Embedding N h) ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hgc, hg, hgs, hgm, he⟩ := exists_smooth_compact_fundamentalDomain f hε
  refine ⟨interiorSmoothL2 hN hgc hg hgs hgm, ?_⟩
  rw [edist_smoothL2Embedding_eq_coordinate]
  have hdom (w : complexCongruenceDomain N) : fdCoordinateInclusion N w ∈ congruenceDomain N := by
    rw [← range_fdCoordinateInclusion]
    exact mem_range_self w
  have hEq : (fun w : complexCongruenceDomain N =>
      f (surfaceProjection N (fdCoordinateInclusion N w)) -
        (interiorSmoothL2 hN hgc hg hgs hgm).val (fdCoordinateInclusion N w)) =
      (fun w : complexCongruenceDomain N => f (surfaceProjection N (fdCoordinateInclusion N w))) -
        (fun w : complexCongruenceDomain N => g w.val) := by
    funext w
    rw [interiorSmoothL2_on_domain hN hgc hg hgs hgm (hdom w)]
    rfl
  rw [hEq]
  exact he

lemma smoothL2Embedding_denseRange {N : ℕ} (hN : 0 < N) : DenseRange (smoothL2Embedding N) := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨h, he⟩ := exists_interiorSmoothL2_edist_le hN f (show 0 < ε / 2 by positivity)
  refine ⟨h, lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)⟩
  rw [Lp.edist_dist] at he
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceL2Lift.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def surfaceL2MeasurableRep {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : CongruenceSurface N → ℂ :=
  (Lp.memLp u).aestronglyMeasurable.mk u

lemma surfaceL2MeasurableRep_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    Measurable (surfaceL2MeasurableRep u) :=
  (Lp.memLp u).aestronglyMeasurable.measurable_mk

lemma surfaceL2MeasurableRep_ae {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    u =ᵐ[quotientArea N] surfaceL2MeasurableRep u :=
  (Lp.memLp u).aestronglyMeasurable.ae_eq_mk

lemma surfaceL2MeasurableRep_memLp {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    MemLp (surfaceL2MeasurableRep u) 2 (quotientArea N) :=
  (Lp.memLp u).ae_eq (surfaceL2MeasurableRep_ae u)

def surfaceL2Lift {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) (z : UpperHalfPlane) : ℂ :=
  surfaceL2MeasurableRep u (surfaceProjection N z)

lemma surfaceProjection_smul {N : ℕ} (h : effectiveGamma0 N) (z : UpperHalfPlane) :
    surfaceProjection N (h • z) = surfaceProjection N z :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨h, rfl⟩)

lemma surfaceL2Lift_invariant {N : ℕ} (u : Lp ℂ 2 (quotientArea N))
    (h : effectiveGamma0 N) (z : UpperHalfPlane) : surfaceL2Lift u (h • z) = surfaceL2Lift u z := by
  simp only [surfaceL2Lift, surfaceProjection_smul]

lemma surfaceL2Lift_measurable {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) : Measurable (surfaceL2Lift u) :=
  (surfaceL2MeasurableRep_measurable u).comp measurable_quotient_mk''

lemma surfaceL2Lift_memLp_fundamentalDomain {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    MemLp (surfaceL2Lift u) 2 (volume.restrict (congruenceDomain N)) :=
  (surfaceL2MeasurableRep_memLp u).comp_measurePreserving (surfaceProjection_measurePreserving N)

lemma surfaceL2Lift_square_mass {N : ℕ} (u : Lp ℂ 2 (quotientArea N)) :
    (∫ z in congruenceDomain N, ‖surfaceL2Lift u z‖ ^ 2) = ‖u‖ ^ 2 := by
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [PoincareBound.l2_norm_sq_eq_integral (quotientArea N)]
  calc
    _ = ∫ q : CongruenceSurface N, ‖surfaceL2MeasurableRep u q‖ ^ 2 ∂quotientArea N := by
      rw [quotientArea, integral_map hπ.aemeasurable
        ((surfaceL2MeasurableRep_measurable u).norm.pow_const 2).aestronglyMeasurable]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [surfaceL2MeasurableRep_ae u] with q hq
      rw [hq]

def highStrip (b : ℝ) : Set UpperHalfPlane := standardStrip ∩ {z | b ≤ z.im}

lemma measurableSet_highStrip (b : ℝ) : MeasurableSet (highStrip b) :=
  measurableSet_standardStrip.inter (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet

lemma surfaceL2Lift_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ENNReal.ofReal (‖u‖ ^ 2) := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ≥0∞ := H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2))
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : Measurable f := ((surfaceL2Lift_measurable u).norm.pow_const 2).ennreal_ofReal.indicator hH
  have hper : ∀ (h : effectiveInfinity N) z, f (h • z) = f z := by
    intro h z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
    change (if b ≤ (h • z).im then ENNReal.ofReal (‖surfaceL2Lift u (h • z)‖ ^ 2) else 0) =
      if b ≤ z.im then ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) else 0
    have hh : (h • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hl : surfaceL2Lift u (h • z) = surfaceL2Lift u z := surfaceL2Lift_invariant u h.val z
    rw [hh, hl]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, f (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, f (cuspRepresentative q • z)) =
        ∑ q ∈ Q, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) (cuspRepresentative q • z) = _
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), surfaceL2Lift_invariant]
      · intro q hq
        have hheight : ¬ b ≤ (cuspRepresentative q • z).im := by
          rw [PoincareBound.representative_height]
          exact fun hh => hq ((finite_height_ge hN z hb).mem_toFinset.mpr hh)
        change H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) (cuspRepresentative q • z) = 0
        exact Set.indicator_of_notMem (show cuspRepresentative q • z ∉ H from hheight) _
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hs := PoincareBound.lintegral_periodization f hf hper
  have hleft : (∫⁻ z in standardStrip, f z) =
      ∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := by
    change (∫⁻ z in standardStrip, H.indicator (fun z => ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← hs]
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) := lintegral_mono hpoint
    _ = ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) *
        ∫⁻ z in congruenceDomain N, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (surfaceL2Lift_memLp_fundamentalDomain u).aestronglyMeasurable).mp
          (surfaceL2Lift_memLp_fundamentalDomain u)) (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
        surfaceL2Lift_square_mass]

lemma surfaceL2Lift_integrable_sq_highStrip {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖surfaceL2Lift u z‖ ^ 2) (highStrip b) := by
  refine ⟨((surfaceL2Lift_measurable u).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have hf : (∫⁻ z in highStrip b, ENNReal.ofReal (‖surfaceL2Lift u z‖ ^ 2)) < (⊤ : ℝ≥0∞) :=
    (surfaceL2Lift_lintegral_highStrip_le hN u hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top ENNReal.ofReal_ne_top.lt_top)
  change (∫⁻ z in highStrip b, ‖‖surfaceL2Lift u z‖ ^ 2‖ₑ) < (⊤ : ℝ≥0∞)
  simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hf

lemma surfaceL2Lift_memLp_highStrip {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    MemLp (surfaceL2Lift u) 2 (volume.restrict (highStrip b)) :=
  (memLp_two_iff_integrable_sq_norm (surfaceL2Lift_measurable u).aestronglyMeasurable).mpr
    (surfaceL2Lift_integrable_sq_highStrip hN u hb)

lemma surfaceL2Lift_highStrip_square_mass_le {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {b : ℝ} (hb : 0 < b) :
    (∫ z in highStrip b, ‖surfaceL2Lift u z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ‖u‖ ^ 2 := by
  have hh := surfaceL2Lift_lintegral_highStrip_le hN u hb
  rw [← ofReal_integral_eq_lintegral_ofReal (surfaceL2Lift_integrable_sq_highStrip hN u hb)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hh
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (sq_nonneg _))).mp hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/HolomorphicSieve/HeightMass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare

def heightDensity (F : UpperHalfPlane → ℂ) (y : ℝ) : ℝ :=
  (1 / y ^ 2) * ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2

lemma heightDensity_integrable_and_integral {F : UpperHalfPlane → ℂ} {b : ℝ} (hb : 0 < b)
    (hi : IntegrableOn (fun z => ‖F z‖ ^ 2) (highStrip b)) :
    IntegrableOn (heightDensity F) (Ici b) ∧
      (∫ y in Ici b, heightDensity F y) = ∫ z in highStrip b, ‖F z‖ ^ 2 := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let f : UpperHalfPlane → ℝ := H.indicator (fun z => ‖F z‖ ^ 2)
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hf : IntegrableOn f standardStrip := by
    change Integrable (H.indicator (fun z => ‖F z‖ ^ 2)) (volume.restrict standardStrip)
    rw [integrable_indicator_iff hH, IntegrableOn, Measure.restrict_restrict hH, inter_comm]
    exact hi
  have hfc : IntegrableOn (fun z => (f z : ℂ)) standardStrip := Complex.ofRealCLM.integrable_comp hf
  have hcoord := integrable_coordinateAreaIntegrand hfc
  have heval (x y : ℝ) (hy : 0 < y) :
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y) =
        ((if b ≤ y then (1 / y ^ 2 : ℝ) * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) := by
    have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
      rfl
    change (1 / y ^ 2 : ℝ) •
      ((if b ≤ (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im then
        ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 else 0 : ℝ) : ℂ) = _
    rw [him]
    split_ifs <;> simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_zero, mul_zero]
  let g : ℝ → ℝ := (Ici b).indicator (heightDensity F)
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)) = (g y : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x y hy), integral_complex_ofReal]
    change _ = ((if b ≤ y then heightDensity F y else 0 : ℝ) : ℂ)
    by_cases hby : b ≤ y
    · simp only [hby, ↓reduceIte, integral_const_mul, heightDensity]
    · simp only [hby, ↓reduceIte, integral_zero]
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1,
      coordinateAreaIntegrand (fun z => (f z : ℂ)) (x, y)).re = g y
    rw [hinner y hy, Complex.ofReal_re]
  have hsub : Ici b ⊆ Ioi (0 : ℝ) := fun y hy => hb.trans_le hy
  have ht : IntegrableOn (heightDensity F) (Ici b) := by
    change Integrable ((Ici b).indicator (heightDensity F)) (volume.restrict (Ioi (0 : ℝ))) at hg
    rw [integrable_indicator_iff measurableSet_Ici, IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub] at hg
    exact hg
  refine ⟨ht, ?_⟩
  have hgi : (∫ y in Ioi (0 : ℝ), g y) = ∫ z in standardStrip, f z := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
      (integral_standardStrip_eq_iterated hfc).symm
  change (∫ y in Ici b, heightDensity F y) = _
  have hgint : (∫ y in Ioi (0 : ℝ), g y) = ∫ y in Ici b, heightDensity F y := by
    change (∫ y in Ioi (0 : ℝ), (Ici b).indicator (heightDensity F) y) = _
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_self_of_subset_left hsub]
  rw [← hgint, hgi]
  change (∫ z in standardStrip, H.indicator (fun z => ‖F z‖ ^ 2) z) = _
  rw [integral_indicator hH, Measure.restrict_restrict hH, inter_comm]
  rfl

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/PoincareBound/InvariantMass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set MaassPoincare
open scoped ENNReal

theorem invariant_lintegral_highStrip_le {N : ℕ} (hN : 0 < N)
    (G : UpperHalfPlane → ℝ≥0∞) (hG : Measurable G)
    (hGi : ∀ (g : effectiveGamma0 N) z, G (g • z) = G z) {b : ℝ} (hb : 0 < b) :
    (∫⁻ z in highStrip b, G z) ≤
      ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * ∫⁻ z in congruenceDomain N, G z := by
  let H : Set UpperHalfPlane := {z | b ≤ z.im}
  let F : UpperHalfPlane → ℝ≥0∞ := H.indicator G
  have hH : MeasurableSet H := (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
  have hF : Measurable F := hG.indicator hH
  have hperiodic : ∀ (g : effectiveInfinity N) z, F (g • z) = F z := by
    intro g z
    obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation g
    have him : (g • z).im = z.im := by rw [hk, UpperHalfPlane.vadd_im]
    have hgg : G (g • z) = G z := hGi g.val z
    change (if b ≤ (g • z).im then G (g • z) else 0) = if b ≤ z.im then G z else 0
    rw [him, hgg]
  have hpoint (z : UpperHalfPlane) :
      (∑' q : CuspCoset N, F (cuspRepresentative q • z)) ≤
        ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * G z := by
    classical
    let Q := (finite_height_ge hN z hb).toFinset
    have heq : (∑' q : CuspCoset N, F (cuspRepresentative q • z)) = ∑ _q ∈ Q, G z := by
      rw [tsum_eq_sum (s := Q)]
      · apply Finset.sum_congr rfl
        intro q hq
        have hheight : b ≤ (cuspRepresentative q • z).im := by
          rw [representative_height]
          exact (finite_height_ge hN z hb).mem_toFinset.mp hq
        change H.indicator G (cuspRepresentative q • z) = _
        rw [Set.indicator_of_mem (show cuspRepresentative q • z ∈ H from hheight), hGi]
      · intro q hq
        have hheight : ¬ b ≤ (cuspRepresentative q • z).im := by
          rw [representative_height]
          exact fun hh => hq ((finite_height_ge hN z hb).mem_toFinset.mpr hh)
        exact Set.indicator_of_notMem (show cuspRepresentative q • z ∉ H from hheight) _
    have hcard : (Q.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
      simpa only [Q, ← Set.ncard_eq_toFinset_card _ (finite_height_ge hN z hb)] using ncard_height_ge_le hN z hb
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul' _ le_rfl
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hleft : (∫⁻ z in standardStrip, F z) = ∫⁻ z in highStrip b, G z := by
    change (∫⁻ z in standardStrip, H.indicator G z) = _
    rw [lintegral_indicator hH, Measure.restrict_restrict hH, inter_comm]
    rfl
  rw [← hleft, ← lintegral_periodization F hF hperiodic]
  calc
    _ ≤ ∫⁻ z in congruenceDomain N, ENNReal.ofReal (1 + Real.pi / ((N : ℝ) * b)) * G z := lintegral_mono hpoint
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/HolomorphicSieve/Hilbert.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

lemma weighted_memLp {N k : ℕ} [NeZero N] (f : Forms N k) :
    MemLp (weighted k f) 2 (volume.restrict (congruenceDomain N)) := by
  have hf := weighted_continuous k (ModularFormClass.continuous f)
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  let : IsFiniteMeasure (volume.restrict (congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left (k : ℤ)
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
  apply Integrable.of_bound (hf.norm.pow 2).aestronglyMeasurable C
  filter_upwards [] with z
  have hh := hC z
  rw [← weighted_inner, inner_self_eq_norm_sq_to_K] at hh
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hh
  change ‖‖weighted k f z‖ ^ 2‖ ≤ C
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖weighted k f z‖)]

def peterssonVector {N k : ℕ} [NeZero N] (f : Forms N k) :
    Lp ℂ 2 (volume.restrict (congruenceDomain N)) :=
  (weighted_memLp f).toLp (weighted k f)

lemma peterssonVector_ae {N k : ℕ} [NeZero N] (f : Forms N k) :
    peterssonVector f =ᵐ[volume.restrict (congruenceDomain N)] weighted k f :=
  (weighted_memLp f).coeFn_toLp

lemma peterssonVector_norm_sq {N k : ℕ} [NeZero N] (f : Forms N k) :
    ‖peterssonVector f‖ ^ 2 = ∫ z in congruenceDomain N, ‖weighted k f z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral]
  exact integral_congr_ae ((peterssonVector_ae f).mono (fun z hz => by dsimp only; rw [hz]))

lemma peterssonVector_add {N k : ℕ} [NeZero N] (f g : Forms N k) :
    peterssonVector (f + g) = peterssonVector f + peterssonVector g := by
  apply Lp.ext
  filter_upwards [peterssonVector_ae (f + g), peterssonVector_ae f,
    peterssonVector_ae g, Lp.coeFn_add (peterssonVector f) (peterssonVector g)] with z hfg hf hg ha
  rw [hfg, ha]
  simp only [Pi.add_apply, hf, hg]
  change weighted k ((f : UpperHalfPlane → ℂ) + g) z = _
  exact congrFun (weighted_add k f g) z

lemma peterssonVector_smul {N k : ℕ} [NeZero N] (c : ℂ) (f : Forms N k) :
    peterssonVector (c • f) = c • peterssonVector f := by
  apply Lp.ext
  filter_upwards [peterssonVector_ae (c • f), peterssonVector_ae f,
    Lp.coeFn_smul c (peterssonVector f)] with z hcf hf hc
  rw [hcf, hc]
  simp only [Pi.smul_apply, hf]
  change weighted k (c • (f : UpperHalfPlane → ℂ)) z = _
  exact congrFun (weighted_smul k c f) z

def peterssonLinear {N k : ℕ} [NeZero N] :
    Forms N k →ₗ[ℂ] Lp ℂ 2 (volume.restrict (congruenceDomain N)) where
  toFun := peterssonVector
  map_add' := peterssonVector_add
  map_smul' := peterssonVector_smul

lemma weighted_highStrip_integrable_and_bound {N k : ℕ} [NeZero N] (hN : 0 < N) (f : Forms N k)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z => ‖weighted k f z‖ ^ 2) (highStrip b) ∧
      (∫ z in highStrip b, ‖weighted k f z‖ ^ 2) ≤
        (1 + Real.pi / ((N : ℝ) * b)) * ‖peterssonVector (N := N) f‖ ^ 2 := by
  have hm := weighted_continuous k (ModularFormClass.continuous f)
  have hfd := (memLp_two_iff_integrable_sq_norm (weighted_memLp f).aestronglyMeasurable).mp
    (weighted_memLp f)
  have hh := PoincareBound.invariant_lintegral_highStrip_le hN
    (fun z => ENNReal.ofReal (‖weighted k f z‖ ^ 2))
    (hm.norm.pow 2).measurable.ennreal_ofReal
    (fun g z => congrArg ENNReal.ofReal (weighted_norm_sq_invariant f g z)) hb
  rw [← ofReal_integral_eq_lintegral_ofReal hfd
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)), ← peterssonVector_norm_sq] at hh
  have hi : IntegrableOn (fun z => ‖weighted k f z‖ ^ 2) (highStrip b) := by
    refine ⟨(hm.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hfin := hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top
      ENNReal.ofReal_ne_top.lt_top)
    change (∫⁻ z in highStrip b, ‖‖weighted k f z‖ ^ 2‖ₑ) < ⊤
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hfin
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))] at hh
  have hC : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hC] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp hh

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicSieve/Parseval.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory Set MaassPoincare UpperHalfPlane
open scoped MatrixGroups

lemma one_mem_strictPeriods (N : ℕ) :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp only [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

def qCoefficient {N k : ℕ} (f : Forms N k) (n : ℕ) : ℂ := (qExpansion 1 f).coeff n

lemma qCoefficient_add {N k : ℕ} (f g : Forms N k) (n : ℕ) :
    qCoefficient (f + g) n = qCoefficient f n + qCoefficient g n := by
  unfold qCoefficient
  change (qExpansion 1 ((f : UpperHalfPlane → ℂ) + g)).coeff n = _
  rw [show qExpansion 1 (f + g) = qExpansion 1 f + qExpansion 1 g from
    ModularForm.qExpansion_add zero_lt_one (one_mem_strictPeriods N) f g]
  simp only [map_add]

lemma qCoefficient_smul {N k : ℕ} (c : ℂ) (f : Forms N k) (n : ℕ) :
    qCoefficient (c • f) n = c * qCoefficient f n := by
  unfold qCoefficient
  change (qExpansion 1 (c • (f : UpperHalfPlane → ℂ))).coeff n = _
  rw [show qExpansion 1 (c • f) = c • qExpansion 1 f from
    ModularForm.qExpansion_smul zero_lt_one (one_mem_strictPeriods N) c f]
  simp only [map_smul, smul_eq_mul]

lemma finite_qCoefficient_parseval {N k : ℕ} [NeZero N] (f : Forms N k) (I : Finset ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 * Real.exp (-(4 * Real.pi * n * y)) ≤
      ∫ x in Ico (0 : ℝ) 1, ‖f (ofComplex ⟨x, y⟩)‖ ^ 2 := by
  have hh := UpperHalfPlane.hasSum_norm_sq_qExpansion_coeff_mul_exp zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods N))
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) hy
  have heval (x : ℝ) :
      (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) = ofComplex ⟨x, y⟩ := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  simp only [qCoefficient, div_one, inv_one, one_mul, heval] at hh ⊢
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc] at hh
  exact sum_le_hasSum I (fun _ _ => by positivity) hh

lemma heightDensity_weighted {N m : ℕ} (f : Forms N (m + 2)) {y : ℝ} (hy : 0 < y) :
    heightDensity (weighted (m + 2) f) y =
      y ^ m * ∫ x in Ico (0 : ℝ) 1, ‖f (ofComplex ⟨x, y⟩)‖ ^ 2 := by
  unfold heightDensity
  have him (x : ℝ) : (ofComplex (⟨x, y⟩ : ℂ)).im = y := by
    rw [ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  simp_rw [norm_weighted_sq, him]
  rw [integral_const_mul]
  have he : 1 / y ^ 2 * y ^ (m + 2) = y ^ m := by
    rw [pow_add]
    field_simp
  simp only [← mul_assoc, he]

lemma finite_qCoefficient_height_le {N m : ℕ} [NeZero N] (f : Forms N (m + 2)) (I : Finset ℕ)
    {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ I, ‖qCoefficient f n‖ ^ 2 * (y ^ m * Real.exp (-(4 * Real.pi * n * y))) ≤
      heightDensity (weighted (m + 2) f) y := by
  rw [heightDensity_weighted f hy]
  have hh := mul_le_mul_of_nonneg_left (finite_qCoefficient_parseval f I hy)
    (pow_nonneg hy.le m)
  rw [Finset.mul_sum] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicSieve/Normalized.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

def normalizedCoefficient {N m : ℕ} (f : Forms N (m + 2)) (n : ℕ) : ℂ :=
  qCoefficient f n / (((4 * Real.pi * n) ^ (((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)

def normalizedCoefficientLinear {N m : ℕ} (n : ℕ) : Forms N (m + 2) →ₗ[ℂ] ℂ where
  toFun f := normalizedCoefficient f n
  map_add' f g := by simp only [normalizedCoefficient, qCoefficient_add, add_div]
  map_smul' c f := by
    simp only [normalizedCoefficient, qCoefficient_smul, smul_eq_mul, RingHom.id_apply]
    ring

lemma normalizedCoefficient_norm_sq {N m : ℕ} (f : Forms N (m + 2)) {n : ℕ} (hn : 0 < n) :
    ‖normalizedCoefficient f n‖ ^ 2 =
      ‖qCoefficient f n‖ ^ 2 / (4 * Real.pi * n) ^ (m + 1) := by
  have hp : (0 : ℝ) < 4 * Real.pi * n := by positivity
  rw [normalizedCoefficient, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _), halfPower_square (m + 1) _ hp]

end

end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicPoincare/CoefficientNormalization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve
open scoped ComplexConjugate

def spectralCoefficient {N k : ℕ} (f : Forms N k) (n : ℕ) : ℂ :=
  qCoefficient f n / (((4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ)

lemma spectralCoefficient_eq_normalizedCoefficient {N k : ℕ} (f : Forms N (k + 2)) (n : ℕ) :
    spectralCoefficient f n = normalizedCoefficient f n := by
  simp only [spectralCoefficient, normalizedCoefficient]
  congr 4

lemma rpow_ratio_scale (p : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (B / A) ^ ((p : ℝ) / 2) / B ^ p =
      1 / (A ^ ((p : ℝ) / 2) * B ^ ((p : ℝ) / 2)) := by
  have hAn : A ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hBn : B ^ ((p : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
  rw [Real.div_rpow hB.le hA.le, ← halfPower_square p B hB]
  field_simp

lemma fourier_ratio_scale (p : ℕ) {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    (m / n) ^ ((p : ℝ) / 2) / (4 * Real.pi * m) ^ p =
      1 / ((4 * Real.pi * n) ^ ((p : ℝ) / 2) * (4 * Real.pi * m) ^ ((p : ℝ) / 2)) := by
  have he : (4 * Real.pi * m) / (4 * Real.pi * n) = m / n := by
    field_simp
  rw [← he]
  exact rpow_ratio_scale p (by positivity) (by positivity)

theorem spectralCoefficient_normalization {N k n m : ℕ} (f : Forms N k)
    (hn : 0 < n) (hm : 0 < m) (G : ℝ) :
    (G : ℂ) * (spectralCoefficient f n * conj (spectralCoefficient f m)) =
      ((((m : ℝ) / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((G / (4 * Real.pi * m) ^ (k - 1) : ℝ) : ℂ) *
          (qCoefficient f n * conj (qCoefficient f m)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he := congrArg Complex.ofReal (fourier_ratio_scale (k - 1) hnR hmR)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one] at he
  unfold spectralCoefficient
  simp only [map_div₀, Complex.conj_ofReal]
  rw [Complex.ofReal_div]
  calc
    _ = (G : ℂ) * (1 /
        ((((4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((4 * Real.pi * m) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))) *
            (qCoefficient f n * conj (qCoefficient f m)) := by ring
    _ = _ := by rw [← he]; ring

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/NativeSpectralBasis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory HolomorphicSieve

def nAtivePeterssonRange (N k : ℕ) [NeZero N] :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (MaassPoincare.congruenceDomain N))) :=
  (peterssonLinear (N := N) (k := k)).range

def nAtivePeterssonClosure (N k : ℕ) [NeZero N] :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (MaassPoincare.congruenceDomain N))) :=
  (nAtivePeterssonRange N k).topologicalClosure

def nAtiveClosureVector {N k : ℕ} [NeZero N] (f : Forms N k) : nAtivePeterssonClosure N k :=
  ⟨peterssonVector f, (nAtivePeterssonRange N k).le_topologicalClosure ⟨f, rfl⟩⟩

structure NativeSpectralBasis (N k : ℕ) [NeZero N] where
  index : Type
  countable : Countable index
  forms : index → Forms N k
  basis : HilbertBasis index ℂ (nAtivePeterssonClosure N k)
  vectors_eq : ∀ i, nAtiveClosureVector (forms i) = basis i

theorem exists_nAtiveSpectralBasis (N k : ℕ) [NeZero N] : Nonempty (NativeSpectralBasis N k) := by
  letI : IsFiniteMeasure (volume.restrict (MaassPoincare.congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι, hι, b, hb⟩ := exists_hilbertBasis_mem_submodule (nAtivePeterssonRange N k)
  have hforms : ∀ i : ι, ∃ f : Forms N k, peterssonVector f = (b i).val := hb
  choose forms hforms using hforms
  refine ⟨⟨ι, hι, forms, b, fun i => ?_⟩⟩
  apply Subtype.ext
  exact hforms i

def nAtiveSpectralBasis (N k : ℕ) [NeZero N] : NativeSpectralBasis N k :=
  Classical.choice (exists_nAtiveSpectralBasis N k)

theorem NativeSpectralBasis.orthonormal {N k : ℕ} [NeZero N] (B : NativeSpectralBasis N k) :
    Orthonormal ℂ (fun i => peterssonVector (B.forms i)) := by
  classical
  have hh := B.basis.orthonormal
  rw [orthonormal_iff_ite] at hh ⊢
  intro i j
  have he := hh i j
  rw [← B.vectors_eq i, ← B.vectors_eq j] at he
  exact he

theorem NativeSpectralBasis.hasSum_inner {N k : ℕ} [NeZero N] (B : NativeSpectralBasis N k)
    (f g : Forms N k) :
    HasSum (fun i => inner ℂ (peterssonVector f) (peterssonVector (B.forms i)) *
      inner ℂ (peterssonVector (B.forms i)) (peterssonVector g))
      (inner ℂ (peterssonVector f) (peterssonVector g)) := by
  have hh := B.basis.hasSum_inner_mul_inner (nAtiveClosureVector f) (nAtiveClosureVector g)
  have he (i : B.index) := B.vectors_eq i
  simp_rw [← he] at hh
  exact hh

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/MaassPoincare/EnergySupport.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff MatrixGroups

lemma CoordinateSmooth.coordinateDerivative_continuous {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) : Continuous (coordinateDerivative f) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ((hf z).continuousAt_fderiv (by simp)).comp UpperHalfPlane.continuous_coe.continuousAt

lemma dirichletDensity_continuous {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) : Continuous (dirichletDensity f h) := by
  have hdf := hf.coordinateDerivative_continuous
  have hdh := hh.coordinateDerivative_continuous
  unfold dirichletDensity
  fun_prop

lemma dirichletDensity_seed_support (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (F : UpperHalfPlane → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {z : UpperHalfPlane}
    (hz : dirichletDensity (seed n φ) F z ≠ 0) : b ≤ z.im ∧ z.im ≤ B := by
  by_cases hp : φ z.im = 0
  · by_cases hd : deriv φ z.im = 0
    · apply False.elim
      apply hz
      simp only [dirichletDensity, coordinateDerivative_seed_one n hφ,
        coordinateDerivative_seed_I n hφ, hp, hd, zero_mul, zero_add, smul_zero]
    · exact deriv_support_height_interval φ hcut hd
  · exact hcut z.im hp

lemma integrableOn_standardStrip_of_height_support {f : UpperHalfPlane → ℂ}
    (hf : Continuous f) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, f z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) : IntegrableOn f standardStrip := by
  have hbox : IntegrableOn f (heightBox b B) :=
    hf.continuousOn.integrableOn_compact (isCompact_heightBox hb B)
  apply hbox.of_forall_sdiff_eq_zero measurableSet_standardStrip
  intro z hz
  by_contra hn
  exact hz.2 ⟨⟨hz.1.1, hz.1.2.le⟩, hcut z hn⟩

lemma integrableOn_dirichletDensity_seed_smooth (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (dirichletDensity (seed n φ) F) standardStrip :=
  integrableOn_standardStrip_of_height_support
    (dirichletDensity_continuous (seed_coordinate_contDiffAt n hφ) hF) hb
    (fun _ hz => dirichletDensity_seed_support n hφ F hcut hz)

lemma dirichletDensity_term_representative {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N) (q : CuspCoset N) (z : UpperHalfPlane) :
    dirichletDensity (term n φ q) F.val z =
      dirichletDensity (seed n φ) F.val (cuspRepresentative q • z) := by
  have heT : term n φ q = fun w => seed n φ ((representative q).val • w) :=
    funext (term_representative n φ q)
  have heF : (fun w => F.val ((representative q).val • w)) = F.val :=
    funext (invariant_gamma_of_effective F.property.1 (representative q))
  rw [heT, cuspRepresentative_smul]
  have hs := (seed_coordinate_contDiffAt n hφ ((representative q).val • z)).differentiableAt (by simp)
  have hFs := (F.property.2.1 ((representative q).val • z)).differentiableAt (by simp)
  have hh := dirichletDensity_mobius (representative q).val z hs hFs
  rwa [heF] at hh

lemma dirichletDensity_seed_infinity {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N) (h : effectiveInfinity N) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) F.val (h • z) = dirichletDensity (seed n φ) F.val z := by
  obtain ⟨k, hk⟩ := effectiveInfinity_exists_translation h
  have hγ (w : UpperHalfPlane) : (translation N k).val • w = (k : ℝ) +ᵥ w :=
    UpperHalfPlane.modular_T_zpow_smul w k
  have heS : (fun w => seed n φ ((translation N k).val • w)) = seed n φ := by
    funext w
    rw [hγ, seed_translate]
  have heF : (fun w => F.val ((translation N k).val • w)) = F.val :=
    funext (invariant_gamma_of_effective F.property.1 (translation N k))
  have hs := (seed_coordinate_contDiffAt n hφ ((translation N k).val • z)).differentiableAt (by simp)
  have hFs := (F.property.2.1 ((translation N k).val • z)).differentiableAt (by simp)
  have hh := dirichletDensity_mobius (translation N k).val z hs hFs
  rw [heS, heF, hγ] at hh
  rw [hk]
  exact hh.symm

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LocalHeightGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integral_eq_interval_of_height_support {f : ℝ → ℂ} {a b B A : ℝ}
    (hab : a < b) (hBA : B < A) (haA : a ≤ A)
    (hcut : ∀ y, f y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, f y) = ∫ y in a..A, f y := by
  rw [intervalIntegral.integral_of_le haA]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hn
  exact hy ⟨hab.trans_le (hcut y hn).1, ((hcut y hn).2.trans_lt hBA).le⟩

lemma integral_second_mul_conj_of_positive {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) =
      -(∫ y : ℝ, deriv φ y * conj (deriv ψ y)) := by
  let a := b / 2
  let A := max B b + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B b]
  have hbA : b < A := by dsimp [A]; linarith [le_max_right B b]
  have haA : a ≤ A := (hab.trans hbA).le
  have hypos {y : ℝ} (hy : y ∈ uIcc a A) : 0 < y := by
    rw [uIcc_of_le haA] at hy
    exact ha.trans_le hy.1
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hd2φ := contDiff_iteratedDeriv_two hφ
  have hψc : ContinuousOn ψ (uIcc a A) :=
    fun y hy => (hψ y (hypos hy)).continuousAt.continuousWithinAt
  have hdψc : ContinuousOn (deriv ψ) (uIcc a A) := by
    intro y hy
    change ContinuousWithinAt (fun t => fderiv ℝ ψ t 1) (uIcc a A) y
    exact ((hψ y (hypos hy)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      |>.continuousWithinAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y => conj (ψ y)) (u' := fun y => conj (deriv ψ y))
    (v := deriv φ) (v' := iteratedDeriv 2 φ)
    (Complex.continuous_conj.comp_continuousOn hψc) hdφ.continuous.continuousOn
    (fun y hy => by
      have hyy : y ∈ uIcc a A := ⟨hy.1.le, hy.2.le⟩
      exact ((hψ y (hypos hyy)).differentiableAt (by simp)).hasDerivAt.star)
    (fun y _ => by rw [iteratedDeriv_two_eq]; exact (hdφ.differentiable (by simp) y).hasDerivAt)
    (Complex.continuous_conj.comp_continuousOn hdψc).intervalIntegrable
    (hd2φ.continuous.intervalIntegrable a A)
  have hda : deriv φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (deriv_support_height_interval φ hcut hn).1
  have hdA : deriv φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (deriv_support_height_interval φ hcut hn).2
  have hcut2 : ∀ y, iteratedDeriv 2 φ y ≠ 0 → b ≤ y ∧ y ≤ B := by
    intro y hy
    rw [iteratedDeriv_two_eq] at hy
    exact deriv_support_height_interval (deriv φ) (fun _ h => deriv_support_height_interval φ hcut h) hy
  rw [integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => hcut2 y (left_ne_zero_of_mul hy)),
    integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul hy))]
  simpa only [hda, hdA, mul_zero, zero_mul, sub_self, zero_sub, mul_comm] using hh

lemma CoordinateSmooth.vertical {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    ContDiffAt ℝ ∞ (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y := by
  have hh := hF (horocyclePoint x y hy)
  exact hh.comp y (complexMk_vertical_contDiff x).contDiffAt

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/HorizontalGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma phase_contDiff (n : ℤ) : ContDiff ℝ ∞ (phase n) := by
  unfold phase
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

@[simp] lemma phase_zero (n : ℤ) : phase n 0 = 1 := by simp [phase]

@[simp] lemma phase_one (n : ℤ) : phase n 1 = 1 := by
  have hh := phase_add_int n 1 0
  simpa only [Int.cast_one, zero_add, phase_zero] using hh

lemma integral_phase_second_mul_conj (n : ℤ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hperiod : ψ 1 = ψ 0) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (phase n) x * conj (ψ x)) =
      -(∫ x in (0 : ℝ)..1, deriv (phase n) x * conj (deriv ψ x)) := by
  have hdφ := (contDiff_infty_iff_deriv.mp (phase_contDiff n)).2
  have hdψ := (contDiff_infty_iff_deriv.mp hψ).2
  have hd2φ := contDiff_iteratedDeriv_two (phase_contDiff n)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun y => conj (ψ y)) (u' := fun y => conj (deriv ψ y))
    (v := deriv (phase n)) (v' := iteratedDeriv 2 (phase n))
    (Complex.continuous_conj.comp hψ.continuous).continuousOn hdφ.continuous.continuousOn
    (fun y _ => (hψ.differentiable (by simp) y).hasDerivAt.star)
    (fun y _ => by
      rw [iteratedDeriv_two_eq]
      exact (hdφ.differentiable (by simp) y).hasDerivAt)
    ((Complex.continuous_conj.comp hdψ.continuous).intervalIntegrable 0 1)
    (hd2φ.continuous.intervalIntegrable 0 1)
  have hder : deriv (phase n) 1 = deriv (phase n) 0 := by
    rw [(phase_hasDerivAt n 1).deriv, (phase_hasDerivAt n 0).deriv, phase_one, phase_zero]
  simpa only [hperiod, hder, sub_self, zero_sub, mul_comm] using hh

lemma CoordinateSmooth.horizontal {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (y : ℝ) (hy : 0 < y) :
    ContDiff ℝ ∞ (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hf : ContDiffAt ℝ ∞ (fun w : ℂ => F (UpperHalfPlane.ofComplex w)) (⟨x, y⟩ : ℂ) :=
    hF (horocyclePoint x y hy)
  simpa only [Function.comp_def] using!
    hf.comp x (complexMk_horizontal_contDiff y).contDiffAt

lemma smoothL2Domain_horizontal_boundary {N : ℕ} (F : smoothL2Domain N)
    (y : ℝ) (hy : 0 < y) :
    F.val (UpperHalfPlane.ofComplex ⟨1, y⟩) = F.val (UpperHalfPlane.ofComplex ⟨0, y⟩) := by
  have hh := F.property.1 (gammaEffectiveProjection N (translation N 1)) (horocyclePoint 0 y hy)
  rw [gammaEffectiveProjection_smul] at hh
  change F.val ((ModularGroup.T ^ (1 : ℤ)) • horocyclePoint 0 y hy) = _ at hh
  rw [UpperHalfPlane.modular_T_zpow_smul] at hh
  norm_num only [Int.cast_one] at hh
  have he : (1 : ℝ) +ᵥ horocyclePoint 0 y hy = UpperHalfPlane.ofComplex ⟨1, y⟩ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy]
    exact (by simpa only [Int.cast_one, zero_add, horocyclePoint] using (horocyclePoint_add_int 1 0 y hy).symm)
  rw [he] at hh
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
  exact hh

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CoordinateProducts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def scaledHeight (φ : ℝ → ℂ) (y : ℝ) : ℂ := (y ^ 2 : ℝ) • φ y

def coordinatePairing (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ p.2 * phase n p.1 * conj (F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩))

lemma coordinateAreaIntegrand_scaled_seed (n : ℤ) (φ : ℝ → ℂ)
    (F : UpperHalfPlane → ℂ) (x y : ℝ) (hy : 0 < y) :
    coordinateAreaIntegrand (fun z => seed n (scaledHeight φ) z * conj (F z)) (x, y) =
      coordinatePairing n φ F (x, y) := by
  change (1 / y ^ 2 : ℝ) •
    (seed n (scaledHeight φ) (UpperHalfPlane.ofComplex ⟨x, y⟩) *
      conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩))) = _
  rw [seed_ofComplex_horocycle n (scaledHeight φ) hy]
  have he : scaledHeight φ y * phase n x * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      (y ^ 2 : ℝ) • coordinatePairing n φ F (x, y) := by
    simp only [scaledHeight, coordinatePairing, Complex.real_smul]
    ring
  rw [he, smul_smul]
  simp [ne_of_gt hy]

lemma integrable_coordinatePairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    Integrable (coordinatePairing n φ F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hs : Continuous (scaledHeight φ) := by
    unfold scaledHeight
    fun_prop
  have hscut : ∀ y, scaledHeight φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_smul hy)
  have hi := integrableOn_seed_mul_standardStrip n hs hb hscut (Complex.continuous_conj.comp hF)
  have hc := integrable_coordinateAreaIntegrand hi
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hc ⊢
  apply IntegrableOn.congr_fun hc _ (measurableSet_Ico.prod measurableSet_Ioi)
  intro p hp
  exact coordinateAreaIntegrand_scaled_seed n φ F p.1 p.2 hp.2

lemma integral_coordinatePairing_horizontal (n : ℤ) (φ : ℝ → ℂ)
    (F : UpperHalfPlane → ℂ) (y : ℝ) :
    (∫ x in Ico (0 : ℝ) 1, coordinatePairing n φ F (x, y)) =
      φ y * conj (heightFourierCoefficient F n y) := by
  have he (x : ℝ) : coordinatePairing n φ F (x, y) =
      φ y * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
    simp only [coordinatePairing, map_mul, phase_conj, neg_neg]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_conj, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rfl

lemma integral_scaled_seed_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, seed n (scaledHeight φ) z * conj (F z)) =
      ∫ y in Ioi (0 : ℝ), φ y * conj (heightFourierCoefficient F n y) := by
  have hs : Continuous (scaledHeight φ) := by unfold scaledHeight; fun_prop
  have hscut : ∀ y, scaledHeight φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_smul hy)
  have hi : IntegrableOn (fun z => seed n (scaledHeight φ) z * conj (F z)) standardStrip := by
    simpa only [Function.comp_def] using
      integrableOn_seed_mul_standardStrip n hs hb hscut (Complex.continuous_conj.comp hF)
  rw [integral_standardStrip_eq_iterated hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have he : (∫ x in Ico (0 : ℝ) 1, (1 / y ^ 2 : ℝ) •
      (seed n (scaledHeight φ) (UpperHalfPlane.ofComplex ⟨x, y⟩) *
        conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩)))) =
      ∫ x in Ico (0 : ℝ) 1, coordinatePairing n φ F (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ico
    intro x _
    exact coordinateAreaIntegrand_scaled_seed n φ F x y hy
  exact he.trans (integral_coordinatePairing_horizontal n φ F y)

lemma integrable_heightFourier_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun y => φ y * conj (heightFourierCoefficient F n y)) (Ioi (0 : ℝ)) := by
  have hi := (integrable_coordinatePairing n hφ hF hb hcut).integral_prod_right
  exact hi.congr (Filter.Eventually.of_forall (fun y => integral_coordinatePairing_horizontal n φ F y))

def verticalDerivative (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  coordinateDerivative F z Complex.I

lemma CoordinateSmooth.verticalDerivative_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (verticalDerivative F) :=
  hF.coordinateDerivative_continuous.clm_apply continuous_const

lemma verticalDerivative_eq_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y := by
  have hs := (hF (horocyclePoint x y hy)).differentiableAt (by simp)
  have he := vertical_deriv_eq_fderiv hs
  change deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨x, t⟩)) y =
    coordinateDerivative F (horocyclePoint x y hy) Complex.I at he
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  exact he.symm

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/HorizontalFourierGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def horizontalDerivative (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  coordinateDerivative F z 1

lemma CoordinateSmooth.horizontalDerivative_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (horizontalDerivative F) :=
  hF.coordinateDerivative_continuous.clm_apply continuous_const

lemma horizontalDerivative_eq_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (x y : ℝ) (hy : 0 < y) :
    horizontalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) =
      deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨t, y⟩)) x := by
  have hs := (hF (horocyclePoint x y hy)).differentiableAt (by simp)
  have he := horizontal_deriv_eq_fderiv hs
  change deriv (fun t : ℝ => F (UpperHalfPlane.ofComplex ⟨t, y⟩)) x =
    coordinateDerivative F (horocyclePoint x y hy) 1 at he
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  exact he.symm

lemma integral_phase_conj_eq (n : ℤ) (F : UpperHalfPlane → ℂ) (y : ℝ) :
    (∫ x in (0 : ℝ)..1, phase n x * conj (F (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
      conj (heightFourierCoefficient F n y) := by
  have hh := integral_coordinatePairing_horizontal n (fun _ => 1) F y
  simp only [coordinatePairing, one_mul] at hh
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
  exact hh

lemma phase_second_explicit (n : ℤ) (x : ℝ) :
    iteratedDeriv 2 (phase n) x =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * phase n x := by
  rw [iteratedDeriv_phase]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma heightFourierCoefficient_horizontal_green {N : ℕ} (n : ℤ) (F : smoothL2Domain N)
    (y : ℝ) (hy : 0 < y) :
    (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * conj (heightFourierCoefficient F.val n y) =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) *
        conj (heightFourierCoefficient (horizontalDerivative F.val) n y) := by
  have hh := integral_phase_second_mul_conj n (F.property.2.1.horizontal y hy)
    (smoothL2Domain_horizontal_boundary F y hy)
  have hl : (∫ x in (0 : ℝ)..1, iteratedDeriv 2 (phase n) x *
      conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
      -((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
        conj (heightFourierCoefficient F.val n y)) := by
    simp_rw [phase_second_explicit]
    rw [show (fun x : ℝ =>
        -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * phase n x *
          conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) =
        fun x => -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) *
          (phase n x * conj (F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) from by funext x; ring]
    rw [intervalIntegral.integral_const_mul, integral_phase_conj_eq, neg_mul]
  have hr : (∫ x in (0 : ℝ)..1, deriv (phase n) x *
      conj (deriv (fun t : ℝ => F.val (UpperHalfPlane.ofComplex ⟨t, y⟩)) x)) =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) *
        conj (heightFourierCoefficient (horizontalDerivative F.val) n y) := by
    have he : (fun x : ℝ => deriv (phase n) x *
        conj (deriv (fun t : ℝ => F.val (UpperHalfPlane.ofComplex ⟨t, y⟩)) x)) =
        fun x => ((n : ℂ) * (2 * Real.pi * Complex.I)) *
          (phase n x * conj (horizontalDerivative F.val (UpperHalfPlane.ofComplex ⟨x, y⟩))) := by
      funext x
      rw [(phase_hasDerivAt n x).deriv, horizontalDerivative_eq_deriv F.property.2.1 x y hy]
      ring
    rw [he, intervalIntegral.integral_const_mul, integral_phase_conj_eq]
  rw [hl, hr] at hh
  exact neg_injective hh

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/VerticalGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma secondDeriv_support_height_interval (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : iteratedDeriv 2 φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  rw [iteratedDeriv_two_eq] at hy
  exact deriv_support_height_interval (deriv φ)
    (fun _ h => deriv_support_height_interval φ hcut h) hy

lemma setIntegral_Ioi_eq_integral_of_height_support {f : ℝ → ℂ} {b B : ℝ}
    (hb : 0 < b) (hcut : ∀ y, f y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ y : ℝ, f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hn
  exact hy (hb.trans_le (hcut y hn).1)

lemma coordinatePairing_vertical_green (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (x : ℝ) :
    (∫ y in Ioi (0 : ℝ), coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) =
      -(∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) := by
  let ψ : ℝ → ℂ := fun y => F (UpperHalfPlane.ofComplex ⟨x, y⟩)
  have hg := integral_second_mul_conj_of_positive hφ (hF.vertical x) hb hcut
  have hl : (∫ y in Ioi (0 : ℝ), coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) =
      phase n x * (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) := by
    rw [setIntegral_Ioi_eq_integral_of_height_support
      (f := fun y => coordinatePairing n (iteratedDeriv 2 φ) F (x, y)) hb
      (fun y hy => secondDeriv_support_height_interval φ hcut (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [coordinatePairing, ψ]
    ring
  have hr : (∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) =
      phase n x * (∫ y : ℝ, deriv φ y * conj (deriv ψ y)) := by
    have he : (∫ y in Ioi (0 : ℝ), coordinatePairing n (deriv φ) (verticalDerivative F) (x, y)) =
        ∫ y in Ioi (0 : ℝ), deriv φ y * phase n x * conj (deriv ψ y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change deriv φ y * phase n x * conj (verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) = _
      rw [verticalDerivative_eq_deriv hF x y hy]
    rw [he, setIntegral_Ioi_eq_integral_of_height_support hb
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  rw [hl, hr, hg, mul_neg]

lemma heightFourierCoefficient_vertical_green (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F n y)) =
      -(∫ y in Ioi (0 : ℝ), deriv φ y * conj (heightFourierCoefficient (verticalDerivative F) n y)) := by
  have hi2 := integrable_coordinatePairing n (contDiff_iteratedDeriv_two hφ).continuous
    hF.continuous hb (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have hi1 := integrable_coordinatePairing n (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hF.verticalDerivative_continuous hb (fun _ hy => deriv_support_height_interval φ hcut hy)
  have he2 : (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F n y)) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1, coordinatePairing n (iteratedDeriv 2 φ) F (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    exact (integral_coordinatePairing_horizontal n (iteratedDeriv 2 φ) F y).symm
  have he1 : (∫ y in Ioi (0 : ℝ), deriv φ y * conj (heightFourierCoefficient (verticalDerivative F) n y)) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
        coordinatePairing n (deriv φ) (verticalDerivative F) (x, y) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    exact (integral_coordinatePairing_horizontal n (deriv φ) (verticalDerivative F) y).symm
  have hs2 := integral_integral_swap (f := fun x y => coordinatePairing n (iteratedDeriv 2 φ) F (x, y))
    (by apply hi2.congr; filter_upwards [] with p; rcases p with ⟨x, y⟩; rfl)
  have hs1 := integral_integral_swap (f := fun x y => coordinatePairing n (deriv φ) (verticalDerivative F) (x, y))
    (by apply hi1.congr; filter_upwards [] with p; rcases p with ⟨x, y⟩; rfl)
  rw [he2, he1, ← hs2, ← hs1, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  exact coordinatePairing_vertical_green n hφ hF hb hcut x

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CylinderGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma integrableOn_scaled_seed_pairing (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hF : Continuous F) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    IntegrableOn (fun z => seed n (scaledHeight φ) z * conj (F z)) standardStrip := by
  have hs : Continuous (scaledHeight φ) := by unfold scaledHeight; fun_prop
  exact integrableOn_seed_mul_standardStrip n hs hb
    (fun _ hy => hcut _ (right_ne_zero_of_smul hy)) (Complex.continuous_conj.comp hF)

lemma dirichletDensity_seed_decomposition (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (seed n φ) F z =
      seed n (scaledHeight (fun y => ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y)) z *
        conj (horizontalDerivative F z) +
      seed n (scaledHeight (deriv φ)) z * conj (verticalDerivative F z) := by
  rw [dirichletDensity, coordinateDerivative_seed_one n hφ, coordinateDerivative_seed_I n hφ]
  simp only [scaledHeight, seed, phase, horizontalDerivative, verticalDerivative, Complex.real_smul]
  ring

lemma integral_dirichletDensity_seed_smooth (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, dirichletDensity (seed n φ) F z) =
      (∫ y in Ioi (0 : ℝ), (((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y) *
        conj (heightFourierCoefficient (horizontalDerivative F) n y)) +
      (∫ y in Ioi (0 : ℝ), deriv φ y *
        conj (heightFourierCoefficient (verticalDerivative F) n y)) := by
  have hc : Continuous (fun y => ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y) :=
    continuous_const.mul hφ.continuous
  have hccut : ∀ y, ((n : ℂ) * (2 * Real.pi * Complex.I)) * φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun y hy => hcut y (right_ne_zero_of_mul hy)
  have hd := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have hdcut : ∀ y, deriv φ y ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun _ hy => deriv_support_height_interval φ hcut hy
  simp_rw [dirichletDensity_seed_decomposition n hφ]
  rw [integral_add
    (integrableOn_scaled_seed_pairing n hc hF.horizontalDerivative_continuous hb hccut)
    (integrableOn_scaled_seed_pairing n hd hF.verticalDerivative_continuous hb hdcut),
    integral_scaled_seed_pairing n hc hF.horizontalDerivative_continuous hb hccut,
    integral_scaled_seed_pairing n hd hF.verticalDerivative_continuous hb hdcut]

lemma integral_laplacian_seed_smooth_eq_dirichlet {N : ℕ} (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (F : smoothL2Domain N)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ z in standardStrip, hyperbolicLaplacian (seed n φ) z * conj (F.val z)) =
      ∫ z in standardStrip, dirichletDensity (seed n φ) F.val z := by
  simp_rw [hyperbolicLaplacian_seed]
  rw [integral_seed_pairing_eq_height n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy) F.property.2.1.continuous]
  have hc : Continuous (fun y => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y)) := by
    have hh : Continuous (fun _ : ℝ => (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ))) := continuous_const
    simpa only [Pi.smul_apply] using! hh.smul hφ.continuous
  have hccut : ∀ y, (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) ≠ 0 → b ≤ y ∧ y ≤ B :=
    fun _ hy => hcut _ (right_ne_zero_of_smul hy)
  have hi0 := integrable_heightFourier_pairing n hc F.property.2.1.continuous hb hccut
  have hi2 := integrable_heightFourier_pairing n (contDiff_iteratedDeriv_two hφ).continuous
    F.property.2.1.continuous hb (fun _ hy => secondDeriv_support_height_interval φ hcut hy)
  have he : (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
      (laplacianHeight n φ y * conj (heightFourierCoefficient F.val n y))) =
      (∫ y in Ioi (0 : ℝ), ((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) *
        conj (heightFourierCoefficient F.val n y))) -
      (∫ y in Ioi (0 : ℝ), iteratedDeriv 2 φ y * conj (heightFourierCoefficient F.val n y)) := by
    rw [← integral_sub hi0 hi2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (1 / y ^ 2 : ℝ) • (laplacianHeight n φ y * conj (heightFourierCoefficient F.val n y)) = _
    simp only [laplacianHeight, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow]
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp
  rw [he, heightFourierCoefficient_vertical_green n hφ F.property.2.1 hb hcut,
    sub_neg_eq_add, integral_dirichletDensity_seed_smooth n hφ F.property.2.1 hb hcut]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) • φ y) *
      conj (heightFourierCoefficient F.val n y) = _
  rw [Complex.real_smul]
  calc
    _ = φ y * (((((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) *
      conj (heightFourierCoefficient F.val n y)) := by ring
    _ = _ := by rw [heightFourierCoefficient_horizontal_green n F y hy]; ring

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/EnergyUnfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff Pointwise ENNReal

lemma integrable_and_unfold_dirichletDensity {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    IntegrableOn (dirichletDensity (series N n φ) F.val) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z) =
        ∫ z in standardStrip, dirichletDensity (seed n φ) F.val z := by
  let f := dirichletDensity (seed n φ) F.val
  have hfc : Continuous f :=
    dirichletDensity_continuous (seed_coordinate_contDiffAt n hφ) F.property.2.1
  have hperiodic := dirichletDensity_seed_infinity n hφ F
  have hstrip : IntegrableOn f standardStrip :=
    integrableOn_dirichletDensity_seed_smooth n hφ F.property.2.1 hb hcut
  have hwhole : IntegrableOn f (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (fun z => f (cuspRepresentative q • z)) (congruenceDomain N) := by
    have hp := hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    exact (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖f (cuspRepresentative q • z)‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖f z‖ := by
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N => ∫ z in congruenceDomain N, ‖f (cuspRepresentative q • z)‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  have he (z : UpperHalfPlane) : dirichletDensity (series N n φ) F.val z =
      ∑' q : CuspCoset N, f (cuspRepresentative q • z) := by
    rw [dirichletDensity_series hN n hφ hb (fun _ hy => (hcut _ hy).1)]
    exact tsum_congr (fun q => dirichletDensity_term_representative n hφ F q z)
  refine ⟨?_, ?_⟩
  · refine ⟨(dirichletDensity_continuous
      (fun z => series_coordinate_contDiffAt hN n hφ hb (fun _ hy => (hcut _ hy).1) z.im_pos)
      F.property.2.1).aestronglyMeasurable, ?_⟩
    change (∫⁻ z in congruenceDomain N, ‖dirichletDensity (series N n φ) F.val z‖ₑ) < (⊤ : ℝ≥0∞)
    calc
      _ ≤ ∫⁻ z in congruenceDomain N, ∑' q : CuspCoset N, ‖f (cuspRepresentative q • z)‖ₑ := by
        apply lintegral_mono
        intro z
        change ‖dirichletDensity (series N n φ) F.val z‖ₑ ≤
          ∑' q : CuspCoset N, ‖f (cuspRepresentative q • z)‖ₑ
        rw [he]
        exact enorm_tsum_le_tsum_enorm
      _ = ∫⁻ z in standardStrip, ‖f z‖ₑ := by
        have hP : (∫⁻ z in congruenceDomain N, ∑' q : CuspCoset N, ‖f (cuspRepresentative q • z)‖ₑ) =
            ∫⁻ z in standardStrip, ‖f z‖ₑ :=
          PoincareBound.lintegral_periodization (N := N) (fun z : UpperHalfPlane => ‖f z‖ₑ)
            hfc.measurable.enorm (fun g z => congrArg (fun w : ℂ => ‖w‖ₑ) (hperiodic g z))
        exact hP
      _ < (⊤ : ℝ≥0∞) := hstrip.2
  · simp_rw [he]
    rw [← integral_tsum_of_summable_integral_norm hterm hsum]
    have hchange (q : CuspCoset N) :
        (∫ z in congruenceDomain N, f (cuspRepresentative q • z)) =
          ∫ z in cuspRepresentative q • congruenceDomain N, f z := by
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) f (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    simp_rw [hchange]
    rw [← integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole]
    exact (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma smoothL2Embedding_inner {N : ℕ} (f h : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N f) (smoothL2Embedding N h) =
      ∫ z in congruenceDomain N, h.val z * conj (f.val z) := by
  rw [L2.inner_def]
  have he : (∫ u : CongruenceSurface N, inner ℂ (smoothL2Embedding N f u) (smoothL2Embedding N h u)
      ∂quotientArea N) =
      ∫ u : CongruenceSurface N, smoothSurfaceFunction h u * conj (smoothSurfaceFunction f u)
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [(smoothSurfaceFunction_memLp f).coeFn_toLp,
      (smoothSurfaceFunction_memLp h).coeFn_toLp] with u hu hv
    change (smoothL2Embedding N f) u = smoothSurfaceFunction f u at hu
    change (smoothL2Embedding N h) u = smoothSurfaceFunction h u at hv
    rw [RCLike.inner_apply, hu, hv]
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [he, quotientArea, integral_map hπ.aemeasurable]
  · rfl
  · exact (smoothSurfaceFunction_memLp h).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (smoothSurfaceFunction_memLp f).aestronglyMeasurable)

lemma integrable_and_green_poincare {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    IntegrableOn (fun z => hyperbolicLaplacian (series N n φ) z * conj (F.val z)) (congruenceDomain N) ∧
      (∫ z in congruenceDomain N, hyperbolicLaplacian (series N n φ) z * conj (F.val z)) =
        ∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z := by
  have hFc : Continuous (fun z => conj (F.val z)) := Complex.continuous_conj.comp F.property.2.1.continuous
  have hFi : ∀ (g : CongruenceSubgroup.Gamma0 N) z, conj (F.val (g.val • z)) = conj (F.val z) :=
    fun g z => congrArg conj (invariant_gamma_of_effective F.property.1 g z)
  have hu := integrable_and_unfold_series_mul hN n (laplacianHeight_contDiff n hφ).continuous hb
    (fun _ hy => laplacianHeight_support n φ hcut hy) hFc hFi
  have hd := integrable_and_unfold_dirichletDensity hN n hφ hb hcut F
  have he (z : UpperHalfPlane) : hyperbolicLaplacian (series N n φ) z = series N n (laplacianHeight n φ) z :=
    hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z
  refine ⟨?_, ?_⟩
  · simpa only [he, Function.comp_def] using hu.1
  · simp_rw [he]
    rw [hu.2, hd.2]
    simpa only [hyperbolicLaplacian_seed, Function.comp_def] using
      integral_laplacian_seed_smooth_eq_dirichlet n hφ F hb hcut

lemma smoothL2Embedding_inner_laplacianPoincare {N : ℕ} (hN : 0 < N) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (F : smoothL2Domain N) :
    inner ℂ (smoothL2Embedding N F) (laplacianSeedL2 hN n hφ hb hcut) =
      ∫ z in congruenceDomain N, dirichletDensity (series N n φ) F.val z := by
  change inner ℂ (smoothL2Embedding N F)
    (smoothL2Embedding N (poincareSmoothL2 hN n (laplacianHeight_contDiff n hφ) hb
      (fun _ hy => laplacianHeight_support n φ hcut hy))) = _
  rw [smoothL2Embedding_inner]
  have he (z : UpperHalfPlane) : series N n (laplacianHeight n φ) z = hyperbolicLaplacian (series N n φ) z :=
    (hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z).symm
  change (∫ z in congruenceDomain N, series N n (laplacianHeight n φ) z * conj (F.val z)) = _
  simp_rw [he]
  exact (integrable_and_green_poincare hN n hφ hb hcut F).2

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/EnergyLinearity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff

lemma coordinateDerivative_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (z : UpperHalfPlane) :
    coordinateDerivative (f + h) z = coordinateDerivative f z + coordinateDerivative h z := by
  exact fderiv_add ((hf z).differentiableAt (by simp)) ((hh z).differentiableAt (by simp))

lemma coordinateDerivative_smul {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (c : ℂ) (z : UpperHalfPlane) :
    coordinateDerivative (c • f) z = c • coordinateDerivative f z := by
  exact ((hf z).differentiableAt (by simp)).hasFDerivAt.const_smul c |>.fderiv

lemma dirichletDensity_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (f + h) F z = dirichletDensity f F z + dirichletDensity h F z := by
  simp only [dirichletDensity, coordinateDerivative_add hf hh, add_apply, add_mul, smul_add]
  abel

lemma dirichletDensity_smul {f : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (c : ℂ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (c • f) F z = c • dirichletDensity f F z := by
  rw [dirichletDensity, coordinateDerivative_smul hf c]
  simp only [smul_apply, smul_eq_mul, Complex.real_smul, dirichletDensity]
  ring

@[simp] lemma dirichletDensity_zero_left (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity 0 F z = 0 := by
  simp only [dirichletDensity, coordinateDerivative_zero, zero_apply, zero_mul, zero_add, smul_zero]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/PoincareCore.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

noncomputable section

def greenPairs (N : ℕ) : Submodule ℂ (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) where
  carrier := {p | ∃ f : smoothL2Domain N, p.1 = smoothL2Embedding N f ∧
    ∀ F : smoothL2Domain N,
      IntegrableOn (dirichletDensity f.val F.val) (congruenceDomain N) ∧
      inner ℂ (smoothL2Embedding N F) p.2 =
        ∫ z in congruenceDomain N, dirichletDensity f.val F.val z} ; add_mem' := by
    rintro p q ⟨f, hf, hfg⟩ ⟨h, hh, hhg⟩
    refine ⟨f + h, by simp only [Prod.fst_add, hf, hh, map_add], fun F => ?_⟩
    obtain ⟨hfi, hfe⟩ := hfg F
    obtain ⟨hhi, hhe⟩ := hhg F
    have he : dirichletDensity (f + h).val F.val =
        dirichletDensity f.val F.val + dirichletDensity h.val F.val :=
      funext (dirichletDensity_add f.property.2.1 h.property.2.1 F.val)
    rw [he]
    refine ⟨hfi.add hhi, ?_⟩
    change inner ℂ (smoothL2Embedding N F) (p.2 + q.2) =
      ∫ z in congruenceDomain N, dirichletDensity f.val F.val z + dirichletDensity h.val F.val z
    rw [integral_add hfi hhi]
    exact (inner_add_right _ _ _).trans (congrArg₂ (· + ·) hfe hhe)
  zero_mem' := by
    refine ⟨0, by simp, fun F => ?_⟩
    have he : dirichletDensity (0 : UpperHalfPlane → ℂ) F.val = 0 :=
      funext (dirichletDensity_zero_left F.val)
    change IntegrableOn (dirichletDensity (0 : UpperHalfPlane → ℂ) F.val) (congruenceDomain N) ∧
      inner ℂ (smoothL2Embedding N F) 0 =
        ∫ z in congruenceDomain N, dirichletDensity (0 : UpperHalfPlane → ℂ) F.val z
    rw [he]
    exact ⟨integrable_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c p ⟨f, hf, hfg⟩
    refine ⟨c • f, by simp only [Prod.smul_fst, hf, map_smul], fun F => ?_⟩
    obtain ⟨hfi, hfe⟩ := hfg F
    have he : dirichletDensity (c • f).val F.val = c • dirichletDensity f.val F.val :=
      funext (dirichletDensity_smul f.property.2.1 c F.val)
    rw [he]
    refine ⟨hfi.smul c, ?_⟩
    change inner ℂ (smoothL2Embedding N F) (c • p.2) =
      ∫ z in congruenceDomain N, c • dirichletDensity f.val F.val z
    rw [integral_smul, inner_smul_right, hfe, smul_eq_mul]

lemma greenPairs_nonnegative {N : ℕ} {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ greenPairs N) : 0 ≤ (inner ℂ p.1 p.2).re := by
  obtain ⟨f, hf, hfg⟩ := hp
  rw [hf, (hfg f).2]
  simp_rw [dirichletDensity_self]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg (fun _ => by positivity)

lemma greenPairs_symmetric {N : ℕ}
    {p q : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ greenPairs N) (hq : q ∈ greenPairs N) :
    inner ℂ p.1 q.2 = conj (inner ℂ q.1 p.2) := by
  obtain ⟨f, hf, hfg⟩ := hp
  obtain ⟨h, hh, hhg⟩ := hq
  rw [hf, hh, (hhg f).2, (hfg h).2, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  exact (dirichletDensity_conj f.val h.val z).symm

def poincareGraphGenerators {N : ℕ} (hN : 0 < N) : Set
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) :=
  {p | ∃ (n : ℤ) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B),
    p = (poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut)}

def poincareCoreGraph {N : ℕ} (hN : 0 < N) : Submodule ℂ
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) :=
  Submodule.span ℂ (poincareGraphGenerators hN)

lemma poincareCoreGraph_le_actual {N : ℕ} (hN : 0 < N) :
    poincareCoreGraph hN ≤ actualLaplacianGraph N := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  exact poincare_mem_actualLaplacianGraph hN n hφ hb hcut

lemma poincareCoreGraph_le_greenPairs {N : ℕ} (hN : 0 < N) :
    poincareCoreGraph hN ≤ greenPairs N := by
  apply Submodule.span_le.mpr
  rintro p ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
  refine ⟨poincareSmoothL2 hN n hφ hb hcut, rfl, fun F => ?_⟩
  exact ⟨(integrable_and_unfold_dirichletDensity hN n hφ hb hcut F).1,
    smoothL2Embedding_inner_laplacianPoincare hN n hφ hb hcut F⟩

def poincareCoreOperator {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →ₗ.[ℂ] Lp ℂ 2 (quotientArea N) :=
  (poincareCoreGraph hN).toLinearPMap

lemma poincareCoreOperator_graph {N : ℕ} (hN : 0 < N) :
    (poincareCoreOperator hN).graph = poincareCoreGraph hN :=
  (poincareCoreGraph hN).toLinearPMap_graph_eq
    (fun p hp hz => actualLaplacianGraph_functional N p (poincareCoreGraph_le_actual hN hp) hz)

lemma poincareCoreOperator_mem_graph {N : ℕ} (hN : 0 < N) (x : (poincareCoreOperator hN).domain) :
    (x.val, poincareCoreOperator hN x) ∈ poincareCoreGraph hN := by
  rw [← poincareCoreOperator_graph, LinearPMap.mem_graph_iff]
  exact ⟨x, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
lemma poincareCoreOperator_nonnegative {N : ℕ} (hN : 0 < N) (x : (poincareCoreOperator hN).domain) :
    0 ≤ (inner ℂ x.val (poincareCoreOperator hN x)).re :=
  greenPairs_nonnegative (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x))

lemma poincareCoreOperator_symmetric {N : ℕ} (hN : 0 < N)
    (x y : (poincareCoreOperator hN).domain) :
    inner ℂ (poincareCoreOperator hN x) y.val = inner ℂ x.val (poincareCoreOperator hN y) := by
  have hh := greenPairs_symmetric
    (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN x))
    (poincareCoreGraph_le_greenPairs hN (poincareCoreOperator_mem_graph hN y))
  exact (inner_conj_symm (poincareCoreOperator hN x) y.val).symm.trans hh.symm

lemma poincareCoreOperator_formalAdjoint {N : ℕ} (hN : 0 < N) :
    (poincareCoreOperator hN).IsFormalAdjoint (poincareCoreOperator hN) :=
  poincareCoreOperator_symmetric hN

lemma poincareCoreOperator_nonnegative_left {N : ℕ} (hN : 0 < N)
    (x : (poincareCoreOperator hN).domain) :
    0 ≤ (inner ℂ (poincareCoreOperator hN x) x.val).re := by
  change 0 ≤ RCLike.re (inner ℂ (poincareCoreOperator hN x) x.val)
  rw [inner_re_symm]
  exact poincareCoreOperator_nonnegative hN x

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CoreCombinations.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff

lemma poincareL2_mem_poincareCoreDomain {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    poincareL2 hN n hφ.continuous hb hcut ∈ (poincareCoreOperator hN).domain := by
  change poincareL2 hN n hφ.continuous hb hcut ∈
    (poincareCoreGraph hN).map (LinearMap.fst ℂ _ _)
  apply Submodule.mem_map.mpr
  exact ⟨(poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut),
    Submodule.subset_span ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩, rfl⟩

lemma combinationL2_mem_poincareCoreDomain {N : ℕ} (hN : 0 < N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, ContDiff ℝ ∞ (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    PoincareBound.combinationL2 hN I a φ (fun n hn => (hφ n hn).continuous) hb hcut ∈
      (poincareCoreOperator hN).domain := by
  classical
  let v : ℤ → Lp ℂ 2 (quotientArea N) := fun n =>
    if hn : n ∈ I then poincareL2 hN n (hφ n hn).continuous hb (hcut n hn) else 0
  have hv (n : ℤ) (hn : n ∈ I) : v n = poincareL2 hN n (hφ n hn).continuous hb (hcut n hn) :=
    by simp only [v, hn, ↓reduceDIte]
  have hm : (∑ n ∈ I, a n • v n) ∈ (poincareCoreOperator hN).domain := by
    apply Submodule.sum_mem
    intro n hn
    apply Submodule.smul_mem
    rw [hv n hn]
    exact poincareL2_mem_poincareCoreDomain hN n (hφ n hn) hb (hcut n hn)
  have hvec : PoincareBound.combinationL2 hN I a φ (fun n hn => (hφ n hn).continuous) hb hcut =
      ∑ n ∈ I, a n • v n := by
    apply Lp.ext
    have hsum := Lp.coeFn_finsetSum I (fun n => a n • v n)
    have hterms (n : ℤ) (hn : n ∈ I) : ⇑(a n • v n) =ᵐ[quotientArea N]
        (fun u => a n * seriesOnSurface N n (φ n) u) := by
      have hp := (memLp_seriesOnSurface hN n (hφ n hn).continuous hb (hcut n hn)).coeFn_toLp
      have hs := Lp.coeFn_smul (a n) (v n)
      rw [hv n hn] at hs
      rw [hv n hn]
      filter_upwards [hp, hs] with u hu hvu
      change (poincareL2 hN n (hφ n hn).continuous hb (hcut n hn)) u = seriesOnSurface N n (φ n) u at hu
      simpa only [Pi.smul_apply, smul_eq_mul, hu] using hvu
    have hseries := hsum.trans (eventuallyEq_sum hterms)
    have hc := (PoincareBound.memLp_surfaceCombination hN I a φ
      (fun n hn => (hφ n hn).continuous) hb hcut).coeFn_toLp
    apply hc.trans
    filter_upwards [hseries] with u hu
    change (∑ n ∈ I, a n * seriesOnSurface N n (φ n) u) = _
    change (∑ n ∈ I, a n • v n) u = (∑ n ∈ I, fun u => a n * seriesOnSurface N n (φ n) u) u at hu
    rw [Finset.sum_apply] at hu
    exact hu.symm
  rwa [← hvec] at hm

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationDifference.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

lemma periodization_terms_hasFiniteSupport {N : ℕ} (hN : 0 < N) (F : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    (fun q : CuspCoset N => F (cuspRepresentative q • z)).HasFiniteSupport := by
  apply (finite_height_ge hN z hb).subset
  intro q hq
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact hcut _ hq

lemma periodization_sub {N : ℕ} (hN : 0 < N) (F G : UpperHalfPlane → ℂ)
    {b : ℝ} (hb : 0 < b) (hF : ∀ z, F z ≠ 0 → b ≤ z.im)
    (hG : ∀ z, G z ≠ 0 → b ≤ z.im) :
    PoincareBound.periodization N (F - G) =
      PoincareBound.periodization N F - PoincareBound.periodization N G := by
  funext z
  exact (summable_of_hasFiniteSupport (periodization_terms_hasFiniteSupport hN F hb hF z)).tsum_sub
    (summable_of_hasFiniteSupport (periodization_terms_hasFiniteSupport hN G hb hG z))

lemma periodization_difference_integral_norm_sq_le {N : ℕ} (hN : 0 < N)
    {F G : UpperHalfPlane → ℂ} (hFc : Continuous F) (hGc : Continuous G)
    (hFi : ∀ (h : effectiveInfinity N) z, F (h • z) = F z)
    (hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z)
    {b B : ℝ} (hb : 0 < b)
    (hFcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGcut : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hFLp : MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)))
    (hGLp : MemLp (PoincareBound.periodization N G) 2 (volume.restrict (congruenceDomain N))) :
    (∫ z in congruenceDomain N,
      ‖PoincareBound.periodization N F z - PoincareBound.periodization N G z‖ ^ 2) ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∫ z in standardStrip, ‖F z - G z‖ ^ 2 := by
  have hcut : ∀ z, (F - G) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · apply hGcut z
      intro hGz
      exact hz (by simp only [Pi.sub_apply, hFz, hGz, sub_self])
    · exact hFcut z hFz
  have hs := PoincareBound.periodization_lintegral_sq_le hN (hFc.sub hGc).measurable
    (fun h z => by simp only [Pi.sub_apply, hFi, hGi]) hb (fun z hz => (hcut z hz).1)
  rw [periodization_sub hN F G hb (fun z hz => (hFcut z hz).1) (fun z hz => (hGcut z hz).1)] at hs
  simp only [Pi.sub_apply] at hs
  have hleft : IntegrableOn (fun z => ‖PoincareBound.periodization N F z -
      PoincareBound.periodization N G z‖ ^ 2) (congruenceDomain N) := by
    simpa only [IntegrableOn, Pi.sub_apply] using!
      (memLp_two_iff_integrable_sq_norm (hFLp.sub hGLp).aestronglyMeasurable).mp (hFLp.sub hGLp)
  have hright : IntegrableOn (fun z => ‖F z - G z‖ ^ 2) standardStrip := by
    have hc : Continuous (fun z => ‖F z - G z‖ ^ 2) := by
      simpa only [Pi.sub_apply, Pi.pow_apply] using! (hFc.sub hGc).norm.pow 2
    have hi : IntegrableOn (fun z => ((‖F z - G z‖ ^ 2 : ℝ) : ℂ)) standardStrip := by
      apply integrableOn_standardStrip_of_height_support (f := fun z => ((‖F z - G z‖ ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp hc) hb
      intro z hz
      apply hcut z
      intro hzero
      change F z - G z = 0 at hzero
      exact hz (by simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Complex.ofReal_zero])
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re
  rw [← ofReal_integral_eq_lintegral_ofReal hleft (Filter.Eventually.of_forall (fun z => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hright (Filter.Eventually.of_forall (fun z => sq_nonneg _))] at hs
  have hM : 0 ≤ 1 + Real.pi / ((N : ℝ) * b) := by positivity
  rw [← ENNReal.ofReal_mul hM] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg (fun _ => sq_nonneg _)))).mp hs

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CoreApproximation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ENNReal ComplexConjugate

lemma norm_smooth_sub_combination_sq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (I : Finset ℤ) (a : ℤ → ℂ) (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ‖smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut‖ ^ 2 =
      ∫ z in congruenceDomain N, ‖F.val z - PoincareBound.seriesCombination N I a φ z‖ ^ 2 := by
  rw [PoincareBound.l2_norm_sq_eq_integral (quotientArea N)]
  have he : (∫ u : CongruenceSurface N,
      ‖(smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut) u‖ ^ 2 ∂quotientArea N) =
      ∫ u : CongruenceSurface N, ‖smoothSurfaceFunction F u - PoincareBound.surfaceCombination N I a φ u‖ ^ 2
        ∂quotientArea N := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (smoothL2Embedding N F) (PoincareBound.combinationL2 hN I a φ hφ hb hcut),
      (smoothSurfaceFunction_memLp F).coeFn_toLp,
      (PoincareBound.memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp] with u hu hF hC
    change (smoothL2Embedding N F) u = smoothSurfaceFunction F u at hF
    change (PoincareBound.combinationL2 hN I a φ hφ hb hcut) u = PoincareBound.surfaceCombination N I a φ u at hC
    change (smoothL2Embedding N F - PoincareBound.combinationL2 hN I a φ hφ hb hcut) u =
      (smoothL2Embedding N F) u - (PoincareBound.combinationL2 hN I a φ hφ hb hcut) u at hu
    rw [hu, hF, hC]
  rw [he]
  have hm : AEStronglyMeasurable (fun u : CongruenceSurface N =>
      ‖smoothSurfaceFunction F u - PoincareBound.surfaceCombination N I a φ u‖ ^ 2) (quotientArea N) := by
    simpa only [Pi.sub_apply, Pi.pow_apply] using!
      ((smoothSurfaceFunction_memLp F).aestronglyMeasurable.sub
        (PoincareBound.memLp_surfaceCombination hN I a φ hφ hb hcut).aestronglyMeasurable).norm.pow 2
  have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
  rw [quotientArea, integral_map hπ.aemeasurable hm]
  rfl

lemma exists_poincareCore_approximation {N : ℕ} (hN : 0 < N)
    (f : Lp ℂ 2 (quotientArea N)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ (poincareCoreOperator hN).domain, dist f v < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨g, hgc, hg, hgs, hgm, hge⟩ := exists_smooth_compact_fundamentalDomain f hε3
  let H := interiorSmoothL2 hN hgc hg hgs hgm
  let F := interiorPeriodicSeed g
  obtain ⟨hFs, hFc, hFi, b, B, hb, hFcut⟩ := interiorPeriodicSeed_properties hgc hg hgs
  have hfirst : dist f (smoothL2Embedding N H) ≤ ε / 3 := by
    apply (ENNReal.ofReal_le_ofReal_iff hε3.le).mp
    rw [← Lp.edist_dist, edist_smoothL2Embedding_eq_coordinate]
    have he : (fun w : complexCongruenceDomain N =>
        f (surfaceProjection N (fdCoordinateInclusion N w)) - H.val (fdCoordinateInclusion N w)) =
        (fun w : complexCongruenceDomain N => f (surfaceProjection N (fdCoordinateInclusion N w))) -
          (fun w : complexCongruenceDomain N => g w.val) := by
      funext w
      have hw : fdCoordinateInclusion N w ∈ congruenceDomain N := by
        rw [← range_fdCoordinateInclusion]
        exact mem_range_self w
      rw [show H.val (fdCoordinateInclusion N w) = g (fdCoordinateInclusion N w : ℂ) from
        interiorSmoothL2_on_domain hN hgc hg hgs hgm hw]
      rfl
    rw [he]
    exact hge
  let b₀ := b / 4
  let B₀ := 2 * max B b
  let M := 1 + Real.pi / ((N : ℝ) * b₀)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < (ε / 3) ^ 2 / M := div_pos (sq_pos_of_pos hε3) hM
  obtain ⟨I, φ, hφ, hφcut, herr⟩ := exists_smooth_finite_seed_strip_approximation hFc
    (fun k z => horizontalPeriodization_translate _ k z) hb hFcut hδ
  let C := PoincareBound.combinationL2 hN I (fun _ => 1) φ (fun n hn => (hφ n hn).continuous) hb₀ hφcut
  have hCmem : C ∈ (poincareCoreOperator hN).domain :=
    combinationL2_mem_poincareCoreDomain hN I (fun _ => 1) φ hφ hb₀ hφcut
  let G := PoincareBound.seedCombination I (fun _ => 1) φ
  have hGc : Continuous G := PoincareBound.seedCombination_continuous I (fun _ => 1) φ
    (fun n hn => (hφ n hn).continuous)
  have hGi : ∀ (h : effectiveInfinity N) z, G (h • z) = G z :=
    PoincareBound.seedCombination_periodic I (fun _ => 1) φ
  have hGcut : ∀ z, G z ≠ 0 → b₀ ≤ z.im ∧ z.im ≤ B₀ :=
    PoincareBound.seedCombination_heightSupport I (fun _ => 1) φ hφcut
  have hFcut₀ : ∀ z, F z ≠ 0 → b₀ ≤ z.im ∧ z.im ≤ B₀ := by
    intro z hz
    have hh := hFcut z hz
    have hmB := le_max_left B b
    have hmb := le_max_right B b
    change b / 4 ≤ z.im ∧ z.im ≤ 2 * max B b
    constructor <;> linarith
  have hpeq : PoincareBound.periodization N G = PoincareBound.seriesCombination N I (fun _ => 1) φ := by
    funext z
    exact (PoincareBound.seriesCombination_eq_periodization hN I (fun _ => 1) φ hb₀
      (fun n hn y hy => (hφcut n hn y hy).1) z).symm
  have hGLp : MemLp (PoincareBound.periodization N G) 2 (volume.restrict (congruenceDomain N)) := by
    rw [hpeq]
    exact memLp_finsetSum I (fun n hn =>
      (memLp_series_fundamentalDomain hN n (hφ n hn).continuous hb₀ (hφcut n hn)).const_mul 1)
  have hFLp : MemLp (PoincareBound.periodization N F) 2 (volume.restrict (congruenceDomain N)) := H.property.2.2
  have hbound := periodization_difference_integral_norm_sq_le hN hFc hGc hFi hGi hb₀ hFcut₀ hGcut hFLp hGLp
  rw [hpeq] at hbound
  have hsq : ‖smoothL2Embedding N H - C‖ ^ 2 ≤ (ε / 3) ^ 2 := by
    rw [norm_smooth_sub_combination_sq hN H I (fun _ => 1) φ
      (fun n hn => (hφ n hn).continuous) hb₀ hφcut]
    calc
      _ ≤ M * (∫ z in standardStrip, ‖F z - G z‖ ^ 2) := hbound
      _ ≤ M * ((ε / 3) ^ 2 / M) := mul_le_mul_of_nonneg_left herr hM.le
      _ = (ε / 3) ^ 2 := mul_div_cancel₀ _ hM.ne'
  have hsecond : dist (smoothL2Embedding N H) C ≤ ε / 3 := by
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (smoothL2Embedding N H - C)]
  refine ⟨C, hCmem, ?_⟩
  have htriangle := dist_triangle f (smoothL2Embedding N H) C
  linarith

lemma poincareCoreOperator_dense_domain {N : ℕ} (hN : 0 < N) :
    Dense ((poincareCoreOperator hN).domain : Set (Lp ℂ 2 (quotientArea N))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨v, hv, he⟩ := exists_poincareCore_approximation hN f hε
  exact ⟨v, ⟨by simpa only [Metric.mem_ball, dist_comm] using he, hv⟩⟩

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceFriedrichs.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory
open scoped ContDiff

noncomputable section

def surfacePositiveCore {N : ℕ} (hN : 0 < N) :
    HilbertResolvent.PositiveCore (Lp ℂ 2 (quotientArea N)) where
  operator := poincareCoreOperator hN
  dense_domain := poincareCoreOperator_dense_domain hN
  hermitian := poincareCoreOperator_formalAdjoint hN
  nonnegative := poincareCoreOperator_nonnegative_left hN

abbrev SurfaceFormDomain {N : ℕ} (hN : 0 < N) := (surfacePositiveCore hN).FormDomain

def surfaceEnergyEmbedding {N : ℕ} (hN : 0 < N) :
    HilbertResolvent.EnergyEmbedding (Lp ℂ 2 (quotientArea N)) (SurfaceFormDomain hN) :=
  (surfacePositiveCore hN).energyEmbedding

def surfaceLaplacian {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →ₗ.[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfacePositiveCore hN).friedrichsExtension

lemma surfaceLaplacian_nonnegative {N : ℕ} (hN : 0 < N) (u : (surfaceLaplacian hN).domain) :
    0 ≤ (inner ℂ (surfaceLaplacian hN u) u.val).re :=
  (surfacePositiveCore hN).friedrichsExtension_nonnegative u

lemma poincareCoreOperator_le_surfaceLaplacian {N : ℕ} (hN : 0 < N) :
    poincareCoreOperator hN ≤ surfaceLaplacian hN :=
  (surfacePositiveCore hN).operator_le_friedrichsExtension

lemma poincare_mem_surfaceLaplacian_graph {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (poincareL2 hN n hφ.continuous hb hcut, laplacianSeedL2 hN n hφ hb hcut) ∈
      (surfaceLaplacian hN).graph := by
  apply LinearPMap.le_graph_of_le (poincareCoreOperator_le_surfaceLaplacian hN)
  rw [poincareCoreOperator_graph]
  exact Submodule.subset_span ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩

def surfaceResolvent {N : ℕ} (hN : 0 < N) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (surfaceEnergyEmbedding hN).resolvent

lemma surfaceResolvent_injective {N : ℕ} (hN : 0 < N) : Function.Injective (surfaceResolvent hN) :=
  (surfaceEnergyEmbedding hN).resolvent_injective

lemma surfaceResolvent_isSelfAdjoint {N : ℕ} (hN : 0 < N) : IsSelfAdjoint (surfaceResolvent hN) :=
  (surfaceEnergyEmbedding hN).resolvent_isSelfAdjoint

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SurfaceSpectral.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def surfaceSpectralMeasure {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : Measure ℝ :=
  SpectralResolution.operatorScalarMeasure (surfaceEnergyEmbedding hN) u

instance {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : IsFiniteMeasure (surfaceSpectralMeasure hN u) :=
  inferInstanceAs (IsFiniteMeasure (SpectralResolution.operatorScalarMeasure (surfaceEnergyEmbedding hN) u))

def surfaceSpectralProjection {N : ℕ} (hN : 0 < N) (B : Set ℝ) (hB : MeasurableSet B) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  SpectralResolution.operatorProjection (surfaceEnergyEmbedding hN) B hB

lemma surfaceSpectralProjection_isStarProjection {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (surfaceSpectralProjection hN B hB) :=
  SpectralResolution.operatorProjection_isStarProjection _ _ _

lemma surfaceSpectralProjection_inter {N : ℕ} (hN : 0 < N)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    surfaceSpectralProjection hN (B ∩ C) (hB.inter hC) =
      surfaceSpectralProjection hN B hB * surfaceSpectralProjection hN C hC :=
  SpectralResolution.operatorProjection_inter _ _ _ _ _

lemma surfaceSpectralProjection_inner {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N)) :
    inner ℂ u (surfaceSpectralProjection hN B hB u) = ((surfaceSpectralMeasure hN u).real B : ℂ) :=
  SpectralResolution.operatorProjection_inner _ _ _ _

lemma surfaceSpectralMeasure_nonnegative_support {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) : surfaceSpectralMeasure hN u (Iio 0) = 0 :=
  SpectralResolution.operatorScalarMeasure_nonnegative_support _ _

def surfaceParameterFunction (f : SpectralResolution.BoundedBorelFunction ℝ) :
    SpectralResolution.BoundedBorelFunction ℝ where
  toFun t := f (SpectralResolution.operatorParameter t)
  measurable := f.measurable.comp SpectralResolution.operatorParameter_measurable
  bound := f.bound
  norm_le _t := f.norm_le _

def surfaceBorelCalculus {N : ℕ} (hN : 0 < N) (f : SpectralResolution.BoundedBorelFunction ℝ) :
    Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  SpectralResolution.realBoundedBorelCalculus (surfaceResolvent hN) (surfaceResolvent_isSelfAdjoint hN)
    (surfaceParameterFunction f)

lemma surfaceBorelCalculus_mul {N : ℕ} (hN : 0 < N)
    (f g : SpectralResolution.BoundedBorelFunction ℝ) :
    surfaceBorelCalculus hN (f.mul g) = surfaceBorelCalculus hN f * surfaceBorelCalculus hN g :=
  by
    unfold surfaceBorelCalculus
    have he : surfaceParameterFunction (f.mul g) =
        (surfaceParameterFunction f).mul (surfaceParameterFunction g) := rfl
    rw [he]
    exact SpectralResolution.realBoundedBorelCalculus_mul _ _ _ _

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/FourierODE.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

lemma CoordinateSmooth.coordinateDerivative_apply {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (v : ℂ) :
    CoordinateSmooth (fun z => coordinateDerivative F z v) := by
  intro z
  have hh : ContDiffAt ℝ ∞
      (fun w => fderiv ℝ (fun u => F (UpperHalfPlane.ofComplex u)) w v) (z : ℂ) :=
    ((hF z).fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hh.congr_of_eventuallyEq
  filter_upwards [((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos)] with w hw
  simp only [coordinateDerivative, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

lemma CoordinateSmooth.verticalDerivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : CoordinateSmooth (verticalDerivative F) :=
  hF.coordinateDerivative_apply Complex.I

lemma CoordinateSmooth.horizontalDerivative {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : CoordinateSmooth (horizontalDerivative F) :=
  hF.coordinateDerivative_apply 1

lemma heightFourierIntegrand_continuous {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
  have he : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      fun x => F (horocyclePoint x y hy) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  change Continuous ((fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) * phase (-n))
  rw [he]
  exact (hF.comp (horocyclePoint_continuous hy)).mul (phase_continuous _)

lemma heightFourierCoefficient_hasDerivAt {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (heightFourierCoefficient F n)
      (heightFourierCoefficient (verticalDerivative F) n y) y := by
  let a := y / 2
  let B := y + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : Icc a B ∈ 𝓝 y := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [B]; linarith)
  have hcont : Continuous (fun z : UpperHalfPlane =>
      verticalDerivative F z * phase (-n) z.re) :=
    hF.verticalDerivative_continuous.mul ((phase_continuous _).comp UpperHalfPlane.continuous_re)
  obtain ⟨C, hC⟩ := (isCompact_heightBox ha B).bddAbove_image hcont.norm.continuousOn
  have hpos {t : ℝ} (ht : t ∈ Icc a B) : 0 < t := ha.trans_le ht.1
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun t x => F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (F' := fun t x => verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (bound := fun _ => C) hs
    (by filter_upwards [hs] with t ht; exact (heightFourierIntegrand_continuous hF.continuous n (hpos ht)).aestronglyMeasurable)
    ((heightFourierIntegrand_continuous hF.continuous n hy).integrableOn_Ioc)
    ((heightFourierIntegrand_continuous hF.verticalDerivative_continuous n hy).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      intro t ht
      have hz : UpperHalfPlane.ofComplex (⟨x, t⟩ : ℂ) ∈ heightBox a B := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hpos ht)]
        exact ⟨⟨hx.1.le, hx.2⟩, ht⟩
      have hh := hC (mem_image_of_mem _ hz)
      simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, t⟩ : ℂ)) (hpos ht)] using! hh)
    (integrableOn_const (by simp))
    (by
      filter_upwards [] with x
      intro t ht
      rw [verticalDerivative_eq_deriv hF x t (hpos ht)]
      exact ((hF.vertical x t (hpos ht)).differentiableAt (by simp)).hasDerivAt.mul_const _)
  change HasDerivAt (fun t => ∫ x in (0 : ℝ)..1,
      F (UpperHalfPlane.ofComplex ⟨x, t⟩) * phase (-n) x)
    (∫ x in (0 : ℝ)..1, verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) y
  simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hd.2

lemma heightFourierCoefficient_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    deriv (heightFourierCoefficient F n) y =
      heightFourierCoefficient (verticalDerivative F) n y :=
  (heightFourierCoefficient_hasDerivAt hF n hy).deriv

lemma heightFourierCoefficient_contDiffOn {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (n : ℤ) : ContDiffOn ℝ ∞ (heightFourierCoefficient F n) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro k
  induction k generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro y hy
    exact (heightFourierCoefficient_hasDerivAt hF n hy).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    refine ⟨fun y hy => (heightFourierCoefficient_hasDerivAt hF n hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hF.verticalDerivative).congr fun y hy => heightFourierCoefficient_deriv hF n hy

lemma verticalDerivative_vertical_eq_second {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (z : UpperHalfPlane) :
    verticalDerivative (verticalDerivative F) z = verticalSecond F z := by
  have he : (fun y : ℝ => verticalDerivative F (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      deriv (fun y : ℝ => F (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact verticalDerivative_eq_deriv hF z.re y hy
  have hh := verticalDerivative_eq_deriv hF.verticalDerivative z.re z.im z.im_pos
  change verticalDerivative (verticalDerivative F) (UpperHalfPlane.ofComplex (z : ℂ)) = _ at hh
  rw [UpperHalfPlane.ofComplex_apply] at hh
  rw [hh, he.deriv_eq]
  simp only [verticalSecond, iteratedDeriv_two_eq]

lemma heightFourierCoefficient_secondDeriv {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv 2 (heightFourierCoefficient F n) y =
      heightFourierCoefficient (verticalSecond F) n y := by
  have he : deriv (heightFourierCoefficient F n) =ᶠ[𝓝 y]
      heightFourierCoefficient (verticalDerivative F) n := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact heightFourierCoefficient_deriv hF n ht
  rw [iteratedDeriv_two_eq, he.deriv_eq,
    heightFourierCoefficient_deriv hF.verticalDerivative n hy]
  congr 1
  funext z
  exact verticalDerivative_vertical_eq_second hF z

lemma integral_deriv_mul_phase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hperiod : ψ 1 = ψ 0) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, deriv ψ x * phase n x) =
      -((n : ℂ) * (2 * Real.pi * Complex.I)) * (∫ x in (0 : ℝ)..1, ψ x * phase n x) := by
  have hdψ := (contDiff_infty_iff_deriv.mp hψ).2
  have hdφ := (contDiff_infty_iff_deriv.mp (phase_contDiff n)).2
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := phase n) (u' := deriv (phase n)) (v := ψ) (v' := deriv ψ)
    (phase_continuous n).continuousOn hψ.continuous.continuousOn
    (fun x _ => ((phase_contDiff n).differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hψ.differentiable (by simp) x).hasDerivAt)
    (hdφ.continuous.intervalIntegrable 0 1) (hdψ.continuous.intervalIntegrable 0 1)
  have he : (fun x : ℝ => deriv (phase n) x * ψ x) =
      fun x => ((n : ℂ) * (2 * Real.pi * Complex.I)) * (ψ x * phase n x) := by
    funext x
    rw [(phase_hasDerivAt n x).deriv]
    ring
  rw [he, intervalIntegral.integral_const_mul, phase_one, phase_zero, hperiod] at hh
  simpa only [one_mul, sub_self, zero_sub, neg_mul, mul_comm] using hh

lemma integral_second_mul_phase {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hperiod : ∀ x, ψ (x + 1) = ψ x) (n : ℤ) :
    (∫ x in (0 : ℝ)..1, iteratedDeriv 2 ψ x * phase n x) =
      -(((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) * (∫ x in (0 : ℝ)..1, ψ x * phase n x) := by
  have he : (fun x => ψ (x + 1)) = ψ := funext hperiod
  have hp : deriv ψ 1 = deriv ψ 0 := by
    have hh := congrArg (fun f : ℝ → ℂ => deriv f 0) he
    simpa only [deriv_comp_add_const, zero_add] using hh
  simp_rw [iteratedDeriv_two_eq]
  rw [integral_deriv_mul_phase (contDiff_infty_iff_deriv.mp hψ).2 hp n,
    integral_deriv_mul_phase hψ (by simpa only [zero_add] using hperiod 0) n]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma CoordinateSmooth.verticalSecond_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) : Continuous (verticalSecond F) := by
  have he : verticalSecond F = Erdos287.MaassPoincare.verticalDerivative (Erdos287.MaassPoincare.verticalDerivative F) :=
    funext (fun z => (verticalDerivative_vertical_eq_second hF z).symm)
  rw [he]
  exact hF.verticalDerivative.verticalDerivative_continuous

lemma horizontalSecond_integrand_continuous {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) := by
  have he : (fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩)) =
      iteratedDeriv 2 (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) := by
    funext x
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
    rfl
  change Continuous ((fun x : ℝ => horizontalSecond F (UpperHalfPlane.ofComplex ⟨x, y⟩)) * phase (-n))
  rw [he]
  exact (contDiff_iteratedDeriv_two (hF.horizontal y hy)).continuous.mul (phase_continuous _)

end

end Erdos287.MaassPoincare
end
end

