import Conjectures.Erdos.P1017.Part043
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedSaturatedMissingScore
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem IsSaturatedAtomPair.score_increases_across_missing_sets
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hHpos : 0 < μ H) (hLpos : 0 < μ L)
    (hzero : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L), shiftedKernel W m p.1 p.2 = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 H hH⟫) :
    ⟪r.val + u.val, KernelOperator.normalizedSetL2 H hH⟫ <
      ⟪r.val + u.val, KernelOperator.normalizedSetL2 L hL⟫ := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let nH : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 H hH
  let nL : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 L hL
  let f := nL - nH
  let h := S.saturatedDirection r u
  let U := ⟪g, h⟫
  let V := ⟪g, f⟫
  have hf : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded L hL) (KernelOperator.normalizedSetL2_bounded H hH)
  have hfm : (∫ x, f x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪Lp.const 2 μ (1 : ℝ), nL - nH⟫ = 0
    rw [inner_sub_right, KernelOperator.inner_constant_one, KernelOperator.inner_constant_one,
      KernelOperator.normalizedSetL2_integral L hL hLpos,
      KernelOperator.normalizedSetL2_integral H hH hHpos, sub_self]
  have hV : V < 0 := by
    change ⟪g, nL - nH⟫ < 0
    rw [inner_sub_right]
    exact sub_neg.mpr hdegree
  have hU : U < 0 := hpair.degree_inner_neg hW hd hgap hell
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric :=
    KernelOperator.operator_symmetric (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
      ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm))
  have hdiag (T : Set Ω) (hT : MeasurableSet T) :
      0 ≤ ⟪shiftedOperator W m (KernelOperator.normalizedSetL2 T hT),
        KernelOperator.normalizedSetL2 T hT⟫ := by
    rw [show ⟪shiftedOperator W m (KernelOperator.normalizedSetL2 T hT),
      KernelOperator.normalizedSetL2 T hT⟫ = _ from
      KernelOperator.operator_inner_normalizedSetL2 (shiftedKernel W m) (by positivity)
        (shiftedKernel_measurable W m) (shiftedKernel_bound W m) T T hT hT]
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) hW.moment_mem] with p hp
    exact hp.1
  have hcross : ⟪shiftedOperator W m nL, nH⟫ = 0 :=
    KernelOperator.operator_inner_normalizedSetL2_eq_zero (shiftedKernel W m)
      (by positivity) (shiftedKernel_measurable W m) (shiftedKernel_bound W m) H L hH hL hzero
  have hcross' : ⟪shiftedOperator W m nH, nL⟫ = 0 :=
    (hsym nH nL).trans ((real_inner_comm _ _).trans hcross)
  have hef : 0 ≤ ⟪shiftedOperator W m f, f⟫ := by
    change 0 ≤ ⟪shiftedOperator W m (nL - nH), nL - nH⟫
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hcross, hcross']
    linarith [hdiag H hH, hdiag L hL]
  have heh : 0 < ⟪shiftedOperator W m h, h⟫ := hpair.shifted_energy_pos hW hd hgap hell
  have hB : 0 < ⟪shiftedOperator W m h, f⟫ := by
    by_contra hnot
    have hBnonpos := le_of_not_gt hnot
    let k := V • h - U • f
    have hk : k ∈ KernelOperator.boundedL2Submodule μ :=
      (KernelOperator.boundedL2Submodule μ).sub_mem
        ((KernelOperator.boundedL2Submodule μ).smul_mem V (S.saturatedDirection_bounded r u))
        ((KernelOperator.boundedL2Submodule μ).smul_mem U hf)
    have hkm : (∫ x, k x ∂μ) = 0 := by
      rw [← KernelOperator.inner_constant_one]
      change ⟪Lp.const 2 μ (1 : ℝ), V • h - U • f⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        KernelOperator.inner_constant_one, KernelOperator.inner_constant_one, hfm]
      change V * (∫ x, S.saturatedDirection r u x ∂μ) - U * 0 = 0
      rw [S.saturatedDirection_integral]
      ring
    have hkd : ⟪g, k⟫ = 0 := by
      change ⟪g, V • h - U • f⟫ = 0
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      change V * U - U * V = 0
      ring
    have hn := hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
      k hk hkm hkd
    have hBsym : ⟪shiftedOperator W m f, h⟫ = ⟪shiftedOperator W m h, f⟫ :=
      (hsym f h).trans (real_inner_comm _ _)
    change ⟪shiftedOperator W m (V • h - U • f), V • h - U • f⟫ ≤ 0 at hn
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at hn
    rw [hBsym] at hn
    have hp : 0 < V ^ 2 * ⟪shiftedOperator W m h, h⟫ :=
      mul_pos (sq_pos_of_neg hV) heh
    have hq : 0 ≤ U ^ 2 * ⟪shiftedOperator W m f, f⟫ :=
      mul_nonneg (sq_nonneg _) hef
    have hc : 0 ≤ -(V * U * ⟪shiftedOperator W m h, f⟫) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos hV.le hU.le) hBnonpos)
    nlinarith
  have hconst : ⟪Lp.const 2 μ (1 : ℝ), f⟫ = 0 := by
    rw [KernelOperator.inner_constant_one, hfm]
  rw [S.shiftedOperator_saturatedDirection r u hW, inner_sub_left,
    real_inner_smul_left, hconst, mul_zero, sub_zero] at hB
  change 0 < ⟪r.val + u.val, nL - nH⟫ at hB
  rw [inner_sub_right] at hB
  exact sub_pos.mp hB
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairIncidence
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : Model Ω μ} {m : ℝ}
theorem IsSaturatedAtomPair.symm {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) : S.IsSaturatedAtomPair u r := by
  refine ⟨hpair.1.symm, ?_⟩
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hpair.2
  filter_upwards [hswap, chargeKernel_symm W] with p hp hsym hu hr
  exact hsym.trans (hp hr hu)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem IsSaturatedAtomPair.outer_block_zero
    {S : SelectedHighLowStructure W m} {r u v : S.I}
    (hru : S.IsSaturatedAtomPair r u) (huv : S.IsSaturatedAtomPair u v)
    (_hrv : r ≠ v) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ((r.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = v.val}] fun _ => 0) ∧
      ((v.val : Ω → ℝ) =ᵐ[μ.restrict {x | S.ρ x = r.val}] fun _ => 0) ∧
      (∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod
        (μ.restrict {x | S.ρ x = v.val}),
        shiftedKernel W m p.1 p.2 = 0 ∧ adjacencyKernel W p.1 p.2 = 0 ∧
          chargeKernel W p.1 p.2 = 0) := by
  let V : Set Ω := {x | S.ρ x = v.val}
  have hVmeas : MeasurableSet V := (S.hfibers v.val v.property).1
  have hVpos : 0 < μ V := (S.hfibers v.val v.property).2.1
  have hscore := S.ae_saturated_head_score_le hW hd hgap hell r u hru.1 hru.2
  have hurow := huv.row_on_other
  have hnonpos : ∀ᵐ x ∂μ.restrict V, r.val x ≤ 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self hscore, hurow] with x hs hu
    linarith
  have hmass : μ (V ∩ {x | r.val x ≤ 0}) = μ V := by
    have h := Measure.measure_inter_eq_of_ae (μ := μ.restrict V)
      (s := univ) (show ∀ᵐ x ∂μ.restrict V, x ∈ {x | r.val x ≤ 0} from hnonpos)
    have hTmeas : MeasurableSet {x | r.val x ≤ 0} :=
      (Lp.stronglyMeasurable r.val).measurableSet_le stronglyMeasurable_const
    change (μ.restrict V) ({x | r.val x ≤ 0} ∩ univ) = (μ.restrict V) univ at h
    rw [Set.inter_univ, Measure.restrict_apply hTmeas, Measure.restrict_apply_univ] at h
    simpa only [inter_comm] using h
  have hmissing : 0 < μ (V ∩ {x | r.val x ≤ 0}) := by rw [hmass]; exact hVpos
  exact KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
    r.val v.val
    (S.hfibers r.val r.property).2.1 (S.hfibers v.val v.property).2.1
    (S.hfibers r.val r.property).2.2.2 (S.hfibers v.val v.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun p hp => hp.symm)) hW.moment_mem
    hVmeas hmissing
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairOrientation
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem IsSaturatedAtomPair.high_head_null
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    μ ({x | S.ρ x = r.val} ∩ S.H) = 0 := by
  by_contra hnull
  let I := {x | S.ρ x = r.val}
  let N := KernelOperator.wholeFiberMissingSet S.ρ r.val
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let s := r.val + u.val
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hIpos : 0 < μ I := (S.hfibers r.val r.property).2.1
  have hN : MeasurableSet N :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r.val
  have hhigh : ∀ᵐ x ∂μ.restrict I, x ∈ S.H :=
    S.high_fiber_of_positive_high_subset r (I ∩ S.H)
      (pos_iff_ne_zero.mpr hnull) inter_subset_right inter_subset_left
  have hmass := S.ae_outsideSectionMass_eq_missingRegion_on_fiber hW r.val r.property
  obtain ⟨y, _, hyH, hyEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hIpos.ne' (hhigh.and hmass)
  rw [S.hH] at hyH
  change 0 < μ {x | (x, y) ∈ actualZeroRelation W m S.ρ ∧ g x < g y} at hyH
  have hcol : 0 < μ {x | (x, y) ∈ actualZeroRelation W m S.ρ} :=
    lt_of_lt_of_le hyH (measure_mono (fun _ hx => hx.1))
  have hout : 0 < S.outsideSectionMass y :=
    ENNReal.toReal_pos hcol.ne' (measure_ne_top μ _)
  have hNr : 0 < μ.real N := hyEq ▸ hout
  have hNpos : 0 < μ N := pos_iff_ne_zero.mpr (by
    intro hz
    change 0 < (μ N).toReal at hNr
    rw [hz, ENNReal.toReal_zero] at hNr
    exact (lt_irrefl _ hNr))
  have hzero := KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m)
    S.ρ S.hρ r.val ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
  have hdegreeI : ⟪g, KernelOperator.normalizedSetL2 I hI⟫ = wholeRowDegree r.val :=
    KernelOperator.normalizedSetL2_inner_eq_of_ae_eq I hI hIpos g _
      (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
  have hdegreeN : ⟪g, KernelOperator.normalizedSetL2 N hN⟫ < wholeRowDegree r.val :=
    KernelOperator.normalizedSetL2_inner_lt_of_ae_lt N hN hNpos g _
      ((S.ae_missingRegion_low_degree_lt hW r.val r.property hhigh).mono (fun _ hx => hx.2))
  have hscoreI : ⟪s, KernelOperator.normalizedSetL2 I hI⟫ = 1 - m := by
    apply KernelOperator.normalizedSetL2_inner_eq_of_ae_eq I hI hIpos
    filter_upwards [S.root_row_zero_on_fiber r, hpair.symm.row_on_other,
      ae_restrict_of_ae (Lp.coeFn_add r.val u.val)] with x hr hu hs
    change (r.val + u.val) x = 1 - m
    rw [hs, Pi.add_apply, hr, hu, zero_add]
  have hscore : ∀ᵐ x ∂μ.restrict N, s x ≤ 1 - m := by
    filter_upwards [ae_restrict_of_ae
      (S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2),
      ae_restrict_of_ae (Lp.coeFn_add r.val u.val)] with x hx hs
    change (r.val + u.val) x ≤ 1 - m
    simpa only [hs, Pi.add_apply] using hx
  have hscoreN : ⟪s, KernelOperator.normalizedSetL2 N hN⟫ ≤ 1 - m := by
    have hi : Integrable (fun x => s x) (μ.restrict N) :=
      ((Lp.memLp s).integrable (by norm_num)).integrableOn
    have hint := integral_mono_ae hi (integrable_const (1 - m)) hscore
    have hmasspos : 0 < μ.real N := ENNReal.toReal_pos hNpos.ne' (measure_ne_top μ _)
    rw [setIntegral_const, smul_eq_mul] at hint
    rw [real_inner_comm, KernelOperator.normalizedSetL2_inner]
    calc
      _ ≤ (μ.real N)⁻¹ * (μ.real N * (1 - m)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmasspos.le)
      _ = 1 - m := by field_simp
  have hstrict := hpair.score_increases_across_missing_sets hW hd hgap hell
    I N hI hN hIpos hNpos hzero (by rw [hdegreeI]; exact hdegreeN)
  change ⟪s, KernelOperator.normalizedSetL2 I hI⟫ <
    ⟪s, KernelOperator.normalizedSetL2 N hN⟫ at hstrict
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedCommonNeighbors
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem tupleCharge_three {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hxy : Y x y = Y y x) (hxz : Y x z = Y z x)
    (hyz : Y y z = Y z y) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hxy, hxz, hyz]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem IsSaturatedAtomPair.ae_common_neighbor_score_le
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, 0 < r.val x → 0 < u.val x → r.val x + u.val x ≤ -2 * m := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hIupos : 0 < μ Iu := (S.hfibers u.val u.property).2.1
  have hs := hW.strict_gap_structure hd hgap
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  let row (q : S.I) (z : Ω) : ℝ := q.val z
  let indicator (q : S.I) (z : Ω) : ℝ := if 0 < row q z then 1 else 0
  have hrows (q : S.I) : ∀ᵐ x ∂μ.restrict {x | S.ρ x = q.val},
      (adjacencyKernel W x =ᵐ[μ] indicator q) ∧
      (chargeKernel W x =ᵐ[μ] fun z => row q z + m * indicator q z) := by
    simpa only [row, indicator] using
      ((S.hfibers q.val q.property).2.2.2.rows.mono (fun _ hx => hx.2))
  have hevent : ∀ᵐ p ∂μ.prod μ,
      (p.1 ∈ Ir → p.2 ∈ Iu → chargeKernel W p.1 p.2 = 1) ∧
      Y p.1 p.2 = chargeKernel W p.1 p.2 ∧
      adjacencyKernel W p.1 p.2 = (if A p.1 p.2 = true then 1 else 0) := by
    filter_upwards [hpair.2, PhysicalRepresentative.charge_ae_eq W m hs.strict_support,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support]
      with p hsat hpY hpA
    exact ⟨hsat, hpY, hpA⟩
  have htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1 := hfull 3
  have htrip : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      (FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1) ∧
      ∀ i j, i ≠ j →
        (v i ∈ Ir → v j ∈ Iu → chargeKernel W (v i) (v j) = 1) ∧
        Y (v i) (v j) = chargeKernel W (v i) (v j) ∧
        adjacencyKernel W (v i) (v j) =
          (if A (v i) (v j) = true then 1 else 0) :=
    htest.and (FiniteArity.ae_all_pairs μ 3 _ hevent)
  have hroot := FiniteArity.ae_root_sections μ 2 _ htrip
  have hpairx := Measure.ae_ae_of_ae_prod hevent
  obtain ⟨x, hxIr, hxrows, hxroot, hxpair⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      ((hrows r).and ((ae_restrict_of_ae hroot).and (ae_restrict_of_ae hpairx)))
  have hpairSection : ∀ᵐ p ∂μ.prod μ,
      (FiniteArity.TupleClique A ![x, p.1, p.2] →
        FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1) ∧
      ∀ i j, i ≠ j →
        (![x, p.1, p.2] i ∈ Ir → ![x, p.1, p.2] j ∈ Iu →
          chargeKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) = 1) ∧
        Y (![x, p.1, p.2] i) (![x, p.1, p.2] j) =
          chargeKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) ∧
        adjacencyKernel W (![x, p.1, p.2] i) (![x, p.1, p.2] j) =
          (if A (![x, p.1, p.2] i) (![x, p.1, p.2] j) = true then 1 else 0) := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
          ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hxroot] with p hp
    simpa only [hvec] using hp
  have hyu := Measure.ae_ae_of_ae_prod hpairSection
  obtain ⟨y, hyIu, hyrows, hysection, hxy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIupos.ne'
      ((hrows u).and ((ae_restrict_of_ae hyu).and (ae_restrict_of_ae hxpair)))
  filter_upwards [hxrows.1, hxrows.2, hyrows.1, hyrows.2, hysection]
    with z hAxz hYxz hAyz hYyz htr hrz huz
  change 0 < row r z at hrz
  change 0 < row u z at huz
  have hxy' := hxy.1 hxIr hyIu
  have hxyY : Y x y = 1 := (hxy.2.1).trans hxy'
  have hxyA : A x y = true := by
    by_contra hn
    have hf : A x y = false := Bool.eq_false_iff.mpr hn
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m x y hf
    linarith
  have hxz := htr.2 0 2 (by decide)
  have hyz := htr.2 1 2 (by decide)
  have hphys_xz : Y x z = chargeKernel W x z := by simpa using hxz.2.1
  have hphys_yz : Y y z = chargeKernel W y z := by simpa using hyz.2.1
  have hAx : A x z = true := by
    have h := hxz.2.2
    change adjacencyKernel W x z =
      (if A x z = true then (1 : ℝ) else 0) at h
    rw [hAxz] at h
    simp [indicator, hrz] at h
    by_contra hn
    have hf : A x z = false := Bool.eq_false_iff.mpr hn
    simp [hf] at h
  have hAy : A y z = true := by
    have h := hyz.2.2
    change adjacencyKernel W y z =
      (if A y z = true then (1 : ℝ) else 0) at h
    rw [hAyz] at h
    simp [indicator, huz] at h
    by_contra hn
    have hf : A y z = false := Bool.eq_false_iff.mpr hn
    simp [hf] at h
  have hAyX : A y x = true := by
    simpa [A, PhysicalRepresentative.adjacency_symm] using hxyA
  have hAzX : A z x = true := by
    simpa [A, PhysicalRepresentative.adjacency_symm] using hAx
  have hAzY : A z y = true := by
    simpa [A, PhysicalRepresentative.adjacency_symm] using hAy
  have hclique : FiniteArity.TupleClique A ![x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact hxyA | exact hAyX | exact hAx | exact hAy | exact hAzX |
        exact hAzY | exact False.elim (hij rfl)
  have hbound := htr.1 hclique
  rw [tupleCharge_three Y x y z (PhysicalRepresentative.charge_symm W m x y)
    (PhysicalRepresentative.charge_symm W m x z)
    (PhysicalRepresentative.charge_symm W m y z)] at hbound
  have hYx : Y x z = row r z + m := by
    rw [hphys_xz, hYxz]
    simp [indicator, hrz]
  have hYy : Y y z = row u z + m := by
    rw [hphys_yz, hYyz]
    simp [indicator, huz]
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedSources
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem measurableSet_reverseCompulsorySource (S : SelectedHighLowStructure W m)
    (P : Finset S.I) : MeasurableSet (S.reverseCompulsorySource P) := by
  classical
  let _ : Countable S.I := S.hI.to_subtype
  have hN (r : S.I) : MeasurableSet (KernelOperator.wholeFiberMissingSet S.ρ r.val) :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r.val
  have hsome : MeasurableSet
      {x | ∃ r : S.I, r ∈ S.eligibleReverseAtom ∧
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val} := by
    have heq : {x | ∃ r : S.I, r ∈ S.eligibleReverseAtom ∧
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val} =
        ⋃ r : S.I, if r ∈ S.eligibleReverseAtom then
          KernelOperator.wholeFiberMissingSet S.ρ r.val else ∅ := by
      ext x
      constructor
      · rintro ⟨r, hr, hx⟩
        exact mem_iUnion.mpr ⟨r, by simpa [hr]⟩
      · intro hx
        obtain ⟨r, hr⟩ := mem_iUnion.mp hx
        by_cases hel : r ∈ S.eligibleReverseAtom
        · exact ⟨r, hel, by simpa [hel] using hr⟩
        · simp [hel] at hr
    rw [heq]
    exact MeasurableSet.iUnion (fun r => by
      by_cases hel : r ∈ S.eligibleReverseAtom <;> simp [hel, hN r])
  have hall : MeasurableSet
      {x | ∀ r : S.I, r ∈ S.eligibleReverseAtom →
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val → r ∈ P} := by
    have heq : {x | ∀ r : S.I, r ∈ S.eligibleReverseAtom →
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val → r ∈ P} =
        ⋂ r : S.I, if r ∈ S.eligibleReverseAtom ∧ r ∉ P then
          (KernelOperator.wholeFiberMissingSet S.ρ r.val)ᶜ else univ := by
      ext x
      constructor
      · intro hx
        apply mem_iInter.mpr
        intro r
        by_cases h : r ∈ S.eligibleReverseAtom ∧ r ∉ P
        · simpa [h] using (fun hxr => h.2 (hx r h.1 hxr))
        · simp [h]
      · intro hx r hel hxr
        by_contra hn
        have hr := mem_iInter.mp hx r
        have hnotmem : x ∉ KernelOperator.wholeFiberMissingSet S.ρ r.val := by
          simpa [hel, hn] using hr
        exact hnotmem hxr
    rw [heq]
    exact MeasurableSet.iInter (fun r => by
      by_cases h : r ∈ S.eligibleReverseAtom ∧ r ∉ P <;> simp [h, hN r])
  exact S.hpartition.1.inter
    ((measurableSet_eq_fun S.measurable_reverseDiffuseSupply measurable_const).inter
      (hsome.inter hall))
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem disjoint_singleton_compulsorySources (S : SelectedHighLowStructure W m)
    (r u : S.I) (hru : r ≠ u) :
    Disjoint (S.reverseCompulsorySource {r}) (S.reverseCompulsorySource {u}) := by
  apply disjoint_left.mpr
  intro x hx hu
  obtain ⟨v, hv, hxv⟩ := hu.2.2.1
  have hvr : v = r := Finset.mem_singleton.mp (hx.2.2.2 v hv hxv)
  have hvu : v = u := Finset.mem_singleton.mp (hu.2.2.2 v hv hxv)
  exact hru (hvr.symm.trans hvu)
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem IsSaturatedAtomPair.head_eligibleReverseAtom
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) : r ∈ S.eligibleReverseAtom := by
  change ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.H
  have hzero := hpair.high_head_null hW hd hgap hell
  rw [measure_eq_zero_iff_ae_notMem] at hzero
  exact (ae_restrict_iff' ((S.hfibers r.val r.property).1)).mpr
    (hzero.mono (fun x hx hxr hHmem => hx ⟨hxr, hHmem⟩))
theorem IsSaturatedAtomPair.head_compulsorySource_null
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (P : Finset S.I) :
    μ ({x | S.ρ x = r.val} ∩ S.reverseCompulsorySource P) = 0 := by
  apply le_zero_iff.mp
  calc
    μ ({x | S.ρ x = r.val} ∩ S.reverseCompulsorySource P)
        ≤ μ ({x | S.ρ x = r.val} ∩ S.H) := measure_mono (by
          intro x hx
          exact ⟨hx.1, hx.2.1⟩)
    _ = 0 := hpair.high_head_null hW hd hgap hell
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedTwoCenterPatterns
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def twoCenterPrivate (S : SelectedHighLowStructure W m) (r u : S.I) : Set Ω :=
  (S.reverseCompulsorySource {r, u} ∩ KernelOperator.wholeFiberMissingSet S.ρ r.val) \
    KernelOperator.wholeFiberMissingSet S.ρ u.val
def twoCenterShared (S : SelectedHighLowStructure W m) (r u : S.I) : Set Ω :=
  S.reverseCompulsorySource {r, u} ∩ KernelOperator.wholeFiberMissingSet S.ρ r.val ∩
    KernelOperator.wholeFiberMissingSet S.ρ u.val
theorem twoCenter_source_partition (r u : S.I) :
    S.reverseCompulsorySource {r, u} =
      S.twoCenterPrivate r u ∪ S.twoCenterPrivate u r ∪ S.twoCenterShared r u := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, hxv⟩ := hx.2.2.1
    have hp := hx.2.2.2 v hv hxv
    have hru : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val ∨
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val := by
      rcases (show v = r ∨ v = u from by simpa only [Finset.mem_insert, Finset.mem_singleton] using hp) with h | h
      · exact Or.inl (h ▸ hxv)
      · exact Or.inr (h ▸ hxv)
    by_cases hr : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val
    · by_cases hu : x ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val
      · exact Or.inr ⟨⟨hx, hr⟩, hu⟩
      · exact Or.inl (Or.inl ⟨⟨hx, hr⟩, hu⟩)
    · have hu := hru.resolve_left hr
      exact Or.inl (Or.inr ⟨⟨by simpa only [Finset.pair_comm] using hx, hu⟩, hr⟩)
  · rintro ((h | h) | h)
    · exact h.1.1
    · simpa only [Finset.pair_comm] using h.1.1
    · exact h.1.1
theorem twoCenter_patterns_disjoint (r u : S.I) :
    Disjoint (S.twoCenterPrivate r u) (S.twoCenterPrivate u r) ∧
      Disjoint (S.twoCenterPrivate r u) (S.twoCenterShared r u) ∧
      Disjoint (S.twoCenterPrivate u r) (S.twoCenterShared r u) := by
  exact ⟨disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.1.2),
    disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.2),
    disjoint_left.mpr (fun _ h₁ h₂ => h₁.2 h₂.1.2)⟩
theorem twoCenterShared_comm (r u : S.I) : S.twoCenterShared r u = S.twoCenterShared u r := by
  ext x
  simp only [twoCenterShared, Finset.pair_comm, mem_inter_iff]
  tauto
namespace ReverseRecovery
variable (R : S.ReverseRecovery)
def headFraction (r : S.I) : Ω → ℝ :=
  MissingFlow.RestrictedAtomicAssignment.liftFraction S.H R.fractions (R.data.code r)
def sharedReceipt (r u : S.I) : ℝ := ∫ x in S.twoCenterShared r u, R.headFraction r x ∂μ
theorem measurableSet_twoCenter_patterns [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hp : R.plateau = {r, u}) :
    MeasurableSet (S.twoCenterPrivate r u) ∧ MeasurableSet (S.twoCenterPrivate u r) ∧
      MeasurableSet (S.twoCenterShared r u) := by
  have hC : MeasurableSet (S.reverseCompulsorySource {r, u}) := by
    simpa only [hp] using R.measurableSet_source
  have hr := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r.val
  have hu := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ u.val
  refine ⟨(hC.inter hr).diff hu, ?_, (hC.inter hr).inter hu⟩
  have hC' : MeasurableSet (S.reverseCompulsorySource {u, r}) := by
    simpa only [Finset.pair_comm] using hC
  exact (hC'.inter hu).diff hr
theorem codePlateau_eq_pair (r u : S.I) (hp : R.plateau = {r, u}) :
    R.codePlateau = {R.data.code r, R.data.code u} := by
  have h := R.data.plateauLabels_code_image R.codePlateau R.active_codePlateau
  change R.plateau.image R.data.code = R.codePlateau at h
  simp only [hp, Finset.image_insert, Finset.image_singleton] at h
  exact h.symm
theorem headFraction_add_eq_source (r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u}) :
    R.headFraction r + R.headFraction u =ᵐ[μ]
      (S.reverseCompulsorySource {r, u}).indicator (fun _ => 1) := by
  have h := R.original_entire_source_fractions
  have hcode : R.data.code r ≠ R.data.code u := R.data.code.injective.ne hru
  filter_upwards [h] with x hx
  simpa only [R.codePlateau_eq_pair r u hp, Finset.sum_pair hcode, hp,
    headFraction, Pi.add_apply] using hx
theorem headFraction_properties (r : S.I) :
    Integrable (R.headFraction r) μ ∧ (∀ᵐ x ∂μ, 0 ≤ R.headFraction r x) ∧
      (∫ x, R.headFraction r x ∂μ) = ∫ x, R.fractions (R.data.code r) x ∂μ.restrict S.H := by
  have hi : Integrable (R.headFraction r) μ := by
    apply (integrable_indicator_iff S.hpartition.1).mpr
    exact (Lp.memLp (R.fractions (R.data.code r))).integrable (by norm_num)
  refine ⟨hi, ?_, integral_indicator S.hpartition.1⟩
  have hn := (ae_restrict_iff' S.hpartition.1).mp
    ((R.feasible.box (R.data.code r)).mono (fun _ hx => hx.1))
  filter_upwards [hn] with x hx
  by_cases hH : x ∈ S.H
  · simpa only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
      indicator_of_mem hH] using hx hH
  · simp only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
      indicator_of_notMem hH, le_refl]
theorem headFraction_zero_off_missing (r : S.I) (hr : r ∈ R.plateau) :
    ∀ᵐ x ∂μ, x ∉ KernelOperator.wholeFiberMissingSet S.ρ r.val → R.headFraction r x = 0 := by
  have hel := R.plateau_eligible r hr
  have ha : R.data.allowed (R.data.code r) = KernelOperator.wholeFiberMissingSet S.ρ r.val := by
    rw [R.data.hallowed]
    simp only [reverseAllowed, R.data.label_at_code r hel]
  have hs := (ae_restrict_iff' S.hpartition.1).mp (R.feasible.support (R.data.code r))
  filter_upwards [hs] with x hx hn
  by_cases hH : x ∈ S.H
  · change S.H.indicator (fun x => R.fractions (R.data.code r) x) x = 0
    rw [indicator_of_mem hH]
    exact hx hH (by simpa only [ha] using hn)
  · simp only [headFraction, MissingFlow.RestrictedAtomicAssignment.liftFraction,
      indicator_of_notMem hH]
theorem headFraction_pattern_decomposition (r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u}) :
    R.headFraction r =ᵐ[μ] fun x =>
      (S.twoCenterPrivate r u).indicator (fun _ => 1) x +
        (S.twoCenterShared r u).indicator (R.headFraction r) x := by
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hu : u ∈ R.plateau := by rw [hp]; simp
  filter_upwards [R.headFraction_add_eq_source r u hru hp,
    (R.headFraction_properties r).2.1, (R.headFraction_properties u).2.1,
    R.headFraction_zero_off_missing r hr, R.headFraction_zero_off_missing u hu]
    with x hs hn hm hz hw
  change R.headFraction r x + R.headFraction u x = _ at hs
  by_cases hc : x ∈ S.reverseCompulsorySource {r, u}
  · rw [indicator_of_mem hc] at hs
    by_cases hi : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val
    · by_cases hj : x ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val
      · have hpv : x ∉ S.twoCenterPrivate r u := fun h => h.2 hj
        have hsh : x ∈ S.twoCenterShared r u := ⟨⟨hc, hi⟩, hj⟩
        rw [indicator_of_notMem hpv, indicator_of_mem hsh, zero_add]
      · have hpv : x ∈ S.twoCenterPrivate r u := ⟨⟨hc, hi⟩, hj⟩
        have hsh : x ∉ S.twoCenterShared r u := fun h => hj h.2
        rw [indicator_of_mem hpv, indicator_of_notMem hsh, add_zero]
        linarith [hw hj]
    · have hpv : x ∉ S.twoCenterPrivate r u := fun h => hi h.1.2
      have hsh : x ∉ S.twoCenterShared r u := fun h => hi h.1.2
      rw [indicator_of_notMem hpv, indicator_of_notMem hsh, add_zero]
      exact hz hi
  · rw [indicator_of_notMem hc] at hs
    have hpv : x ∉ S.twoCenterPrivate r u := fun h => hc h.1.1
    have hsh : x ∉ S.twoCenterShared r u := fun h => hc h.1.1
    rw [indicator_of_notMem hpv, indicator_of_notMem hsh, add_zero]
    linarith
theorem sharedReceipt_nonnegative (r u : S.I) : 0 ≤ R.sharedReceipt r u :=
  integral_nonneg_of_ae (ae_restrict_of_ae (R.headFraction_properties r).2.1)
theorem sharedReceipt_add [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    R.sharedReceipt r u + R.sharedReceipt u r = μ.real (S.twoCenterShared r u) := by
  have hC := (R.measurableSet_twoCenter_patterns r u hp).2.2
  rw [sharedReceipt, sharedReceipt, ← S.twoCenterShared_comm r u,
    ← integral_add (R.headFraction_properties r).1.integrableOn
      (R.headFraction_properties u).1.integrableOn]
  have he : (fun x => R.headFraction r x + R.headFraction u x) =ᵐ[μ.restrict (S.twoCenterShared r u)]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (R.headFraction_add_eq_source r u hru hp),
      ae_restrict_mem hC] with x hx hc
    change R.headFraction r x + R.headFraction u x = _ at hx
    exact hx.trans (indicator_of_mem hc.1.1 _)
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul, mul_one]
theorem twoCenter_head_balance [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    μ.real {x | S.ρ x = r.val} + μ.real (S.twoCenterPrivate r u) +
      R.sharedReceipt r u = R.height := by
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hcode := (R.data.code_mem_iff_plateauLabels R.codePlateau R.active_codePlateau r).mpr hr
  have hm := (R.mass_eq_iff (R.data.code r)).mpr hcode
  have hbase : R.data.a (R.data.code r) = μ.real {x | S.ρ x = r.val} := by
    rw [R.data.ha]
    simp only [reverseAtomMass, R.data.label_at_code r (R.plateau_eligible r hr)]
  rw [ReverseAssignment.mass, hbase, ← (R.headFraction_properties r).2.2,
    integral_congr_ae (R.headFraction_pattern_decomposition r u hru hp)] at hm
  have hmeas := R.measurableSet_twoCenter_patterns r u hp
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hmeas.1)
    ((R.headFraction_properties r).1.indicator hmeas.2.2), integral_indicator hmeas.1,
    integral_indicator hmeas.2.2, setIntegral_const, smul_eq_mul, mul_one] at hm
  exact (add_assoc _ _ _).trans hm
theorem column_on_head_eq_fraction [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {d c : ℝ} (hW : FullStationaryClass d c W m) (r : S.I) :
    (fun x => ∫ y in {y | S.ρ y = r.val}, R.flow (y, x) ∂μ) =ᵐ[μ] R.headFraction r := by
  have hcol := MissingFlow.CompletedAtomicRelation.setIntegral_column_on_atom
    S.hpartition.1 (S.measurableSet_reverseAllAtomFiber R.data.code)
    (R.data.raw_feasible hW R.fractions R.feasible)
    (S.reverseAllAtomFiber_pairwise R.data.code) (R.data.code r)
  simpa only [S.reverseAllAtomFiber_code, headFraction,
    MissingFlow.RestrictedAtomicAssignment.liftFraction, flow,
    ReverseAssignmentData.completedFlow, reverseAssignmentRelation] using hcol
theorem sharedReceipt_eq_physical [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {d c : ℝ} (hW : FullStationaryClass d c W m) (r u : S.I) :
    R.sharedReceipt r u = ∫ x in S.twoCenterShared r u,
      (∫ y in {y | S.ρ y = r.val}, R.flow (y, x) ∂μ) ∂μ := by
  rw [sharedReceipt]
  apply integral_congr_ae
  exact ae_restrict_of_ae (R.column_on_head_eq_fraction hW r).symm
theorem headFraction_one_on_private (r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u}) :
    ∀ᵐ x ∂μ, x ∈ S.twoCenterPrivate r u → R.headFraction r x = 1 := by
  filter_upwards [R.headFraction_pattern_decomposition r u hru hp] with x hx hi
  have hs : x ∉ S.twoCenterShared r u := fun h =>
    disjoint_left.mp (S.twoCenter_patterns_disjoint r u).2.1 hi h
  simpa only [indicator_of_mem hi, indicator_of_notMem hs, add_zero] using hx
theorem private_receipt_eq_mass [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    (∫ x in S.twoCenterPrivate r u,
      (∫ y in {y | S.ρ y = r.val}, R.flow (y, x) ∂μ) ∂μ) =
        μ.real (S.twoCenterPrivate r u) := by
  have hP := (R.measurableSet_twoCenter_patterns r u hp).1
  have he : (fun x => ∫ y in {y | S.ρ y = r.val}, R.flow (y, x) ∂μ) =ᵐ[μ.restrict (S.twoCenterPrivate r u)]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_restrict_of_ae (R.column_on_head_eq_fraction hW r),
      ae_restrict_of_ae (R.headFraction_one_on_private r u hru hp), ae_restrict_mem hP]
      with x hx hy hi
    exact hx.trans (hy hi)
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul, mul_one]
theorem twoCenter_receipt_balances [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r u : S.I) (hru : r ≠ u) (hp : R.plateau = {r, u}) :
    0 ≤ R.sharedReceipt r u ∧ 0 ≤ R.sharedReceipt u r ∧
      R.sharedReceipt r u + R.sharedReceipt u r = μ.real (S.twoCenterShared r u) ∧
      μ.real {x | S.ρ x = r.val} + μ.real (S.twoCenterPrivate r u) + R.sharedReceipt r u = R.height ∧
      μ.real {x | S.ρ x = u.val} + μ.real (S.twoCenterPrivate u r) + R.sharedReceipt u r = R.height := by
  exact ⟨R.sharedReceipt_nonnegative r u, R.sharedReceipt_nonnegative u r,
    R.sharedReceipt_add r u hru hp, R.twoCenter_head_balance r u hru hp,
    R.twoCenter_head_balance u r hru.symm (by simpa only [Finset.pair_comm] using hp)⟩
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedTwoCenterGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
def plateauOther : Set Ω := S.Hᶜ \ R.plateauRegion
variable [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem ae_reverse_pair_to_source_plateau {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, p.2 ∈ S.reverseCompulsorySource R.plateau →
      p ∈ S.reverseAssignmentRelation → p.1 ∈ R.plateauRegion := by
  let : Countable S.I := S.hI.to_subtype
  have hrows : ∀ᵐ p ∂μ.prod μ, ∀ u : S.I,
      S.ρ p.1 = u.val → p.2 ∈ S.H →
        (p ∈ S.reverseAssignmentRelation ↔
          p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val) :=
    ae_all_iff.mpr (fun u => S.ae_reverse_fiber_relation_iff_missing u.val u.property
      (hW.moment_mem.mono (fun _ hp => hp.1)))
  filter_upwards [hrows, Measure.quasiMeasurePreserving_fst.ae (ae_fiber_high_iff (S := S)),
    R.ae_no_diffuse_reverse_pair_to_source, S.hrelation] with p hp he hd hz hc hR
  have hnD : p.1 ∉ S.D := fun h => hd h hc hR
  have hU : p.1 ∈ ⋃ u ∈ S.I, {x | S.ρ x = u} := by
    by_contra h
    exact hnD (by rw [S.hDeq]; exact h)
  obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp hU
  let v : S.I := ⟨u, hu⟩
  have hv : v ∈ S.eligibleReverseAtom := by
    by_contra hnot
    have hH := (he v hpu).mpr hnot
    rcases hz hR.1 with h | h
    · exact (not_lt_of_ge h.2.2.le) hR.2
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hH h.2.1
  have hmissing := (hp v hpu hc.1).mp hR
  exact mem_iUnion₂.mpr ⟨v, hc.2.2.2 v hv hmissing, hpu⟩
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_plateau_not_high : ∀ᵐ x ∂μ, x ∈ R.plateauRegion → x ∉ S.H := by
  filter_upwards [ae_fiber_high_iff (S := S)] with x hx hm
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hm
  intro hH
  exact ((hx r hxr).mp hH) (R.plateau_eligible r hr)
theorem retainedWeight_on_plateau {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ, x ∈ R.plateauRegion → R.retainedWeight x = 1 := by
  have havoid : ∀ᵐ p ∂μ.prod μ, p.1 ∈ R.plateauRegion →
      MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow p = 0 := by
    filter_upwards [R.ae_plateau_source_iff hW] with p hp hi
    by_cases hc : p.2 ∈ S.reverseCompulsorySource R.plateau
    · simp only [MissingFlow.sourceSlice, mem_compl_iff, hc, not_true_eq_false, ite_false]
    · have hz : R.flow p = 0 := by
        by_contra hne
        exact hc ((hp hne).mp hi)
      simp only [MissingFlow.sourceSlice, hz, ite_self]
  filter_upwards [Measure.ae_ae_of_ae_prod havoid, R.ae_plateau_not_high,
    R.isFullReverseFlow.sourceSlice_compl_supply (S.reverseCompulsorySource R.plateau)]
    with x hx hn hs hi
  have hreceipt : MissingFlow.receipt μ
      (MissingFlow.sourceSlice (S.reverseCompulsorySource R.plateau)ᶜ R.flow) x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    exact hy hi
  have hns : x ∉ S.H \ S.reverseCompulsorySource R.plateau := fun h => hn hi h.1
  simp only [retainedWeight, integrableTiltWeight, one_mul]
  change 1 + (MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x) = 1
  rw [hreceipt, hs, indicator_of_notMem hns]
  ring
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem retainedWeight_zero_off_plateau :
    ∀ᵐ x ∂μ, x ∉ R.plateauRegion ∪ S.reverseCompulsorySource R.plateau ∪ R.plateauOther →
      R.retainedWeight x = 0 := by
  filter_upwards [R.isFullReverseFlow.sourceSlice_receipt_zero_off_low
    (S.reverseCompulsorySource R.plateau)ᶜ,
    R.isFullReverseFlow.sourceSlice_compl_supply (S.reverseCompulsorySource R.plateau)]
    with x hx hs hnot
  have hni : x ∉ R.plateauRegion := fun h => hnot (Or.inl (Or.inl h))
  have hnC : x ∉ S.reverseCompulsorySource R.plateau := fun h => hnot (Or.inl (Or.inr h))
  have hxH : x ∈ S.H := by
    by_contra h
    exact hnot (Or.inr ⟨h, hni⟩)
  have hnL : x ∉ S.L := fun h => disjoint_left.mp S.hpartition.2.2.2.2.1 hxH h
  simp only [retainedWeight, integrableTiltWeight, one_mul]
  change 1 + (MissingFlow.receipt μ _ x - MissingFlow.supply μ _ x) = 0
  rw [hx hnL, hs, indicator_of_mem (show x ∈ S.H \ S.reverseCompulsorySource R.plateau from ⟨hxH, hnC⟩)]
  ring
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem plateau_head_joined_half (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∉ S.H → S.ρ p.2 ≠ r.val →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hel := R.plateau_eligible r hr
  have hnot := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hel
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hnot, S.hcoverage, S.hrelation,
    hW.moment_mem, (hW.strict_gap_structure hd hgap).strict_support]
    with p hp hc hz hn hs hi ho hne
  have hpos : 0 < shiftedMoment W m p := by
    apply lt_of_le_of_ne hn.1
    intro he
    rcases hc he.symm with ⟨u, _, hxu, hyu⟩ | hZ
    · exact hne (hyu.trans (hxu.symm.trans hi))
    · rcases hz hZ with h | h
      · exact hp hi h.1
      · exact ho h.1
  change W.moment CappedColor.adjacency p = 1
  simpa only [hpos, ite_true] using hs
theorem plateau_source_joined_other {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.reverseCompulsorySource R.plateau → p.2 ∈ R.plateauOther →
      adjacencyKernel W p.1 p.2 = 1 := by
  have hraw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (R.ae_reverse_pair_to_source_plateau hW)
  filter_upwards [hraw, Measure.quasiMeasurePreserving_fst.ae (ae_fiber_high_iff (S := S)),
    Measure.quasiMeasurePreserving_snd.ae (ae_fiber_high_iff (S := S)),
    S.hcoverage, S.hrelation, actualZeroRelation_symm W m S.ρ,
    hW.moment_mem, (hW.strict_gap_structure hd hgap).strict_support]
    with p hp hf hg hc hz hsym hn hs hC hO
  have hpos : 0 < shiftedMoment W m p := by
    apply lt_of_le_of_ne hn.1
    intro he
    rcases hc he.symm with ⟨u, hu, hxu, hyu⟩ | hZ
    · let v : S.I := ⟨u, hu⟩
      exact hO.1 ((hg v hyu).mpr ((hf v hxu).mp hC.1))
    · have hlt : adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.2 <
          adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) p.1 := by
        rcases hz hZ with h | h
        · exact h.2.2
        · exact False.elim (hO.1 h.1)
      have hR : (p.2, p.1) ∈ S.reverseAssignmentRelation := ⟨hsym.mp hZ, hlt⟩
      exact hO.2 (hp hC hR)
  change W.moment CappedColor.adjacency p = 1
  simpa only [hpos, ite_true] using hs
theorem plateau_head_source_blocks (r : S.I) (hr : r ∈ R.plateau) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.reverseCompulsorySource R.plateau →
      adjacencyKernel W p.1 p.2 =
        if p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val then 0 else 1 := by
  have hel := R.plateau_eligible r hr
  filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property,
    Measure.quasiMeasurePreserving_snd.ae (ae_fiber_high_iff (S := S)),
    hW.moment_mem, (hW.strict_gap_structure hd hgap).strict_support]
    with p he hf hn hs hi hc
  have hne : S.ρ p.2 ≠ r.val := fun h => ((hf r h).mp hc.1) hel
  by_cases hN : p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val
  · have hzero : shiftedMoment W m p = 0 := le_antisymm ((he hi).trans_le hN.2) hn.1
    change W.moment CappedColor.adjacency p = _
    simpa only [hzero, hN, lt_self_iff_false, ite_false, ite_true] using hs
  · have hpos : 0 < shiftedMoment W m p := by
      apply lt_of_le_of_ne hn.1
      intro hzero
      exact hN ⟨hne, (he hi).symm.trans_le hzero.symm.le⟩
    change W.moment CappedColor.adjacency p = _
    simpa only [hpos, hN, ite_true, ite_false] using hs
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem plateauRegion_eq_pair (r u : S.I) (hp : R.plateau = {r, u}) :
    R.plateauRegion = {x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val} := by
  ext x
  simp only [plateauRegion, hp, Finset.mem_insert, Finset.mem_singleton,
    iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left, mem_union, mem_ofPred_eq]
structure TwoCenterRetainedGeometry (r u : S.I) : Prop where
  measurable_patterns : MeasurableSet (S.twoCenterPrivate r u) ∧
    MeasurableSet (S.twoCenterPrivate u r) ∧ MeasurableSet (S.twoCenterShared r u)
  measurable_other : MeasurableSet R.plateauOther
  source_partition : S.reverseCompulsorySource {r, u} =
    S.twoCenterPrivate r u ∪ S.twoCenterPrivate u r ∪ S.twoCenterShared r u
  patterns_disjoint : Disjoint (S.twoCenterPrivate r u) (S.twoCenterPrivate u r) ∧
    Disjoint (S.twoCenterPrivate r u) (S.twoCenterShared r u) ∧
    Disjoint (S.twoCenterPrivate u r) (S.twoCenterShared r u)
  heads_disjoint : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val}
  head_source_disjoint_ae : ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {r, u} →
    S.ρ x ≠ r.val ∧ S.ρ x ≠ u.val
  integrable_weight : Integrable R.retainedWeight μ
  weight_heads : ∀ᵐ x ∂μ, S.ρ x = r.val ∨ S.ρ x = u.val → R.retainedWeight x = 1
  weight_source : ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {r, u} → R.retainedWeight x = 1
  weight_off : ∀ᵐ x ∂μ,
    x ∉ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) ∪
      S.reverseCompulsorySource {r, u} ∪ R.plateauOther → R.retainedWeight x = 0
  zero_first_head : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = r.val →
    adjacencyKernel W p.1 p.2 = 0
  zero_second_head : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → S.ρ p.2 = u.val →
    adjacencyKernel W p.1 p.2 = 0
  joined_heads : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
    adjacencyKernel W p.1 p.2 = 1
  first_head_source : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
    p.2 ∈ S.reverseCompulsorySource {r, u} → adjacencyKernel W p.1 p.2 =
      if p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val then 0 else 1
  second_head_source : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val →
    p.2 ∈ S.reverseCompulsorySource {r, u} → adjacencyKernel W p.1 p.2 =
      if p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val then 0 else 1
  joined_heads_other : ∀ᵐ p ∂μ.prod μ, (S.ρ p.1 = r.val ∨ S.ρ p.1 = u.val) →
    p.2 ∈ R.plateauOther → adjacencyKernel W p.1 p.2 = 1
  joined_source_other : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.reverseCompulsorySource {r, u} →
    p.2 ∈ R.plateauOther → adjacencyKernel W p.1 p.2 = 1
  receipt_balances : 0 ≤ R.sharedReceipt r u ∧ 0 ≤ R.sharedReceipt u r ∧
    R.sharedReceipt r u + R.sharedReceipt u r = μ.real (S.twoCenterShared r u) ∧
    μ.real {x | S.ρ x = r.val} + μ.real (S.twoCenterPrivate r u) + R.sharedReceipt r u = R.height ∧
    μ.real {x | S.ρ x = u.val} + μ.real (S.twoCenterPrivate u r) + R.sharedReceipt u r = R.height
theorem twoCenter_retained_geometry (r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) : R.TwoCenterRetainedGeometry r u := by
  have hr : r ∈ R.plateau := by rw [hp]; simp
  have hu : u ∈ R.plateau := by rw [hp]; simp
  have hregion := R.plateauRegion_eq_pair r u hp
  have hregion_mem (x : Ω) (hx : S.ρ x = r.val ∨ S.ρ x = u.val) : x ∈ R.plateauRegion := by
    rw [hregion]
    exact hx
  have hweight_source : ∀ᵐ x ∂μ, x ∈ S.reverseCompulsorySource {r, u} → R.retainedWeight x = 1 := by
    simpa only [hp] using R.retainedWeight_on_source
  have hhead_disjoint : Disjoint {x | S.ρ x = r.val} {x | S.ρ x = u.val} := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  refine {
    measurable_patterns := R.measurableSet_twoCenter_patterns r u hp
    measurable_other := S.hpartition.1.compl.diff R.measurableSet_plateauRegion
    source_partition := S.twoCenter_source_partition r u
    patterns_disjoint := S.twoCenter_patterns_disjoint r u
    heads_disjoint := hhead_disjoint
    head_source_disjoint_ae := ?_
    integrable_weight := integrableTiltWeight_integrable _
      (MissingFlow.integrable_direction (MissingFlow.integrable_sourceSlice
        R.isFullReverseFlow.integrable R.measurableSet_source.compl)) 1
    weight_heads := ?_
    weight_source := hweight_source
    weight_off := ?_
    zero_first_head := singleton_zero_II r
    zero_second_head := singleton_zero_II u
    joined_heads := ?_
    first_head_source := ?_
    second_head_source := ?_
    joined_heads_other := ?_
    joined_source_other := ?_
    receipt_balances := R.twoCenter_receipt_balances r u hru hp
  }
  · filter_upwards [R.ae_plateau_not_high] with x hx hc
    have hxH : x ∈ S.H := hc.1
    exact ⟨fun h => hx (hregion_mem x (Or.inl h)) hxH,
      fun h => hx (hregion_mem x (Or.inr h)) hxH⟩
  · filter_upwards [R.retainedWeight_on_plateau hW] with x hx hi
    exact hx (hregion_mem x hi)
  · simpa only [hregion, hp] using R.retainedWeight_zero_off_plateau
  · filter_upwards [R.plateau_head_joined_half r hr hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae R.ae_plateau_not_high] with p hG hn hx hy
    exact hG hx (hn (hregion_mem p.2 (Or.inr hy)))
      (fun h => hru (Subtype.ext (h.symm.trans hy)))
  · simpa only [hp] using R.plateau_head_source_blocks r hr hW hd hgap
  · simpa only [hp] using R.plateau_head_source_blocks u hu hW hd hgap
  · filter_upwards [R.plateau_head_joined_half r hr hW hd hgap,
      R.plateau_head_joined_half u hu hW hd hgap] with p hR hU hx hy
    rcases hx with hx | hx
    · exact hR hx hy.1 (fun h => hy.2 (hregion_mem p.2 (Or.inl h)))
    · exact hU hx hy.1 (fun h => hy.2 (hregion_mem p.2 (Or.inr h)))
  · simpa only [hp] using R.plateau_source_joined_other hW hd hgap
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedTwoCenterFiberPatterns
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def fiberDiffuseMass (S : SelectedHighLowStructure W m) (k : S.I) : ℝ :=
  μ.real {y | y ∈ S.D ∩ S.L ∧ k.val y = 0 ∧ k.val ≠ S.ρ y}
def fiberMissingLabels (S : SelectedHighLowStructure W m) (k : S.I) : Set S.I :=
  {r | ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
    x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val}
theorem ae_reverseDiffuseSupply_on_fiber (k : S.I) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, S.reverseDiffuseSupply x = S.fiberDiffuseMass k := by
  have hsym : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = k.val}).prod μ,
      p ∈ actualZeroRelation W m S.ρ ↔ p.swap ∈ actualZeroRelation W m S.ρ :=
    ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) (actualZeroRelation_symm W m S.ρ)
  filter_upwards [(S.hfibers k.val k.property).2.2.2.rows,
    ae_restrict_mem (S.hfibers k.val k.property).1, Measure.ae_ae_of_ae_prod hsym]
    with x hx hmem hs
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hx.1, hs] with y hy hz

  change (y ∈ S.D ∩ S.L ∧ (y, x) ∈ actualZeroRelation W m S.ρ) ↔
    (y ∈ S.D ∩ S.L ∧ k.val y = 0 ∧ k.val ≠ S.ρ y)
  change (x, y) ∈ actualZeroRelation W m S.ρ ↔ (y, x) ∈ actualZeroRelation W m S.ρ at hz
  rw [← hz]
  change (y ∈ S.D ∩ S.L ∧ shiftedKernel W m x y = 0 ∧ S.ρ x ≠ S.ρ y) ↔ _
  rw [hy, hmem]
theorem ae_fiber_missing_or_not (k r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∉ KernelOperator.wholeFiberMissingSet S.ρ r.val) := by
  by_cases hkr : k = r
  · right
    filter_upwards [ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hn
    exact hn.1 (hx.trans (congrArg Subtype.val hkr))
  · obtain ⟨q, _, hrq, _, _⟩ := KernelOperator.exists_cross_constant_of_homogeneous_rows
      (shiftedKernel W m) r.val k.val (Lp.stronglyMeasurable r.val) (Lp.stronglyMeasurable k.val)
      {x | S.ρ x = r.val} {x | S.ρ x = k.val}
      (S.hfibers r.val r.property).2.1 (S.hfibers k.val k.property).2.1
      (shiftedKernel_measurable W m)
      ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
      ((S.hfibers k.val k.property).2.2.2.rows.mono (fun _ hx => hx.1))
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) 4 hW.moment_mem
    by_cases hq : q ≤ 0
    · left
      filter_upwards [hrq, ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hm
      exact ⟨fun he => hkr (Subtype.ext (hm.symm.trans he)), hx.trans_le hq⟩
    · right
      filter_upwards [hrq] with x hx hn
      exact hq (hx ▸ hn.2)
theorem ae_missing_iff_fiberMissingLabels (k r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val ↔ r ∈ S.fiberMissingLabels k := by
  rcases S.ae_fiber_missing_or_not k r hW with hall | hnone
  · filter_upwards [hall] with x hx
    exact ⟨fun _ => hall, fun _ => hx⟩
  · have hnot : r ∉ S.fiberMissingLabels k := by
      intro hall
      change ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val at hall
      obtain ⟨x, _, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (S.hfibers k.val k.property).2.1.ne' (hall.and hnone)
      exact hn hx
    filter_upwards [hnone] with x hx
    exact ⟨fun h => False.elim (hx h), fun h => False.elim (hnot h)⟩
def fiberCompulsoryPredicate (S : SelectedHighLowStructure W m) (k : S.I) (P : Finset S.I) : Prop :=
  k ∉ S.eligibleReverseAtom ∧ S.fiberDiffuseMass k = 0 ∧
    (∃ r : S.I, r ∈ S.eligibleReverseAtom ∧ r ∈ S.fiberMissingLabels k) ∧
    ∀ r : S.I, r ∈ S.eligibleReverseAtom → r ∈ S.fiberMissingLabels k → r ∈ P
theorem ae_compulsorySource_iff_fiberPredicate (k : S.I) (P : Finset S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource P ↔ S.fiberCompulsoryPredicate k P := by
  let : Countable S.I := S.hI.to_subtype
  have hlabels : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, ∀ r : S.I,
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val ↔ r ∈ S.fiberMissingLabels k :=
    ae_all_iff.mpr (fun r => S.ae_missing_iff_fiberMissingLabels k r hW)
  filter_upwards [hlabels, S.ae_reverseDiffuseSupply_on_fiber k,
    ae_restrict_of_ae (ReverseRecovery.ae_fiber_high_iff (S := S)),
    ae_restrict_mem (S.hfibers k.val k.property).1] with x hl hd hh hx
  have hH := hh k hx
  simp only [reverseCompulsorySource, fiberCompulsoryPredicate, mem_inter_iff,
    mem_ofPred_eq, hH, hd]
  simp_rw [hl]
namespace ReverseRecovery
variable (R : S.ReverseRecovery)
theorem whole_fiber_twoCenter_pattern (k r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hp : R.plateau = {r, u}) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, S.ρ x = r.val) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, S.ρ x = u.val) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate u r) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterShared r u) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∉ R.plateauRegion ∪ S.reverseCompulsorySource R.plateau) := by
  by_cases hkr : k = r
  · left
    filter_upwards [ae_restrict_mem (S.hfibers k.val k.property).1] with x hx
    exact hx.trans (congrArg Subtype.val hkr)
  right
  by_cases hku : k = u
  · left
    filter_upwards [ae_restrict_mem (S.hfibers k.val k.property).1] with x hx
    exact hx.trans (congrArg Subtype.val hku)
  right
  by_cases hC : S.fiberCompulsoryPredicate k {r, u}
  · have hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
        x ∈ S.reverseCompulsorySource {r, u} :=
      (S.ae_compulsorySource_iff_fiberPredicate k {r, u} hW).mono (fun _ hx => hx.mpr hC)
    rcases S.ae_fiber_missing_or_not k r hW with hr | hr
    · rcases S.ae_fiber_missing_or_not k u hW with hu | hu
      · exact Or.inr (Or.inr (Or.inl (by
          filter_upwards [hsource, hr, hu] with x hc hx hy
          exact ⟨⟨hc, hx⟩, hy⟩)))
      · exact Or.inl (by
          filter_upwards [hsource, hr, hu] with x hc hx hy
          exact ⟨⟨hc, hx⟩, hy⟩)
    · rcases S.ae_fiber_missing_or_not k u hW with hu | hu
      · exact Or.inr (Or.inl (by
          filter_upwards [hsource, hr, hu] with x hc hx hy
          exact ⟨⟨by simpa only [Finset.pair_comm] using hc, hy⟩, hx⟩))
      · obtain ⟨x, _, hc, hx, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
          (S.hfibers k.val k.property).2.1.ne' (hsource.and (hr.and hu))
        obtain ⟨v, hv, hxv⟩ := hc.2.2.1
        have hmem := hc.2.2.2 v hv hxv
        have hvr : v = r ∨ v = u := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
        exact False.elim (hvr.elim (fun h => hx (h ▸ hxv)) (fun h => hy (h ▸ hxv)))
  · right; right; right
    filter_upwards [S.ae_compulsorySource_iff_fiberPredicate k {r, u} hW,
      ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hk hmem
    rcases hmem with hhead | hsource
    · rw [R.plateauRegion_eq_pair r u hp] at hhead
      rcases hhead with hr | hu
      · exact hkr (Subtype.ext (hk.symm.trans hr))
      · exact hku (Subtype.ext (hk.symm.trans hu))
    · exact hC (hx.mp (by simpa only [hp] using hsource))
end ReverseRecovery
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedExtraHoleGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem degree_average_gt_of_zero_rectangle
    (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hHpos : 0 < μ H) (hLpos : 0 < μ L)
    (hHhigh : H ⊆ S.H)
    (hdifferent : ∀ p : Ω × Ω, p.1 ∈ H → p.2 ∈ L → S.ρ p.1 ≠ S.ρ p.2)
    (hzero : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m p.1 p.2 = 0) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 H hH⟫ := by
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hle : (μ.restrict H).prod (μ.restrict L) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hrect : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L), g p.2 < g p.1 := by
    filter_upwards [hzero, ae_mono hle S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hH),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hL)]
      with p hz hrel hpH hpL
    have hpHigh : p.1 ∈ S.H := hHhigh hpH
    have hZ : (p.1, p.2) ∈ actualZeroRelation W m S.ρ :=
      ⟨hz, hdifferent p hpH hpL⟩
    rcases hrel hZ with h | h
    · exact h.2.2
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hpHigh h.2.1)
  have hsec := Measure.ae_ae_of_ae_prod hrect
  have hgt : ∀ᵐ x ∂μ.restrict H,
      ⟪g, KernelOperator.normalizedSetL2 L hL⟫ < g x :=
    hsec.mono (fun x hx =>
      KernelOperator.normalizedSetL2_inner_lt_of_ae_lt L hL hLpos g (g x) hx)
  exact KernelOperator.normalizedSetL2_inner_gt_of_ae_gt H hH hHpos g _ hgt
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem exists_extra_eligible_hole
    {r u : S.I} (hrEligible : r ∈ S.eligibleReverseAtom)
    (x : Ω) (hxH : x ∈ S.H) (hxδ : S.reverseDiffuseSupply x = 0)
    (hxr : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val)
    (hxu : x ∉ KernelOperator.wholeFiberMissingSet S.ρ u.val)
    (hxSA : x ∉ S.reverseCompulsorySource {r}) :
    ∃ v : S.I, v ∈ S.eligibleReverseAtom ∧ v ≠ r ∧ v ≠ u ∧
      x ∈ KernelOperator.wholeFiberMissingSet S.ρ v.val := by
  by_contra hnot
  push Not at hnot
  apply hxSA
  refine ⟨hxH, hxδ, ⟨r, hrEligible, hxr⟩, ?_⟩
  intro v hv hxv
  by_contra hvnot
  have hvr : v ≠ r := by simpa using hvnot
  have hvu : v ≠ u := by
    intro he
    exact hxu (he ▸ hxv)
  exact hnot v hv hvr hvu hxv
private theorem ae_reverseDiffuseSupply_zero_on_diffuse
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.D → S.reverseDiffuseSupply x = 0 := by
  have hcover := S.ae_diffuse_missing_covered_by_atoms hW hd hgap
  filter_upwards [hcover] with x hx hxD
  have hnull : μ {y | y ∈ S.D ∩ S.L ∧
      (y, x) ∈ actualZeroRelation W m S.ρ} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hx hxD] with y hy hbad
    obtain ⟨r, hr⟩ := hy hbad.2
    exact S.row_ne_atom_of_mem_diffuse y hbad.1.1 r hr
  change (μ {y | y ∈ S.D ∩ S.L ∧
    (y, x) ∈ actualZeroRelation W m S.ρ}).toReal = 0
  rw [hnull]
  rfl
omit [IsProbabilityMeasure μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem exists_positive_cell_of_ae_cover
    {ι : Type*} [Countable ι]
    (E : Set Ω) (T : ι → Set Ω) (hEpos : 0 < μ E)
    (hcover : ∀ᵐ x ∂μ, x ∈ E → ∃ i, x ∈ T i) :
    ∃ i, 0 < μ (E ∩ T i) := by
  have heq : μ E = μ (⋃ i, E ∩ T i) := by
    apply measure_congr
    filter_upwards [hcover] with x hx

    constructor
    · intro h
      obtain ⟨i, hi⟩ := hx h
      exact mem_iUnion.mpr ⟨i, ⟨h, hi⟩⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hi.1
  apply exists_measure_pos_of_not_measure_iUnion_null
  rw [← heq]
  exact hEpos.ne'
private theorem exists_low_witness_of_atom_hole
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (H : Set Ω) (hH : MeasurableSet H) (hHpos : 0 < μ H)
    (hHhigh : H ⊆ S.H) (v : S.I)
    (hHmissing : H ⊆ KernelOperator.wholeFiberMissingSet S.ρ v.val) :
    ∃ (L : Set Ω) (hL : MeasurableSet L), 0 < μ L ∧
      L ⊆ S.L ∧ L ⊆ {x | S.ρ x = v.val} ∧
      (∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
        shiftedKernel W m p.1 p.2 = 0) ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
          KernelOperator.normalizedSetL2 H hH⟫ := by
  let Iv := {x | S.ρ x = v.val}
  let Nv := KernelOperator.wholeFiberMissingSet S.ρ v.val
  have hIv : MeasurableSet Iv := (S.hfibers v.val v.property).1
  have hIvpos : 0 < μ Iv := (S.hfibers v.val v.property).2.1
  have hzeroV := KernelOperator.ae_zero_fiber_prod_missingSet
    (shiftedKernel W m) S.ρ S.hρ v.val
    ((S.hfibers v.val v.property).2.2.2.rows.mono (fun _ hx => hx.1))
    (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
  have hle : (μ.restrict Iv).prod (μ.restrict H) ≤
      (μ.restrict Iv).prod (μ.restrict Nv) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hHmissing le_rfl)
  have hzeroIH : ∀ᵐ p ∂(μ.restrict Iv).prod (μ.restrict H),
      shiftedKernel W m p.1 p.2 = 0 := ae_mono hle hzeroV
  have hzeroHI : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict Iv),
      shiftedKernel W m p.1 p.2 = 0 := by
    have hswap := (Measure.measurePreserving_swap (μ := μ.restrict H)
      (ν := μ.restrict Iv)).quasiMeasurePreserving.ae hzeroIH
    filter_upwards [hswap, ae_mono (Measure.prod_mono Measure.restrict_le_self
      Measure.restrict_le_self) (shiftedMoment_symm W m)] with p hp hs
    change shiftedKernel W m p.2 p.1 = 0 at hp
    change shiftedKernel W m p.2 p.1 = shiftedKernel W m p.1 p.2 at hs
    exact hs.symm.trans hp
  have hlow : ∀ᵐ y ∂μ.restrict Iv, y ∈ S.L := by
    have hrect : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict Iv), p.2 ∈ S.L := by
      have hle' : (μ.restrict H).prod (μ.restrict Iv) ≤ μ.prod μ :=
        Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
      filter_upwards [hzeroHI, ae_mono hle' S.hrelation,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hH),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hIv)]
        with p hz hrel hpH hpIv
      have hpZ : (p.1, p.2) ∈ actualZeroRelation W m S.ρ :=
        ⟨hz, fun he => (hHmissing hpH).1 (he.trans hpIv)⟩
      rcases hrel hpZ with h | h
      · exact h.2.1
      · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1
          (hHhigh hpH) h.2.1)
    have hsec := Measure.ae_ae_of_ae_prod hrect
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hHpos.ne' hsec
    exact hx
  let L := Iv ∩ S.L
  have hL : MeasurableSet L := hIv.inter S.hpartition.2.1
  have hLpos : 0 < μ L := by
    have heq : μ L = μ Iv := by
      have ht := Measure.measure_inter_eq_of_ae (s := univ) hlow
      change (μ.restrict Iv) (S.L ∩ univ) = (μ.restrict Iv) univ at ht
      rw [Set.inter_univ, Measure.restrict_apply S.hpartition.2.1,
        Measure.restrict_apply_univ] at ht
      simpa [L, Set.inter_comm] using ht
    rw [heq]
    exact hIvpos
  have hzeroHL : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl
      (Measure.restrict_mono (show L ⊆ Iv from inter_subset_left) le_rfl)) hzeroHI
  refine ⟨L, hL, hLpos, inter_subset_right, inter_subset_left, hzeroHL, ?_⟩
  apply degree_average_gt_of_zero_rectangle H L hH hL hHpos hLpos hHhigh
  · intro p hpH hpL he
    exact (hHmissing hpH).1 (he.trans hpL.1)
  · exact hzeroHL
private theorem exists_low_witness_of_diffuse_supply
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (E : Set Ω) (hE : MeasurableSet E) (hEpos : 0 < μ E)
    (hEhigh : E ⊆ S.H)
    (hEδ : ∀ x ∈ E, 0 < S.reverseDiffuseSupply x) :
    ∃ (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L),
      0 < μ H ∧ H ⊆ E ∧ 0 < μ L ∧ L ⊆ S.D ∩ S.L ∧
      (∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
        shiftedKernel W m p.1 p.2 = 0) ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
          KernelOperator.normalizedSetL2 H hH⟫ := by
  let _ : Countable S.I := S.hI.to_subtype
  have hcover : ∀ᵐ x ∂μ, x ∈ E → ∃ k : S.I, S.ρ x = k.val := by
    filter_upwards [S.ae_reverseDiffuseSupply_zero_on_diffuse hW hd hgap] with x hx hxE
    have hxnotD : x ∉ S.D := by
      intro hxD
      linarith [hx hxD, hEδ x hxE]
    rw [S.hDeq] at hxnotD
    obtain ⟨r, hr⟩ := mem_iUnion.mp (not_not.mp hxnotD)
    obtain ⟨hrI, hrx⟩ := mem_iUnion.mp hr
    exact ⟨⟨r, hrI⟩, hrx⟩
  obtain ⟨k, hkpos⟩ := exists_positive_cell_of_ae_cover E
    (fun k : S.I => {x | S.ρ x = k.val}) hEpos hcover
  let H := E ∩ {x | S.ρ x = k.val}
  have hH : MeasurableSet H := hE.inter (S.hfibers k.val k.property).1
  have hHhigh : H ⊆ S.H := fun _ hx => hEhigh hx.1
  have hδk : 0 < S.fiberDiffuseMass k := by
    have hδae : ∀ᵐ x ∂μ.restrict H,
        S.reverseDiffuseSupply x = S.fiberDiffuseMass k :=
      ae_mono (Measure.restrict_mono (show H ⊆ {x | S.ρ x = k.val} from
        inter_subset_right) le_rfl) (S.ae_reverseDiffuseSupply_on_fiber k)
    obtain ⟨x, hxH, hxδ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hkpos.ne' hδae
    have hxE : x ∈ E := hxH.1
    exact hxδ ▸ hEδ x hxE
  let L : Set Ω := {y | y ∈ S.D ∩ S.L ∧ k.val y = 0 ∧ k.val ≠ S.ρ y}
  have hL : MeasurableSet L := by
    let : MeasurableSpace (Lp ℝ 2 μ) := borel _
    let : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
    have hrow := (Lp.stronglyMeasurable k.val).measurable
    have hρ := S.hρ.measurable
    have hneq : MeasurableSet {y | k.val ≠ S.ρ y} := by
      have heq : MeasurableSet {y | S.ρ y = k.val} :=
        hρ (measurableSet_singleton k.val)
      have hset : {y | k.val ≠ S.ρ y} = {y | S.ρ y = k.val}ᶜ := by
        ext y
        simp [eq_comm]
      rw [hset]
      exact heq.compl
    exact (S.hD.inter S.hpartition.2.1).inter
      ((measurableSet_eq_fun hrow measurable_const).inter hneq)
  have hLpos : 0 < μ L := by
    by_contra hn
    have hz : μ L = 0 := le_antisymm (le_of_not_gt hn) bot_le
    change 0 < (μ L).toReal at hδk
    rw [hz, ENNReal.toReal_zero] at hδk
    exact (lt_irrefl 0) hδk
  have hLsub : L ⊆ S.D ∩ S.L := fun _ hx => hx.1
  have hLmissing : L ⊆ KernelOperator.wholeFiberMissingSet S.ρ k.val := by
    intro y hy
    exact ⟨hy.2.2.symm, hy.2.1.le⟩
  have hzero : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m p.1 p.2 = 0 := by
    have hz := KernelOperator.ae_zero_fiber_prod_missingSet
      (shiftedKernel W m) S.ρ S.hρ k.val
      ((S.hfibers k.val k.property).2.2.2.rows.mono (fun _ hx => hx.1))
      (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
    exact ae_mono (Measure.prod_mono
      (Measure.restrict_mono (show H ⊆ {x | S.ρ x = k.val} from inter_subset_right) le_rfl)
      (Measure.restrict_mono hLmissing le_rfl)) hz
  refine ⟨H, L, hH, hL, hkpos, inter_subset_left, hLpos, hLsub, hzero, ?_⟩
  apply degree_average_gt_of_zero_rectangle H L hH hL hkpos hLpos hHhigh
  · intro p hpH hpL he
    exact (hLmissing hpL).1 (he.symm.trans hpH.2)
  · exact hzero
theorem IsSaturatedAtomPair.exists_low_extra_hole_witness
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    {r u : S.I} (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (E : Set Ω) (hE : MeasurableSet E) (hEpos : 0 < μ E)
    (hEH : E ⊆ S.H)
    (hEr : E ⊆ KernelOperator.wholeFiberMissingSet S.ρ r.val)
    (hEnu : E ⊆ (KernelOperator.wholeFiberMissingSet S.ρ u.val)ᶜ)
    (hEnSA : E ⊆ (S.reverseCompulsorySource {r})ᶜ)
    (_hEnheads : E ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ) :
    ∃ (H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L),
      0 < μ H ∧ H ⊆ E ∧ 0 < μ L ∧ L ⊆ S.L ∧
      L ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ ∧
      (∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
        shiftedKernel W m p.1 p.2 = 0) ∧
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
        ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
          KernelOperator.normalizedSetL2 H hH⟫ := by
  let Eplus := E ∩ {x | 0 < S.reverseDiffuseSupply x}
  have hEplus : MeasurableSet Eplus :=
    hE.inter (measurableSet_lt measurable_const S.measurable_reverseDiffuseSupply)
  by_cases hplus : 0 < μ Eplus
  · obtain ⟨H, L, hH, hL, hHpos, hHEplus, hLpos, hLD, hzero, hdegree⟩ :=
      S.exists_low_witness_of_diffuse_supply hW hd hgap Eplus hEplus hplus
        (fun x hx => hEH hx.1) (fun x hx => hx.2)
    refine ⟨H, L, hH, hL, hHpos, (fun x hx => (hHEplus hx).1), hLpos,
      (fun x hx => (hLD hx).2), ?_, hzero, hdegree⟩
    intro x hx hhead
    have hxD := (hLD hx).1
    rcases hhead with hr | hu
    · exact S.row_ne_atom_of_mem_diffuse x hxD r hr
    · exact S.row_ne_atom_of_mem_diffuse x hxD u hu
  · have hnull : μ Eplus = 0 := le_antisymm (le_of_not_gt hplus) bot_le
    let Ezero := E ∩ {x | S.reverseDiffuseSupply x = 0}
    have hEzero : MeasurableSet Ezero :=
      hE.inter (measurableSet_eq_fun S.measurable_reverseDiffuseSupply measurable_const)
    have hzeroAE : ∀ᵐ x ∂μ.restrict E, S.reverseDiffuseSupply x = 0 := by
      have hnullAE : ∀ᵐ x ∂μ, x ∉ Eplus :=
        (measure_eq_zero_iff_ae_notMem).mp hnull
      apply (ae_restrict_iff' hE).mpr
      filter_upwards [hnullAE] with x hx hxE
      have hnot : ¬0 < S.reverseDiffuseSupply x := by
        intro hp
        exact hx ⟨hxE, hp⟩
      exact le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
    have hEzeropos : 0 < μ Ezero := by
      have heq : μ Ezero = μ E := by
        have ht := Measure.measure_inter_eq_of_ae (s := univ) (show ∀ᵐ x ∂μ.restrict E, x ∈ {x | S.reverseDiffuseSupply x = 0} from hzeroAE)
        change (μ.restrict E) ({x | S.reverseDiffuseSupply x = 0} ∩ univ) =
          (μ.restrict E) univ at ht
        rw [Set.inter_univ, Measure.restrict_apply
          (measurableSet_eq_fun S.measurable_reverseDiffuseSupply (measurable_const (a := (0 : ℝ)))),
          Measure.restrict_apply_univ] at ht
        simpa [Ezero, Set.inter_comm] using ht
      rw [heq]
      exact hEpos
    have hrEligible : r ∈ S.eligibleReverseAtom :=
      hpair.head_eligibleReverseAtom hW hd hgap hell
    let _ : Countable S.I := S.hI.to_subtype
    let T (v : S.I) : Set Ω :=
      if v ∈ S.eligibleReverseAtom ∧ v ≠ r ∧ v ≠ u then
        KernelOperator.wholeFiberMissingSet S.ρ v.val else ∅
    have hcover : ∀ᵐ x ∂μ, x ∈ Ezero → ∃ v : S.I, x ∈ T v :=
      Eventually.of_forall (fun x hx => by
        obtain ⟨v, hv, hvr, hvu, hxv⟩ := S.exists_extra_eligible_hole
          hrEligible x (hEH hx.1) hx.2 (hEr hx.1)
          (hEnu hx.1) (hEnSA hx.1)
        exact ⟨v, by simpa [T, hv, hvr, hvu] using hxv⟩)
    obtain ⟨v, hvpos⟩ := exists_positive_cell_of_ae_cover Ezero T hEzeropos hcover
    have hv : v ∈ S.eligibleReverseAtom ∧ v ≠ r ∧ v ≠ u := by
      by_contra hn
      have hT : T v = ∅ := by simp [T, hn]
      rw [hT, Set.inter_empty, measure_empty] at hvpos
      exact (lt_irrefl 0) hvpos
    let H := Ezero ∩ T v
    have hT : T v = KernelOperator.wholeFiberMissingSet S.ρ v.val := by
      simp [T, hv]
    have hH : MeasurableSet H := by
      rw [show H = Ezero ∩ KernelOperator.wholeFiberMissingSet S.ρ v.val from by
        simp [H, hT]]
      exact hEzero.inter (KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ v.val)
    have hHhigh : H ⊆ S.H := fun x hx => hEH hx.1.1
    have hHmissing : H ⊆ KernelOperator.wholeFiberMissingSet S.ρ v.val := by
      intro x hx
      exact hT ▸ hx.2
    obtain ⟨L, hL, hLpos, hLlow, hLfiber, hzero, hdegree⟩ :=
      S.exists_low_witness_of_atom_hole hW H hH hvpos hHhigh v hHmissing
    refine ⟨H, L, hH, hL, hvpos, (fun x hx => hx.1.1), hLpos, hLlow,
      ?_, hzero, hdegree⟩
    intro x hx hhead
    have hxv := hLfiber hx
    rcases hhead with hr | hu
    · exact hv.2.1 (Subtype.ext (hxv.symm.trans hr))
    · exact hv.2.2 (Subtype.ext (hxv.symm.trans hu))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedScoreFloor
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem normalizedSetL2_inner_le_of_ae_le (s : Set Ω)
    (hs : MeasurableSet s) (hspos : 0 < μ s) (f : Lp ℝ 2 μ) (a : ℝ)
    (hf : ∀ᵐ x ∂μ.restrict s, f x ≤ a) :
    ⟪f, KernelOperator.normalizedSetL2 s hs⟫ ≤ a := by
  have hi : Integrable (fun x => f x) (μ.restrict s) :=
    ((Lp.memLp f).integrable (by norm_num)).integrableOn
  have hint := integral_mono_ae hi (integrable_const a) hf
  have hmasspos : 0 < μ.real s := ENNReal.toReal_pos hspos.ne' (measure_ne_top μ _)
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [real_inner_comm, KernelOperator.normalizedSetL2_inner]
  calc
    _ ≤ (μ.real s)⁻¹ * (μ.real s * a) :=
      mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmasspos.le)
    _ = a := by field_simp
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_whole_row_nonneg (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∀ᵐ x ∂μ, 0 ≤ r.val x := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → 0 ≤ r.val p.2 := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property, hW.moment_mem]
      with p hp hn hIr
    exact (hp hIr) ▸ hn.1
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem ae_row_pos_of_nonhigh_head
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hhead : μ ({x | S.ρ x = r.val} ∩ S.H) = 0) :
    ∀ᵐ x ∂μ, x ∉ S.H → S.ρ x ≠ r.val → 0 < r.val x := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hhead' : ∀ᵐ x ∂μ, x ∈ Ir → x ∉ S.H := by
    filter_upwards [compl_mem_ae_iff.mpr hhead] with x hx hr hh
    exact hx ⟨hr, hh⟩
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∉ S.H →
      S.ρ p.2 ≠ r.val → 0 < r.val p.2 := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property, hW.moment_mem,
      S.hcoverage, S.hrelation, Measure.quasiMeasurePreserving_fst.ae hhead']
      with p hrow hnonneg hcover hrelation hn hr hnotH hdiff
    have hfirst : p.1 ∉ S.H := hn hr
    have hK : shiftedKernel W m p.1 p.2 = r.val p.2 := hrow hr
    have hnonneg' : 0 ≤ r.val p.2 := hK ▸ hnonneg.1
    by_contra hnotpos
    have hzero : shiftedKernel W m p.1 p.2 = 0 := by
      rw [hK]
      exact le_antisymm (le_of_not_gt hnotpos) hnonneg'
    rcases hcover hzero with ⟨q, _, hq1, hq2⟩ | hZ
    · exact hdiff (hq2.trans (hq1.symm.trans hr))
    · rcases hrelation hZ with h | h
      · exact hfirst h.1
      · exact hnotH h.1
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨y, hy, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne' (ae_restrict_of_ae hsections)
  filter_upwards [hgood] with x hx hnotH hdiff
  exact hx hy hnotH hdiff
theorem IsSaturatedAtomPair.ae_score_le_neg_two_m_of_not_high
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ, x ∉ S.H → S.ρ x ≠ r.val → S.ρ x ≠ u.val →
      r.val x + u.val x ≤ -2 * m := by
  filter_upwards [S.ae_row_pos_of_nonhigh_head r hW
    (hpair.high_head_null hW hd hgap hell),
    S.ae_row_pos_of_nonhigh_head u hW
      (hpair.symm.high_head_null hW hd hgap hell),
    hpair.ae_common_neighbor_score_le hW hd hgap]
    with x hr hu hcommon hnotH hnotr hnotu
  exact hcommon (hr hnotH hnotr) (hu hnotH hnotu)
private theorem ae_score_floor_of_extra_hole_null
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (R : Set Ω)
    (hRmeas : MeasurableSet R)
    (hR : R ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ)
    (hnullr : μ (R ∩ S.H ∩ KernelOperator.wholeFiberMissingSet S.ρ r.val ∩
      (KernelOperator.wholeFiberMissingSet S.ρ u.val)ᶜ ∩
      {x | -2 * m < r.val x + u.val x}) = 0)
    (hnullu : μ (R ∩ S.H ∩ KernelOperator.wholeFiberMissingSet S.ρ u.val ∩
      (KernelOperator.wholeFiberMissingSet S.ρ r.val)ᶜ ∩
      {x | -2 * m < r.val x + u.val x}) = 0) :
    ∀ᵐ x ∂μ.restrict R, r.val x + u.val x ≤ -2 * m := by
  have hm : m < 0 := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hnotr := compl_mem_ae_iff.mpr hnullr
  have hnotu := compl_mem_ae_iff.mpr hnullu
  filter_upwards [ae_restrict_of_ae hnotr, ae_restrict_of_ae hnotu,
    ae_restrict_of_ae (S.ae_whole_row_nonneg r hW),
    ae_restrict_of_ae (S.ae_whole_row_nonneg u hW),
    ae_restrict_of_ae (hpair.ae_common_neighbor_score_le hW hd hgap),
    ae_restrict_of_ae (hpair.ae_score_le_neg_two_m_of_not_high hW hd hgap hell),
    ae_restrict_mem hRmeas]
    with x hnoR hnoU hrnonneg hunonneg hcommon hnonhigh hxR
  have hnotIr : S.ρ x ≠ r.val := by
    intro hx
    exact hR hxR (Or.inl hx)
  have hnotIu : S.ρ x ≠ u.val := by
    intro hx
    exact hR hxR (Or.inr hx)
  by_contra hbad
  have hbad' : -2 * m < r.val x + u.val x := lt_of_not_ge hbad
  have hxH : x ∈ S.H := by
    by_contra hn
    exact (not_lt_of_ge (hnonhigh hn hnotIr hnotIu)) hbad'
  by_cases hrpos : 0 < r.val x
  · by_cases hupos : 0 < u.val x
    · exact (not_lt_of_ge (hcommon hrpos hupos)) hbad'
    · have huzero : u.val x = 0 := le_antisymm (le_of_not_gt hupos) hunonneg
      have hNu : x ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val :=
        ⟨hnotIu, by simp [huzero]⟩
      have hnotNr : x ∉ KernelOperator.wholeFiberMissingSet S.ρ r.val :=
        fun hx => not_lt_of_ge hx.2 hrpos
      exact hnoU ⟨⟨⟨⟨hxR, hxH⟩, hNu⟩, hnotNr⟩, hbad'⟩
  · by_cases hupos : 0 < u.val x
    · have hrzero : r.val x = 0 := le_antisymm (le_of_not_gt hrpos) hrnonneg
      have hNr : x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val :=
        ⟨hnotIr, by simp [hrzero]⟩
      have hnotNu : x ∉ KernelOperator.wholeFiberMissingSet S.ρ u.val :=
        fun hx => not_lt_of_ge hx.2 hupos
      exact hnoR ⟨⟨⟨⟨hxR, hxH⟩, hNr⟩, hnotNu⟩, hbad'⟩
    · have hrzero : r.val x = 0 := le_antisymm (le_of_not_gt hrpos) hrnonneg
      have huzero : u.val x = 0 := le_antisymm (le_of_not_gt hupos) hunonneg
      rw [hrzero, huzero] at hbad'
      linarith
private theorem no_positive_bad_region_with_zero_rectangle
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (E H L : Set Ω) (hH : MeasurableSet H) (hL : MeasurableSet L)
    (hHpos : 0 < μ H) (hLpos : 0 < μ L)
    (hHE : H ⊆ E) (hEbad : E ⊆ {x | -2 * m < r.val x + u.val x})
    (hLLow : L ⊆ S.L)
    (hLr : L ⊆ {x | S.ρ x ≠ r.val})
    (hLu : L ⊆ {x | S.ρ x ≠ u.val})
    (hzero : ∀ᵐ p ∂(μ.restrict H).prod (μ.restrict L),
      shiftedKernel W m p.1 p.2 = 0)
    (hdegree : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 L hL⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 H hH⟫) : False := by
  let score : Lp ℝ 2 μ := r.val + u.val
  have hHscore : ∀ᵐ x ∂μ.restrict H, -2 * m < score x := by
    filter_upwards [ae_restrict_mem hH,
      ae_restrict_of_ae (Lp.coeFn_add r.val u.val)] with x hx hs
    change (r.val + u.val) x = r.val x + u.val x at hs
    have hbad := hEbad (hHE hx)
    change -2 * m < r.val x + u.val x at hbad
    simpa only [score, hs] using hbad
  have hLscore : ∀ᵐ x ∂μ.restrict L, score x ≤ -2 * m := by
    filter_upwards [ae_restrict_mem hL,
      ae_restrict_of_ae (hpair.ae_score_le_neg_two_m_of_not_high hW hd hgap hell),
      ae_restrict_of_ae (Lp.coeFn_add r.val u.val)] with x hx hs hc
    have hnotH : x ∉ S.H :=
      fun hh => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hh (hLLow hx)
    change (r.val + u.val) x = r.val x + u.val x at hc
    simpa only [score, hc] using hs hnotH (hLr hx) (hLu hx)
  have hHavg := KernelOperator.normalizedSetL2_inner_gt_of_ae_gt
    H hH hHpos score (-2 * m) hHscore
  have hLavg := normalizedSetL2_inner_le_of_ae_le
    L hL hLpos score (-2 * m) hLscore
  have hstrict := hpair.score_increases_across_missing_sets hW hd hgap hell
    H L hH hL hHpos hLpos hzero hdegree
  change ⟪score, KernelOperator.normalizedSetL2 H hH⟫ <
    ⟪score, KernelOperator.normalizedSetL2 L hL⟫ at hstrict
  linarith
theorem IsSaturatedAtomPair.ae_entire_source_score_floor
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict
      ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val} ∪
        S.reverseCompulsorySource {r} ∪ S.reverseCompulsorySource {u})ᶜ,
      1 + m ≤ 1 - m - r.val x - u.val x := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let SA := S.reverseCompulsorySource {r}
  let SB := S.reverseCompulsorySource {u}
  let R := (Ir ∪ Iu ∪ SA ∪ SB)ᶜ
  let Nr := KernelOperator.wholeFiberMissingSet S.ρ r.val
  let Nu := KernelOperator.wholeFiberMissingSet S.ρ u.val
  let bad : Set Ω := {x | -2 * m < r.val x + u.val x}
  let Er := R ∩ S.H ∩ Nr ∩ Nuᶜ ∩ bad
  let Eu := R ∩ S.H ∩ Nu ∩ Nrᶜ ∩ bad
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hSA : MeasurableSet SA := S.measurableSet_reverseCompulsorySource {r}
  have hSB : MeasurableSet SB := S.measurableSet_reverseCompulsorySource {u}
  have hR : MeasurableSet R := (((hIr.union hIu).union hSA).union hSB).compl
  have hNr : MeasurableSet Nr :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ r.val
  have hNu : MeasurableSet Nu :=
    KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ u.val
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const
    ((Lp.stronglyMeasurable r.val).measurable.add
      (Lp.stronglyMeasurable u.val).measurable)
  have hEr : MeasurableSet Er :=
    (((hR.inter S.hpartition.1).inter hNr).inter hNu.compl).inter hbad
  have hEu : MeasurableSet Eu :=
    (((hR.inter S.hpartition.1).inter hNu).inter hNr.compl).inter hbad
  have hRsub : R ⊆ (Ir ∪ Iu)ᶜ := by
    intro x hx h
    exact hx (Or.inl (Or.inl h))
  have hErzero : μ Er = 0 := by
    by_contra hne
    have hpos : 0 < μ Er := pos_iff_ne_zero.mpr hne
    obtain ⟨H, L, hH, hL, hHpos, hHE, hLpos, hLLow, hLout, hzero, hdegree⟩ :=
      hpair.exists_low_extra_hole_witness hW hd hgap hell Er hEr hpos
        (fun x hx => hx.1.1.1.2) (fun x hx => hx.1.1.2)
        (fun x hx => hx.1.2)
        (fun x hx hs => hx.1.1.1.1 (Or.inl (Or.inr hs)))
        (fun x hx => hRsub hx.1.1.1.1)
    exact no_positive_bad_region_with_zero_rectangle hpair hW hd hgap hell
      Er H L hH hL hHpos hLpos hHE (fun x hx => hx.2) hLLow
      (fun x hx hr => hLout hx (Or.inl hr))
      (fun x hx hu => hLout hx (Or.inr hu)) hzero hdegree
  have hEuzero : μ Eu = 0 := by
    by_contra hne
    have hpos : 0 < μ Eu := pos_iff_ne_zero.mpr hne
    obtain ⟨H, L, hH, hL, hHpos, hHE, hLpos, hLLow, hLout, hzero, hdegree⟩ :=
      hpair.symm.exists_low_extra_hole_witness hW hd hgap hell Eu hEu hpos
        (fun x hx => hx.1.1.1.2) (fun x hx => hx.1.1.2)
        (fun x hx => hx.1.2)
        (fun x hx hs => hx.1.1.1.1 (Or.inr hs))
        (fun x hx h => hRsub hx.1.1.1.1 h.symm)
    exact no_positive_bad_region_with_zero_rectangle hpair hW hd hgap hell
      Eu H L hH hL hHpos hLpos hHE (fun x hx => hx.2) hLLow
      (fun x hx hr => hLout hx (Or.inr hr))
      (fun x hx hu => hLout hx (Or.inl hu)) hzero hdegree
  have hscore := ae_score_floor_of_extra_hole_null hpair hW hd hgap hell
    R hR hRsub hErzero hEuzero
  filter_upwards [hscore] with x hx
  change r.val x + u.val x ≤ -2 * m at hx
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedTwoCenterAtomLocation
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
def outsidePlateauSource : Set Ω :=
  (R.plateauRegion ∪ S.reverseCompulsorySource R.plateau)ᶜ
theorem measurableSet_outsidePlateauSource : MeasurableSet R.outsidePlateauSource :=
  (R.measurableSet_plateauRegion.union R.measurableSet_source).compl
theorem outsidePlateauSource_mass (r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u}) :
    μ.real R.outsidePlateauSource = 1 - 2 * R.height := by
  have hdisj : AEDisjoint μ R.plateauRegion (S.reverseCompulsorySource R.plateau) := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [R.ae_plateau_not_high] with x hx hm
    exact hx hm.1 hm.2.1
  have hh : μ.real R.plateauRegion =
      μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val} := by
    rw [R.plateauRegion_eq_pair r u hp]
    apply measureReal_union _ (S.hfibers u.val u.property).1
    apply disjoint_left.mpr
    intro x hx hy
    exact hru (Subtype.ext (hx.symm.trans hy))
  have hb : 2 * R.height =
      μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val} +
        μ.real (S.reverseCompulsorySource R.plateau) := by
    have h := R.original_source_balance
    simpa only [hp, Finset.card_pair hru, Nat.cast_ofNat, Finset.sum_pair hru] using h
  rw [outsidePlateauSource,
    measureReal_compl (R.measurableSet_plateauRegion.union R.measurableSet_source),
    probReal_univ, measureReal_union₀ R.measurableSet_source.nullMeasurableSet hdisj, hh]
  linarith
theorem original_atom_mass_le_outside (k : S.I)
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ R.outsidePlateauSource) :
    μ.real {x | S.ρ x = k.val} ≤ μ.real R.outsidePlateauSource := by
  have hsub := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hout
  exact ENNReal.toReal_mono (measure_ne_top μ R.outsidePlateauSource) (measure_mono_ae hsub)
theorem original_atom_twoCenter_location (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hp : R.plateau = {r, u})
    (hlarge : 1 - 2 * R.height < μ.real {x | S.ρ x = k.val}) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, S.ρ x = r.val) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, S.ρ x = u.val) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate u r) ∨
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterShared r u) := by
  rcases R.whole_fiber_twoCenter_pattern k r u hW hp with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · have hle := R.original_atom_mass_le_outside k h
    rw [R.outsidePlateauSource_mass r u hru hp] at hle
    exact False.elim (not_le_of_gt hlarge hle)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SchurHeadPlane
section
noncomputable section
open scoped RealInnerProductSpace
namespace Erdos1017.SchurHeadPlane
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def PositiveIndexOn (B : LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) (n : ℕ) : Prop :=
  ∀ W : Submodule ℝ V, W ≤ H → ∀ (_ : FiniteDimensional ℝ W),
    (∀ x ∈ W, x ≠ 0 → 0 < B x x) → Module.finrank ℝ W ≤ n
theorem positive_orthogonal_dimension (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (H : Submodule ℝ V) (n : ℕ)
    (hindex : PositiveIndexOn B H n) (a : V) (ha : a ∈ H) (hqa : 0 < B a a)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] (hW : W ≤ H)
    (horth : ∀ x ∈ W, B a x = 0) (hpositive : ∀ x ∈ W, x ≠ 0 → 0 < B x x) :
    Module.finrank ℝ W + 1 ≤ n := by
  have ha0 : a ≠ 0 := by intro h; simp only [h, map_zero] at hqa; linarith
  let A : Submodule ℝ V := Submodule.span ℝ {a}
  have hA : A ≤ H := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x = a := Set.mem_singleton_iff.mp hx
    exact he ▸ ha
  have hdisj : Disjoint W A := by
    apply disjoint_iff.mpr
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
    have hxW := hx.1
    have he := horth (t • a) hxW
    simp only [map_smul, smul_eq_mul] at he
    have ht : t = 0 := (mul_eq_zero.mp he).resolve_right hqa.ne'
    simp only [ht, zero_smul]
  have hpos : ∀ x ∈ W ⊔ A, x ≠ 0 → 0 < B x x := by
    intro x hx hx0
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have haw := horth w hw
    have hwa : B w a = 0 := (hsym w a).trans haw
    have he : B (w + t • a) (w + t • a) = B w w + t ^ 2 * B a a := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, haw, hwa, mul_zero, zero_add, add_zero]
      ring
    rw [he]
    by_cases hw0 : w = 0
    · have ht : t ≠ 0 := by intro ht; simp only [hw0, ht, zero_smul, add_zero] at hx0; exact hx0 rfl
      simpa only [hw0, map_zero, LinearMap.zero_apply, zero_add] using
        mul_pos (sq_pos_of_ne_zero ht) hqa
    · exact add_pos_of_pos_of_nonneg (hpositive w hw hw0) (mul_nonneg (sq_nonneg t) hqa.le)
  have hdim := hindex (W ⊔ A) (sup_le hW hA) inferInstance hpos
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W A
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hdimA : Module.finrank ℝ A = 1 := finrank_span_singleton ha0
  omega
theorem nonpositive_on_positive_orthogonal (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (H : Submodule ℝ V)
    (hindex : PositiveIndexOn B H 1) (w : V) (hw : w ∈ H) (hqw : 0 < B w w)
    (x : V) (hx : x ∈ H) (horth : B w x = 0) : B x x ≤ 0 := by
  by_contra hneg
  have hqx : 0 < B x x := lt_of_not_ge hneg
  have hx0 : x ≠ 0 := by intro h; simp only [h, map_zero] at hqx; linarith
  let X : Submodule ℝ V := Submodule.span ℝ {x}
  have hX : X ≤ H := by
    apply Submodule.span_le.mpr
    intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    exact he ▸ hx
  have horthX : ∀ y ∈ X, B w y = 0 := by
    intro y hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, smul_eq_mul, horth, mul_zero]
  have hpositive : ∀ y ∈ X, y ≠ 0 → 0 < B y y := by
    intro y hy hy0
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have ht : t ≠ 0 := by intro ht; exact hy0 (by rw [ht, zero_smul])
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two] using
      mul_pos (sq_pos_of_ne_zero ht) hqx
  have hdim := positive_orthogonal_dimension B hsym H 1 hindex w hw hqw X hX horthX hpositive
  have hxDim : Module.finrank ℝ X = 1 := finrank_span_singleton hx0
  omega
theorem pairing_nonnegative_of_positive_reference (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (H : Submodule ℝ V)
    (hindex : PositiveIndexOn B H 1) (w x y : V)
    (hw : w ∈ H) (hx : x ∈ H) (hy : y ∈ H)
    (hqw : 0 < B w w) (hqx : 0 ≤ B x x) (hqy : 0 ≤ B y y)
    (hwx : 0 < B w x) (hwy : 0 < B w y) : 0 ≤ B x y := by
  let t := B w x / B w y
  have ht : 0 < t := div_pos hwx hwy
  have hcancel : t * B w y = B w x := div_mul_cancel₀ _ hwy.ne'
  have horth : B w (x - t • y) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, hcancel, sub_self]
  have hn := nonpositive_on_positive_orthogonal B hsym H hindex w hw hqw
    (x - t • y) (H.sub_mem hx (H.smul_mem t hy)) horth
  have hyx := hsym y x
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hyx] at hn
  have hty : 0 ≤ t ^ 2 * B y y := mul_nonneg (sq_nonneg t) hqy
  nlinarith
theorem pairing_nonnegative_of_common_reference (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (H : Submodule ℝ V)
    (hindex : PositiveIndexOn B H 1) (z x y : V)
    (hz : z ∈ H) (hx : x ∈ H) (hy : y ∈ H)
    (hqz : 0 ≤ B z z) (hqx : 0 ≤ B x x) (hqy : 0 ≤ B y y)
    (hzx : 0 < B z x) (hzy : 0 < B z y) : 0 ≤ B x y := by
  by_cases hxy : 0 ≤ B x y
  · exact hxy
  have hn : B x y < 0 := lt_of_not_ge hxy
  let ε := B z y / (-2 * B x y)
  have hε : 0 < ε := div_pos hzy (by linarith)
  have hεxy : ε * B x y = -(B z y) / 2 := by
    dsimp only [ε]
    field_simp [ne_of_lt hn]
  let w := z + ε • x
  have hw : w ∈ H := H.add_mem hz (H.smul_mem ε hx)
  have hwx : 0 < B w x := by
    have he : B w x = B z x + ε * B x x := by simp only [w, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [he]
    exact add_pos_of_pos_of_nonneg hzx (mul_nonneg hε.le hqx)
  have hwy : 0 < B w y := by
    have he : B w y = B z y + ε * B x y := by simp only [w, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [he, hεxy]
    linarith
  have hqw : 0 < B w w := by
    have hxz := hsym x z
    have he : B w w = B z z + 2 * ε * B z x + ε ^ 2 * B x x := by
      simp only [w, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, hxz]
      ring
    rw [he]
    have h1 := mul_pos hε hzx
    have h2 := mul_nonneg (sq_nonneg ε) hqx
    nlinarith
  exact pairing_nonnegative_of_positive_reference B hsym H hindex w x y hw hx hy hqw hqx hqy hwx hwy
def headComplement (B : LinearMap.BilinForm ℝ V) (a b : V) : Submodule ℝ V :=
  (B a).ker ⊓ (B b).ker
theorem headComplement_index_le_one (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (hindex : PositiveIndexOn B ⊤ 2)
    (a b : V) (haa : B a a = 0) (hbb : B b b = 0) (hab : 0 < B a b) :
    PositiveIndexOn B (headComplement B a b) 1 := by
  intro W hW hfinite hpositive
  let := hfinite
  have hsum : 0 < B (a + b) (a + b) := by
    simp only [map_add, LinearMap.add_apply, haa, hbb, hsym b a]
    linarith
  have horth : ∀ x ∈ W, B (a + b) x = 0 := by
    intro x hx
    have hm := hW hx
    change B a x = 0 ∧ B b x = 0 at hm
    simp only [map_add, LinearMap.add_apply, hm.1, hm.2, add_zero]
  have hdim := positive_orthogonal_dimension B hsym ⊤ 2 hindex (a + b)
    (Submodule.mem_top) hsum W le_top horth hpositive
  omega
def headResidual (B : LinearMap.BilinForm ℝ V) (a b x : V) : V :=
  x - (B b x / B a b) • a - (B a x / B a b) • b
theorem headResidual_zero (B : LinearMap.BilinForm ℝ V) (a b : V) :
    headResidual B a b 0 = 0 := by simp only [headResidual, map_zero, zero_div, zero_smul, sub_zero]
theorem headResidual_add (B : LinearMap.BilinForm ℝ V) (a b x y : V) :
    headResidual B a b (x + y) = headResidual B a b x + headResidual B a b y := by
  simp only [headResidual, map_add, add_div, add_smul]
  abel
theorem headResidual_mem (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (a b x : V)
    (haa : B a a = 0) (hbb : B b b = 0) (hab : B a b ≠ 0) :
    headResidual B a b x ∈ headComplement B a b := by
  change B a (headResidual B a b x) = 0 ∧ B b (headResidual B a b x) = 0
  constructor
  · simp only [headResidual, map_sub, map_smul, smul_eq_mul, haa, mul_zero, sub_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hab).symm
  · simp only [headResidual, map_sub, map_smul, smul_eq_mul, hbb, mul_zero,
      hsym b a, div_mul_cancel₀ _ hab, sub_self]
theorem pairing_headResidual (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (a b x y : V)
    (haa : B a a = 0) (hbb : B b b = 0) (hab : B a b ≠ 0) :
    B (headResidual B a b x) (headResidual B a b y) =
      B x y - (B a x * B b y + B b x * B a y) / B a b := by
  simp only [headResidual, map_sub, LinearMap.sub_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, haa, hbb, hsym b a, hsym x a, hsym x b]
  field_simp [hab]
  ring
theorem residual_pairing_nonnegative_of_common_reference (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (hindex : PositiveIndexOn B ⊤ 2)
    (a b z x y : V) (haa : B a a = 0) (hbb : B b b = 0) (hab : 0 < B a b)
    (hqz : 0 ≤ B (headResidual B a b z) (headResidual B a b z))
    (hqx : 0 ≤ B (headResidual B a b x) (headResidual B a b x))
    (hqy : 0 ≤ B (headResidual B a b y) (headResidual B a b y))
    (hzx : 0 < B (headResidual B a b z) (headResidual B a b x))
    (hzy : 0 < B (headResidual B a b z) (headResidual B a b y)) :
    0 ≤ B (headResidual B a b x) (headResidual B a b y) :=
  pairing_nonnegative_of_common_reference B hsym (headComplement B a b)
    (headComplement_index_le_one B hsym hindex a b haa hbb hab)
    _ _ _ (headResidual_mem B hsym a b z haa hbb hab.ne')
    (headResidual_mem B hsym a b x haa hbb hab.ne')
    (headResidual_mem B hsym a b y haa hbb hab.ne') hqz hqx hqy hzx hzy
section Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def operatorForm (T : E →L[ℝ] E) : LinearMap.BilinForm ℝ E := (innerₗ E).comp T.toLinearMap
theorem operator_positiveIndexOn (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hsym : T.toLinearMap.IsSymmetric) [FiniteDimensional ℝ (KernelOperator.positiveSpectralSubspace T)]
    (n : ℕ) (hi : Module.finrank ℝ (KernelOperator.positiveSpectralSubspace T) ≤ n) :
    PositiveIndexOn (operatorForm T) ⊤ n := by
  intro W _ hfinite hpositive
  let := hfinite
  exact (KernelOperator.positive_subspace_finrank_le_index T hc hsym W hpositive).trans hi
end Operator
end Erdos1017.SchurHeadPlane
end
end
-- SchurSourceEnergy
section
noncomputable section
namespace Erdos1017.SchurHeadPlane
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem source_energy_ge_shared (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (hindex : PositiveIndexOn B ⊤ 2)
    (a b e c₁ c₂ c₁₂ : V) (ν s₁ s₂ R₁ R₂ : ℝ)
    (hν : 0 < ν) (hκν : 2 * ν ≤ B a b)
    (haa : B a a = 0) (hbb : B b b = 0)
    (hee : B e e = ν) (hea : B e a = ν) (heb : B e b = ν)
    (hec₁ : B e c₁ = ν * s₁) (hec₂ : B e c₂ = ν * s₂)
    (hec₁₂ : 0 < B e c₁₂)
    (ha₁ : B a c₁ = 0) (hb₂ : B b c₂ = 0)
    (ha₁₂ : B a c₁₂ = 0) (hb₁₂ : B b c₁₂ = 0)
    (hq₁ : 0 ≤ B c₁ c₁) (hq₂ : 0 ≤ B c₂ c₂) (hq₁₂ : 0 ≤ B c₁₂ c₁₂)
    (hc₁ : c₁ ≠ 0 → 0 < B c₁₂ c₁) (hc₂ : c₂ ≠ 0 → 0 < B c₁₂ c₂)
    (hr₁ : s₁ ≤ R₁) (hr₂ : s₂ ≤ R₂) :
    B (R₁ • a + R₂ • b - (c₁ + c₂ + c₁₂))
        (R₁ • a + R₂ • b - (c₁ + c₂ + c₁₂)) ≥ B c₁₂ (c₁ + c₂ + c₁₂) := by
  let κ := B a b
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hκ0 : B a b ≠ 0 := hκ.ne'
  let w := headResidual B a b e
  let x := headResidual B a b c₁
  let y := headResidual B a b c₂
  let z := headResidual B a b c₁₂
  have hae : B a e = ν := (hsym a e).trans hea
  have hbe : B b e = ν := (hsym b e).trans heb
  have hw : 0 ≤ B w w := by
    have he : B w w = ν - 2 * ν ^ 2 / κ := by
      rw [show w = headResidual B a b e from rfl,
        pairing_headResidual B hsym a b e e haa hbb hκ0, hee, hae, hbe]
      dsimp only [κ]
      ring
    have hle : 2 * ν ^ 2 / κ ≤ ν := (div_le_iff₀ hκ).mpr (by
      have hm := mul_le_mul_of_nonneg_left hκν hν.le
      dsimp only [κ]
      nlinarith only [hm])
    rw [he]
    linarith
  have hx : 0 ≤ B x x := by
    have he := pairing_headResidual B hsym a b c₁ c₁ haa hbb hκ0
    change 0 ≤ B (headResidual B a b c₁) (headResidual B a b c₁)
    rw [he]
    simpa only [ha₁, zero_mul, mul_zero, add_zero, zero_div, sub_zero] using hq₁
  have hy : 0 ≤ B y y := by
    have he := pairing_headResidual B hsym a b c₂ c₂ haa hbb hκ0
    change 0 ≤ B (headResidual B a b c₂) (headResidual B a b c₂)
    rw [he]
    simpa only [hb₂, zero_mul, mul_zero, add_zero, zero_div, sub_zero] using hq₂
  have hz : 0 ≤ B z z := by
    have he := pairing_headResidual B hsym a b c₁₂ c₁₂ haa hbb hκ0
    change 0 ≤ B (headResidual B a b c₁₂) (headResidual B a b c₁₂)
    rw [he]
    simpa only [ha₁₂, hb₁₂, zero_mul, mul_zero, add_zero, zero_div, sub_zero] using hq₁₂
  have hzw : 0 < B z w := by
    have he := pairing_headResidual B hsym a b c₁₂ e haa hbb hκ0
    change 0 < B (headResidual B a b c₁₂) (headResidual B a b e)
    rw [he]
    simpa only [ha₁₂, hb₁₂, zero_mul, add_zero, zero_div, sub_zero,
      hsym c₁₂ e] using hec₁₂
  have hzx : B z x = B c₁₂ c₁ := by
    simpa only [z, x, ha₁₂, hb₁₂, zero_mul, add_zero, zero_div, sub_zero] using
      pairing_headResidual B hsym a b c₁₂ c₁ haa hbb hκ0
  have hzy : B z y = B c₁₂ c₂ := by
    simpa only [z, y, ha₁₂, hb₁₂, zero_mul, add_zero, zero_div, sub_zero] using
      pairing_headResidual B hsym a b c₁₂ c₂ haa hbb hκ0
  have hxzero : c₁ = 0 → x = 0 := by
    intro h
    simp only [x, h, headResidual_zero]
  have hyzero : c₂ = 0 → y = 0 := by
    intro h
    simp only [y, h, headResidual_zero]
  have hwx : 0 ≤ B w x := by
    by_cases hc : c₁ = 0
    · simp only [hxzero hc, map_zero, le_refl]
    · exact residual_pairing_nonnegative_of_common_reference B hsym hindex a b c₁₂ e c₁
        haa hbb hκ hz hw hx hzw (hzx ▸ hc₁ hc)
  have hwy : 0 ≤ B w y := by
    by_cases hc : c₂ = 0
    · simp only [hyzero hc, map_zero, le_refl]
    · exact residual_pairing_nonnegative_of_common_reference B hsym hindex a b c₁₂ e c₂
        haa hbb hκ hz hw hy hzw (hzy ▸ hc₂ hc)
  have hxy : 0 ≤ B x y := by
    by_cases hc : c₁ = 0
    · simp only [hxzero hc, map_zero, LinearMap.zero_apply, le_refl]
    · by_cases hd : c₂ = 0
      · simp only [hyzero hd, map_zero, le_refl]
      · exact residual_pairing_nonnegative_of_common_reference B hsym hindex a b c₁₂ c₁ c₂
          haa hbb hκ hz hx hy (hzx ▸ hc₁ hc) (hzy ▸ hc₂ hd)
  have hzx0 : 0 ≤ B z x := by
    by_cases hc : c₁ = 0
    · simp only [hxzero hc, map_zero, le_refl]
    · exact (hzx ▸ hc₁ hc).le
  have hzy0 : 0 ≤ B z y := by
    by_cases hc : c₂ = 0
    · simp only [hyzero hc, map_zero, le_refl]
    · exact (hzy ▸ hc₂ hc).le
  let U := B a c₂
  let V := B b c₁
  have hwx_eq : B w x = ν * (s₁ - V / κ) := by
    rw [show w = headResidual B a b e from rfl, show x = headResidual B a b c₁ from rfl,
      pairing_headResidual B hsym a b e c₁ haa hbb hκ0, hec₁, hae, hbe, ha₁]
    dsimp only [V, κ]
    ring
  have hwy_eq : B w y = ν * (s₂ - U / κ) := by
    rw [show w = headResidual B a b e from rfl, show y = headResidual B a b c₂ from rfl,
      pairing_headResidual B hsym a b e c₂ haa hbb hκ0, hec₂, hae, hbe, hb₂]
    dsimp only [U, κ]
    ring
  have hV : V ≤ κ * s₁ := by
    have hdiv : V / κ ≤ s₁ := by
      apply (mul_le_mul_iff_right₀ hν).mp
      rw [hwx_eq] at hwx
      nlinarith only [hwx]
    simpa only [mul_comm] using (div_le_iff₀ hκ).mp hdiv
  have hU : U ≤ κ * s₂ := by
    have hdiv : U / κ ≤ s₂ := by
      apply (mul_le_mul_iff_right₀ hν).mp
      rw [hwy_eq] at hwy
      nlinarith only [hwy]
    simpa only [mul_comm] using (div_le_iff₀ hκ).mp hdiv
  have hleft : 0 ≤ κ * R₁ - V := by nlinarith only [hV, mul_le_mul_of_nonneg_left hr₁ hκ.le]
  have hright : 0 ≤ κ * R₂ - U := by nlinarith only [hU, mul_le_mul_of_nonneg_left hr₂ hκ.le]
  let C := c₁ + c₂ + c₁₂
  have hres : B c₁₂ C ≤ B (headResidual B a b C) (headResidual B a b C) := by
    have hzz : B z z = B c₁₂ c₁₂ := by
      simpa only [z, ha₁₂, hb₁₂, zero_mul, add_zero, zero_div, sub_zero] using
        pairing_headResidual B hsym a b c₁₂ c₁₂ haa hbb hκ0
    have he : B (headResidual B a b C) (headResidual B a b C) =
        B x x + B y y + B z z + 2 * B x y + 2 * B z x + 2 * B z y := by
      simp only [C, headResidual_add, show headResidual B a b c₁ = x from rfl,
        show headResidual B a b c₂ = y from rfl,
        show headResidual B a b c₁₂ = z from rfl,
        map_add, LinearMap.add_apply, hsym y x, hsym x z, hsym y z]
      ring
    rw [he]
    change B c₁₂ (c₁ + c₂ + c₁₂) ≤ _
    simp only [map_add]
    rw [← hzx, ← hzy, ← hzz]
    linarith only [hx, hy, hxy, hzx0, hzy0]
  have henergy : B (R₁ • a + R₂ • b - C) (R₁ • a + R₂ • b - C) =
      B (headResidual B a b C) (headResidual B a b C) +
        2 * (κ * R₁ - V) * (κ * R₂ - U) / κ := by
    rw [pairing_headResidual B hsym a b C C haa hbb hκ0]
    simp only [C, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, haa, hbb, ha₁, hb₂, ha₁₂, hb₁₂,
      hsym b a, hsym c₁ a, hsym c₁ b, hsym c₂ a, hsym c₂ b, hsym c₁₂ a, hsym c₁₂ b]
    dsimp only [U, V, κ]
    field_simp [hκ0]
    ring
  have hproduct : 0 ≤ 2 * (κ * R₁ - V) * (κ * R₂ - U) / κ := by positivity
  change B c₁₂ C ≤ B (R₁ • a + R₂ • b - C) (R₁ • a + R₂ • b - C)
  rw [henergy]
  linarith only [hproduct, hres]
end Erdos1017.SchurHeadPlane
end
end
-- SelectedTwoCenterSchurData
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
def schurForm (W : Model Ω μ) (m : ℝ) : LinearMap.BilinForm ℝ (Lp ℝ 2 μ) :=
  SchurHeadPlane.operatorForm (shiftedOperator W m)
def normalizedHead (S : SelectedHighLowStructure W m) (r : S.I) : Lp ℝ 2 μ :=
  KernelOperator.normalizedSetL2 {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
def headPairing (S : SelectedHighLowStructure W m) (r u : S.I) : ℝ :=
  schurForm W m (S.normalizedHead r) (S.normalizedHead u)
theorem schurForm_eq_kernelPairing (f g : Lp ℝ 2 μ) :
    schurForm W m f g = KernelOperator.kernelPairing (μ := μ) (shiftedKernel W m) f g := by
  change ⟪shiftedOperator W m f, g⟫ = _
  rw [shiftedOperator, KernelOperator.operator_inner]
  rfl
theorem schurForm_symm (f g : Lp ℝ 2 μ) : schurForm W m f g = schurForm W m g f := by
  rw [schurForm_eq_kernelPairing, schurForm_eq_kernelPairing]
  apply KernelOperator.kernelPairing_symm
  exact (shiftedMoment_symm W m).mono (fun _ hp => hp.symm)
theorem schurForm_positiveIndexOn [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {d c : ℝ} (hW : FullStationaryClass d c W m) :
    SchurHeadPlane.PositiveIndexOn (schurForm W m) ⊤ 2 := by
  let := hW.finite_positive
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric :=
    KernelOperator.operator_symmetric _ _ _ _
      ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm))
  exact SchurHeadPlane.operator_positiveIndexOn (shiftedOperator W m)
    (KernelOperator.operator_isCompact _ _ _ _) hsym 2 hW.index_le_two
theorem normalizedHead_coe (r : S.I) :
    (S.normalizedHead r : Ω → ℝ) =ᵐ[μ]
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} := by
  filter_upwards [KernelOperator.normalizedSetL2_coe {x | S.ρ x = r.val}
    (S.hfibers r.val r.property).1] with x hx
  rw [show S.normalizedHead r x =
    (μ.real {x | S.ρ x = r.val})⁻¹ * {x | S.ρ x = r.val}.indicator (fun _ => (1 : ℝ)) x from hx]
  by_cases hm : S.ρ x = r.val
  · have hi : x ∈ {x | S.ρ x = r.val} := hm
    simp only [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_mem hi, mul_one]
  · have hi : x ∉ {x | S.ρ x = r.val} := hm
    simp only [MissingFlow.AtomicAssignment.recipientDensity, indicator_of_notMem hi, mul_zero]
theorem operator_normalizedHead (r : S.I) : shiftedOperator W m (S.normalizedHead r) = r.val := by
  exact KernelOperator.operator_normalizedSetL2_of_homogeneous_rows _ _ _ _
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) _
    (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.1 r.val
    ((S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1))
theorem schurForm_head_self (r : S.I) : schurForm W m (S.normalizedHead r) (S.normalizedHead r) = 0 := by
  obtain ⟨q, _, hrq, _, hzero, _⟩ := (S.hfibers r.val r.property).2.2.2.internal
  have hq : q = 0 := hzero.mp (S.hfibers r.val r.property).2.2.1
  have hnorm := KernelOperator.normalizedSetL2_inner_of_constant
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
    (S.hfibers r.val r.property).2.1 r.val 0 (by
      filter_upwards [hrq] with x hx
      exact hx.trans hq)
  change ⟪shiftedOperator W m (S.normalizedHead r), S.normalizedHead r⟫ = 0
  rw [S.operator_normalizedHead r, real_inner_comm]
  exact hnorm
theorem exists_original_head_block (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∃ q ∈ Icc (0 : ℝ) 4, S.headPairing r u = q ∧
      ∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict {x | S.ρ x = u.val}),
        shiftedKernel W m p.1 p.2 = q ∧
          adjacencyKernel W p.1 p.2 = (if 0 < q then 1 else 0) ∧
          chargeKernel W p.1 p.2 = q + m * (if 0 < q then 1 else 0) := by
  obtain ⟨q, hq, hrq, _, hblock⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ r.val u.val
    (S.hfibers r.val r.property).2.1 (S.hfibers u.val u.property).2.1
    (S.hfibers r.val r.property).2.2.2 (S.hfibers u.val u.property).2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W) (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ hp => hp.symm)) hW.moment_mem
  refine ⟨q, hq, ?_, hblock⟩
  change ⟪shiftedOperator W m (S.normalizedHead r), S.normalizedHead u⟫ = q
  rw [S.operator_normalizedHead r, real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _
    (S.hfibers u.val u.property).1 (S.hfibers u.val u.property).2.1 r.val q hrq
theorem schurForm_constant {d c : ℝ} (hW : FullStationaryClass d c W m) (f : Lp ℝ 2 μ) :
    schurForm W m (Lp.const 2 μ (1 : ℝ)) f = 2 * (c - m * d) * ∫ x, f x ∂μ := by
  have he := KernelOperator.constant_one_eigenvector_of_stationary (shiftedKernel W m)
    (by positivity) (shiftedKernel_measurable W m) (shiftedKernel_bound W m) _ hW.stationary
  change shiftedOperator W m (Lp.const 2 μ (1 : ℝ)) =
    (2 * (c - m * d)) • Lp.const 2 μ (1 : ℝ) at he
  change ⟪shiftedOperator W m (Lp.const 2 μ (1 : ℝ)), f⟫ = _
  rw [he, real_inner_smul_left, KernelOperator.inner_constant_one]
def indicatorVector (A : Set Ω) (hA : MeasurableSet A) : Lp ℝ 2 μ :=
  indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
theorem indicatorVector_integral (A : Set Ω) (hA : MeasurableSet A) :
    (∫ x, indicatorVector (μ := μ) A hA x ∂μ) = μ.real A := by
  rw [integral_congr_ae (show (indicatorVector A hA : Ω → ℝ) =ᵐ[μ]
    A.indicator (fun _ => 1) from indicatorConstLp_coeFn), integral_indicator hA,
    setIntegral_const, smul_eq_mul, mul_one]
theorem indicatorVector_zero_of_null (A : Set Ω) (hA : MeasurableSet A) (hn : μ A = 0) :
    indicatorVector (μ := μ) A hA = 0 := by
  apply Lp.ext
  filter_upwards [show (indicatorVector A hA : Ω → ℝ) =ᵐ[μ] A.indicator (fun _ => 1) from
    indicatorConstLp_coeFn, measure_eq_zero_iff_ae_notMem.mp hn, Lp.coeFn_zero ℝ 2 μ]
    with x hx hnot hz
  rw [hx, hz, indicator_of_notMem hnot]
  rfl
theorem schurForm_indicators (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    schurForm W m (indicatorVector A hA) (indicatorVector B hB) =
      ∫ p in B ×ˢ A, shiftedKernel W m p.1 p.2 ∂μ.prod μ := by
  rw [schurForm_eq_kernelPairing, KernelOperator.kernelPairing,
    ← integral_indicator (hB.prod hA)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (show (indicatorVector A hA : Ω → ℝ) =ᵐ[μ] A.indicator (fun _ => 1) from indicatorConstLp_coeFn),
    Measure.quasiMeasurePreserving_fst.ae
    (show (indicatorVector B hB : Ω → ℝ) =ᵐ[μ] B.indicator (fun _ => 1) from indicatorConstLp_coeFn)]
    with p hp hq
  rw [hp, hq]
  by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ A <;> simp [hx, hy]
theorem schurForm_indicator_nonnegative (A : Set Ω) (hA : MeasurableSet A)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    0 ≤ schurForm W m (indicatorVector A hA) (indicatorVector A hA) := by
  rw [schurForm_indicators]
  exact integral_nonneg_of_ae (ae_restrict_of_ae (hW.moment_mem.mono (fun _ hp => hp.1)))
theorem schurForm_indicators_positive (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAp : 0 < μ A) (hBp : 0 < μ B)
    (hpos : ∀ᵐ p ∂μ.prod μ, p.1 ∈ B → p.2 ∈ A → 0 < shiftedKernel W m p.1 p.2) :
    0 < schurForm W m (indicatorVector A hA) (indicatorVector B hB) := by
  rw [schurForm_indicators]
  have hi : Integrable (fun p : Ω × Ω => shiftedKernel W m p.1 p.2) (μ.prod μ) :=
    (integrable_const _).mono' (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
  have hp : ∀ᵐ p ∂(μ.prod μ).restrict (B ×ˢ A), 0 < shiftedKernel W m p.1 p.2 := by
    filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem (hB.prod hA)] with p hp hm
    exact hp hm.1 hm.2
  by_contra hn
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono (fun _ h => h.le)) hi.integrableOn).mp
    (le_antisymm (le_of_not_gt hn) (integral_nonneg_of_ae (hp.mono (fun _ h => h.le))))
  have hmass : (μ.prod μ) (B ×ˢ A) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hBp.ne' hAp.ne'
  obtain ⟨p, _, hpositive, hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmass (hp.and hz)
  exact (ne_of_gt hpositive) hzero
theorem schurForm_head_indicator_zero_of_missing [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (r : S.I) (A : Set Ω) (hA : MeasurableSet A)
    (hAN : A ⊆ KernelOperator.wholeFiberMissingSet S.ρ r.val)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    schurForm W m (S.normalizedHead r) (indicatorVector A hA) = 0 := by
  have hrows := (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.1)
  have hz := KernelOperator.ae_zero_fiber_prod_missingSet (shiftedKernel W m) S.ρ S.hρ r.val
    hrows (shiftedKernel_measurable W m) (hW.moment_mem.mono (fun _ hp => hp.1))
  have hzero : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict A),
      shiftedKernel W m p.1 p.2 = 0 :=
    ae_mono (Measure.prod_mono le_rfl (Measure.restrict_mono hAN le_rfl)) hz
  have hrzero := KernelOperator.homogeneous_row_zero_of_zero_rectangle
    (shiftedKernel W m) {x | S.ρ x = r.val} A (S.hfibers r.val r.property).2.1 r.val hrows hzero
  change ⟪shiftedOperator W m (S.normalizedHead r), indicatorVector A hA⟫ = 0
  rw [S.operator_normalizedHead r, real_inner_comm, indicatorVector,
    L2.inner_indicatorConstLp_one, integral_eq_zero_of_ae hrzero]
theorem ae_same_fiber_missing_iff (r : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, ∀ k : S.I, S.ρ p.1 = k.val → S.ρ p.2 = k.val →
      (p.1 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val ↔
        p.2 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val) := by
  let : Countable S.I := S.hI.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ k : S.I, S.ρ x = k.val →
      (x ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val ↔ r ∈ S.fiberMissingLabels k) :=
    ae_all_iff.mpr (fun k => (ae_restrict_iff' (S.hfibers k.val k.property).1).mp
      (S.ae_missing_iff_fiberMissingLabels k r hW))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall,
    Measure.quasiMeasurePreserving_snd.ae hall] with p hp hq k hx hy
  exact (hp k hx).trans (hq k hy).symm
theorem shared_private_kernel_positive (r u : S.I) {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.twoCenterPrivate r u → p.2 ∈ S.twoCenterShared r u →
      0 < shiftedKernel W m p.1 p.2 := by
  filter_upwards [S.ae_same_fiber_missing_iff u hW, S.hcoverage, S.hrelation,
    hW.moment_mem] with p hf hc hz hn hprivate hshared
  apply lt_of_le_of_ne hn.1
  intro he
  rcases hc he.symm with ⟨k, hk, hx, hy⟩ | hZ
  · exact hprivate.2 ((hf ⟨k, hk⟩ hx hy).mpr hshared.2)
  · rcases hz hZ with h | h
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hshared.1.1.1 h.2.1
    · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hprivate.1.1.1 h.2.1
theorem schurForm_shared_private_positive [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (R : S.ReverseRecovery) (r u : S.I) (hp : R.plateau = {r, u})
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hshared : 0 < μ (S.twoCenterShared r u))
    (hprivate : indicatorVector (μ := μ) (S.twoCenterPrivate r u)
      (R.measurableSet_twoCenter_patterns r u hp).1 ≠ 0) :
    0 < schurForm W m
      (indicatorVector (S.twoCenterShared r u) (R.measurableSet_twoCenter_patterns r u hp).2.2)
      (indicatorVector (S.twoCenterPrivate r u) (R.measurableSet_twoCenter_patterns r u hp).1) := by
  have hpositive : 0 < μ (S.twoCenterPrivate r u) := by
    by_contra h
    have hz : μ (S.twoCenterPrivate r u) = 0 := le_antisymm (le_of_not_gt h) zero_le
    exact hprivate (indicatorVector_zero_of_null _ _ hz)
  exact schurForm_indicators_positive _ _ _ _ hshared hpositive
    (S.shared_private_kernel_positive r u hW)
theorem schurForm_constant_indicator (A : Set Ω) (hA : MeasurableSet A)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    schurForm W m (Lp.const 2 μ (1 : ℝ)) (indicatorVector A hA) =
      2 * (c - m * d) * μ.real A := by
  rw [schurForm_constant hW, indicatorVector_integral]
theorem schurForm_constant_head (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m) :
    schurForm W m (Lp.const 2 μ (1 : ℝ)) (S.normalizedHead r) = 2 * (c - m * d) := by
  rw [schurForm_constant hW, normalizedHead,
    KernelOperator.normalizedSetL2_integral _ _ (S.hfibers r.val r.property).2.1, mul_one]
theorem schurForm_constant_self {d c : ℝ} (hW : FullStationaryClass d c W m) :
    schurForm W m (Lp.const 2 μ (1 : ℝ)) (Lp.const 2 μ (1 : ℝ)) = 2 * (c - m * d) := by
  rw [schurForm_constant hW, integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℝ))]
  change 2 * (c - m * d) * (∫ _ : Ω, (1 : ℝ) ∂μ) = 2 * (c - m * d)
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul, mul_one]
theorem schurForm_energy_of_ae_coe (v : Lp ℝ 2 μ) (f : Ω → ℝ) (hv : (v : Ω → ℝ) =ᵐ[μ] f) :
    schurForm W m v v = KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) f := by
  rw [schurForm_eq_kernelPairing, KernelOperator.kernelPairing, KernelOperator.kernelEnergy]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with p hx hy
  rw [hx, hy]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
