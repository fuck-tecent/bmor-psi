import Conjectures.Erdos.P1017.Part049

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedLowerE2UniversalExclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem hole_atom_mass_lt_peak_sub_partner (S : SelectedHighLowStructure W m)
    (r p j : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hwhole : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val},
      x ∈ S.universalPartnerHoleRegion r p) :
    S.originalAtomMass j < S.originalAtomMass r - S.originalAtomMass p := by
  let Ij := {x | S.ρ x = j.val}
  let Ip := {x | S.ρ x = p.val}
  have hIj := S.hfibers j.val j.property
  obtain ⟨x, hx, hxH⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIj.2.1.ne' hwhole
  have hjr : j ≠ r := fun he => hxH (Or.inl (Or.inl
    (hx.trans (congrArg Subtype.val he))))
  have hjp : j ≠ p := fun he => hxH (Or.inl (Or.inr
    (hx.trans (congrArg Subtype.val he))))
  have hhigh : ∀ᵐ x ∂μ.restrict Ij, x ∈ S.H := by
    have hH := (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
      (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell)
    filter_upwards [hwhole, ae_restrict_of_ae hH] with x hx hh
    exact hh hx
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∉ S.L :=
    hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨f, hf, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap r
  have hredirect := hf.atomRedirect_of_stationary hW j j.property hhigh
  have hne : (j : Lp ℝ 2 μ) ≠ r := fun he => hjr (Subtype.ext he)
  have hstill := S.atomRedirect_avoids j r hne f havoid
  have hmassR := hredirect.classMass_eq_original_of_avoids_nonlow r hnonlow hstill
  have hmassJ : S.forwardClassMass (S.atomRedirect j f) j =
      μ.real Ij + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
    rw [S.forwardClassMass_eq_fiber]
    exact hf.atomRedirect_endpoint_mass hW j j.property hhigh
  have hsep := (hpeak (S.atomRedirect j f) hredirect).2.2 j hjr
  rw [hmassR, hmassJ] at hsep
  have hmissing : 0 < μ (Ij ∩ {x | p.val x ≤ 0}) := by
    have hz := (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
      (S.ae_partner_row_zero_on_universalHole r p hW)
    have hsub : ∀ᵐ x ∂μ, x ∈ Ij → x ∈ Ij ∩ {x | p.val x ≤ 0} := by
      have hw := (ae_restrict_iff' hIj.1).mp hwhole
      filter_upwards [hw, hz] with x hx hz hxj
      exact ⟨hxj, (hz (hx hxj)).le⟩
    exact lt_of_lt_of_le hIj.2.1 (measure_mono_ae hsub)
  have hcross := KernelOperator.whole_row_cross_block_zero_of_positive_nonpositive
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ p.val j.val
    (S.hfibers p.val p.property).2.1 hIj.2.1
    (S.hfibers p.val p.property).2.2.2 hIj.2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ h => h.symm)) hW.moment_mem hIj.1 hmissing
  have hbmissing : S.originalAtomMass p ≤
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
    have h := (ae_restrict_iff' (S.hfibers p.val p.property).1).mp hcross.2.1
    have hsub : ∀ᵐ x ∂μ, x ∈ Ip →
        x ∈ KernelOperator.wholeFiberMissingSet S.ρ j.val := by
      filter_upwards [h] with x hx hxp
      refine ⟨?_, by simp [hx hxp]⟩
      intro hsame
      exact hjp (Subtype.ext (hsame.symm.trans hxp))
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
  have hgapEq : forwardPeakGap d c m = 2 * c - (1 - 2 * d) := by
    simp [forwardPeakGap, ForwardPeak.peakGap, show ¬1 ≤ -m from not_le.mpr hell]
  have hgapPos : 0 < forwardPeakGap d c m := by
    rw [hgapEq]
    have hB := Benchmark.benchmark_ge_missing ⟨hd.1.le, hd.2.le⟩
    linarith only [hB, hgap]
  change S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) +
    forwardPeakGap d c m ≤ S.originalAtomMass r at hsep
  linarith only [hsep, hbmissing, hgapPos]
theorem saturated_ratio_ge_eight_twentyFifths (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hholes : 0 < μ (S.universalPartnerHoleRegion r p)) :
    8 / 25 ≤ (1 - m - 4 * (c - m * d)) / (1 + m) := by
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let u := μ.real (S.universalPartnerCommonRegion r p)
  let y := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real (S.universalPartnerHoleRegion r p) + u - y
  let E := y - A
  by_contra hn
  have hy : y < 8 / 25 := lt_of_not_ge hn
  have hAy : A ≤ y := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell hN hholes
  have hA : 0 < A := ENNReal.toReal_pos_iff.mpr
    ⟨(S.hfibers r.val r.property).2.1, lt_top_iff_ne_top.mpr (measure_ne_top μ _)⟩
  have hb : b < A := by
    obtain ⟨hDelta, i, _, _, hi, hlargest, _, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
    subst i
    exact hlargest p hpair.1.symm
  have hmass := S.universalPartner_regions_mass r p hpair.1
  have hL : L = 1 - A - b - y := by dsimp only [L, u, A, b]; linarith only [hmass]
  have hLpos : 0 < L := by rw [hL]; linarith only [hb, hAy, hy]
  have hEL : E < L := by dsimp only [E]; rw [hL]; linarith only [hb, hAy, hy]
  have hsmall : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x < L := by
    filter_upwards [S.ae_universalPartnerHole_atom_of_missing_mass_pos
      r p hpair hW hd hgap hell] with x hx
    by_cases hpos : 0 < S.universalPartnerHoleMissingMass r p x
    · obtain ⟨j, _, hj, heq, _⟩ := hx hpos
      rw [heq]
      have hbound := S.hole_atom_mass_lt_peak_sub_partner r p j hpair hW hd hgap hell hN
        hpeak hj
      change S.originalAtomMass j < A - b at hbound
      rw [hL]
      linarith only [hbound, hAy, hy]
    · have hz := S.universalPartnerHoleMissingMass_nonneg r p x
      exact (le_antisymm (le_of_not_gt hpos) hz) ▸ hLpos
  obtain ⟨hsquare, _, _⟩ := S.empty_sat_small_parts_integrated_bounds
    r p hpair hW hd hgap hell hN hholes hLpos hEL hsmall
  change L ^ 2 ≤ E * (y - u) at hsquare
  rw [hL] at hsquare
  exact UniversalDeficit.false_of_small_ratio_square hA hb hAy hy measureReal_nonneg hsquare
private theorem partner_universal_of_hole_null (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hnull : μ (S.universalPartnerHoleRegion r p) = 0) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = p.val → adjacencyKernel W z.1 z.2 =
      if S.ρ z.2 = p.val then 0 else 1 := by
  have hnotH : ∀ᵐ x ∂μ, x ∉ S.universalPartnerHoleRegion r p :=
    compl_mem_ae_iff.mpr hnull
  have hSAT := (ae_restrict_iff' (S.hfibers r.val r.property).1).mp hpair.symm.row_on_other
  have hmneg := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hsets : ∀ᵐ x ∂μ, x ∈ S.rootNeighborhood p ↔ S.ρ x ≠ p.val := by
    filter_upwards [hnotH, hSAT] with x hn hs
    constructor
    · exact fun h => h.1
    · intro hxp
      by_cases hxr : S.ρ x = r.val
      · exact ⟨hxp, by rw [hs hxr]; linarith only [hmneg]⟩
      · by_contra hnot
        exact hn (by
          intro hh
          rcases hh with (hh | hh) | hh
          · exact hxr hh
          · exact hxp hh
          · exact hnot hh)
  filter_upwards [S.ae_root_adjacency p hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    Measure.quasiMeasurePreserving_snd.ae hsets] with z hz ha hs hzp
  change adjacencyKernel W z.1 z.2 =
    (if PhysicalRepresentative.adjacency W m z.1 z.2 = true then 1 else 0) at ha
  by_cases hy : S.ρ z.2 = p.val
  · have hf : PhysicalRepresentative.adjacency W m z.1 z.2 = false :=
      Bool.eq_false_iff.mpr (fun he => (hs.mp ((hz hzp).mp he)) hy)
    simpa only [hf, Bool.false_eq_true, ite_false, hy, ite_true] using ha
  · have ht := (hz hzp).mpr (hs.mpr hy)
    simpa only [ht, ite_true, hy, ite_false] using ha
theorem no_lowerE2_universal_saturated_peak (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨hq.1, by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ Benchmark.e2_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ := hW.e2_gamma_floor hq' hdq hgap hglobal
  by_cases hnull : μ (S.universalPartnerHoleRegion r p) = 0
  · exact hpair.not_both_universal_e2 hW hq' hdq hgap hglobal
      (S.neutral_atom_adjacency r hW hd hgap hN)
      (S.partner_universal_of_hole_null r p hpair hW hd hgap hnull)
  have hholes : 0 < μ (S.universalPartnerHoleRegion r p) := bot_lt_iff_ne_bot.mpr hnull
  have hratio := S.saturated_ratio_ge_eight_twentyFifths r p hpair hW hd hgap hell.2
    hN hpeak hholes
  have hδ : 0 < 1 + m := by linarith only [hell.2]
  have hdef : 1 - m - 4 * (c - m * d) <
      (1 + m) * (9 * q / (2 * LowerE2Scalar.denominator q)) := by
    have href := LowerE2Scalar.deficit_eq_gap_mul_ratio hq.1.le
    rw [show LowerE2Scalar.multiplier q = -m by linarith only [hm]] at href
    nlinarith only [href, hgamma]
  have hupper : (1 - m - 4 * (c - m * d)) / (1 + m) < 2 / 7 :=
    ((div_lt_iff₀ hδ).mpr (by nlinarith only [hdef])).trans
      (LowerE2Scalar.ratio_lt_two_sevenths ⟨hq.1.le, by linarith only [hq.2]⟩)
  linarith only [hratio, hupper]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedLowerE2Exclusion
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem no_lowerE2_contact (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (hq : q ∈ Ioc (0 : ℝ) (1 / 10))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  obtain ⟨r, p, hpair, hpeak, _, hN, _⟩ :=
    S.exists_lowerE2_universal_saturated_peak hW hq hdq hgap hglobal
  exact S.no_lowerE2_universal_saturated_peak r p hpair hW hq hdq hgap hglobal hpeak hN
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2PrivateCovariance
section
noncomputable section
open MeasureTheory Set
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem covariance_scalar {A k D ν DK E Q : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hD : 0 < D) (hν : 0 < ν)
    (hDK : 0 < DK) (hDKbound : DK ≤ k * (A + k))
    (hE : k < E) (hQ : 0 ≤ Q)
    (hneg : Q + 2 * (DK / (A * k)) * A * E - 4 * ν * (DK / D) ^ 2 ≤ 0) :
    D ^ 2 < 2 * ν * k * (A + k) := by
  have hstep : (DK / (A * k)) * A * E ≤ 2 * ν * (DK / D) ^ 2 := by
    linarith
  have heqL : (DK / (A * k)) * A * E = (DK / k) * E := by
    field_simp
  have heqR : 2 * ν * (DK / D) ^ 2 =
      (DK / k) * (2 * ν * k * DK / D ^ 2) := by
    field_simp
  rw [heqL, heqR] at hstep
  have hbound : E ≤ 2 * ν * k * DK / D ^ 2 :=
    le_of_mul_le_mul_left hstep (div_pos hDK hk)
  have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
  have hupper : 2 * ν * k * DK / D ^ 2 ≤
      2 * ν * k * (k * (A + k)) / D ^ 2 := by
    gcongr
  have hstrict : k < 2 * ν * k * (k * (A + k)) / D ^ 2 :=
    hE.trans_le (hbound.trans hupper)
  have hdiv : 1 < 2 * ν * k * (A + k) / D ^ 2 := by
    have heq : 2 * ν * k * (k * (A + k)) / D ^ 2 =
        k * (2 * ν * k * (A + k) / D ^ 2) := by ring
    rw [heq] at hstrict
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hstrict) hk.le
  exact (one_lt_div hD2).mp hdiv
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem private_covariance_necessary
    (S : SelectedHighLowStructure W m) (i p : S.I)
    (K : Set Ω) (hK : MeasurableSet K)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hPI : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, (p.val : Ω → ℝ) x = 0)
    (hPK : ∀ᵐ x ∂μ.restrict K, (p.val : Ω → ℝ) x = 0)
    (hk : 0 < μ K) (D DK : ℝ)
    (hD : D = ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      Lp.const 2 μ (1 : ℝ) - S.normalizedHead p⟫)
    (hDpos : 0 < D)
    (hDI : ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      S.normalizedHead i - S.normalizedHead p⟫ = μ.real K)
    (hDK : DK = μ.real K * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 K hK - S.normalizedHead p⟫)
    (hDKpos : 0 < DK)
    (hDKupper : DK ≤ μ.real K * (μ.real {x | S.ρ x = i.val} + μ.real K))
    (hE : μ.real K < ∫ z in K, (i.val : Ω → ℝ) z ∂μ) :
    D ^ 2 < 2 * (2 * (c - m * d)) * μ.real K *
      (μ.real {x | S.ρ x = i.val} + μ.real K) := by
  let I := {x | S.ρ x = i.val}
  let A := μ.real I
  let k := μ.real K
  let a := S.normalizedHead i
  let b := S.normalizedHead p
  let z := KernelOperator.normalizedSetL2 (μ := μ) K hK
  let e := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W e
  let B := schurForm W m
  let ν := 2 * (c - m * d)
  let f := b - e
  let wI := A • (b - a)
  let wK := k • (b - z)
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne' (measure_ne_top μ I)
  have hk' : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  have hν : 0 < ν := (hW.strict_gap_structure hd hgap).stationary_pos
  have haa : B a a = 0 := S.schurForm_head_self i
  have hbb : B b b = 0 := S.schurForm_head_self p
  have hsym (x y : Lp ℝ 2 μ) : B x y = B y x := schurForm_symm x y
  have hbe : B e b = ν := S.schurForm_constant_head p hW
  have hee : B e e = ν := schurForm_constant_self hW
  have hba : B b a = 0 := by
    change ⟪shiftedOperator W m b, a⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant I hI
      (S.hfibers i.val i.property).2.1 p.val 0 hPI
  have hbz : B b z = 0 := by
    change ⟪shiftedOperator W m b, z⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant K hK hk p.val 0 hPK
  have haz : B a z = k⁻¹ * (∫ x in K, (i.val : Ω → ℝ) x ∂μ) := by
    change ⟪shiftedOperator W m a, z⟫ = _
    rw [S.operator_normalizedHead i, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner K hK i.val
  have hzz : 0 ≤ B z z := by
    change 0 ≤ B ((μ.real K)⁻¹ • indicatorVector K hK)
      ((μ.real K)⁻¹ • indicatorVector K hK)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (schurForm_indicator_nonnegative K hK hW))
  have heb : B b e = ν := (hsym b e).trans hbe
  have hea : B e a = ν := S.schurForm_constant_head i hW
  have hae : B a e = ν := (hsym a e).trans hea
  have hez : B e z = ν := by
    rw [schurForm_constant hW, KernelOperator.normalizedSetL2_integral K hK hk]
    ring
  have hab : B a b = 0 := (hsym a b).trans hba
  have hzb : B z b = 0 := (hsym z b).trans hbz
  have hff : B f f = -ν := by
    simp only [f, map_sub, LinearMap.sub_apply]
    rw [hbb, heb, hbe, hee]
    ring
  have hfwI : B f wI = 0 := by
    simp only [f, wI, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hba, hbe, hea]
    ring
  have hfwK : B f wK = 0 := by
    simp only [f, wK, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hbz, hbe, hez]
    ring
  have hwIwI : B wI wI = 0 := by
    simp only [wI, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hba, hab, haa]
    ring
  have hwIwK : B wI wK = A * (∫ x in K, (i.val : Ω → ℝ) x ∂μ) := by
    simp only [wI, wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hab, haz]
    field_simp [ne_of_gt hk']
    ring
  have hwKwK : B wK wK = k ^ 2 * B z z := by
    simp only [wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hzb]
    ring
  have heA : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral I hI (S.hfibers i.val i.property).2.1
  have heB : ⟪e, b⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers p.val p.property).2.1
  have heZ : ⟪e, z⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral K hK hk
  have heeInner : ⟪e, e⟫ = 1 := by
    change ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hfbound : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded _ _)
      Variation.constant_one_bounded
  have hwIbound : wI ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem A
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  have hwKbound : wK ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem k
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  let t := DK / (A * k)
  let ucoef := 2 * DK / D
  let v := wK + t • wI - ucoef • f
  have ht : t * (A * k) = DK := by
    dsimp [t]
    field_simp [ne_of_gt hA, ne_of_gt hk']
  have hu : ucoef * D = 2 * DK := by
    dsimp [ucoef]
    field_simp [ne_of_gt hDpos]
  have hvmean : (∫ x, v x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
      real_inner_smul_right]
    rw [heA, heB, heZ, heeInner]
    ring
  have hvbound : v ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      ((KernelOperator.boundedL2Submodule μ).add_mem hwKbound
        ((KernelOperator.boundedL2Submodule μ).smul_mem t hwIbound))
      ((KernelOperator.boundedL2Submodule μ).smul_mem ucoef hfbound)
  have hvdegree : ⟪g, v⟫ = 0 := by
    simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
      real_inner_smul_right]
    have hD' := hD
    have hDI' := hDI
    have hDK' := hDK
    change D = ⟪g, e - b⟫ at hD'
    change ⟪g, a - b⟫ = k at hDI'
    change DK = k * ⟪g, z - b⟫ at hDK'
    rw [inner_sub_right] at hD' hDI' hDK'
    have h0 : k * (⟪g, b⟫ - ⟪g, z⟫) = -DK := by linarith only [hDK']
    have h1 : A * (⟪g, b⟫ - ⟪g, a⟫) = -(A * k) := by
      calc
        _ = -(A * (⟪g, a⟫ - ⟪g, b⟫)) := by ring
        _ = _ := by rw [hDI']
    have h2 : ⟪g, b⟫ - ⟪g, e⟫ = -D := by linarith only [hD']
    rw [h0, h1, h2]
    linarith only [ht, hu]
  have hQ : B v v ≤ 0 :=
    hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
      v hvbound hvmean hvdegree
  have hwKwI : B wK wI = B wI wK := hsym wK wI
  have hwIf : B wI f = 0 := (hsym wI f).trans hfwI
  have hwKf : B wK f = 0 := (hsym wK f).trans hfwK
  have hQexp : B v v = k ^ 2 * B z z +
      2 * t * A * (∫ x in K, (i.val : Ω → ℝ) x ∂μ) - ucoef ^ 2 * ν := by
    simp only [v, map_sub, map_add, map_smul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hwKwK, hwIwK, hwKwI, hwIwI, hfwI, hfwK, hwIf, hwKf, hff, hwIwK]
    ring
  have hQ0 : 0 ≤ k ^ 2 * B z z := mul_nonneg (sq_nonneg _) hzz
  have hneg : k ^ 2 * B z z +
      2 * (DK / (A * k)) * A * (∫ x in K, (i.val : Ω → ℝ) x ∂μ) -
        4 * ν * (DK / D) ^ 2 ≤ 0 := by
    calc
      _ = B v v := by
        rw [hQexp]
        dsimp only [t, ucoef]
        ring
      _ ≤ 0 := hQ
  have hscalar := covariance_scalar hA hk' hDpos hν hDKpos
    (show DK ≤ k * (A + k) from hDKupper) hE hQ0 hneg
  simpa only [A, k, ν, I] using hscalar
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2PrivateCovarianceGeometry
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem wholeRowDegree_eq_rootNeighborhood
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
private theorem ae_private_second_root_off_first
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_whole_row_zero_off_root
    (S : SelectedHighLowStructure W m) (r : S.I)
    (T : Set Ω)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hoff : ∀ᵐ x ∂μ.restrict T, x ∉ S.rootNeighborhood r) :
    ∀ᵐ x ∂μ.restrict T, (r.val : Ω → ℝ) x = 0 := by
  filter_upwards [hoff, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
    ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
  exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
private theorem ae_private_second_row_zero_first
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, (p.val : Ω → ℝ) x = 0 :=
  S.ae_whole_row_zero_off_root p _ hW
    (S.ae_private_second_root_off_first i p hW hd hgap hprivate)
private theorem private_wholeRowDegrees
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let E := I ∪ P
    let K := Eᶜ \ S.rootNeighborhood p
    wholeRowDegree i.val = 1 - μ.real I - μ.real P ∧
      wholeRowDegree p.val = 1 - μ.real I - μ.real P - μ.real K := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let N := S.rootNeighborhood p
  let K := Eᶜ \ N
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood p
  have hK : MeasurableSet K := hE.compl.diff hN
  have hdis : Disjoint I P := disjoint_left.mpr (fun _ hi hp =>
    hip (Subtype.ext (hi.symm.trans hp)))
  have hNi : S.rootNeighborhood i =ᵐ[μ] Eᶜ :=
    (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate).mono
      (fun _ hx => (by simpa only [E, I, P, mem_compl_iff, mem_union,
        mem_ofPred_eq, not_or] using hx))
  have hNpI := S.ae_private_second_root_off_first i p hW hd hgap hprivate
  have hNpE : ∀ᵐ x ∂μ, x ∈ N → x ∉ E := by
    filter_upwards [(ae_restrict_iff' hI).mp hNpI] with x hx hn he
    rcases he with hi | hp
    · exact hx hi hn
    · exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint p) hp hn
  have hclip : N =ᵐ[μ] Eᶜ ∩ N := by
    filter_upwards [hNpE] with x hx
    exact ⟨(fun hn => ⟨hx hn, hn⟩), And.right⟩
  have hunion : Eᶜ = (Eᶜ ∩ N) ∪ K := by
    ext x
    simp only [K, mem_compl_iff, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdis' : Disjoint (Eᶜ ∩ N) K := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hEreal : μ.real Eᶜ = 1 - μ.real I - μ.real P := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    ring
  have hNreal : μ.real N = 1 - μ.real I - μ.real P - μ.real K := by
    have hpart : μ.real Eᶜ = μ.real (Eᶜ ∩ N) + μ.real K := by
      calc
        μ.real Eᶜ = μ.real ((Eᶜ ∩ N) ∪ K) := congrArg μ.real hunion
        _ = μ.real (Eᶜ ∩ N) + μ.real K :=
          measureReal_union hdis' hK (measure_ne_top μ _) (measure_ne_top μ _)
    rw [← measureReal_congr hclip] at hpart
    linarith [hEreal]
  constructor
  · rw [S.wholeRowDegree_eq_rootNeighborhood i, measureReal_congr hNi]
    exact hEreal
  · rw [S.wholeRowDegree_eq_rootNeighborhood p]
    exact hNreal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_normalizedHead
    (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.normalizedHead r⟫ =
      wholeRowDegree r.val := by
  rw [real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers r.val r.property).2.1 _ _
    (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_one {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      2 * d := by
  rw [← weighted_adjacency_eq, weightedPairIntegral_one]
  have hdW := hW.density_eq
  unfold density at hdW
  change (∫ q, adjacencyKernel W q.1 q.2 ∂μ.prod μ) / 2 = d at hdW
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_zero_rect_of_row_zero
    (S : SelectedHighLowStructure W m) (p : S.I)
    (T : Set Ω)
    (hzero : ∀ᵐ x ∂μ.restrict T, (p.val : Ω → ℝ) x = 0) :
    ∀ᵐ q ∂(μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T),
      shiftedKernel W m q.1 q.2 = 0 := by
  have hle : (μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle (S.ae_kernel_eq_fiber_row p.val p.property),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (S.hfibers p.val p.property).1),
    Measure.quasiMeasurePreserving_snd.ae hzero] with q hrow hp hz
  exact (hrow hp).trans hz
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
private theorem ae_private_second_low
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = p.val}, x ∈ S.L := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hI := (S.hfibers i.val i.property).1
  have hP := (S.hfibers p.val p.property).1
  have hNi := S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate
  have hiOff : ∀ᵐ x ∂μ.restrict P, x ∉ S.rootNeighborhood i := by
    filter_upwards [ae_restrict_of_ae hNi, ae_restrict_mem hP] with x hx hp hn
    exact (hx.mp hn).2 hp
  have hirowP := S.ae_whole_row_zero_off_root i P hW hiOff
  have hzero := S.ae_zero_rect_of_row_zero i P hirowP
  have hle : (μ.restrict I).prod (μ.restrict P) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hprod : ∀ᵐ q ∂(μ.restrict I).prod (μ.restrict P), q.2 ∈ S.L := by
    filter_upwards [hzero, ae_mono hle S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_fst.ae hhigh]
      with q hz hrel hi hp hhi
    have hneq : S.ρ q.1 ≠ S.ρ q.2 := by
      intro he
      exact hip (Subtype.ext (hi.symm.trans (he.trans hp)))
    rcases hrel ⟨hz, hneq⟩ with h | h
    · exact h.2.1
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hhi h.2.1)
  obtain ⟨x, _, hsec⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne'
    ((Measure.ae_ae_of_ae_prod hprod).and (ae_restrict_mem hI))
  exact hsec.1
theorem ae_private_hole_high
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p), x ∈ S.H := by
  let P := {x | S.ρ x = p.val}
  let K := ({x | S.ρ x = i.val} ∪ P)ᶜ \ S.rootNeighborhood p
  have hP := (S.hfibers p.val p.property).1
  have hPpos := (S.hfibers p.val p.property).2.1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union hP).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hlow := S.ae_private_second_low i p hip hW hd hgap hhigh hprivate
  have hOff : ∀ᵐ x ∂μ.restrict K, x ∉ S.rootNeighborhood p :=
    (ae_restrict_mem hK).mono (fun _ hx => hx.2)
  have hpzero := S.ae_whole_row_zero_off_root p K hW hOff
  have hzero := S.ae_zero_rect_of_row_zero p K hpzero
  have hle : (μ.restrict P).prod (μ.restrict K) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hprod : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict K), q.2 ∈ S.H := by
    filter_upwards [hzero, ae_mono hle S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK),
      Measure.quasiMeasurePreserving_fst.ae hlow]
      with q hz hrel hp hk hLp
    have hneq : S.ρ q.1 ≠ S.ρ q.2 := by
      intro he
      exact hk.1 (Or.inr (he.symm.trans hp))
    rcases hrel ⟨hz, hneq⟩ with h | h
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 h.1 hLp)
    · exact h.1
  obtain ⟨x, _, hsec⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hPpos.ne' ((Measure.ae_ae_of_ae_prod hprod).and (ae_restrict_mem hP))
  exact hsec.1
private theorem private_hole_degree_gt_second
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p)) :
    let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.normalizedHead p⟫ <
      ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
        KernelOperator.normalizedSetL2 K ((S.hfibers i.val i.property).1.union
          (S.hfibers p.val p.property).1 |>.compl.diff
            (S.measurableSet_rootNeighborhood p))⟫ := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let K := Eᶜ \ S.rootNeighborhood p
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hP := (S.hfibers p.val p.property).1
  have hPpos := (S.hfibers p.val p.property).2.1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union hP).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hhighK := S.ae_private_hole_high i p hip hW hd hgap hhigh hprivate
  have hOff : ∀ᵐ x ∂μ.restrict K, x ∉ S.rootNeighborhood p :=
    (ae_restrict_mem hK).mono (fun _ hx => hx.2)
  have hpzero := S.ae_whole_row_zero_off_root p K hW hOff
  have hzero := S.ae_zero_rect_of_row_zero p K hpzero
  have hle : (μ.restrict P).prod (μ.restrict K) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have horder : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict K), g q.1 < g q.2 := by
    filter_upwards [hzero, ae_mono hle S.hrelation,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK),
      Measure.quasiMeasurePreserving_snd.ae hhighK]
      with q hz hrel hp hk' hHk
    have hneq : S.ρ q.1 ≠ S.ρ q.2 := by
      intro he
      exact hk'.1 (Or.inr (he.symm.trans hp))
    rcases hrel ⟨hz, hneq⟩ with h | h
    · exact False.elim (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hHk h.2.1)
    · exact h.2.2
  have hsec := Measure.ae_ae_of_ae_prod horder
  have hlt : ∀ᵐ x ∂μ.restrict P,
      g x < ⟪g, KernelOperator.normalizedSetL2 K hK⟫ :=
    hsec.mono (fun x hx =>
      KernelOperator.normalizedSetL2_inner_gt_of_ae_gt K hK hk g (g x) hx)
  exact KernelOperator.normalizedSetL2_inner_lt_of_ae_lt P hP hPpos g _ hlt
private theorem private_hole_degree_le_one_sub_second_mass
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p)) :
    let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 K ((S.hfibers i.val i.property).1.union
        (S.hfibers p.val p.property).1 |>.compl.diff
          (S.measurableSet_rootNeighborhood p))⟫ ≤
        1 - μ.real {x | S.ρ x = p.val} := by
  let P := {x | S.ρ x = p.val}
  let K := ({x | S.ρ x = i.val} ∪ P)ᶜ \ S.rootNeighborhood p
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hP := (S.hfibers p.val p.property).1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union hP).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hOff : ∀ᵐ x ∂μ.restrict K, x ∉ S.rootNeighborhood p :=
    (ae_restrict_mem hK).mono (fun _ hx => hx.2)
  have hpzero := S.ae_whole_row_zero_off_root p K hW hOff
  have hzero := S.ae_zero_rect_of_row_zero p K hpzero
  have hAdjPK : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict K),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict P).prod (μ.restrict K) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hzero,
      ae_mono hle (hW.strict_gap_structure hd hgap).strict_support] with q hz hs
    change adjacencyKernel W q.1 q.2 =
      (if 0 < shiftedKernel W m q.1 q.2 then 1 else 0) at hs
    rw [hz] at hs
    simpa only [lt_irrefl, ↓reduceIte] using hs
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict K) (ν := μ.restrict P)).quasiMeasurePreserving
  have hAdjKP : ∀ᵐ q ∂(μ.restrict K).prod (μ.restrict P),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict K).prod (μ.restrict P) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hswap.ae hAdjPK, ae_mono hle (adjacencyKernel_symm W)]
      with q hz hs
    change adjacencyKernel W q.2 q.1 = 0 at hz
    exact hs.trans hz
  have hsec := Measure.ae_ae_of_ae_prod hAdjKP
  have hbound : ∀ᵐ x ∂μ.restrict K, g x ≤ 1 - μ.real P := by
    filter_upwards [hsec,
      ae_restrict_of_ae (KernelOperator.onL2_coe (adjacencyKernel W)
        (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
        (Lp.const 2 μ (1 : ℝ)))] with x hx hg
    have hzeroP := (ae_restrict_iff' hP).mp hx
    have hpoint : ∀ᵐ y ∂μ,
        adjacencyKernel W x y ≤ 1 - P.indicator (fun _ => (1 : ℝ)) y := by
      filter_upwards [hzeroP] with y hy
      by_cases hp : y ∈ P
      · rw [hy hp, indicator_of_mem hp]
        norm_num
      · simp only [indicator_of_notMem hp, sub_zero]
        exact (adjacency_moment_mem W (x, y)).2
    have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
      ((W.stronglyMeasurable_moment
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => by
        change ‖W.moment CappedColor.adjacency (x, y)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, y)).1]
        exact (adjacency_moment_mem W (x, y)).2))
    have hiP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator hP
    have hle' := integral_mono_ae hi ((integrable_const 1).sub hiP) hpoint
    change (∫ y, adjacencyKernel W x y ∂μ) ≤
      ∫ y, (1 : ℝ) - P.indicator (fun _ => (1 : ℝ)) y ∂μ at hle'
    rw [integral_sub (integrable_const 1) hiP, integral_const, probReal_univ,
      one_smul] at hle'
    have hiPeq : (∫ y, P.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real P :=
      integral_indicator_one hP
    rw [hiPeq] at hle'
    have hgeq : g x = ∫ y, adjacencyKernel W x y ∂μ := by
      change g x = KernelOperator.applyKernel (adjacencyKernel W)
        (Lp.const 2 μ (1 : ℝ)) x at hg
      rw [hg, KernelOperator.applyKernel]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
      simp only [hy, Function.const_apply, mul_one]
    rw [hgeq]
    exact hle'
  exact normalizedSetL2_inner_le_of_ae_le K hK hk g _ hbound
theorem private_covariance_of_private_hole
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hnA : 1 - 2 * d < μ.real {x | S.ρ x = i.val})
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p))
    (hE : μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) <
      ∫ z in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p), (i.val : Ω → ℝ) z ∂μ) :
    let A := μ.real {x | S.ρ x = i.val}
    let b := μ.real {x | S.ρ x = p.val}
    let k := μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p)
    (A + b + k - (1 - 2 * d)) ^ 2 < 2 * (2 * (c - m * d)) * k * (A + k) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let b := μ.real P
  let k := μ.real K
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)
  let z := KernelOperator.normalizedSetL2 (μ := μ) K hK
  have hkreal : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  have hdegrees := S.private_wholeRowDegrees i p hip hW hd hgap hprivate
  have hdegI : wholeRowDegree i.val = 1 - A - b := hdegrees.1
  have hdegP : wholeRowDegree p.val = 1 - A - b - k := hdegrees.2
  have hgi : ⟪g, S.normalizedHead i⟫ = wholeRowDegree i.val :=
    S.adjacency_inner_normalizedHead i
  have hgp : ⟪g, S.normalizedHead p⟫ = wholeRowDegree p.val :=
    S.adjacency_inner_normalizedHead p
  have hge : ⟪g, Lp.const 2 μ (1 : ℝ)⟫ = 2 * d :=
    adjacency_inner_one hW
  have hgt : ⟪g, S.normalizedHead p⟫ < ⟪g, z⟫ :=
    S.private_hole_degree_gt_second i p hip hW hd hgap hhigh hprivate hk
  have hupper : ⟪g, z⟫ ≤ 1 - b :=
    S.private_hole_degree_le_one_sub_second_mass i p hW hd hgap hk
  have hPI := S.ae_private_second_row_zero_first i p hW hd hgap hprivate
  have hPK : ∀ᵐ x ∂μ.restrict K, (p.val : Ω → ℝ) x = 0 :=
    S.ae_whole_row_zero_off_root p K hW
      ((ae_restrict_mem hK).mono (fun _ hx => hx.2))
  let D := A + b + k - (1 - 2 * d)
  let DK := k * ⟪g, z - S.normalizedHead p⟫
  have hD : D = ⟪g, Lp.const 2 μ (1 : ℝ) - S.normalizedHead p⟫ := by
    rw [inner_sub_right, hge, hgp, hdegP]
    dsimp [D]
    ring
  have hDpos : 0 < D := by
    have hb0 : 0 ≤ b := measureReal_nonneg
    dsimp [D]
    linarith [hnA, hkreal]
  have hDI : ⟪g, S.normalizedHead i - S.normalizedHead p⟫ = k := by
    rw [inner_sub_right, hgi, hgp, hdegI, hdegP]
    ring
  have hDKpos : 0 < DK := by
    dsimp [DK]
    rw [inner_sub_right]
    exact mul_pos hkreal (sub_pos.mpr hgt)
  have hDKupper : DK ≤ k * (A + k) := by
    have hdiff : ⟪g, z - S.normalizedHead p⟫ ≤ A + k := by
      rw [inner_sub_right, hgp, hdegP]
      linarith [hupper]
    exact mul_le_mul_of_nonneg_left hdiff hkreal.le
  have hcov := S.private_covariance_necessary i p K hK hW hd hgap
    hPI hPK hk D DK hD hDpos hDI rfl hDKpos hDKupper hE
  simpa only [D, A, b, k, I, P, K] using hcov
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2PrivateCovariance
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical RealInnerProductSpace
namespace Erdos1017.MiddleE2PrivateScalar
theorem curvature_schur {A k D ν C DK E Q : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hν : 0 < ν) (hC : 0 < C)
    (hDK : DK ≤ k * (A + k)) (hE : k < E) (hQ : 0 ≤ Q)
    (hall : ∀ y w : ℝ, Q + 2 * y * A * E - w ^ 2 * ν ≤
      C * (DK + y * A * k + w * D) ^ 2) :
    D ^ 2 < ν * (2 * k * (A + k) - 1 / C) := by
  by_contra hneg
  have hneg' : ν * (2 * k * (A + k) - 1 / C) ≤ D ^ 2 := le_of_not_gt hneg
  have hΔ : 0 < ν + C * D ^ 2 := by positivity
  have hEpos : 0 < E := hk.trans hE
  have hCν : 0 < C * ν * k := by positivity
  have hcap : 2 * C * ν * k * (A + k) ≤ ν + C * D ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hneg' hC.le
    have heq : C * (ν * (2 * k * (A + k) - 1 / C)) = 2 * C * ν * k * (A + k) - ν := by
      field_simp
    linarith
  obtain ⟨l, hl⟩ : ∃ l, l = E * (ν + C * D ^ 2) / (C * ν * k) := ⟨_, rfl⟩
  have hkey := hall ((l - DK) / (A * k)) (-(C * l * D / (ν + C * D ^ 2)))
  have h1 : DK + (l - DK) / (A * k) * A * k + -(C * l * D / (ν + C * D ^ 2)) * D =
      l * ν / (ν + C * D ^ 2) := by
    field_simp
    ring
  have h2 : 2 * ((l - DK) / (A * k)) * A * E = 2 * E * (l - DK) / k := by
    field_simp
  have h3 : C * (l * ν / (ν + C * D ^ 2)) ^ 2 +
      (-(C * l * D / (ν + C * D ^ 2))) ^ 2 * ν = l * E / k := by
    rw [hl]
    field_simp
  rw [h1, h2] at hkey
  have hstep : 2 * E * (l - DK) / k ≤ l * E / k := by linarith
  have hl2 : l ≤ 2 * DK := by
    have h := mul_le_mul_of_nonneg_right hstep hk.le
    field_simp at h
    linarith
  have hEΔ : E * (ν + C * D ^ 2) ≤ 2 * DK * (C * ν * k) := by
    have h := mul_le_mul_of_nonneg_right hl2 hCν.le
    rw [hl, div_mul_cancel₀ _ hCν.ne'] at h
    exact h
  have hDKC : 2 * DK * (C * ν * k) ≤ k * (2 * C * ν * k * (A + k)) := by
    have h := mul_le_mul_of_nonneg_right hDK (show 0 ≤ 2 * (C * ν * k) by positivity)
    nlinarith
  have hfinal : E * (ν + C * D ^ 2) ≤ k * (ν + C * D ^ 2) :=
    hEΔ.trans (hDKC.trans (mul_le_mul_of_nonneg_left hcap hk.le))
  have := le_of_mul_le_mul_right hfinal hΔ
  linarith
end Erdos1017.MiddleE2PrivateScalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem wholeRowDegree_eq_rootNeighborhood_local2
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
private theorem ae_private_second_root_off_first_local2
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_whole_row_zero_off_root_local2
    (S : SelectedHighLowStructure W m) (r : S.I)
    (T : Set Ω)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hoff : ∀ᵐ x ∂μ.restrict T, x ∉ S.rootNeighborhood r) :
    ∀ᵐ x ∂μ.restrict T, (r.val : Ω → ℝ) x = 0 := by
  filter_upwards [hoff, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
    ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
  exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
theorem private_wholeRowDegrees_sector
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    wholeRowDegree i.val = 1 - μ.real {x | S.ρ x = i.val} - μ.real {x | S.ρ x = p.val} ∧
      μ.real (S.rootNeighborhood p) = 1 - μ.real {x | S.ρ x = i.val} -
        μ.real {x | S.ρ x = p.val} -
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let N := S.rootNeighborhood p
  let K := Eᶜ \ N
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hK : MeasurableSet K := hE.compl.diff (S.measurableSet_rootNeighborhood p)
  have hdis : Disjoint I P := disjoint_left.mpr (fun _ hi hp =>
    hip (Subtype.ext (hi.symm.trans hp)))
  have hNi : S.rootNeighborhood i =ᵐ[μ] Eᶜ :=
    (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate).mono
      (fun _ hx => (by simpa only [E, I, P, mem_compl_iff, mem_union,
        mem_ofPred_eq, not_or] using hx))
  have hNpI := S.ae_private_second_root_off_first i p hW hd hgap hprivate
  have hNpE : ∀ᵐ x ∂μ, x ∈ N → x ∉ E := by
    filter_upwards [(ae_restrict_iff' hI).mp hNpI] with x hx hn he
    rcases he with hi | hp
    · exact hx hi hn
    · exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint p) hp hn
  have hclip : N =ᵐ[μ] Eᶜ ∩ N := by
    filter_upwards [hNpE] with x hx
    exact ⟨(fun hn => ⟨hx hn, hn⟩), And.right⟩
  have hunion : Eᶜ = (Eᶜ ∩ N) ∪ K := by
    ext x
    simp only [K, mem_compl_iff, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdis' : Disjoint (Eᶜ ∩ N) K := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hEreal : μ.real Eᶜ = 1 - μ.real I - μ.real P := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    ring
  have hNreal : μ.real N = 1 - μ.real I - μ.real P - μ.real K := by
    have hpart : μ.real Eᶜ = μ.real (Eᶜ ∩ N) + μ.real K := by
      calc
        μ.real Eᶜ = μ.real ((Eᶜ ∩ N) ∪ K) := congrArg μ.real hunion
        _ = μ.real (Eᶜ ∩ N) + μ.real K :=
          measureReal_union hdis' hK (measure_ne_top μ _) (measure_ne_top μ _)
    rw [← measureReal_congr hclip] at hpart
    linarith [hEreal]
  constructor
  · rw [S.wholeRowDegree_eq_rootNeighborhood i, measureReal_congr hNi]
    exact hEreal
  · exact hNreal
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_normalizedHead_local2
    (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.normalizedHead r⟫ =
      wholeRowDegree r.val := by
  rw [real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers r.val r.property).2.1 _ _
    (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_one_local2 {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      2 * d := by
  rw [← weighted_adjacency_eq, weightedPairIntegral_one]
  have hdW := hW.density_eq
  unfold density at hdW
  change (∫ q, adjacencyKernel W q.1 q.2 ∂μ.prod μ) / 2 = d at hdW
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem normalizedSetL2_inner_le_of_ae_le_local2 (s : Set Ω)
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
private theorem ae_zero_rect_of_row_zero_local2
    (S : SelectedHighLowStructure W m) (p : S.I)
    (T : Set Ω)
    (hzero : ∀ᵐ x ∂μ.restrict T, (p.val : Ω → ℝ) x = 0) :
    ∀ᵐ q ∂(μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T),
      shiftedKernel W m q.1 q.2 = 0 := by
  have hle : (μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle (S.ae_kernel_eq_fiber_row p.val p.property),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (S.hfibers p.val p.property).1),
    Measure.quasiMeasurePreserving_snd.ae hzero] with q hrow hp hz
  exact (hrow hp).trans hz
private theorem private_hole_degree_le_one_sub_second_mass_local2
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p)) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) ((S.hfibers i.val i.property).1.union
        (S.hfibers p.val p.property).1 |>.compl.diff
          (S.measurableSet_rootNeighborhood p))⟫ ≤
        1 - μ.real {x | S.ρ x = p.val} := by
  let P := {x | S.ρ x = p.val}
  let K := ({x | S.ρ x = i.val} ∪ P)ᶜ \ S.rootNeighborhood p
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hP := (S.hfibers p.val p.property).1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union hP).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hOff : ∀ᵐ x ∂μ.restrict K, x ∉ S.rootNeighborhood p :=
    (ae_restrict_mem hK).mono (fun _ hx => hx.2)
  have hpzero := S.ae_whole_row_zero_off_root p K hW hOff
  have hzero := S.ae_zero_rect_of_row_zero p K hpzero
  have hAdjPK : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict K),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict P).prod (μ.restrict K) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hzero,
      ae_mono hle (hW.strict_gap_structure hd hgap).strict_support] with q hz hs
    change adjacencyKernel W q.1 q.2 =
      (if 0 < shiftedKernel W m q.1 q.2 then 1 else 0) at hs
    rw [hz] at hs
    simpa only [lt_irrefl, ↓reduceIte] using hs
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict K) (ν := μ.restrict P)).quasiMeasurePreserving
  have hAdjKP : ∀ᵐ q ∂(μ.restrict K).prod (μ.restrict P),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict K).prod (μ.restrict P) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hswap.ae hAdjPK, ae_mono hle (adjacencyKernel_symm W)]
      with q hz hs
    change adjacencyKernel W q.2 q.1 = 0 at hz
    exact hs.trans hz
  have hsec := Measure.ae_ae_of_ae_prod hAdjKP
  have hbound : ∀ᵐ x ∂μ.restrict K, g x ≤ 1 - μ.real P := by
    filter_upwards [hsec,
      ae_restrict_of_ae (KernelOperator.onL2_coe (adjacencyKernel W)
        (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
        (Lp.const 2 μ (1 : ℝ)))] with x hx hg
    have hzeroP := (ae_restrict_iff' hP).mp hx
    have hpoint : ∀ᵐ y ∂μ,
        adjacencyKernel W x y ≤ 1 - P.indicator (fun _ => (1 : ℝ)) y := by
      filter_upwards [hzeroP] with y hy
      by_cases hp : y ∈ P
      · rw [hy hp, indicator_of_mem hp]
        norm_num
      · simp only [indicator_of_notMem hp, sub_zero]
        exact (adjacency_moment_mem W (x, y)).2
    have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
      ((W.stronglyMeasurable_moment
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => by
        change ‖W.moment CappedColor.adjacency (x, y)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, y)).1]
        exact (adjacency_moment_mem W (x, y)).2))
    have hiP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator hP
    have hle' := integral_mono_ae hi ((integrable_const 1).sub hiP) hpoint
    change (∫ y, adjacencyKernel W x y ∂μ) ≤
      ∫ y, (1 : ℝ) - P.indicator (fun _ => (1 : ℝ)) y ∂μ at hle'
    rw [integral_sub (integrable_const 1) hiP, integral_const, probReal_univ,
      one_smul] at hle'
    have hiPeq : (∫ y, P.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real P :=
      integral_indicator_one hP
    rw [hiPeq] at hle'
    have hgeq : g x = ∫ y, adjacencyKernel W x y ∂μ := by
      change g x = KernelOperator.applyKernel (adjacencyKernel W)
        (Lp.const 2 μ (1 : ℝ)) x at hg
      rw [hg, KernelOperator.applyKernel]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
      simp only [hy, Function.const_apply, mul_one]
    rw [hgeq]
    exact hle'
  exact normalizedSetL2_inner_le_of_ae_le_local2 K hK hk g _ hbound
theorem private_curvature_covariance
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c C : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hC : 0 < C)
    (hcurv : ∀ f : Lp ℝ 2 μ, f ∈ KernelOperator.boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 →
      ⟪shiftedOperator W m f, f⟫ ≤ C * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p))
    (hE : μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) <
      ∫ z in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p), (i.val : Ω → ℝ) z ∂μ) :
    (μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val} +
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) -
        (1 - 2 * d)) ^ 2 <
      2 * (c - m * d) *
        (2 * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) *
          (μ.real {x | S.ρ x = i.val} +
            μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)) -
          1 / C) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)
  let A := μ.real I
  let b := μ.real P
  let k := μ.real K
  let a := S.normalizedHead i
  let bh := S.normalizedHead p
  let z := KernelOperator.normalizedSetL2 (μ := μ) K hK
  let e := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W e
  let B := schurForm W m
  let ν := 2 * (c - m * d)
  let E := ∫ x in K, (i.val : Ω → ℝ) x ∂μ
  let f := bh - e
  let wI := A • (bh - a)
  let wK := k • (bh - z)
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ I)
  have hk' : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  have hν : 0 < ν := (hW.strict_gap_structure hd hgap).stationary_pos
  have hdegrees := S.private_wholeRowDegrees_sector i p hip hW hd hgap hprivate
  have hdegI : wholeRowDegree i.val = 1 - A - b := hdegrees.1
  have hdegP : wholeRowDegree p.val = 1 - A - b - k := by
    rw [S.wholeRowDegree_eq_rootNeighborhood p]
    exact hdegrees.2
  have hgi : ⟪g, a⟫ = wholeRowDegree i.val := S.adjacency_inner_normalizedHead i
  have hgp : ⟪g, bh⟫ = wholeRowDegree p.val := S.adjacency_inner_normalizedHead p
  have hge : ⟪g, e⟫ = 2 * d := adjacency_inner_one_local2 hW
  have hupper : ⟪g, z⟫ ≤ 1 - b :=
    S.private_hole_degree_le_one_sub_second_mass i p hW hd hgap hk
  have hPI : ∀ᵐ x ∂μ.restrict I, (p.val : Ω → ℝ) x = 0 :=
    S.ae_whole_row_zero_off_root p I hW
      (S.ae_private_second_root_off_first i p hW hd hgap hprivate)
  have hPK : ∀ᵐ x ∂μ.restrict K, (p.val : Ω → ℝ) x = 0 :=
    S.ae_whole_row_zero_off_root p K hW
      ((ae_restrict_mem hK).mono (fun _ hx => hx.2))
  let D := A + b + k - (1 - 2 * d)
  let DK := k * (⟪g, z⟫ - ⟪g, bh⟫)
  have hDKupper : DK ≤ k * (A + k) := by
    have hdiff : ⟪g, z⟫ - ⟪g, bh⟫ ≤ A + k := by
      rw [hgp, hdegP]
      linarith [hupper]
    exact mul_le_mul_of_nonneg_left hdiff hk'.le
  have haa : B a a = 0 := S.schurForm_head_self i
  have hbb : B bh bh = 0 := S.schurForm_head_self p
  have hsym (x y : Lp ℝ 2 μ) : B x y = B y x := schurForm_symm x y
  have hbe : B e bh = ν := S.schurForm_constant_head p hW
  have hee : B e e = ν := schurForm_constant_self hW
  have hba : B bh a = 0 := by
    change ⟪shiftedOperator W m bh, a⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant I hI
      (S.hfibers i.val i.property).2.1 p.val 0 hPI
  have hbz : B bh z = 0 := by
    change ⟪shiftedOperator W m bh, z⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant K hK hk p.val 0 hPK
  have haz : B a z = k⁻¹ * E := by
    change ⟪shiftedOperator W m a, z⟫ = _
    rw [S.operator_normalizedHead i, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner K hK i.val
  have hzz : 0 ≤ B z z := by
    change 0 ≤ B ((μ.real K)⁻¹ • indicatorVector K hK)
      ((μ.real K)⁻¹ • indicatorVector K hK)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (schurForm_indicator_nonnegative K hK hW))
  have heb : B bh e = ν := (hsym bh e).trans hbe
  have hea : B e a = ν := S.schurForm_constant_head i hW
  have hez : B e z = ν := by
    rw [schurForm_constant hW, KernelOperator.normalizedSetL2_integral K hK hk]
    ring
  have hab : B a bh = 0 := (hsym a bh).trans hba
  have hzb : B z bh = 0 := (hsym z bh).trans hbz
  have hff : B f f = -ν := by
    simp only [f, map_sub, LinearMap.sub_apply]
    rw [hbb, heb, hbe, hee]
    ring
  have hfwI : B f wI = 0 := by
    simp only [f, wI, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hba, hbe, hea]
    ring
  have hfwK : B f wK = 0 := by
    simp only [f, wK, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hbz, hbe, hez]
    ring
  have hwIwI : B wI wI = 0 := by
    simp only [wI, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hba, hab, haa]
    ring
  have hwIwK : B wI wK = A * E := by
    simp only [wI, wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hab, haz]
    field_simp [ne_of_gt hk']
    ring
  have hwKwK : B wK wK = k ^ 2 * B z z := by
    simp only [wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hzb]
    ring
  have heA : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral I hI (S.hfibers i.val i.property).2.1
  have heB : ⟪e, bh⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers p.val p.property).2.1
  have heZ : ⟪e, z⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral K hK hk
  have heeInner : ⟪e, e⟫ = 1 := by
    change ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hfbound : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded _ _)
      Variation.constant_one_bounded
  have hwIbound : wI ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem A
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  have hwKbound : wK ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem k
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  have hall : ∀ y w : ℝ, k ^ 2 * B z z + 2 * y * A * E - w ^ 2 * ν ≤
      C * (DK + y * A * k + w * D) ^ 2 := by
    intro y w
    let v := wK + y • wI + w • f
    have hvmean : (∫ x, v x ∂μ) = 0 := by
      rw [← KernelOperator.inner_constant_one]
      simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
        real_inner_smul_right]
      rw [heA, heB, heZ, heeInner]
      ring
    have hvbound : v ∈ KernelOperator.boundedL2Submodule μ :=
      (KernelOperator.boundedL2Submodule μ).add_mem
        ((KernelOperator.boundedL2Submodule μ).add_mem hwKbound
          ((KernelOperator.boundedL2Submodule μ).smul_mem y hwIbound))
        ((KernelOperator.boundedL2Submodule μ).smul_mem w hfbound)
    have hvdegree : ⟪g, v⟫ = -(DK + y * A * k + w * D) := by
      simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
        real_inner_smul_right]
      have hgai : ⟪g, a⟫ = ⟪g, bh⟫ + k := by
        rw [hgi, hgp, hdegI, hdegP]
        ring
      have hgee : ⟪g, e⟫ = ⟪g, bh⟫ + D := by
        rw [hge, hgp, hdegP]
        ring
      rw [hgai, hgee]
      ring
    have hQ := hcurv v hvbound hvmean
    change B v v ≤ C * ⟪g, v⟫ ^ 2 at hQ
    have hwKwI : B wK wI = B wI wK := hsym wK wI
    have hwIf : B wI f = 0 := (hsym wI f).trans hfwI
    have hwKf : B wK f = 0 := (hsym wK f).trans hfwK
    have hQexp : B v v = k ^ 2 * B z z + 2 * y * A * E - w ^ 2 * ν := by
      simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hwKwK, hwIwK, hwKwI, hwIwI, hfwI, hfwK, hwIf, hwKf, hff, hwIwK]
      ring
    rw [hQexp, hvdegree] at hQ
    simpa only [neg_sq] using hQ
  have hscalar := MiddleE2PrivateScalar.curvature_schur hA hk' hν hC hDKupper hE
    (mul_nonneg (sq_nonneg k) hzz) hall
  simpa only [D, A, b, k, I, P, K, ν] using hscalar
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddlePrivateSoleSourceScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddlePrivateSoleSourceScalar
open LowerE2Scalar
theorem multiplier_ge {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    9 / 11 ≤ multiplier q := by
  unfold multiplier
  rw [le_div_iff₀ (by linarith [hq.1])]
  linarith [hq.2]
theorem missingMass_lt_quarter {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    missingMass q < 1 / 4 := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have h2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  have h3 : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq.2 3
  have h4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq.2 4
  have hid : 8 * denominator q ^ 2 - 4 * ((q + 2) ^ 2 * (1 + 4 * q + 13 * q ^ 2)) =
      -(44 * q ^ 4 + 112 * q ^ 3 - 132 * q ^ 2 - 32 * q + 8) := by
    unfold denominator
    ring
  unfold missingMass
  rw [div_lt_iff₀ (by positivity)]
  norm_num at h2 h3 h4
  nlinarith [hq.1]
theorem selectorValue_lt_gapFloor_of_le {q A : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hA : A ∈ Icc (0 : ℝ) (61 / 200)) :
    (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hden : 0 < 2 + q := by linarith
  have hR := denominator_pos hq0
  have hell1 : multiplier q ≤ 1 := by
    unfold multiplier
    rw [div_le_iff₀ hden]
    linarith
  have hell0 : 0 ≤ multiplier q := by
    unfold multiplier
    exact div_nonneg (by linarith [hq.2]) hden.le
  have hbracket : 0 ≤ 8 - (7 + 6 * multiplier q) * (61 / 200 + A) := by
    nlinarith [hA.2, hA.1]
  have hmono : (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 ≤
      (-1 + 8 * (61 / 200) - (7 + 6 * multiplier q) * (61 / 200) ^ 2) / 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.2) hbracket]
  have h2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  have h3 : (187 / 1000 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq.1 3
  have hpoly : 0 < -18454 + 56943 * q + 204393 * q ^ 2 + 186121 * q ^ 3 := by
    norm_num at h2 h3
    linarith [hq.1]
  have hfloor : (-1 + 8 * (61 / 200) - (7 + 6 * multiplier q) * (61 / 200) ^ 2) / 6 <
      gapFloor q := by
    have hid : (gapFloor q - (-1 + 8 * (61 / 200) -
        (7 + 6 * multiplier q) * (61 / 200) ^ 2) / 6) *
        (240000 * denominator q * (2 + q)) =
        -18454 + 56943 * q + 204393 * q ^ 2 + 186121 * q ^ 3 := by
      unfold gapFloor multiplier
      field_simp
      unfold denominator
      ring
    have hpos : 0 < 240000 * denominator q * (2 + q) := by positivity
    rw [← hid] at hpoly
    exact sub_pos.mp (pos_of_mul_pos_left hpoly hpos.le)
  linarith
theorem curvature_schur_scaled {A k D ν C DK E Q ell : ℝ}
    (hA : 0 < A) (hk : 0 < k) (hν : 0 < ν) (hC : 0 < C) (hell : 0 ≤ ell)
    (hDK : DK ≤ k * (A + k)) (hE : ell * k < E) (hQ : 0 ≤ Q)
    (hall : ∀ y w : ℝ, Q + 2 * y * A * E - w ^ 2 * ν ≤
      C * (DK + y * A * k + w * D) ^ 2) :
    ell * (ν + C * D ^ 2) < 2 * C * ν * k * (A + k) := by
  have hΔ : 0 < ν + C * D ^ 2 := by positivity
  have hCν : 0 < C * ν * k := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = E * (ν + C * D ^ 2) / (C * ν * k) := ⟨_, rfl⟩
  have hkey := hall ((l - DK) / (A * k)) (-(C * l * D / (ν + C * D ^ 2)))
  have h1 : DK + (l - DK) / (A * k) * A * k + -(C * l * D / (ν + C * D ^ 2)) * D =
      l * ν / (ν + C * D ^ 2) := by
    field_simp
    ring
  have h2 : 2 * ((l - DK) / (A * k)) * A * E = 2 * E * (l - DK) / k := by
    field_simp
  have h3 : C * (l * ν / (ν + C * D ^ 2)) ^ 2 +
      (-(C * l * D / (ν + C * D ^ 2))) ^ 2 * ν = l * E / k := by
    rw [hl]
    field_simp
  rw [h1, h2] at hkey
  have hstep : 2 * E * (l - DK) / k ≤ l * E / k := by linarith
  have hEpos : 0 < E := lt_of_le_of_lt (mul_nonneg hell hk.le) hE
  have hl2 : l ≤ 2 * DK := by
    have h := mul_le_mul_of_nonneg_right hstep hk.le
    rw [div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne'] at h
    by_contra hc
    have hc' : 0 < l - 2 * DK := by linarith
    nlinarith [mul_pos hEpos hc']
  have hEΔ : E * (ν + C * D ^ 2) ≤ 2 * DK * (C * ν * k) := by
    have h := mul_le_mul_of_nonneg_right hl2 hCν.le
    rw [hl, div_mul_cancel₀ _ hCν.ne'] at h
    exact h
  have hDKC : 2 * DK * (C * ν * k) ≤ k * (2 * C * ν * k * (A + k)) := by
    have h := mul_le_mul_of_nonneg_right hDK (show 0 ≤ 2 * (C * ν * k) by positivity)
    nlinarith
  have hlow : ell * k * (ν + C * D ^ 2) < E * (ν + C * D ^ 2) :=
    mul_lt_mul_of_pos_right hE hΔ
  have hfinal : k * (ell * (ν + C * D ^ 2)) < k * (2 * C * ν * k * (A + k)) := by
    nlinarith
  exact lt_of_mul_lt_mul_left hfinal hk.le
theorem curvature_ratio_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 21 / 40) :
    12 * z * (z - 7 / 20) * 1163 ≤ 882 * (1 + 6 * (z - 1 / 4) ^ 2) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z + 385 / 1444 by linarith)]
theorem sole_source_false {ell C ν h A b k : ℝ}
    (hell : 9 / 11 ≤ ell) (hC : 0 < C) (hC6 : C < 6) (hν : 0 < ν) (hν1 : ν < 1)
    (hh : h < 1 / 4) (hA : 0 < A) (hb : 0 ≤ b) (hk : 0 < k)
    (hα : 7 / 20 < A + b) (hz : A + b + k < 21 / 40)
    (hschur : ell * (ν + C * (A + b + k - h) ^ 2) < 2 * C * ν * k * (A + k)) : False := by
  set z := A + b + k with hzdef
  set s := (z - 1 / 4) ^ 2 with hsdef
  have hD : z - 1 / 4 ≤ z - h := by linarith
  have hD0 : 0 ≤ z - 1 / 4 := by linarith
  have hsq : s ≤ (z - h) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hkz : k ≤ z - 7 / 20 := by linarith
  have hAkz : A + k ≤ z := by linarith
  have hkA : k * (A + k) ≤ (z - 7 / 20) * z :=
    mul_le_mul hkz hAkz (by linarith) (by linarith)
  have hP : 0 < C * ν := mul_pos hC hν
  have hpoly := curvature_ratio_le (z := z) (by linarith) hz.le
  have hCs : C * s ≤ C * (z - h) ^ 2 := mul_le_mul_of_nonneg_left hsq hC.le
  have hleft1 : ell * (ν + C * s) ≤ ell * (ν + C * (z - h) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hCs]) (by linarith only [hell])
  have hνC : C * ν < 6 * ν := mul_lt_mul_of_pos_right hC6 hν
  have hsC : 0 ≤ C * s * (1 - ν) := mul_nonneg (mul_nonneg hC.le hs0) (by linarith)
  have hmid : C * ν * (1 + 6 * s) / 6 ≤ ν + C * s := by
    have he : C * ν * (1 + 6 * s) / 6 = C * ν / 6 + C * s - C * s * (1 - ν) := by ring
    rw [he]
    linarith only [hνC, hsC]
  have hpos : 0 ≤ C * ν * (1 + 6 * s) / 6 := by positivity
  have hleft2 : 9 / 11 * (C * ν * (1 + 6 * s) / 6) ≤ ell * (ν + C * s) :=
    calc 9 / 11 * (C * ν * (1 + 6 * s) / 6) ≤ ell * (C * ν * (1 + 6 * s) / 6) :=
          mul_le_mul_of_nonneg_right hell hpos
      _ ≤ ell * (ν + C * s) := mul_le_mul_of_nonneg_left hmid (by linarith only [hell])
  have h1 : k * (A + k) * (2 * C * ν) ≤ (z - 7 / 20) * z * (2 * C * ν) :=
    mul_le_mul_of_nonneg_right hkA (by positivity)
  have h2 : (z - 7 / 20) * z ≤ 147 / 1163 / 2 * (1 + 6 * s) := by
    rw [hsdef]
    linarith only [hpoly]
  have h3 : (z - 7 / 20) * z * (2 * C * ν) ≤ 147 / 1163 / 2 * (1 + 6 * s) * (2 * C * ν) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hQ : 0 < C * ν * (1 + 6 * s) := by positivity
  have hright : 2 * C * ν * k * (A + k) ≤ C * ν * (1 + 6 * s) * (147 / 1163) := by
    have e1 : 2 * C * ν * k * (A + k) = k * (A + k) * (2 * C * ν) := by ring
    have e2 : 147 / 1163 / 2 * (1 + 6 * s) * (2 * C * ν) =
        C * ν * (1 + 6 * s) * (147 / 1163) := by ring
    rw [e1, ← e2]
    exact h1.trans h3
  have hl2' : 9 / 11 * (C * ν * (1 + 6 * s) / 6) = C * ν * (1 + 6 * s) * (3 / 22) := by ring
  rw [hl2'] at hleft2
  linarith only [hleft1, hleft2, hright, hschur, hQ]
private theorem insertion_margin_zero {A γ ℓ a b f L : ℝ}
    (hA : 61 / 200 ≤ A) (hγ : 27 / 500 < γ) (hℓ : 9 / 11 ≤ ℓ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hw : a + b + f ≤ 1 / 4) (hL : L < 7 / 3000) :
    0 < (A - a) * (γ + ℓ * (a + b + f)) - A * f - L := by
  set w := a + b + f with hwdef
  have hw0 : 0 ≤ w := by linarith
  have hid : (A - a) * (γ + ℓ * w) - A * f - L =
      A * (γ - (1 - ℓ) * w + b) + a * (A - γ - ℓ * w) - L := by
    rw [hwdef]; ring
  rw [hid]
  have hδw : (1 - ℓ) * w ≤ 2 / 11 * (1 / 4) :=
    mul_le_mul (by linarith) hw hw0 (by norm_num)
  by_cases hc : 0 ≤ A - γ - ℓ * w
  · have h1 : 0 ≤ a * (A - γ - ℓ * w) := mul_nonneg ha hc
    have h2 : 61 / 200 * (27 / 500 - 1 / 22) ≤ A * (γ - (1 - ℓ) * w) :=
      mul_le_mul hA (by linarith) (by norm_num) (by linarith)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ A by linarith) hb]
  · have hc' : A - γ - ℓ * w < 0 := lt_of_not_ge hc
    have h1 : (w - b) * (A - γ - ℓ * w) ≤ a * (A - γ - ℓ * w) :=
      mul_le_mul_of_nonpos_right (by linarith) hc'.le
    have hid2 : A * (γ - (1 - ℓ) * w + b) + (w - b) * (A - γ - ℓ * w) =
        (A - w + b) * (γ + ℓ * w) := by ring
    have hγw : 27 / 500 ≤ γ + ℓ * w := by nlinarith
    have h2 : 11 / 200 * (27 / 500) ≤ (A - w + b) * (γ + ℓ * w) :=
      mul_le_mul (by linarith) hγw (by norm_num) (by linarith)
    linarith
private theorem insertion_margin_neg {A γ ℓ a b f L R : ℝ}
    (hA : 61 / 200 ≤ A) (hA3 : A ≤ 1 / 3) (hγ : 27 / 500 < γ) (hℓ : 9 / 11 ≤ ℓ)
    (hℓ83 : ℓ < 83 / 100)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hw : a + b + f ≤ 1 / 4)
    (hL0 : 0 ≤ L) (hL : L < 7 / 3000) (hR : 2 * R = A * (3 * A + b - 1) + L) :
    0 < (A - a) * (γ + ℓ * (a + b + f)) - A * f - L + ℓ * (R + A * f) := by
  have hw0 : 0 ≤ a + b + f := by linarith
  generalize hwdef : a + b + f = w at hw hw0 ⊢
  have hA0 : 0 ≤ A := by linarith
  have hcnt : 83 / 100 * (A * (3 * A - 1)) / 2 ≤ ℓ * (A * (3 * A - 1)) / 2 := by
    have hneg : A * (3 * A - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 83 / 100 - ℓ by linarith) hneg
    linarith
  have hbase : 1 / 2000 < A * γ + 83 / 100 * (A * (3 * A - 1)) / 2 - L := by
    have hbr : 61 / 200 * (27 / 500 - 83 / 100 * (1 - 3 * (61 / 200)) / 2) ≤
        A * (γ - 83 / 100 * (1 - 3 * A) / 2) :=
      mul_le_mul hA (by linarith) (by norm_num) hA0
    linarith
  have hid : (A - a) * (γ + ℓ * w) - A * f - L + ℓ * (R + A * f) =
      (A - a) * (γ + ℓ * w) - (1 - ℓ) * A * f + ℓ * (A * (3 * A + b - 1)) / 2 -
        (1 - ℓ / 2) * L := by
    have : ℓ * R = ℓ * (A * (3 * A + b - 1)) / 2 + ℓ * L / 2 := by
      linear_combination (ℓ / 2) * hR
    linarith
  rw [hid]
  have hLterm : (1 - ℓ / 2) * L ≤ L := by
    have := mul_nonneg (show 0 ≤ ℓ by linarith) hL0
    linarith
  have hbterm : 0 ≤ ℓ * (A * b) / 2 := by positivity
  have hcount : ℓ * (A * (3 * A + b - 1)) / 2 = ℓ * (A * (3 * A - 1)) / 2 + ℓ * (A * b) / 2 := by
    ring
  rw [hcount]
  have hf' : f = w - a - b := by linarith
  rw [hf']
  by_cases hc : 0 ≤ (1 - ℓ) * A - (γ + ℓ * w)
  ·
    have h1 : 0 ≤ a * ((1 - ℓ) * A - (γ + ℓ * w)) := mul_nonneg ha hc
    have hid0 : (A - a) * (γ + ℓ * w) - (1 - ℓ) * A * (w - a - b) =
        A * γ + A * w * (2 * ℓ - 1) + (1 - ℓ) * A * b +
          a * ((1 - ℓ) * A - (γ + ℓ * w)) := by ring
    rw [hid0]
    have h2 : 0 ≤ A * w * (2 * ℓ - 1) := mul_nonneg (mul_nonneg hA0 hw0) (by linarith)
    have h3 : 0 ≤ (1 - ℓ) * A * b := mul_nonneg (mul_nonneg (by linarith) hA0) hb
    linarith
  ·
    have hc' : (1 - ℓ) * A - (γ + ℓ * w) < 0 := lt_of_not_ge hc
    have h1 : (w - b) * ((1 - ℓ) * A - (γ + ℓ * w)) ≤ a * ((1 - ℓ) * A - (γ + ℓ * w)) :=
      mul_le_mul_of_nonpos_right (by linarith) hc'.le
    have hid1 : (A - a) * (γ + ℓ * w) - (1 - ℓ) * A * (w - a - b) =
        A * γ + A * w * (2 * ℓ - 1) + (1 - ℓ) * A * b +
          a * ((1 - ℓ) * A - (γ + ℓ * w)) := by ring
    have hid2 : A * γ + A * w * (2 * ℓ - 1) + (1 - ℓ) * A * b +
        (w - b) * ((1 - ℓ) * A - (γ + ℓ * w)) = (A - w + b) * (γ + ℓ * w) := by ring
    rw [hid1]
    have hbw : (A - w) * (γ + ℓ * w) ≤ (A - w + b) * (γ + ℓ * w) := by
      have hγw : 0 ≤ γ + ℓ * w := by
        have := mul_nonneg (show 0 ≤ ℓ by linarith) hw0
        linarith
      have := mul_nonneg hb hγw
      linarith
    have hconc : (1 - 4 * w) * (A * γ) + 4 * w * ((A - 1 / 4) * (γ + ℓ / 4)) ≤
        (A - w) * (γ + ℓ * w) := by
      have : 0 ≤ ℓ * w * (1 / 4 - w) := mul_nonneg (mul_nonneg (by linarith) hw0) (by linarith)
      linarith
    have hquad : 0 ≤ 3 * A ^ 2 / 2 - A / 4 - 1 / 16 := by
      have := mul_nonneg (show 0 ≤ A - 61 / 200 by linarith)
        (show 0 ≤ 3 / 2 * (A + 61 / 200) - 1 / 4 by linarith)
      linarith
    have hB1 : 1 / 2000 < A * γ + ℓ * (A * (3 * A - 1)) / 2 - L := by linarith
    have hB2 : 1 / 2000 < (A - 1 / 4) * (γ + ℓ / 4) + ℓ * (A * (3 * A - 1)) / 2 - L := by
      have hid3 : (A - 1 / 4) * (γ + ℓ / 4) + ℓ * (A * (3 * A - 1)) / 2 =
          (A - 1 / 4) * γ + ℓ * (3 * A ^ 2 / 2 - A / 4 - 1 / 16) := by ring
      have h4 : 11 / 200 * (27 / 500) ≤ (A - 1 / 4) * γ :=
        mul_le_mul (by linarith) hγ.le (by norm_num) (by linarith)
      have h5 : 0 ≤ ℓ * (3 * A ^ 2 / 2 - A / 4 - 1 / 16) := mul_nonneg (by linarith) hquad
      linarith
    have hm1 : 0 ≤ (1 - 4 * w) * (A * γ + ℓ * (A * (3 * A - 1)) / 2 - L - 1 / 2000) :=
      mul_nonneg (by linarith) (by linarith)
    have hm2 : 0 ≤ 4 * w *
        ((A - 1 / 4) * (γ + ℓ / 4) + ℓ * (A * (3 * A - 1)) / 2 - L - 1 / 2000) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
theorem failed_insertion_margin {A γ ℓ a b f L R β : ℝ}
    (hA : 61 / 200 ≤ A) (hA3 : A ≤ 1 / 3) (hγ : 27 / 500 < γ) (hℓ : 9 / 11 ≤ ℓ)
    (hℓ83 : ℓ < 83 / 100)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hw : a + b + f ≤ 1 / 4)
    (hL0 : 0 ≤ L) (hL : L < 7 / 3000) (hR : 2 * R = A * (3 * A + b - 1) + L)
    (hβ : -ℓ ≤ β) (hβ0 : β ≤ 0) :
    (R + A * f) * β < (A - a) * (γ + ℓ * (a + b + f)) - A * f - L := by
  have h0 := insertion_margin_zero hA hγ hℓ ha hb hf hw hL
  have h1 := insertion_margin_neg hA hA3 hγ hℓ hℓ83 ha hb hf hw hL0 hL hR
  by_cases hs : 0 ≤ R + A * f
  · have : (R + A * f) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hβ0
    linarith
  · have hs' : R + A * f < 0 := lt_of_not_ge hs
    have : (R + A * f) * (β + ℓ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs'.le (by linarith)
    nlinarith
end Erdos1017.MiddlePrivateSoleSourceScalar
end
end
-- SelectedMiddlePrivateSoleSourceCovariance
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem wholeRowDegree_eq_rootNeighborhood_local3
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
private theorem ae_private_second_root_off_first_local3
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem ae_whole_row_zero_off_root_local3
    (S : SelectedHighLowStructure W m) (r : S.I)
    (T : Set Ω)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hoff : ∀ᵐ x ∂μ.restrict T, x ∉ S.rootNeighborhood r) :
    ∀ᵐ x ∂μ.restrict T, (r.val : Ω → ℝ) x = 0 := by
  filter_upwards [hoff, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
    ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
  exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_normalizedHead_local3
    (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), S.normalizedHead r⟫ =
      wholeRowDegree r.val := by
  rw [real_inner_comm]
  exact KernelOperator.normalizedSetL2_inner_of_constant _ _
    (S.hfibers r.val r.property).2.1 _ _
    (wholeRowFiber_degree W m S.ρ r.val (S.hfibers r.val r.property).2.2.2)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem adjacency_inner_one_local3 {d c : ℝ}
    (hW : FullStationaryClass d c W m) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), Lp.const 2 μ (1 : ℝ)⟫ =
      2 * d := by
  rw [← weighted_adjacency_eq, weightedPairIntegral_one]
  have hdW := hW.density_eq
  unfold density at hdW
  change (∫ q, adjacencyKernel W q.1 q.2 ∂μ.prod μ) / 2 = d at hdW
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem normalizedSetL2_inner_le_of_ae_le_local3 (s : Set Ω)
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
private theorem ae_zero_rect_of_row_zero_local3
    (S : SelectedHighLowStructure W m) (p : S.I)
    (T : Set Ω)
    (hzero : ∀ᵐ x ∂μ.restrict T, (p.val : Ω → ℝ) x = 0) :
    ∀ᵐ q ∂(μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T),
      shiftedKernel W m q.1 q.2 = 0 := by
  have hle : (μ.restrict {x | S.ρ x = p.val}).prod (μ.restrict T) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle (S.ae_kernel_eq_fiber_row p.val p.property),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (S.hfibers p.val p.property).1),
    Measure.quasiMeasurePreserving_snd.ae hzero] with q hrow hp hz
  exact (hrow hp).trans hz
private theorem private_hole_degree_le_one_sub_second_mass_local3
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p)) :
    ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)),
      KernelOperator.normalizedSetL2 (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p) ((S.hfibers i.val i.property).1.union
        (S.hfibers p.val p.property).1 |>.compl.diff
          (S.measurableSet_rootNeighborhood p))⟫ ≤
        1 - μ.real {x | S.ρ x = p.val} := by
  let P := {x | S.ρ x = p.val}
  let K := ({x | S.ρ x = i.val} ∪ P)ᶜ \ S.rootNeighborhood p
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hP := (S.hfibers p.val p.property).1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union hP).compl.diff
      (S.measurableSet_rootNeighborhood p)
  have hOff : ∀ᵐ x ∂μ.restrict K, x ∉ S.rootNeighborhood p :=
    (ae_restrict_mem hK).mono (fun _ hx => hx.2)
  have hpzero := S.ae_whole_row_zero_off_root p K hW hOff
  have hzero := S.ae_zero_rect_of_row_zero p K hpzero
  have hAdjPK : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict K),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict P).prod (μ.restrict K) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hzero,
      ae_mono hle (hW.strict_gap_structure hd hgap).strict_support] with q hz hs
    change adjacencyKernel W q.1 q.2 =
      (if 0 < shiftedKernel W m q.1 q.2 then 1 else 0) at hs
    rw [hz] at hs
    simpa only [lt_irrefl, ↓reduceIte] using hs
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict K) (ν := μ.restrict P)).quasiMeasurePreserving
  have hAdjKP : ∀ᵐ q ∂(μ.restrict K).prod (μ.restrict P),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict K).prod (μ.restrict P) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hswap.ae hAdjPK, ae_mono hle (adjacencyKernel_symm W)]
      with q hz hs
    change adjacencyKernel W q.2 q.1 = 0 at hz
    exact hs.trans hz
  have hsec := Measure.ae_ae_of_ae_prod hAdjKP
  have hbound : ∀ᵐ x ∂μ.restrict K, g x ≤ 1 - μ.real P := by
    filter_upwards [hsec,
      ae_restrict_of_ae (KernelOperator.onL2_coe (adjacencyKernel W)
        (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
        (Lp.const 2 μ (1 : ℝ)))] with x hx hg
    have hzeroP := (ae_restrict_iff' hP).mp hx
    have hpoint : ∀ᵐ y ∂μ,
        adjacencyKernel W x y ≤ 1 - P.indicator (fun _ => (1 : ℝ)) y := by
      filter_upwards [hzeroP] with y hy
      by_cases hp : y ∈ P
      · rw [hy hp, indicator_of_mem hp]
        norm_num
      · simp only [indicator_of_notMem hp, sub_zero]
        exact (adjacency_moment_mem W (x, y)).2
    have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
      ((W.stronglyMeasurable_moment
        CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall (fun y => by
        change ‖W.moment CappedColor.adjacency (x, y)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, y)).1]
        exact (adjacency_moment_mem W (x, y)).2))
    have hiP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator hP
    have hle' := integral_mono_ae hi ((integrable_const 1).sub hiP) hpoint
    change (∫ y, adjacencyKernel W x y ∂μ) ≤
      ∫ y, (1 : ℝ) - P.indicator (fun _ => (1 : ℝ)) y ∂μ at hle'
    rw [integral_sub (integrable_const 1) hiP, integral_const, probReal_univ,
      one_smul] at hle'
    have hiPeq : (∫ y, P.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real P :=
      integral_indicator_one hP
    rw [hiPeq] at hle'
    have hgeq : g x = ∫ y, adjacencyKernel W x y ∂μ := by
      change g x = KernelOperator.applyKernel (adjacencyKernel W)
        (Lp.const 2 μ (1 : ℝ)) x at hg
      rw [hg, KernelOperator.applyKernel]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
      simp only [hy, Function.const_apply, mul_one]
    rw [hgeq]
    exact hle'
  exact normalizedSetL2_inner_le_of_ae_le_local3 K hK hk g _ hbound
theorem private_curvature_covariance_scaled
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c C ell : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hC : 0 < C) (hell : 0 ≤ ell)
    (hcurv : ∀ f : Lp ℝ 2 μ, f ∈ KernelOperator.boundedL2Submodule μ →
      (∫ x, f x ∂μ) = 0 →
      ⟪shiftedOperator W m f, f⟫ ≤ C * ⟪adjacencyOperator W (Lp.const 2 μ (1 : ℝ)), f⟫ ^ 2)
    (hk : 0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p))
    (hE : ell * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) <
      ∫ z in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
        S.rootNeighborhood p), (i.val : Ω → ℝ) z ∂μ) :
    ell * (2 * (c - m * d) + C *
        (μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val} +
          μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) -
          (1 - 2 * d)) ^ 2) <
      2 * C * (2 * (c - m * d)) *
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) *
        (μ.real {x | S.ρ x = i.val} +
          μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p)
  let A := μ.real I
  let b := μ.real P
  let k := μ.real K
  let a := S.normalizedHead i
  let bh := S.normalizedHead p
  let z := KernelOperator.normalizedSetL2 (μ := μ) K hK
  let e := Lp.const 2 μ (1 : ℝ)
  let g := adjacencyOperator W e
  let B := schurForm W m
  let ν := 2 * (c - m * d)
  let E := ∫ x in K, (i.val : Ω → ℝ) x ∂μ
  let f := bh - e
  let wI := A • (bh - a)
  let wK := k • (bh - z)
  have hA : 0 < A := ENNReal.toReal_pos (S.hfibers i.val i.property).2.1.ne'
    (measure_ne_top μ I)
  have hk' : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  have hν : 0 < ν := (hW.strict_gap_structure hd hgap).stationary_pos
  have hdegrees := S.private_wholeRowDegrees_sector i p hip hW hd hgap hprivate
  have hdegI : wholeRowDegree i.val = 1 - A - b := hdegrees.1
  have hdegP : wholeRowDegree p.val = 1 - A - b - k := by
    rw [S.wholeRowDegree_eq_rootNeighborhood p]
    exact hdegrees.2
  have hgi : ⟪g, a⟫ = wholeRowDegree i.val := S.adjacency_inner_normalizedHead i
  have hgp : ⟪g, bh⟫ = wholeRowDegree p.val := S.adjacency_inner_normalizedHead p
  have hge : ⟪g, e⟫ = 2 * d := adjacency_inner_one_local3 hW
  have hupper : ⟪g, z⟫ ≤ 1 - b :=
    S.private_hole_degree_le_one_sub_second_mass i p hW hd hgap hk
  have hPI : ∀ᵐ x ∂μ.restrict I, (p.val : Ω → ℝ) x = 0 :=
    S.ae_whole_row_zero_off_root p I hW
      (S.ae_private_second_root_off_first i p hW hd hgap hprivate)
  have hPK : ∀ᵐ x ∂μ.restrict K, (p.val : Ω → ℝ) x = 0 :=
    S.ae_whole_row_zero_off_root p K hW
      ((ae_restrict_mem hK).mono (fun _ hx => hx.2))
  let D := A + b + k - (1 - 2 * d)
  let DK := k * (⟪g, z⟫ - ⟪g, bh⟫)
  have hDKupper : DK ≤ k * (A + k) := by
    have hdiff : ⟪g, z⟫ - ⟪g, bh⟫ ≤ A + k := by
      rw [hgp, hdegP]
      linarith [hupper]
    exact mul_le_mul_of_nonneg_left hdiff hk'.le
  have haa : B a a = 0 := S.schurForm_head_self i
  have hbb : B bh bh = 0 := S.schurForm_head_self p
  have hsym (x y : Lp ℝ 2 μ) : B x y = B y x := schurForm_symm x y
  have hbe : B e bh = ν := S.schurForm_constant_head p hW
  have hee : B e e = ν := schurForm_constant_self hW
  have hba : B bh a = 0 := by
    change ⟪shiftedOperator W m bh, a⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant I hI
      (S.hfibers i.val i.property).2.1 p.val 0 hPI
  have hbz : B bh z = 0 := by
    change ⟪shiftedOperator W m bh, z⟫ = 0
    rw [S.operator_normalizedHead p, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant K hK hk p.val 0 hPK
  have haz : B a z = k⁻¹ * E := by
    change ⟪shiftedOperator W m a, z⟫ = _
    rw [S.operator_normalizedHead i, real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner K hK i.val
  have hzz : 0 ≤ B z z := by
    change 0 ≤ B ((μ.real K)⁻¹ • indicatorVector K hK)
      ((μ.real K)⁻¹ • indicatorVector K hK)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (schurForm_indicator_nonnegative K hK hW))
  have heb : B bh e = ν := (hsym bh e).trans hbe
  have hea : B e a = ν := S.schurForm_constant_head i hW
  have hez : B e z = ν := by
    rw [schurForm_constant hW, KernelOperator.normalizedSetL2_integral K hK hk]
    ring
  have hab : B a bh = 0 := (hsym a bh).trans hba
  have hzb : B z bh = 0 := (hsym z bh).trans hbz
  have hff : B f f = -ν := by
    simp only [f, map_sub, LinearMap.sub_apply]
    rw [hbb, heb, hbe, hee]
    ring
  have hfwI : B f wI = 0 := by
    simp only [f, wI, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hba, hbe, hea]
    ring
  have hfwK : B f wK = 0 := by
    simp only [f, wK, map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hbb, hbz, hbe, hez]
    ring
  have hwIwI : B wI wI = 0 := by
    simp only [wI, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hba, hab, haa]
    ring
  have hwIwK : B wI wK = A * E := by
    simp only [wI, wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hab, haz]
    field_simp [ne_of_gt hk']
    ring
  have hwKwK : B wK wK = k ^ 2 * B z z := by
    simp only [wK, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hbb, hbz, hzb]
    ring
  have heA : ⟪e, a⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral I hI (S.hfibers i.val i.property).2.1
  have heB : ⟪e, bh⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers p.val p.property).2.1
  have heZ : ⟪e, z⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral K hK hk
  have heeInner : ⟪e, e⟫ = 1 := by
    change ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have hfbound : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      (KernelOperator.normalizedSetL2_bounded _ _)
      Variation.constant_one_bounded
  have hwIbound : wI ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem A
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  have hwKbound : wK ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).smul_mem k
      ((KernelOperator.boundedL2Submodule μ).sub_mem
        (KernelOperator.normalizedSetL2_bounded _ _)
        (KernelOperator.normalizedSetL2_bounded _ _))
  have hall : ∀ y w : ℝ, k ^ 2 * B z z + 2 * y * A * E - w ^ 2 * ν ≤
      C * (DK + y * A * k + w * D) ^ 2 := by
    intro y w
    let v := wK + y • wI + w • f
    have hvmean : (∫ x, v x ∂μ) = 0 := by
      rw [← KernelOperator.inner_constant_one]
      simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
        real_inner_smul_right]
      rw [heA, heB, heZ, heeInner]
      ring
    have hvbound : v ∈ KernelOperator.boundedL2Submodule μ :=
      (KernelOperator.boundedL2Submodule μ).add_mem
        ((KernelOperator.boundedL2Submodule μ).add_mem hwKbound
          ((KernelOperator.boundedL2Submodule μ).smul_mem y hwIbound))
        ((KernelOperator.boundedL2Submodule μ).smul_mem w hfbound)
    have hvdegree : ⟪g, v⟫ = -(DK + y * A * k + w * D) := by
      simp only [v, wK, wI, f, inner_sub_right, inner_add_right,
        real_inner_smul_right]
      have hgai : ⟪g, a⟫ = ⟪g, bh⟫ + k := by
        rw [hgi, hgp, hdegI, hdegP]
        ring
      have hgee : ⟪g, e⟫ = ⟪g, bh⟫ + D := by
        rw [hge, hgp, hdegP]
        ring
      rw [hgai, hgee]
      ring
    have hQ := hcurv v hvbound hvmean
    change B v v ≤ C * ⟪g, v⟫ ^ 2 at hQ
    have hwKwI : B wK wI = B wI wK := hsym wK wI
    have hwIf : B wI f = 0 := (hsym wI f).trans hfwI
    have hwKf : B wK f = 0 := (hsym wK f).trans hfwK
    have hQexp : B v v = k ^ 2 * B z z + 2 * y * A * E - w ^ 2 * ν := by
      simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hwKwK, hwIwK, hwKwI, hwIwI, hfwI, hfwK, hwIf, hwKf, hff, hwIwK]
      ring
    rw [hQexp, hvdegree] at hQ
    simpa only [neg_sq] using hQ
  have hscalar := MiddlePrivateSoleSourceScalar.curvature_schur_scaled hA hk' hν hC hell
    hDKupper hE (mul_nonneg (sq_nonneg k) hzz) hall
  simpa only [D, A, b, k, I, P, K, ν] using hscalar
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TriangleInsertion
section
noncomputable section
namespace Erdos1017.TriangleInsertion
def majorant (ell s0 s1 s2 : ℝ) (b0 b1 b2 : Bool) : ℝ :=
  if b0 then
    if b1 then (if b2 then 0 else s2 - ell)
    else if b2 then s1 - ell else 1 - 2 * ell
  else if b1 then (if b2 then s0 - ell else 1 - 2 * ell)
    else if b2 then 1 - 2 * ell else -3 * ell
theorem insertion_le_majorant (ell s0 s1 s2 a0 a1 a2 : ℝ) (b0 b1 b2 : Bool)
    (h0 : b0 = false → a0 = 0) (h1 : b1 = false → a1 = 0)
    (h2 : b2 = false → a2 = 0)
    (hp0 : b0 = true → a0 ≤ 1) (hp1 : b1 = true → a1 ≤ 1)
    (hp2 : b2 = true → a2 ≤ 1)
    (ht01 : b0 = true → b1 = true → a0 + a1 ≤ s2)
    (ht02 : b0 = true → b2 = true → a0 + a2 ≤ s1)
    (ht12 : b1 = true → b2 = true → a1 + a2 ≤ s0)
    (hfour : b0 = true → b1 = true → b2 = true → a0 + a1 + a2 ≤ 0) :
    a0 + a1 + a2 - ell * ((if b0 then 0 else 1) +
      (if b1 then 0 else 1) + (if b2 then 0 else 1)) ≤
        majorant ell s0 s1 s2 b0 b1 b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all [majorant] <;> linarith
theorem majorant_le_universal_cover (ell u v : ℝ) (b0 b1 b2 : Bool) (i : Prop)
    [Decidable i] (h0 : b0 = false ↔ i) (h1 : i → b1 = true) (h2 : i → b2 = true)
    (hell : 0 ≤ ell) (hu : u ≤ 0) :
    majorant ell (u + v) (1 - v) (1 - u) b0 b1 b2 ≤
      (if i then u + v - ell else 0) +
        (if b1 = false then max (1 - ell - v) 0 else 0) +
        (if b2 = false then 1 - ell - u else 0) := by
  by_cases hi : i
  · have hb0 := h0.mpr hi
    simp [majorant, hi, hb0, h1 hi, h2 hi]
  · have hb0 : b0 = true := by cases b0 <;> simp_all
    cases b1 <;> cases b2 <;>
      simp only [majorant, hb0, hi, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
    all_goals linarith [le_max_left (1 - ell - v) 0, le_max_right (1 - ell - v) 0]
theorem nonpositive_star_capacity {A ell u v : ℝ}
    (hA : 1 / 3 ≤ A) (hell : 0 ≤ ell) (hu : u ≤ 0) (hv : v ≤ 1) :
    A * (u + v - ell) + (1 - 2 * A) *
      (max (1 - ell - v) 0 + (1 - ell - u)) ≤ (1 - ell) * (1 - A) := by
  have hcoef : 0 ≤ 3 * A - 1 := by linarith
  have hA0 : 0 ≤ A := by linarith
  by_cases h : 0 ≤ 1 - ell - v
  · rw [max_eq_left h]
    have ht : (3 * A - 1) * (u + v - (1 - ell)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef (by linarith)
    nlinarith [mul_nonneg hA0 hell]
  · rw [max_eq_right (le_of_not_ge h)]
    have ht := mul_nonpos_of_nonneg_of_nonpos hcoef hu
    have hv' := mul_nonpos_of_nonneg_of_nonpos hA0 (sub_nonpos.mpr hv)
    nlinarith
end Erdos1017.TriangleInsertion
end
end
-- PrivateTriangleExposure
section
noncomputable section
open scoped Classical
namespace Erdos1017.TriangleInsertion
theorem majorant_le_private_K_cover (ell u v : ℝ) (b0 b1 b2 : Bool)
    (i p : Prop) [Decidable i] [Decidable p]
    (h0 : b0 = false ↔ i ∨ p)
    (hI1 : i → b1 = true) (hI2 : i → b2 = true)
    (hP1 : p → b1 = false)
    (hell : (1 / 2 : ℝ) ≤ ell) (hu : u ≤ 1 - ell) :
    majorant ell (u + v) (1 - v) (1 - u) b0 b1 b2 ≤
      (if i then u + v - ell else 0) +
        (if b1 = false then max (1 - ell - v) 0 else 0) +
        (if b2 = false then 1 - ell - u else 0) := by
  by_cases hi : i
  · have hb0 := h0.mpr (Or.inl hi)
    simp [majorant, hi, hb0, hI1 hi, hI2 hi]
  · by_cases hp : p
    · have hb0 := h0.mpr (Or.inr hp)
      have hb1 := hP1 hp
      cases hb2 : b2
      · have hm : majorant ell (u + v) (1 - v) (1 - u)
            b0 b1 false = -3 * ell := by simp [majorant, hb0, hb1]
        rw [hm]
        simp only [hi, hb1, ↓reduceIte, zero_add]
        linarith [le_max_right (1 - ell - v) 0]
      · have hm : majorant ell (u + v) (1 - v) (1 - u)
            b0 b1 true = 1 - 2 * ell := by simp [majorant, hb0, hb1]
        rw [hm]
        simp only [hi, hb1, Bool.true_eq_false, ↓reduceIte, zero_add]
        linarith [le_max_right (1 - ell - v) 0]
    · have hb0 : b0 = true := by cases b0 <;> simp_all
      cases b1 <;> cases b2 <;>
        simp only [majorant, hb0, hi, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, zero_add, add_zero] <;>
        linarith [le_max_left (1 - ell - v) 0, le_max_right (1 - ell - v) 0]
theorem private_NN_star_capacity {α R ell u v : ℝ}
    (hα : 0 ≤ α) (hRα : R ≤ α)
    (hell : 0 ≤ ell) (hu : u ≤ 0) (hv : v ≤ 1) :
    α * (u + v - ell) + R * (max (1 - ell - v) 0 + (1 - ell - u)) ≤
      (1 - ell) * (α + R) := by
  by_cases h : 0 ≤ 1 - ell - v
  · rw [max_eq_left h]
    have ht : 0 ≤ (α - R) * (1 - ell - u - v) := by
      apply mul_nonneg
      · linarith
      · linarith [h, hu]
    nlinarith [mul_nonneg hα hell]
  · rw [max_eq_right (le_of_not_ge h)]
    have ht : (α - R) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hu
    nlinarith [mul_nonneg hα (sub_nonneg.mpr hv)]
theorem private_K_star_capacity {A ell u v : ℝ}
    (hA : 0 ≤ A) (hell : 0 ≤ ell) (hv : v ≤ 1) :
    A * (u + v - ell) + A * (max (1 - ell - v) 0 + (1 - ell - u)) ≤
      2 * (1 - ell) * A := by
  by_cases h : 0 ≤ 1 - ell - v
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hA hell]
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hv)]
end Erdos1017.TriangleInsertion
end
end
-- PhysicalRefinedPartitionAverages
section
noncomputable section
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ENNReal Classical
namespace Erdos1017.PhysicalRefinedPartitionAverages
variable {Ω : Type*} [MeasurableSpace Ω] [CountablyGenerated Ω]
private def sideLabel (D : Set Ω) (x : Ω) : Bool := decide (x ∈ D)
omit [CountablyGenerated Ω] in
private theorem measurable_sideLabel (D : Set Ω) (hD : MeasurableSet D) :
    Measurable (sideLabel D : Ω → Bool) := by
  classical
  have heq : sideLabel D = fun x => if x ∈ D then true else false := by
    funext x
    by_cases hx : x ∈ D <;> simp [sideLabel, hx]
  rw [heq]
  exact Measurable.ite hD measurable_const measurable_const
private def refinedLabel (D : Set Ω) (n : ℕ) (x : Ω) :
    Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool :=
  (Erdos1017.PhysicalPartitionAverages.cellIndex n x, sideLabel D x)
private theorem measurable_refinedLabel (D : Set Ω) (hD : MeasurableSet D) (n : ℕ) :
    Measurable (refinedLabel D n : Ω → Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool) :=
  (Erdos1017.PhysicalPartitionAverages.measurable_cellIndex n).prodMk
    (measurable_sideLabel D hD)
def refinedCell (D : Set Ω) (n : ℕ) (x : Ω) : Set Ω :=
  countablePartitionSet n x ∩ if x ∈ D then D else Dᶜ
theorem measurableSet_refinedCell (D : Set Ω) (hD : MeasurableSet D)
    (n : ℕ) (x : Ω) : MeasurableSet (refinedCell D n x) := by
  have hc : MeasurableSet (countablePartitionSet n x) :=
    ((countableFiltration Ω).le n) _
      (measurableSet_countableFiltration_countablePartitionSet n x)
  by_cases hx : x ∈ D
  · simpa [refinedCell, hx] using hc.inter hD
  · simpa [refinedCell, hx] using hc.inter hD.compl
theorem refinedCell_subset_of_mem (D : Set Ω) (n : ℕ) (x : Ω)
    (hx : x ∈ D) : refinedCell D n x ⊆ D := by
  simp [refinedCell, hx]
private theorem label_fiber (D : Set Ω) (n : ℕ) (x : Ω) :
    refinedLabel D n ⁻¹' {refinedLabel D n x} = refinedCell D n x := by
  classical
  ext y
  simp only [refinedLabel, refinedCell, mem_preimage, mem_singleton_iff,
    Prod.mk.injEq, Erdos1017.PhysicalPartitionAverages.cellIndex,
    Subtype.mk.injEq, mem_inter_iff]
  rw [countablePartitionSet_eq_iff _ (countablePartitionSet_mem n x)]
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [sideLabel, hx, hy]
theorem ae_positive_refinedCells (μ : Measure Ω) (D : Set Ω) :
    ∀ᵐ x ∂μ, ∀ n, μ (refinedCell D n x) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [Erdos1017.PhysicalPartitionAverages.ae_positive_fiber μ
    (refinedLabel D n)] with x hx
  rwa [label_fiber] at hx
private def refinedFiltration (D : Set Ω) (hD : MeasurableSet D) :
    Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := countableFiltration Ω n ⊔ (⊤ : MeasurableSpace Bool).comap (sideLabel D)
  mono' i j hij := sup_le_sup (countableFiltration Ω |>.mono hij) le_rfl
  le' n := sup_le (countableFiltration Ω |>.le n) (by
    exact (measurable_sideLabel D hD).comap_le)
private theorem refinedLabel_comap (D : Set Ω) (hD : MeasurableSet D) (n : ℕ) :
    (inferInstance : MeasurableSpace (Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool)).comap
      (refinedLabel D n) = refinedFiltration D hD n := by
  change ((⊤ : MeasurableSpace (Erdos1017.PhysicalPartitionAverages.Cell Ω n)).prod
    (inferInstance : MeasurableSpace Bool)).comap (refinedLabel D n) = _
  rw [show (inferInstance : MeasurableSpace Bool) = ⊤ from rfl]
  rw [MeasurableSpace.comap_prodMk]
  change (⊤ : MeasurableSpace (Erdos1017.PhysicalPartitionAverages.Cell Ω n)).comap
    (Erdos1017.PhysicalPartitionAverages.cellIndex n) ⊔
    (⊤ : MeasurableSpace Bool).comap (sideLabel D) = _
  rw [Erdos1017.PhysicalPartitionAverages.cellIndex_comap]
  rfl
private theorem iSup_refinedFiltration (D : Set Ω) (hD : MeasurableSet D) :
    ⨆ n, refinedFiltration D hD n = (inferInstance : MeasurableSpace Ω) := by
  apply le_antisymm
  · exact iSup_le (fun n => (refinedFiltration D hD).le n)
  · calc
      (inferInstance : MeasurableSpace Ω) = ⨆ n, countableFiltration Ω n :=
        (iSup_countableFiltration Ω).symm
      _ ≤ ⨆ n, refinedFiltration D hD n := iSup_mono (fun n => le_sup_left)
private def refinedPairFiltration (D : Set Ω) (hD : MeasurableSet D) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × Ω)) where
  seq n := (refinedFiltration D hD n).prod (refinedFiltration D hD n)
  mono' i j hij := by
    dsimp only [MeasurableSpace.prod]
    exact sup_le_sup (comap_mono ((refinedFiltration D hD).mono hij))
      (comap_mono ((refinedFiltration D hD).mono hij))
  le' n := by
    dsimp only [MeasurableSpace.prod]
    exact sup_le_sup (comap_mono ((refinedFiltration D hD).le n))
      (comap_mono ((refinedFiltration D hD).le n))
private theorem iSup_refinedPairFiltration (D : Set Ω) (hD : MeasurableSet D) :
    ⨆ n, refinedPairFiltration D hD n = (inferInstance : MeasurableSpace (Ω × Ω)) := by
  change (⨆ n, ((refinedFiltration D hD n).comap Prod.fst) ⊔
    ((refinedFiltration D hD n).comap Prod.snd)) = _
  rw [iSup_sup_eq, ← MeasurableSpace.comap_iSup, ← MeasurableSpace.comap_iSup,
    iSup_refinedFiltration D hD]
  rfl
def refinedCellAverage (μ : Measure Ω) (D : Set Ω) (n : ℕ)
    (f : Ω × Ω → ℝ) (z : Ω × Ω) : ℝ :=
  ⨍ w in refinedCell D n z.1 ×ˢ refinedCell D n z.2, f w ∂μ.prod μ
private theorem refinedCellAverage_ae_eq_condExp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set Ω) (hD : MeasurableSet D) (n : ℕ)
    {f : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ)) :
    refinedCellAverage μ D n f =ᵐ[μ.prod μ]
      (μ.prod μ)[f | refinedPairFiltration D hD n] := by
  let q : Ω × Ω →
      (Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool) ×
        (Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool) :=
    fun z => (refinedLabel D n z.1, refinedLabel D n z.2)
  have hq : Measurable q :=
    ((measurable_refinedLabel D hD n).comp measurable_fst).prodMk
      ((measurable_refinedLabel D hD n).comp measurable_snd)
  have hcomap : (inferInstance : MeasurableSpace _).comap q =
      refinedPairFiltration D hD n := by
    change ((inferInstance : MeasurableSpace
      (Erdos1017.PhysicalPartitionAverages.Cell Ω n × Bool)).prod inferInstance).comap
        (Prod.map (refinedLabel D n) (refinedLabel D n)) = _
    rw [MeasurableSpace.comap_prodMap, refinedLabel_comap D hD]
    rfl
  have hfiber (z : Ω × Ω) : q ⁻¹' {q z} =
      refinedCell D n z.1 ×ˢ refinedCell D n z.2 := by
    ext w
    simp only [q, mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_prod]
    rw [← label_fiber D n z.1, ← label_fiber D n z.2]
    simp only [mem_preimage, mem_singleton_iff]
  filter_upwards [Erdos1017.PhysicalPartitionAverages.ae_positive_fiber (μ.prod μ) q]
    with z hz
  have heq := Erdos1017.PhysicalPartitionAverages.fiberAverage_eq_condExp
    (μ.prod μ) q hq hf z hz
  rw [hcomap, hfiber] at heq
  exact heq
theorem ae_tendsto_refinedCellAverage (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Set Ω) (hD : MeasurableSet D)
    {f : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ)) (hfm : StronglyMeasurable f) :
    ∀ᵐ z ∂μ.prod μ,
      Tendsto (fun n => refinedCellAverage μ D n f z) atTop (nhds (f z)) := by
  have hmeas : StronglyMeasurable[⨆ n, refinedPairFiltration D hD n] f := by
    rw [iSup_refinedPairFiltration D hD]
    exact hfm
  have ht := hf.tendsto_ae_condExp (ℱ := refinedPairFiltration D hD) hmeas
  have heq : ∀ᵐ z ∂μ.prod μ, ∀ n,
      refinedCellAverage μ D n f z =
        ((μ.prod μ)[f | refinedPairFiltration D hD n]) z :=
    ae_all_iff.mpr (fun n => refinedCellAverage_ae_eq_condExp μ D hD n hf)
  filter_upwards [ht, heq] with z hz heq
  simpa only [heq] using hz
end Erdos1017.PhysicalRefinedPartitionAverages
end
end
