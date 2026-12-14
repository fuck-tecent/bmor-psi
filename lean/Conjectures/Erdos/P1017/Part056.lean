import Conjectures.Erdos.P1017.Part055

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddleSharpDiffuseCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
private theorem diffuse_middle_sharp_budget (S : SelectedHighLowStructure W m)
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hret : S.forwardClassMass q i = S.originalAtomMass i)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (C : Set Ω) (hC : MeasurableSet C) (hCD : C ⊆ S.D)
    (b : ℝ) (hb : 0 < b) (hmass : (missingFlowEndpointLaw μ q).real C = b)
    (hbA : b ≤ S.originalAtomMass i) :
    2 * (c - m * d) + m +
      KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m) (MissingFlow.direction μ q) +
      (-m - 2 / 3) * (1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2 + b ^ 2) ≤
      (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 +
        ∫ p : Ω × Ω in C ×ˢ C, shiftedKernel W m p.1 p.2
          ∂(missingFlowEndpointLaw μ q).prod (missingFlowEndpointLaw μ q) := by
  let := hq.endpoint_probability
  let : NullSingletonClass (missingFlowEndpointLaw μ q) := by
    change NullSingletonClass (μ.withDensity _)
    infer_instance
  let : Countable S.I := S.hI.to_subtype
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith only [hA.1]
  have hCdust := hCD.trans S.diffuse_subset_collapsed_dust
  have hCpos : 0 < (missingFlowEndpointLaw μ q) C := by
    have hp : 0 < (missingFlowEndpointLaw μ q).real C := by rw [hmass]; exact hb
    exact ENNReal.toReal_pos_iff.mp hp |>.1
  obtain ⟨V, hV, hAdj, _, hDen, hObj⟩ := DustAtomization.exists_model
    hq.endpoint (hq.endpoint_fullFeasible hW.full) S.collapsedPartLabel
    S.measurable_collapsedPartLabel (by
      filter_upwards [hq.endpoint_collapsed_support hW hd hgap] with p hp
      split_ifs at hp ⊢ <;> exact hp)
    C hC hCpos hCdust
  let labels := MultipartiteDustAtomization.atomizedLabels S.collapsedPartLabel C
  have hlabels := MultipartiteDustAtomization.measurable_atomizedLabels
    S.collapsedPartLabel S.measurable_collapsedPartLabel C hC
  have hmassOld (j : S.I) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inl j) =
        S.forwardClassMass q j := by
    simp only [MultipartiteClassMasses.classMass, labels,
      MultipartiteDustAtomization.atomized_old_fiber S.collapsedPartLabel C hCdust,
      forwardClassMass]
  have hmassNew (u : Unit) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inr u) = b := by
    cases u
    simpa only [MultipartiteClassMasses.classMass, labels,
      MultipartiteDustAtomization.atomized_new_fiber] using hmass
  have hp := hq.classMass_properties
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro y (rfl | ⟨j, rfl⟩)
    · norm_num
    · exact (hp.1 j).2
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    rw [← (hpeak q hq).2.1]
    exact le_csSup hbdd (Or.inr (mem_range_self j))
  have hnewMax (j : S.I ⊕ Unit) :
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels j ≤
        MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inl i) := by
    cases j with
    | inl j => simpa only [hmassOld] using hmax j
    | inr u => simpa only [hmassNew, hmassOld, hret] using hbA
  have hnewPos : 0 <
      MultipartiteClassMasses.classMass (missingFlowEndpointLaw μ q) labels (.inl i) := by
    simpa only [hmassOld, hret] using hApos
  obtain ⟨_, hmiddle, _⟩ := MultipartiteClassMasses.objective_sharp_countCells
    V hV labels hlabels (by
      filter_upwards [] with p
      have hp := hAdj p
      split_ifs at hp ⊢ <;> exact hp) (.inl i) hnewPos hnewMax
  rw [hmassOld, hret] at hmiddle
  have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hApos).mpr
      linarith only [hA.2]
    · apply (div_le_iff₀ hApos).mpr
      linarith only [hA.1]
  have hcost := hmiddle hT
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      (-m) * A ^ 2 = (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 := by
    field_simp
    ring
  have hcharge := hq.endpoint_diffuse_internal_charge hW hd hgap C hC hCD
  rw [hmass] at hDen hcharge
  have hbudget := hq.endpoint_budget hW
  change 2 * (c - m * d) + m + _ +
    (-m - 2 / 3) * (1 - 2 * density hq.endpoint - A ^ 2 + b ^ 2) ≤ _
  nlinarith only [hcost, hid, hObj, hDen, hcharge, hbudget]
theorem middle_diffuse_high_excess_sharp_sq_bound (S : SelectedHighLowStructure W m)
    (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m)
    (b : ℝ) (hb : 0 < b) (hbA : b ≤ S.originalAtomMass i)
    (hpositive : 0 < μ (S.D ∩ S.H ∩ {x | b < S.outsideSectionMass x})) :
    2 * (c - m * d) + m + (-m - 2 / 3) * b ^ 2 ≤
      (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  apply le_of_forall_pos_le_add
  intro ε hε
  have hscale : 0 < 8 * b := mul_pos (by norm_num) hb
  obtain ⟨C, J, θ, hC, hJ, hCp, hCD, hCH, hJL, hJI, hzero, hsmall, hθ, hu, hCb, hkeep⟩ :=
    hq.exists_selected_small_diffuse_rerouting hW hd hgap b (ε / (8 * b)) hb
      (div_pos hε hscale) hpositive
  let u := fun p => (1 - θ) * q p + θ * MissingFlow.redirect μ q C J p
  have hstill : ∀ᵐ p ∂μ.prod μ, u p ≠ 0 → S.ρ p.1 ≠ i := hkeep i havoid
  have hret := hu.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
  have hbudget := S.diffuse_middle_sharp_budget hu i hW hd hgap hpeak hret hA
    C hC hCD b hb hCb hbA
  have hp := hu.classMass_properties
  have hsq : Summable (fun j => (S.forwardClassMass u j) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      nlinarith only [(hp.1 j).1, (hp.1 j).2])
  have hsingle := (hsq.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq
    (hu.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [hret] at hsingle
  change (S.originalAtomMass i) ^ 2 ≤ 1 - 2 * density hu.endpoint at hsingle
  have htail := mul_nonneg (sub_nonneg.mpr hell) (sub_nonneg.mpr hsingle)
  have herror := hq.diffuse_endpoint_energy_le_flow_energy_add_error hW hd hgap
    C J hC hJ hCp hCD hCH hJL hJI hzero θ ⟨hθ.1.le, hθ.2.le⟩ b hCb
  rw [hu.endpoint_internal_kernel_integral (shiftedKernel W m) C hC] at hbudget
  have hsmall' : 8 * b * (μ.real C + ∫ x in C, MissingFlow.receipt μ q x ∂μ) < ε := by
    have h := mul_lt_mul_of_pos_left hsmall hscale
    exact h.trans_eq (mul_div_cancel₀ ε hscale.ne')
  nlinarith only [hbudget, htail, herror, hsmall']
theorem ae_middle_diffuse_high_outside_le (S : SelectedHighLowStructure W m)
    (i : S.I) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m)
    {R : ℝ} (hR : 0 < R) (hRA : R ≤ S.originalAtomMass i)
    (hmargin : (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 <
      2 * (c - m * d) + m + (-m - 2 / 3) * R ^ 2) :
    ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ R := by
  have hnull : μ (S.D ∩ S.H ∩ {x | R < S.outsideSectionMass x}) = 0 := by
    by_contra hn
    have hbudget := S.middle_diffuse_high_excess_sharp_sq_bound i hW hd hgap hpeak
      hnonlow hA hell R hR hRA (pos_iff_ne_zero.mpr hn)
    exact (not_lt_of_ge hbudget) hmargin
  have hnot : ∀ᵐ x ∂μ, x ∉ S.D ∩ S.H ∩ {x | R < S.outsideSectionMass x} :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hnot] with x hx hxD hxH
  exact le_of_not_gt (fun h => hx ⟨⟨hxD, hxH⟩, h⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleSharpMissingCap
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
private theorem middle_peak_sharp_tail_budget (S : SelectedHighLowStructure W m)
    {q : Ω × Ω → ℝ} (hq : S.IsFullForwardFlow q) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hret : S.forwardClassMass q i = S.originalAtomMass i)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) :
    0 ≤ 1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2 ∧
      2 * (c - m * d) + m + (-m - 2 / 3) *
        (1 - 2 * density hq.endpoint - (S.originalAtomMass i) ^ 2) ≤
        (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  let A := S.originalAtomMass i
  have hApos : 0 < A := by dsimp only [A]; linarith only [hA.1]
  have hp := hq.classMass_properties
  have hbdd : BddAbove (insert (0 : ℝ) (range (S.forwardClassMass q))) := by
    refine ⟨1, ?_⟩
    rintro y (rfl | ⟨j, rfl⟩)
    · norm_num
    · exact (hp.1 j).2
  have hmax (j : S.I) : S.forwardClassMass q j ≤ S.forwardClassMass q i := by
    rw [← (hpeak q hq).2.1]
    exact le_csSup hbdd (Or.inr (mem_range_self j))
  obtain ⟨_, hσ, _, _, hmiddle, _⟩ :=
    hq.endpoint_sharp_selector_bounds hW hd hgap i (hpeak q hq).1 hmax
  rw [hret] at hσ hmiddle
  have hT : (1 - A) / A ∈ Icc (2 : ℝ) 3 := by
    constructor
    · apply (le_div_iff₀ hApos).mpr
      linarith only [hA.2]
    · apply (div_le_iff₀ hApos).mpr
      linarith only [hA.1]
  have hcost := hmiddle hT
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      (-m) * A ^ 2 = (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 := by
    field_simp
    ring
  have henergy := hq.energy_nonnegative hW hd hgap
  have hbudget := hq.endpoint_budget hW
  refine ⟨hσ, ?_⟩
  change 2 * (c - m * d) + m + (-m - 2 / 3) *
    (1 - 2 * density hq.endpoint - A ^ 2) ≤ _
  nlinarith only [hcost, hid, henergy, hbudget]
theorem middle_common_peak_sharp_gap_bound (S : SelectedHighLowStructure W m) (i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m) :
    2 * (c - m * d) + m ≤
      (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  obtain ⟨hσ, hbudget⟩ := S.middle_peak_sharp_tail_budget hq i hW hd hgap hpeak hret hA
  have htail := mul_nonneg (sub_nonneg.mpr hell) hσ
  linarith only [hbudget, htail]
theorem middle_high_atom_closed_missing_sq_bound (S : SelectedHighLowStructure W m)
    (i j : S.I) (hji : j ≠ i)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hpeak : S.IsCommonForwardPeak d c i)
    (hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = j.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3)) (hell : 2 / 3 ≤ -m) :
    2 * (c - m * d) + m + (-m - 2 / 3) *
      (S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤
      (-1 + 8 * S.originalAtomMass i - (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 := by
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hredirect := hq.atomRedirect_of_stationary hW j j.property hhigh
  have hne : (j : Lp ℝ 2 μ) ≠ i := fun he => hji (Subtype.ext he)
  have hstill := S.atomRedirect_avoids j i hne q havoid
  have hret := hredirect.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
  have hmassJ : S.forwardClassMass (S.atomRedirect j q) j =
      S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val) := by
    rw [S.forwardClassMass_eq_fiber]
    exact hq.atomRedirect_endpoint_mass hW j j.property hhigh
  have hp := hredirect.classMass_properties
  have hsq : Summable (fun k => (S.forwardClassMass (S.atomRedirect j q) k) ^ 2) :=
    hp.2.1.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      nlinarith only [(hp.1 k).1, (hp.1 k).2])
  have htwo := (hsq.sum_le_tsum {i, j} (fun _ _ => sq_nonneg _)).trans_eq
    (hredirect.missing_density_eq_classMass_sq hW hd hgap).symm
  rw [Finset.sum_pair hji.symm, hret, hmassJ] at htwo
  change (S.originalAtomMass i) ^ 2 +
    (S.originalAtomMass j + μ.real (KernelOperator.wholeFiberMissingSet S.ρ j.val)) ^ 2 ≤
      1 - 2 * density hredirect.endpoint at htwo
  obtain ⟨_, hbudget⟩ := S.middle_peak_sharp_tail_budget
    hredirect i hW hd hgap hpeak hret hA
  have htail := mul_le_mul_of_nonneg_left htwo (sub_nonneg.mpr hell)
  nlinarith only [hbudget, htail]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleUnsaturatedSourcePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MiddleUnsaturatedJoinedScalar
open LowerE2Scalar
private theorem gapFloor_gt_floor {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    361 / 6600 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  unfold gapFloor
  rw [lt_div_iff₀ (by positivity)]
  unfold denominator
  norm_num at hq2
  nlinarith [hq.1]
theorem sharp_radius_lt {q A γ T : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hA : A ∈ Icc (3 / 10 : ℝ) (1 / 3)) (hγ : gapFloor q < γ)
    (hcap : (multiplier q - 2 / 3) * T ^ 2 ≤
      (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 - γ) :
    T < 13 / 100 := by
  have hden : 0 < 2 + q := by linarith [hq.1]
  have hell : 9 / 11 ≤ multiplier q := by
    unfold multiplier
    rw [le_div_iff₀ hden]
    linarith [hq.2]
  have hg := (gapFloor_gt_floor hq).trans hγ
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hell9 : (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 ≤
      (-1 + 8 * A - 131 / 11 * A ^ 2) / 6 := by
    nlinarith [mul_nonneg (show 0 ≤ multiplier q - 9 / 11 by linarith) hA2]
  have hbracket : 0 ≤ 8 - 131 / 11 * (1 / 3 + A) := by linarith [hA.2]
  have hmono : (-1 + 8 * A - 131 / 11 * A ^ 2) / 6 ≤ 17 / 297 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.2) hbracket]
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hcoef : 5 / 33 * T ^ 2 ≤ (multiplier q - 2 / 3) * T ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hT2
  have hsq : T ^ 2 < (13 / 100) ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
end Erdos1017.MiddleUnsaturatedJoinedScalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integrable_adjacency_row' (x : Ω) :
    Integrable (adjacencyKernel W x) μ := by
  have hmeas : StronglyMeasurable (adjacencyKernel W x) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  exact Eventually.of_forall (fun z => by
    change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
    exact (adjacency_moment_mem W (x, z)).2)
theorem ae_diffuse_missing_row_le_outside (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, x ∈ S.D → (∫ y, 1 - adjacencyKernel W x y ∂μ) ≤ S.outsideSectionMass x := by
  let Z := actualZeroRelation W m S.ρ
  have hZ : MeasurableSet Z := measurableSet_actualZeroRelation W m S.ρ S.hρ
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hpair : ∀ᵐ z ∂μ.prod μ, z.1 ∈ S.D →
      1 - adjacencyKernel W z.1 z.2 ≤
        {y | (y, z.1) ∈ Z}.indicator (fun _ => (1 : ℝ)) z.2 := by
    filter_upwards [hs, shiftedMoment_symm W m, hW.moment_mem, S.hDcomplete]
      with z hsup hsym hmem hcomp hxD
    by_cases hz : (z.2, z.1) ∈ Z
    · rw [indicator_of_mem (show z.2 ∈ {y | (y, z.1) ∈ Z} from hz)]
      have h0 : 0 ≤ adjacencyKernel W z.1 z.2 := (adjacency_moment_mem W z).1
      linarith only [h0]
    · rw [indicator_of_notMem (show z.2 ∉ {y | (y, z.1) ∈ Z} from hz)]
      have hone : adjacencyKernel W z.1 z.2 = 1 := by
        by_cases hρ : S.ρ z.2 = S.ρ z.1
        · have hyD : z.2 ∈ S.D := by
            rw [S.hDeq] at hxD ⊢
            intro hy
            apply hxD
            simp only [mem_iUnion] at hy ⊢
            obtain ⟨r, hrI, hyr⟩ := hy
            exact ⟨r, hrI, hρ.symm.trans hyr⟩
          exact hcomp hxD hyD
        · have hM : shiftedMoment W m z.swap ≠ 0 := fun h => hz ⟨h, hρ⟩
          have hpos : 0 < shiftedMoment W m z :=
            lt_of_le_of_ne hmem.1 (fun h => hM (hsym.trans h.symm))
          change W.moment CappedColor.adjacency z = 1
          simp only [hsup, hpos, ↓reduceIte]
      rw [hone]
      norm_num
  filter_upwards [Measure.ae_ae_of_ae_prod hpair] with x hx hxD
  have hV : MeasurableSet {y | (y, x) ∈ Z} := measurable_prodMk_right hZ
  calc (∫ y, 1 - adjacencyKernel W x y ∂μ) ≤
        ∫ y, {y | (y, x) ∈ Z}.indicator (fun _ => (1 : ℝ)) y ∂μ :=
        integral_mono_ae ((integrable_const 1).sub (integrable_adjacency_row' x))
          ((integrable_const 1).indicator hV) (hx.mono fun _ hy => hy hxD)
    _ = S.outsideSectionMass x := by
        rw [integral_indicator hV, setIntegral_const, smul_eq_mul, mul_one]
        rfl
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_middle_unsaturated_source_peak_actual (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    m = -LowerE2Scalar.multiplier q ∧ 187 / 1000 < q ∧ 3 * c ≤ d ∧
      ∃ (R : S.ReverseRecovery) (p k : S.I), R.plateau = {p} ∧
        0 < μ (S.reverseCompulsorySource {p}) ∧ k ≠ p ∧
        S.IsCommonForwardPeak d c k ∧ 3 / 10 < S.originalAtomMass k ∧
        (∀ j : S.I, j ≠ k → S.originalAtomMass j < S.originalAtomMass k) ∧
        (2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤
          2 * (S.originalAtomMass k) ^ 2) ∧
        (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.reverseCompulsorySource {p}) ∧
        ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
          adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hqgt, hcount, hγ, R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve,
    hloc⟩ := S.exists_middle_unsaturated_entry hW hq hdq hvalue hderiv hgap hglobal hnull
  refine ⟨hm, hqgt, hcount, R, p, k, hp, hsource, hkp, hpeak, hA, hlargest, hreserve, ?_⟩
  rcases hloc with hsrc | ⟨hjoin, _, _, _, hthird, _, _⟩
  · exact hsrc
  exfalso
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hell : 2 / 3 ≤ -m := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [le_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have hAI : S.originalAtomMass k ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
    ⟨by linarith only [hA], hthird.le⟩
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∉ S.L := by
    obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
    have hjk : j = k := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
    subst hjk
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  have hgapD := S.middle_common_peak_sharp_gap_bound k hW hd hgap hpeak hnonlow hAI hell
  set A := S.originalAtomMass k with hAdef
  set γ := 2 * (c - m * d) + m with hγdef
  set D := (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 with hDdef
  have hcoef : 0 < -m - 2 / 3 := by
    rw [hneg]
    unfold LowerE2Scalar.multiplier
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith only [hq.1])]
    linarith only [hq.2]
  have hrad : 0 ≤ (D - γ) / (-m - 2 / 3) := div_nonneg (by linarith only [hgapD]) hcoef.le
  set T := Real.sqrt ((D - γ) / (-m - 2 / 3)) with hTdef
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T ^ 2 = (D - γ) / (-m - 2 / 3) := Real.sq_sqrt hrad
  have hTcap : (-m - 2 / 3) * T ^ 2 = D - γ := by
    rw [hTsq, mul_div_cancel₀ _ hcoef.ne']
  have hTsmall : T < 13 / 100 := by
    apply MiddleUnsaturatedJoinedScalar.sharp_radius_lt ⟨hqgt.le, hq.2.le⟩
      ⟨hA.le, hthird.le⟩ hγ
    rw [← hneg]
    change (-m - 2 / 3) * T ^ 2 ≤ D - γ
    exact hTcap.le
  have hTA : T < A := by linarith only [hTsmall, hA]
  have hdust : ∀ᵐ x ∂μ, x ∈ S.D → x ∈ S.H → S.outsideSectionMass x ≤ T := by
    have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ S.D → x ∈ S.H →
        S.outsideSectionMass x ≤ T + (A - T) / ((n : ℝ) + 2) := by
      rw [ae_all_iff]
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hstep : 0 < (A - T) / ((n : ℝ) + 2) := div_pos (by linarith only [hTA]) hn
      have hstepA : (A - T) / ((n : ℝ) + 2) ≤ A - T := by
        rw [div_le_iff₀ hn]
        nlinarith only [hTA, hn, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hRpos : 0 < T + (A - T) / ((n : ℝ) + 2) := by linarith only [hT0, hstep]
      have hmargin : D < γ + (-m - 2 / 3) * (T + (A - T) / ((n : ℝ) + 2)) ^ 2 := by
        have hsq : T ^ 2 < (T + (A - T) / ((n : ℝ) + 2)) ^ 2 := by nlinarith only [hT0, hstep]
        nlinarith only [hTcap, mul_lt_mul_of_pos_left hsq hcoef]
      exact S.ae_middle_diffuse_high_outside_le k hW hd hgap hpeak hnonlow hAI hell hRpos
        (by linarith only [hstepA]) hmargin
    filter_upwards [hall] with x hx hxD hxH
    by_contra hlt
    have hδ : 0 < S.outsideSectionMass x - T := by linarith only [lt_of_not_ge hlt]
    obtain ⟨n, hn⟩ := exists_nat_gt ((A - T) / (S.outsideSectionMass x - T))
    have hbound := hx n hxD hxH
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlarge : A - T < (S.outsideSectionMass x - T) * ((n : ℝ) + 2) := by
      rw [div_lt_iff₀ hδ] at hn
      nlinarith only [hn, hδ]
    have hsmall : (A - T) / ((n : ℝ) + 2) < S.outsideSectionMass x - T := by
      rw [div_lt_iff₀ hn2]
      exact hlarge
    linarith only [hbound, hsmall]
  have hC : MeasurableSet (S.reverseCompulsorySource {p}) := R.singleton_measurableSet_source p hp
  have hrows := S.ae_diffuse_missing_row_le_outside hW hd hgap
  have hrow := S.ae_source_sharp_row_of_caps R hW hd hgap p k hp hjoin
    (γ := γ) (ell := -m) (D := D)
    (fun j hjk hH => S.middle_high_atom_closed_missing_sq_bound k j hjk hW hd hgap hpeak
      hnonlow hH hAI hell)
    (by
      filter_upwards [ae_restrict_of_ae hdust, ae_restrict_of_ae hrows, ae_restrict_mem hC]
        with x hxd hxr hxC hxI
      have hxD : x ∈ S.D := by
        rw [S.hDeq]
        intro hx
        simp only [mem_iUnion] at hx
        obtain ⟨r, hrI, hxr⟩ := hx
        exact hxI (by rw [show S.ρ x = r from hxr]; exact hrI)
      have hr := (hxr hxD).trans (hxd hxD hxC.1)
      have hr0 : 0 ≤ ∫ y, 1 - adjacencyKernel W x y ∂μ := integral_nonneg (fun y =>
        sub_nonneg.mpr (adjacency_moment_mem W (x, y)).2)
      have hsq : (∫ y, 1 - adjacencyKernel W x y ∂μ) ^ 2 ≤ T ^ 2 :=
        pow_le_pow_left₀ hr0 hr 2
      nlinarith only [hTcap, mul_le_mul_of_nonneg_left hsq hcoef.le])
  exact S.not_middle_unsaturated_joined R hW hq hdq hvalue hderiv hgap hglobal hnull
    p k hp hkp hsource hpeak hjoin hrow
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddlePrivateUnsaturatedScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddlePrivateUnsaturatedScalar
open LowerE2Scalar
theorem multiplier_lt {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    multiplier q < 83 / 100 := by
  unfold multiplier
  rw [div_lt_iff₀ (by linarith [hq.1])]
  linarith [hq.1]
theorem gapFloor_gt {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    27 / 500 < gapFloor q := by
  have hR := denominator_pos (by linarith [hq.1] : (0 : ℝ) ≤ q)
  unfold gapFloor
  rw [lt_div_iff₀ (by positivity)]
  unfold denominator
  nlinarith [hq.1, hq.2]
theorem surplus_lt {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    (1 - missingMass q) / 2 - 3 * Benchmark.twoHeadValue ((q + 2) / 3) < 1 / 100 := by
  have hq0 : (0 : ℝ) ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hid := pairFloor_eq_twoHeadValue hq0
  have h2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  have h3 : (187 / 1000 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq.1 3
  have h3' : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq.2 3
  have h4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq.2 4
  have hpoly : -100 * pairNumerator q < 8 * denominator q ^ 2 := by
    unfold pairNumerator denominator
    norm_num at h2 h3 h3' h4
    nlinarith [hq.1, hq.2]
  have hfloor : -(2 * pairFloor q) < 1 / 100 := by
    unfold pairFloor
    rw [neg_lt, mul_div_assoc', lt_div_iff₀ (by positivity)]
    linarith
  linarith
theorem phase_false {A b a γ ℓ R L E β Z : ℝ}
    (hA : 3 / 10 < A) (hA3 : 3 * A + b ≤ 1) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (ha4 : a < 4 / 25)
    (hR : 2 * R = A * (3 * A + b - 1) + L) (hL0 : 0 ≤ L) (hL : 3 * L ≤ E)
    (hE : E < 1 / 100)
    (hγ : 27 / 500 < γ) (hl0 : 0 ≤ ℓ) (hl : ℓ < 83 / 100)
    (hβ1 : β ≤ 1) (hβ0 : -ℓ ≤ β) (hZ : γ + ℓ * (a + b) ≤ Z)
    (hphase : (A - a) * Z ≤ R * β) : False := by
  have hAa : 7 / 50 < A - a := by linarith
  have hZpos : 0 < Z := by nlinarith [mul_nonneg hl0 (add_nonneg ha hb)]
  have hlhs : 7 / 50 * (27 / 500) < (A - a) * Z := by
    have h1 : 7 / 50 * Z < (A - a) * Z := mul_lt_mul_of_pos_right hAa hZpos
    nlinarith [mul_nonneg hl0 (add_nonneg ha hb)]
  rcases lt_trichotomy R 0 with hneg | hzero | hpos
  ·
    have hneg' : -R ≤ A * (1 - 3 * A - b) / 2 := by linarith
    have hstar : R * β ≤ ℓ * (A * (1 - 3 * A - b) / 2) := by
      have h1 : R * β = (-R) * (-β) := by ring
      have h2 : (-R) * (-β) ≤ (-R) * ℓ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (-R) * ℓ ≤ (A * (1 - 3 * A - b) / 2) * ℓ :=
        mul_le_mul_of_nonneg_right hneg' hl0
      linarith
    have hcap : (A - a) * (γ + ℓ * (a + b)) ≤ (A - a) * Z :=
      mul_le_mul_of_nonneg_left hZ (by linarith)
    have hconcave : ℓ * (A * (1 - 3 * A - b) / 2) < (A - a) * (γ + ℓ * (a + b)) := by
      have hAup : A ≤ 1 / 3 := by linarith
      have h1 : 0 ≤ ℓ * ((A - a) * a) := mul_nonneg hl0 (by nlinarith)
      have h2 : 0 ≤ ℓ * ((A - a) * b + A * b / 2) := mul_nonneg hl0 (by nlinarith)
      have h3 : ℓ * (A * (1 - 3 * A) / 2) ≤ ℓ * (A / 20) := by
        apply mul_le_mul_of_nonneg_left _ hl0
        nlinarith
      have h4 : (A - a) * γ > 7 / 50 * γ := by nlinarith
      nlinarith
    linarith
  · rw [hzero, zero_mul] at hphase
    linarith
  ·
    have hRup : R ≤ E / 6 := by nlinarith
    have hRβ : R * β ≤ R := by nlinarith
    linarith
end Erdos1017.MiddlePrivateUnsaturatedScalar
end
end
-- SelectedMiddlePrivateUnsaturatedInsertion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.PrivatePhysicalPrimal
private theorem cons_pairs {Ω : Type*} {n : ℕ} (Q : Ω × Ω → Prop) (x : Ω) (v : Fin n → Ω)
    (hx : ∀ j, Q (x, v j) ∧ Q (v j, x)) (hv : ∀ a b, a ≠ b → Q (v a, v b)) :
    ∀ a b : Fin (n + 1), a ≠ b →
      Q ((Fin.cons x v : Fin (n + 1) → Ω) a, (Fin.cons x v : Fin (n + 1) → Ω) b) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact (hab rfl).elim
    | succ b => simpa using (hx b).1
  | succ a =>
    cases b using Fin.cases with
    | zero => simpa using (hx a).2
    | succ b => simpa using hv a b (fun h => hab (by rw [h]))
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
theorem ae_averaged_insertion (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (X X' : Set Ω) (hX : MeasurableSet X)
    (hjoin : ∀ᵐ z ∂μ.prod μ, z.1 ∈ X → z.2 ∉ X' → S.ρ z.2 ≠ p.val →
      PhysicalRepresentative.adjacency W m z.1 z.2 = true) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, (∃ j, S.ρ (v j) = i.val) → (∀ j, v j ∉ X') →
      (∑ j, ∫ x in X, PhysicalRepresentative.charge W m x (v j) ∂μ) ≤ 0 := by
  let G : Ω × Ω → Bool := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y : Ω × Ω → ℝ := Function.uncurry (PhysicalRepresentative.charge W m)
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency W m
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb : ∀ z, |Y z| ≤ 3 := fun z => PhysicalRepresentative.charge_bound W m z.1 z.2
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  by_cases hn : 2 ≤ n
  swap
  · have hz : P.laws n = 0 := by
      interval_cases n
      · exact P.feasible.1
      · exact P.feasible.2.1
    rw [hz, ae_zero]
    exact Filter.eventually_bot
  have : IsFiniteMeasure (P.laws n) := P.finite n
  have hdemand : PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ a b : Fin n, a ≠ b →
      (P.laws n).map (fun v => (v a, v b)) ≪ μ.prod μ := fun a b hab =>
    (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 n ⟨(a, b), hab⟩).trans hdemand
  let Reg : Set (Ω × Ω) := {z | PhysicalCliqueRepresentative.PairRegular μ G Y z}
  have hReg : ∀ᵐ z ∂μ.prod μ, z ∈ Reg :=
    PhysicalCliqueRepresentative.ae_pairRegular μ hG hY 3 hYb
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hgood : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, (x, y) ∈ Reg ∧ (y, x) ∈ Reg ∧
      (x ∈ X → y ∉ X' → S.ρ y ≠ p.val → G (x, y) = true) := by
    have h1 : ∀ᵐ z ∂μ.prod μ, (z.2, z.1) ∈ Reg ∧ z ∈ Reg ∧
        (z.2 ∈ X → z.1 ∉ X' → S.ρ z.1 ≠ p.val → G (z.2, z.1) = true) := by
      filter_upwards [hswap.ae hReg, hReg, hswap.ae hjoin] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact Measure.ae_ae_of_ae_prod h1
  have hcoord : ∀ᵐ v ∂P.laws n, ∀ j, ∀ᵐ x ∂μ, (x, v j) ∈ Reg ∧ (v j, x) ∈ Reg ∧
      (x ∈ X → v j ∉ X' → S.ρ (v j) ≠ p.val → G (x, v j) = true) := by
    apply ae_all_iff.mpr
    intro j
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable
      ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs
        μ hn _ hpairs j).ae_le hgood)
  have hpr : ∀ᵐ v ∂P.laws n, ∀ a b, a ≠ b → (v a, v b) ∈ Reg := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ h => (h hab).elim)
    · exact (ae_of_ae_map ((measurable_pi_apply a).prodMk
        (measurable_pi_apply b)).aemeasurable ((hpairs a b hab).ae_le hReg)).mono
          (fun _ h _ => h)
  filter_upwards [hcoord, hpr, P.feasible.2.2.1 n, P.tight_physical n, P.unique_roots n]
    with v hc hr hcl ht hu hroot havoid
  obtain ⟨k, hk⟩ := hroot
  have hnoP : ∀ j, S.ρ (v j) ≠ p.val := by
    intro j hj
    have hjk := hu j k (Or.inr hj) (Or.inl hk)
    subst hjk
    exact P.distinct_roots (Subtype.ext (hk.symm.trans hj))
  have hx : ∀ᵐ x ∂μ.restrict X,
      (∑ j, PhysicalRepresentative.charge W m x (v j)) ≤ 0 := by
    have hall := ae_all_iff.mpr hc
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hX] with x hxj hxX
    have hadj (j : Fin n) : G (x, v j) = true := (hxj j).2.2 hxX (havoid j) (hnoP j)
    have hcl' : PhysicalCliqueRepresentative.Clique G (Fin.cons x v : Fin (n + 1) → Ω) :=
      cons_pairs (fun z => G z = true) x v
        (fun j => ⟨hadj j, by
          change PhysicalRepresentative.adjacency W m (v j) x = true
          rw [PhysicalRepresentative.adjacency_symm]
          exact hadj j⟩) hcl
    have hreg := cons_pairs (· ∈ Reg) x v (fun j => ⟨(hxj j).1, (hxj j).2.1⟩) hr
    have hle := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY 3
      (by norm_num) hYb htest (n + 1) _ hcl' hreg
    rw [PhysicalTriangleExposure.charge_cons Y (PhysicalRepresentative.charge_symm W m) v x,
      ht] at hle
    change (∑ j, Y (x, v j)) ≤ 0
    linarith
  have hint (j : Fin n) :
      Integrable (fun x => PhysicalRepresentative.charge W m x (v j)) (μ.restrict X) :=
    Integrable.of_bound ((PhysicalRepresentative.measurable_charge W m).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 3
      (Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m x (v j)))
  rw [← integral_finsetSum _ (fun j _ => hint j)]
  exact integral_nonpos_of_ae hx
end Erdos1017.CappedModel.SelectedHighLowStructure.PrivatePhysicalPrimal
end
end
-- SelectedUniversalTwoHeadClique
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem tupleCharge_four {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z w : Ω) (hsym : ∀ a b, Y a b = Y b a) :
    FiniteArity.tupleCharge Y ![x, y, z, w] =
      Y x y + Y x z + Y x w + Y y z + Y y w + Y z w := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
    Fin.sum_univ_succ, hsym y x, hsym z x, hsym w x, hsym z y, hsym w y, hsym w z]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_universal_saturated_four_clique
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ q ∂μ.prod μ, S.ρ q.1 ≠ r.val → S.ρ q.2 ≠ r.val →
      q.1 ∈ S.rootNeighborhood p → q.2 ∈ S.rootNeighborhood p →
        PhysicalRepresentative.adjacency W m q.1 q.2 = true →
          PhysicalRepresentative.charge W m q.1 q.2 ≤
            -(S.rootChargeRow r q.1 + S.rootChargeRow p q.1) -
              (S.rootChargeRow r q.2 + S.rootChargeRow p q.2) := by
  let G := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let Ir := {x | S.ρ x = r.val}
  let Ip := {x | S.ρ x = p.val}
  have hIr := S.hfibers r.val r.property
  have hIp := S.hfibers p.val p.property
  have hs := hW.strict_gap_structure hd hgap
  have hfull :=
    PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic 4
  have hrowr : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val →
      (G q.1 q.2 = true ↔ S.ρ q.2 ≠ r.val) ∧ Y q.1 q.2 = S.rootChargeRow r q.2 := by
    filter_upwards [S.neutral_atom_physical_adjacency r hW hd hgap hN,
      S.ae_root_charge r hW hd hgap] with q hG hY hr
    exact ⟨hG hr, hY hr⟩
  have hrowp : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = p.val →
      (G q.1 q.2 = true ↔ q.2 ∈ S.rootNeighborhood p) ∧
        Y q.1 q.2 = S.rootChargeRow p q.2 := by
    filter_upwards [S.ae_root_adjacency p hW hd hgap,
      S.ae_root_charge p hW hd hgap] with q hG hY hp
    exact ⟨hG hp, hY hp⟩
  have hsat : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = r.val → S.ρ q.2 = p.val → Y q.1 q.2 = 1 := by
    filter_upwards [hpair.2, PhysicalRepresentative.charge_ae_eq W m hs.strict_support]
      with q hq he hr hp
    exact he.trans (hq hr hp)
  have hsections := FiniteArity.ae_root_sections μ 3 _ hfull
  obtain ⟨x, hxIr, hxtest, hxrow, hxsat⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIr.2.1.ne'
      ((ae_restrict_of_ae hsections).and
        ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hrowr)).and
          (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hsat))))
  have hsections' := FiniteArity.ae_root_sections μ 2 _ hxtest
  obtain ⟨y, hyIp, hytest, hyrow, hxy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIp.2.1.ne'
      ((ae_restrict_of_ae hsections').and
        ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hrowp)).and
          (ae_restrict_of_ae hxsat)))
  have hxyY : Y x y = 1 := hxy hxIr hyIp
  have hxyG : G x y = true := by
    by_contra hn
    have hz := PhysicalRepresentative.charge_zero_of_nonedge W m x y (Bool.eq_false_iff.mpr hn)
    linarith
  have hpairTest : ∀ᵐ q ∂μ.prod μ, FiniteArity.TupleClique G ![x, y, q.1, q.2] →
      FiniteArity.tupleCharge Y ![x, y, q.1, q.2] ≤ 1 := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (q : Ω × Ω) :
        Fin.cons x (Fin.cons y ((MeasurableEquiv.finTwoArrow (α := Ω)).symm q)) =
          ![x, y, q.1, q.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hytest] with q hq
    simpa only [hvec] using hq
  filter_upwards [hpairTest, Measure.quasiMeasurePreserving_fst.ae hxrow,
    Measure.quasiMeasurePreserving_snd.ae hxrow, Measure.quasiMeasurePreserving_fst.ae hyrow,
    Measure.quasiMeasurePreserving_snd.ae hyrow] with q ht hrz hrw hpz hpw hzr hwr hzp hwp hzw
  have hxz := (hrz hxIr).1.mpr hzr
  have hxw := (hrw hxIr).1.mpr hwr
  have hyz := (hpz hyIp).1.mpr hzp
  have hyw := (hpw hyIp).1.mpr hwp
  have hsym : ∀ a b, G a b = G b a := PhysicalRepresentative.adjacency_symm W m
  have hclique : FiniteArity.TupleClique G ![x, y, q.1, q.2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at * <;>
      first | exact hxyG | exact hxz | exact hxw | exact hyz | exact hyw | exact hzw |
        exact (hsym _ _).trans hxyG | exact (hsym _ _).trans hxz |
        exact (hsym _ _).trans hxw | exact (hsym _ _).trans hyz |
        exact (hsym _ _).trans hyw | exact (hsym _ _).trans hzw
  have hbound := ht hclique
  rw [tupleCharge_four Y x y q.1 q.2 (PhysicalRepresentative.charge_symm W m),
    hxyY, (hrz hxIr).2, (hrw hxIr).2, (hpz hyIp).2, (hpw hyIp).2] at hbound
  change Y q.1 q.2 ≤ _
  linarith
theorem ae_universal_saturated_common_score_nonpos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → x ∈ S.rootNeighborhood p →
      S.rootChargeRow r x + S.rootChargeRow p x ≤ 0 := by
  have hconstant := S.ae_rootChargeRow_on_constant_block r p hW hd hgap 1 hpair.2
  have htri := Measure.ae_ae_of_ae_prod (S.ae_universal_root_triangle r hW hd hgap hN)
  have hrow : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = p.val →
      (PhysicalRepresentative.adjacency W m q.1 q.2 = true ↔ q.2 ∈ S.rootNeighborhood p) ∧
        PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow p q.2 := by
    filter_upwards [S.ae_root_adjacency p hW hd hgap,
      S.ae_root_charge p hW hd hgap] with q ha hy hp
    exact ⟨ha hp, hy hp⟩
  obtain ⟨y, hy, hc, ht, hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    (hconstant.and ((ae_restrict_of_ae htri).and
      (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hrow))))
  have hyn : S.ρ y ≠ r.val := fun he =>
    hpair.1 (Subtype.ext (he.symm.trans hy))
  filter_upwards [ht, hr] with x hx hrow hxout hxp
  have h := hx hyn hxout ((hrow hy).1.mpr hxp)
  rw [hc, (hrow hy).2] at h
  linarith
theorem ae_universal_saturated_common_charge_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ q ∂μ.prod μ, S.ρ q.1 ≠ r.val → S.ρ q.2 ≠ r.val →
      q.1 ∈ S.rootNeighborhood p → q.2 ∈ S.rootNeighborhood p →
        chargeKernel W q.1 q.2 ≤ -(S.rootChargeRow r q.1 + S.rootChargeRow p q.1) -
          (S.rootChargeRow r q.2 + S.rootChargeRow p q.2) := by
  have hscore := S.ae_universal_saturated_common_score_nonpos r p hpair hW hd hgap hN
  filter_upwards [S.ae_universal_saturated_four_clique r p hpair hW hd hgap hN,
    Measure.quasiMeasurePreserving_fst.ae hscore, Measure.quasiMeasurePreserving_snd.ae hscore,
    PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
    with q hfour hx hy he hxr hyr hxp hyp
  by_cases hA : PhysicalRepresentative.adjacency W m q.1 q.2 = true
  · rw [← he]
    exact hfour hxr hyr hxp hyp hA
  · have hz := PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2
      (Bool.eq_false_iff.mpr hA)
    rw [← he, hz]
    linarith [hx hxr hxp, hy hyr hyp]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UniversalSignedPrice
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.UniversalSignedPrice
def priceFunction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Set Ω) (a D : Ω → ℝ)
    (A b γ θ ax j v : ℝ) : ℝ :=
  ∫ h in H, max (b * v - γ + (D h - θ) * j) 0 /
    (A - a h - ax) ∂μ
theorem atom_square_le_total {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H I : Set Ω) (a : Ω → ℝ)
    (hfi : IntegrableOn a H μ)
    (ha : 0 ≤ᵐ[μ.restrict H] a)
    (hIH : I ≤ᵐ[μ] H)
    (hconst : a =ᵐ[μ.restrict I] fun _ => μ.real I) :
    (μ.real I) ^ 2 ≤ ∫ x in H, a x ∂μ := by
  have hle := setIntegral_mono_set hfi ha hIH
  have hI : (∫ x in I, a x ∂μ) = μ.real I * μ.real I := by
    rw [integral_congr_ae hconst, setIntegral_const, smul_eq_mul]
  rw [hI] at hle
  simpa only [pow_two] using hle
theorem setIntegral_pos_of_ae_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (B : Set Ω) (hB : MeasurableSet B)
    (hBpos : 0 < μ B) (f : Ω → ℝ)
    (hfi : IntegrableOn f B μ)
    (hf : ∀ᵐ x ∂μ.restrict B, 0 < f x) :
    0 < ∫ x in B, f x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hf.mono (fun _ h => h.le)) hfi]
  have hsupport : Function.support f ∩ B =ᵐ[μ] B := by
    have hbase := (ae_restrict_iff' hB).mp hf
    filter_upwards [hbase] with x hx
    exact ⟨fun h => h.2, fun h => ⟨by
      change f x ≠ 0
      exact ne_of_gt (hx h), h⟩⟩
  rw [measure_congr hsupport]
  exact hBpos
theorem zero_price_numerator (γ θ R D j : ℝ)
    (hD : D ≤ 1 - θ) (hj : 0 ≤ j) (hjR : j ≤ R)
    (hmargin : max (1 - 2 * θ) 0 * R < γ) :
    max (-γ + (D - θ) * j) 0 = 0 := by
  have hcoef : D - θ ≤ max (1 - 2 * θ) 0 := by
    exact (by linarith : D - θ ≤ 1 - 2 * θ).trans (le_max_left _ _)
  have hmax : 0 ≤ max (1 - 2 * θ) 0 := le_max_right _ _
  have hprod : (D - θ) * j ≤ max (1 - 2 * θ) 0 * R := by
    nlinarith [mul_nonneg hmax (sub_nonneg.mpr hjR),
      mul_nonneg (sub_nonneg.mpr hcoef) hj]
  rw [max_eq_right (by linarith : -γ + (D - θ) * j ≤ 0)]
theorem priceFunction_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (a D : Ω → ℝ)
    (A b γ θ ax j R : ℝ)
    (hD : ∀ᵐ h ∂μ.restrict H, D h ≤ 1 - θ)
    (hj : 0 ≤ j) (hjR : j ≤ R)
    (hmargin : max (1 - 2 * θ) 0 * R < γ) :
    priceFunction μ H a D A b γ θ ax j 0 = 0 := by
  unfold priceFunction
  have heq : (fun h => max (b * 0 - γ + (D h - θ) * j) 0 /
      (A - a h - ax)) =ᵐ[μ.restrict H] (fun _ => (0 : ℝ)) := by
    filter_upwards [hD] with h hh
    simp only [mul_zero, zero_sub]
    rw [zero_price_numerator γ θ R (D h) j hh hj hjR hmargin]
    simp
  rw [integral_congr_ae heq]
  simp
theorem copied_charge_le_price_integrand
    (A ah ax v numerator error : ℝ)
    (hden : 0 < A - ah - ax) (herror : 0 ≤ error)
    (hcopy : 0 < v → (A - ah - ax) * v ≤ numerator + error) :
    v ≤ max numerator 0 / (A - ah - ax) + error / (A - ah - ax) := by
  by_cases hv : 0 < v
  · have hnum := le_max_left numerator 0
    have hbound := hcopy hv
    calc
      v ≤ (max numerator 0 + error) / (A - ah - ax) :=
        (le_div_iff₀ hden).mpr (by nlinarith only [hbound, hnum])
      _ = _ := add_div _ _ _
  · have hpos : 0 ≤ max numerator 0 / (A - ah - ax) +
        error / (A - ah - ax) := add_nonneg (div_nonneg (le_max_right _ _) hden.le)
        (div_nonneg herror hden.le)
    exact (le_of_not_gt hv).trans hpos
theorem positive_deficit_ratio_le (θ k DH a D : ℝ)
    (hθ : 0 ≤ θ) (hθhalf : θ < 1 / 2)
    (hk : 0 < k) (hDH : 0 ≤ DH) (hDHk : DH < θ * k)
    (hak : a < k)
    (hD : 0 ≤ D) (hDmax : D ≤ 1 - θ)
    (hbudget : a * D ≤ DH) :
    max (D - θ) 0 / (k - a) ≤
      D * (1 - 2 * θ) / (k * (1 - θ) - DH) := by
  have hka : 0 < k - a := by linarith
  have hθpos : 0 < θ := by
    by_contra hn
    have : θ = 0 := le_antisymm (le_of_not_gt hn) hθ
    subst θ
    nlinarith
  have hden : 0 < k * (1 - θ) - DH := by
    have htwo : 0 < 1 - 2 * θ := by linarith
    nlinarith [mul_pos hk htwo]
  by_cases hDθ : D ≤ θ
  · rw [max_eq_right (sub_nonpos.mpr hDθ), zero_div]
    exact div_nonneg (mul_nonneg hD (by linarith)) hden.le
  · have hDθpos : 0 < D - θ := sub_pos.mpr (lt_of_not_ge hDθ)
    rw [max_eq_left hDθpos.le]
    apply (div_le_div_iff₀ hka hden).2
    have hfirst : 0 ≤ (1 - θ - D) * (k * θ - a * D) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hsecond : 0 ≤ (D - θ) * (DH - a * D) :=
      mul_nonneg hDθpos.le (by linarith)
    have hid :
        D * (1 - 2 * θ) * (k - a) -
          (D - θ) * (k * (1 - θ) - DH) =
        (1 - θ - D) * (k * θ - a * D) +
          (D - θ) * (DH - a * D) := by ring
    linarith
theorem reciprocal_denominator_le (A z α a ax : ℝ)
    (hk : 0 < A - z) (hα : α < A - z)
    (ha : 0 ≤ a) (haα : a ≤ α) (hax : ax ≤ z) :
    1 / (A - a - ax) ≤
      1 / (A - z) + a / ((A - z) * (A - z - α)) := by
  let k := A - z
  have hk' : 0 < k := hk
  have hα' : α < k := hα
  have hka : 0 < k - a := by dsimp [k] at *; linarith
  have hden : 0 < A - a - ax := by dsimp [k] at *; linarith
  have hfirst : 1 / (A - a - ax) ≤ 1 / (k - a) := by
    apply (div_le_div_iff₀ hden hka).2
    nlinarith
  have hsecond : 1 / (k - a) ≤ 1 / k + a / (k * (k - α)) := by
    have hαden : 0 < k - α := by linarith
    have hprod : 0 < k * (k - α) := mul_pos hk' hαden
    have hratio : a / (k * (k - a)) ≤ a / (k * (k - α)) := by
      apply (div_le_div_iff₀ (mul_pos hk' hka) hprod).2
      nlinarith [mul_nonneg ha (sub_nonneg.mpr haα)]
    have hid : 1 / (k - a) = 1 / k + a / (k * (k - a)) := by
      field_simp
      ring
    rw [hid]
    simpa only [add_comm] using add_le_add_left hratio (1 / k)
  exact hfirst.trans (by simpa only [k] using hsecond)
theorem reciprocal_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Set Ω) (a : Ω → ℝ) (A z α ax q : ℝ)
    (hk : 0 < A - z) (hα : α < A - z) (hax : ax ≤ z)
    (ha : IntegrableOn a H μ)
    (hrec : IntegrableOn (fun x => 1 / (A - a x - ax)) H μ)
    (haBounds : ∀ᵐ x ∂μ.restrict H, 0 ≤ a x ∧ a x ≤ α)
    (hquare : (∫ x in H, a x ∂μ) ≤ q) :
    (∫ x in H, 1 / (A - a x - ax) ∂μ) ≤
      μ.real H / (A - z) + q / ((A - z) * (A - z - α)) := by
  have hden : 0 < (A - z) * (A - z - α) :=
    mul_pos hk (sub_pos.mpr hα)
  have hupper : (∫ x in H, 1 / (A - a x - ax) ∂μ) ≤
      ∫ x in H, 1 / (A - z) + a x / ((A - z) * (A - z - α)) ∂μ := by
    apply integral_mono_ae hrec
      ((integrable_const (1 / (A - z))).add (ha.div_const _))
    filter_upwards [haBounds] with x hx
    exact reciprocal_denominator_le A z α (a x) ax hk hα hx.1 hx.2 hax
  have hdiv : (∫ x in H, a x / ((A - z) * (A - z - α)) ∂μ) =
      (∫ x in H, a x ∂μ) / ((A - z) * (A - z - α)) :=
    integral_div _ _
  rw [integral_add (integrable_const (1 / (A - z))) (ha.div_const _),
    hdiv, setIntegral_const, smul_eq_mul] at hupper
  have hq : (∫ x in H, a x ∂μ) / ((A - z) * (A - z - α)) ≤
      q / ((A - z) * (A - z - α)) :=
    div_le_div_of_nonneg_right hquare hden.le
  calc
    _ ≤ μ.real H * (1 / (A - z)) +
        (∫ x in H, a x ∂μ) / ((A - z) * (A - z - α)) := hupper
    _ ≤ _ := by
      simpa only [div_eq_mul_inv, one_mul, add_comm] using add_le_add_left hq (μ.real H * (A - z)⁻¹)
theorem positive_deficit_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (H : Set Ω) (a D : Ω → ℝ) (θ k DH : ℝ)
    (hθ : 0 ≤ θ) (hθhalf : θ < 1 / 2)
    (hk : 0 < k) (hDH : 0 ≤ DH) (hDHk : DH < θ * k)
    (hDint : IntegrableOn D H μ)
    (hratio : IntegrableOn (fun x => max (D x - θ) 0 / (k - a x)) H μ)
    (hDsum : (∫ x in H, D x ∂μ) = DH)
    (hpoint : ∀ᵐ x ∂μ.restrict H,
      a x < k ∧ 0 ≤ D x ∧ D x ≤ 1 - θ ∧ a x * D x ≤ DH) :
    (∫ x in H, max (D x - θ) 0 / (k - a x) ∂μ) ≤
      DH * (1 - 2 * θ) / (k * (1 - θ) - DH) := by
  let c := (1 - 2 * θ) / (k * (1 - θ) - DH)
  have hpt : ∀ᵐ x ∂μ.restrict H,
      max (D x - θ) 0 / (k - a x) ≤ D x * c := by
    filter_upwards [hpoint] with x hx
    simpa only [c, div_eq_mul_inv, mul_assoc] using
      positive_deficit_ratio_le θ k DH (a x) (D x)
        hθ hθhalf hk hDH hDHk hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  have hbound := integral_mono_ae hratio (hDint.mul_const c) hpt
  rw [integral_mul_const, hDsum] at hbound
  simpa only [c, div_eq_mul_inv, mul_assoc] using hbound
theorem nonpositive_deficit_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (a D : Ω → ℝ) (θ k : ℝ)
    (hθ : 1 / 2 ≤ θ)
    (hD : ∀ᵐ x ∂μ.restrict H, D x ≤ 1 - θ) :
    (∫ x in H, max (D x - θ) 0 / (k - a x) ∂μ) = 0 := by
  have hzero : ∀ᵐ x ∂μ.restrict H,
      max (D x - θ) 0 / (k - a x) = 0 := by
    filter_upwards [hD] with x hx
    rw [max_eq_right (by linarith : D x - θ ≤ 0), zero_div]
  rw [integral_congr_ae hzero]
  simp
theorem positive_part_chord (base endpoint t : ℝ)
    (hbase : base ≤ 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max ((1 - t) * base + t * endpoint) 0 ≤ t * max endpoint 0 := by
  have h1t : 0 ≤ 1 - t := by linarith
  by_cases hend : endpoint ≤ 0
  · rw [max_eq_right hend]
    have hbaseprod := mul_nonpos_of_nonneg_of_nonpos h1t hbase
    have hendprod := mul_nonpos_of_nonneg_of_nonpos ht0 hend
    rw [max_eq_right (by linarith : (1 - t) * base + t * endpoint ≤ 0)]
    simp
  · rw [max_eq_left (le_of_not_ge hend)]
    apply max_le
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos h1t hbase]
    · exact mul_nonneg ht0 (le_of_not_ge hend)
theorem priced_numerator_chord (b γ offset d ell : ℝ)
    (hell : 0 < ell) (hd : d ∈ Icc (0 : ℝ) ell)
    (hbase : -γ + offset ≤ 0) :
    max (b * d - γ + offset) 0 ≤
      (d / ell) * max (b * ell - γ + offset) 0 := by
  have ht0 : 0 ≤ d / ell := div_nonneg hd.1 hell.le
  have ht1 : d / ell ≤ 1 := (div_le_one₀ hell).2 hd.2
  have heq : (1 - d / ell) * (-γ + offset) +
      (d / ell) * (b * ell - γ + offset) = b * d - γ + offset := by
    field_simp
    ring
  rw [← heq]
  exact positive_part_chord (-γ + offset) (b * ell - γ + offset)
    (d / ell) hbase ht0 ht1
theorem endpoint_numerator_le (R e j : ℝ)
    (hj : 0 ≤ j) :
    max (R + e * j) 0 ≤ max R 0 + max e 0 * j := by
  apply max_le
  · have hR : R ≤ max R 0 := le_max_left _ _
    have he : e ≤ max e 0 := le_max_left _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hj]
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) hj)
theorem endpoint_numerator_le_of_nonpos (R e j : ℝ)
    (hR : R ≤ 0) (hj : 0 ≤ j) :
    max (R + e * j) 0 ≤ max e 0 * j := by
  simpa only [max_eq_right hR, zero_add] using endpoint_numerator_le R e j hj
theorem integrable_priceFunction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (a D : Ω → ℝ)
    (A b γ θ ax j v : ℝ)
    (ha : AEStronglyMeasurable a (μ.restrict H))
    (hD : AEStronglyMeasurable D (μ.restrict H))
    (hj : 0 ≤ j)
    (hden : ∀ᵐ h ∂μ.restrict H, 0 < A - a h - ax)
    (hrec : IntegrableOn (fun h => 1 / (A - a h - ax)) H μ)
    (hdef : IntegrableOn (fun h => max (D h - θ) 0 /
      (A - a h - ax)) H μ) :
    IntegrableOn (fun h => max (b * v - γ + (D h - θ) * j) 0 /
      (A - a h - ax)) H μ := by
  have hsm : AEStronglyMeasurable
      (fun h => max (b * v - γ + (D h - θ) * j) 0 /
        (A - a h - ax)) (μ.restrict H) :=
    (continuous_max.comp_aestronglyMeasurable₂
      (aestronglyMeasurable_const.add
        ((hD.sub aestronglyMeasurable_const).mul aestronglyMeasurable_const))
      aestronglyMeasurable_const).div₀
      ((aestronglyMeasurable_const.sub ha).sub aestronglyMeasurable_const)
  apply Integrable.mono'
    ((hrec.const_mul (max (b * v - γ) 0)).add (hdef.const_mul j)) hsm
  filter_upwards [hden] with h hh
  have hnum := endpoint_numerator_le (b * v - γ) (D h - θ) j hj
  have hdiv := div_le_div_of_nonneg_right hnum hh.le
  have hnonneg : 0 ≤ max (b * v - γ + (D h - θ) * j) 0 /
      (A - a h - ax) := div_nonneg (le_max_right _ _) hh.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc
    _ ≤ (max (b * v - γ) 0 + max (D h - θ) 0 * j) /
      (A - a h - ax) := hdiv
    _ = max (b * v - γ) 0 * (1 / (A - a h - ax)) +
      j * (max (D h - θ) 0 / (A - a h - ax)) := by ring
theorem priceFunction_chord {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (a D : Ω → ℝ)
    (A b γ θ ax j R d ell : ℝ)
    (hell : 0 < ell) (hd : d ∈ Icc (0 : ℝ) ell)
    (hj : 0 ≤ j) (hjR : j ≤ R)
    (hmargin : max (1 - 2 * θ) 0 * R < γ)
    (hpoint : ∀ᵐ h ∂μ.restrict H, D h ≤ 1 - θ ∧ 0 < A - a h - ax)
    (hdint : IntegrableOn (fun h => max (b * d - γ + (D h - θ) * j) 0 /
      (A - a h - ax)) H μ)
    (hellint : IntegrableOn (fun h => max (b * ell - γ + (D h - θ) * j) 0 /
      (A - a h - ax)) H μ) :
    priceFunction μ H a D A b γ θ ax j d ≤
      d / ell * priceFunction μ H a D A b γ θ ax j ell := by
  unfold priceFunction
  have hmono : (∫ h in H, max (b * d - γ + (D h - θ) * j) 0 /
      (A - a h - ax) ∂μ) ≤
      ∫ h in H, d / ell * (max (b * ell - γ + (D h - θ) * j) 0 /
        (A - a h - ax)) ∂μ := by
    apply integral_mono_ae hdint (hellint.const_mul _)
    filter_upwards [hpoint] with h hh
    have hbase : -γ + (D h - θ) * j ≤ 0 := by
      have hz := zero_price_numerator γ θ R (D h) j hh.1 hj hjR hmargin
      have hle := le_max_left (-γ + (D h - θ) * j) 0
      linarith
    have hnum := priced_numerator_chord b γ ((D h - θ) * j) d ell
      hell hd hbase
    have hdiv := div_le_div_of_nonneg_right hnum hh.2.le
    simpa only [div_eq_mul_inv, mul_assoc] using hdiv
  rw [integral_const_mul] at hmono
  exact hmono
theorem priceFunction_endpoint_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (a D : Ω → ℝ)
    (A b γ θ ax j ell Irec χ : ℝ)
    (hj : 0 ≤ j)
    (hden : ∀ᵐ h ∂μ.restrict H, 0 < A - a h - ax)
    (hprice : IntegrableOn (fun h => max (b * ell - γ + (D h - θ) * j) 0 /
      (A - a h - ax)) H μ)
    (hrec : IntegrableOn (fun h => 1 / (A - a h - ax)) H μ)
    (hdef : IntegrableOn (fun h => max (D h - θ) 0 /
      (A - a h - ax)) H μ)
    (hrecBound : (∫ h in H, 1 / (A - a h - ax) ∂μ) ≤ Irec)
    (hdefBound : (∫ h in H, max (D h - θ) 0 /
      (A - a h - ax) ∂μ) ≤ χ) :
    priceFunction μ H a D A b γ θ ax j ell ≤
      max (b * ell - γ) 0 * Irec + j * χ := by
  let R := b * ell - γ
  have hmono : priceFunction μ H a D A b γ θ ax j ell ≤
      ∫ h in H, max R 0 * (1 / (A - a h - ax)) +
        j * (max (D h - θ) 0 / (A - a h - ax)) ∂μ := by
    unfold priceFunction
    apply integral_mono_ae hprice ((hrec.const_mul _).add (hdef.const_mul _))
    filter_upwards [hden] with h hh
    have hnum := endpoint_numerator_le R (D h - θ) j hj
    have hdiv := div_le_div_of_nonneg_right hnum hh.le
    change max (R + (D h - θ) * j) 0 / (A - a h - ax) ≤
      max R 0 * (1 / (A - a h - ax)) +
        j * (max (D h - θ) 0 / (A - a h - ax))
    calc
      _ ≤ (max R 0 + max (D h - θ) 0 * j) / (A - a h - ax) := hdiv
      _ = _ := by ring
  rw [integral_add (hrec.const_mul _) (hdef.const_mul _),
    integral_const_mul, integral_const_mul] at hmono
  have hrec' := mul_le_mul_of_nonneg_left hrecBound (le_max_right R 0)
  have hdef' := mul_le_mul_of_nonneg_left hdefBound hj
  exact hmono.trans (by simpa only [R] using add_le_add hrec' hdef')
theorem weighted_hole_inventory_le (ell χ z R N TB Zd : ℝ)
    (hell : 1 / 2 ≤ ell) (hχ : χ ≤ 1 / 2)
    (hZd : 0 ≤ Zd)
    (hown : TB ≤ z * N) (htotal : TB + Zd ≤ R * N) :
    ell * TB + χ * Zd ≤ ((ell - 1 / 2) * z + R / 2) * N := by
  have hχZd := mul_le_mul_of_nonneg_right hχ hZd
  have hown' := mul_le_mul_of_nonneg_left hown (sub_nonneg.mpr hell)
  have htotal' := mul_le_mul_of_nonneg_left htotal (by norm_num : (0:ℝ) ≤ 1/2)
  nlinarith
theorem integrated_signed_copy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : Set Ω) (v own j error : Ω → ℝ)
    (A b γ ell P χ : ℝ) (hell : 0 < ell)
    (hv : IntegrableOn v B μ)
    (hown : IntegrableOn (fun x => own x * v x) B μ)
    (hj : IntegrableOn (fun x => v x * j x) B μ)
    (herror : IntegrableOn error B μ)
    (hcopy : ∀ᵐ x ∂μ.restrict B,
      (A - b) * v x - own x * v x + γ ≤
        (P * v x + χ * (v x * j x)) / ell + error x) :
    ell * ((A - b) * (∫ x in B, v x ∂μ) -
      (∫ x in B, own x * v x ∂μ) + γ * μ.real B) ≤
        P * (∫ x in B, v x ∂μ) +
          χ * (∫ x in B, v x * j x ∂μ) +
          ell * (∫ x in B, error x ∂μ) := by
  have hleft : IntegrableOn (fun x => (A - b) * v x - own x * v x + γ) B μ :=
    ((hv.const_mul _).sub hown).add (integrable_const _)
  have hright : IntegrableOn (fun x =>
      (P * v x + χ * (v x * j x)) / ell + error x) B μ := by
    exact (((hv.const_mul P).add (hj.const_mul χ)).div_const ell).add herror
  have hmono := integral_mono_ae hleft hright hcopy
  have hleftEq : (∫ x in B, (A - b) * v x - own x * v x + γ ∂μ) =
      (A - b) * (∫ x in B, v x ∂μ) -
        (∫ x in B, own x * v x ∂μ) + γ * μ.real B := by
    calc
      _ = (∫ x in B, (A - b) * v x - own x * v x ∂μ) +
          (∫ x in B, γ ∂μ) :=
        integral_add ((hv.const_mul _).sub hown) (integrable_const _)
      _ = _ := by
        rw [integral_sub (hv.const_mul _) hown, integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
  have hrightEq : (∫ x in B,
      (P * v x + χ * (v x * j x)) / ell + error x ∂μ) =
      (P * (∫ x in B, v x ∂μ) +
        χ * (∫ x in B, v x * j x ∂μ)) / ell +
        (∫ x in B, error x ∂μ) := by
    calc
      _ = (∫ x in B, (P * v x + χ * (v x * j x)) / ell ∂μ) +
          (∫ x in B, error x ∂μ) :=
        integral_add (((hv.const_mul P).add (hj.const_mul χ)).div_const ell) herror
      _ = _ := by
        rw [integral_div, integral_add (hv.const_mul P) (hj.const_mul χ),
          integral_const_mul, integral_const_mul]
  rw [hleftEq, hrightEq] at hmono
  have hscaled := mul_le_mul_of_nonneg_left hmono hell.le
  field_simp [hell.ne'] at hscaled ⊢
  nlinarith only [hscaled]
theorem positive_price_necessary (A b γ ell Ecap P χ z R N n TB Zd : ℝ)
    (hell : 1 / 2 < ell) (hγ : 0 < γ) (hE : Ecap < 3 * γ / 5)
    (hN : 0 < N) (hNn : N < ell * n)
    (hχ : χ ≤ 1 / 2) (hZd : 0 ≤ Zd)
    (hown : TB ≤ z * N) (htotal : TB + Zd ≤ R * N)
    (hcopy : ell * ((A - b) * N - TB + γ * n) ≤
      P * N + χ * Zd + ell * Ecap * n) :
    0 < P + (ell - 1 / 2) * z + R / 2 - ell * (A - b) - 2 * γ / 5 := by
  have hprice := weighted_hole_inventory_le ell χ z R N TB Zd hell.le
    hχ hZd hown htotal
  have hq : 0 < 2 * γ / 5 := by linarith
  have hn : 0 < ell * n := lt_of_lt_of_le hN hNn.le
  have hgain : (2 * γ / 5) * N < (γ - Ecap) * (ell * n) := by
    calc
      _ < (2 * γ / 5) * (ell * n) := mul_lt_mul_of_pos_left hNn hq
      _ < (γ - Ecap) * (ell * n) := by
        apply mul_lt_mul_of_pos_right _ hn
        linarith
  have hcombined :
      (ell * (A - b) + 2 * γ / 5) * N <
        (P + (ell - 1 / 2) * z + R / 2) * N := by
    nlinarith [hcopy, hgain, hprice]
  nlinarith [mul_pos hN (sub_pos.mpr hcombined)]
theorem nonpositive_price_impossible (A b γ ell Ecap χ R N n TB Zd : ℝ)
    (hell : 0 < ell) (hγE : Ecap < γ)
    (hgap : 0 < A - b - R) (hN : 0 < N) (hNn : N < ell * n)
    (hχ : χ ≤ ell) (hZd : 0 ≤ Zd)
    (htotal : TB + Zd ≤ R * N)
    (hcopy : ell * ((A - b) * N - TB + γ * n) ≤
      χ * Zd + ell * Ecap * n) : False := by
  have hn : 0 < n := by nlinarith
  have hweighted : ell * TB + χ * Zd ≤ ell * R * N := by
    have hfirst := mul_le_mul_of_nonneg_right hχ hZd
    have hsecond := mul_le_mul_of_nonneg_left htotal hell.le
    nlinarith
  have hleft : 0 < (A - b - R) * N := mul_pos hgap hN
  have hright : 0 < (γ - Ecap) * n := mul_pos (sub_pos.mpr hγE) hn
  nlinarith [hweighted, hleft, hright]
end Erdos1017.UniversalSignedPrice
end
end
-- SelectedUpperE2UniversalPrimal
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
theorem orderRootLeaves_three_le_partner_of_contains
    (ρ : Measure (Fin 3 → Ω)) (I P B : Set Ω) (hB : MeasurableSet B)
    (hstock : ∀ᵐ v ∂ρ, ∀ i j : Fin 3, i ≠ j → v i ∈ I → v j ∈ B →
      ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ v k ∈ P) :
    orderRootLeaves 3 ρ I B ≤ orderRootLeaves 3 ρ P B := by
  let t : Fin 3 → Fin 3 → Fin 3 := fun i j =>
    if i = 0 then if j = 1 then 2 else 1
    else if i = 1 then if j = 0 then 2 else 0
    else if j = 0 then 1 else 0
  have ht : ∀ i j : Fin 3, i ≠ j → t i j ≠ j ∧ t (t i j) j = i ∧
      ∀ k : Fin 3, k ≠ i → k ≠ j → k = t i j := by decide
  let f : PairIndex 3 → PairIndex 3 := fun ij =>
    ⟨(t ij.val.1 ij.val.2, ij.val.2), (ht _ _ ij.property).1⟩
  have hf : ∀ ij, f (f ij) = ij := by
    intro ij
    apply Subtype.ext
    exact Prod.ext (ht _ _ ij.property).2.1 rfl
  let e : PairIndex 3 ≃ PairIndex 3 := ⟨f, f, hf, hf⟩
  have hterm (ij : PairIndex 3) :
      ((ρ.restrict {v | v ij.val.1 ∈ I}).map (fun v => v ij.val.2)) B ≤
        ((ρ.restrict {v | v (f ij).val.1 ∈ P}).map (fun v => v (f ij).val.2)) B := by
    rw [Measure.map_apply (measurable_pi_apply _) hB,
      Measure.restrict_apply (hB.preimage (measurable_pi_apply _)),
      Measure.map_apply (measurable_pi_apply _) hB,
      Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
    apply measure_mono_ae
    filter_upwards [hstock] with v hv hm
    obtain ⟨k, hki, hkj, hkp⟩ := hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
    have hk := (ht _ _ ij.property).2.2 k hki hkj
    refine ⟨hm.1, ?_⟩
    change v (t ij.val.1 ij.val.2) ∈ P
    rw [← hk]
    exact hkp
  rw [orderRootLeaves, Measure.finsetSum_apply, orderRootLeaves, Measure.finsetSum_apply]
  calc
    (∑ ij : PairIndex 3,
        ((ρ.restrict {v | v ij.val.1 ∈ I}).map (fun v => v ij.val.2)) B) ≤
        ∑ ij : PairIndex 3,
          ((ρ.restrict {v | v (f ij).val.1 ∈ P}).map (fun v => v (f ij).val.2)) B :=
      Finset.sum_le_sum (fun ij _ => hterm ij)
    _ = ∑ ij : PairIndex 3,
        ((ρ.restrict {v | v ij.val.1 ∈ P}).map (fun v => v ij.val.2)) B :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
theorem three_rootLeaves_le_degree_add_triangle
    (η : Laws Ω) (I : Set Ω) (hI : MeasurableSet I)
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j, v i ∈ I → v j ∈ I → i = j)
    (B : Set Ω) (hI2 : orderRootLeaves 2 (η 2) I B = 0) :
    3 * rootLeaves η I B ≤
      (occupation η).fst B + orderRootLeaves 3 (η 3) I B := by
  have hord (n : ℕ) :
      3 * orderRootLeaves n (η n) I B ≤
        (orderOccupation n (η n)).fst B +
          if n = 3 then orderRootLeaves n (η n) I B else 0 := by
    have hroot := orderRootLeaves_le_orderFirstOccupation n (η n) I hI (hunique n) B
    by_cases hn : 4 ≤ n
    · have hnum : (3 : ℝ≥0∞) ≤ (n - 1 : ℕ) := by
        exact_mod_cast (show 3 ≤ n - 1 by omega)
      rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
      simp only [show n ≠ 3 by omega, ↓reduceIte, add_zero]
      exact (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ≥0∞) ≤ 3)).trans
        (mul_le_mul_of_nonneg_right hnum
          (show 0 ≤ orderFirstOccupation n (η n) B from zero_le))
    · interval_cases n
      · simp [orderRootLeaves, orderOccupation]
      · have he : (Finset.univ : Finset (PairIndex 1)) = ∅ := by
          ext ij
          exact False.elim (ij.property (Subsingleton.elim _ _))
        simp [orderRootLeaves, orderOccupation, he]
      · rw [hI2, mul_zero]
        exact zero_le
      · rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
        simp only [↓reduceIte]
        calc
          3 * orderRootLeaves 3 (η 3) I B =
              2 * orderRootLeaves 3 (η 3) I B + orderRootLeaves 3 (η 3) I B := by ring
          _ ≤ 2 * orderFirstOccupation 3 (η 3) B + orderRootLeaves 3 (η 3) I B :=
            by
              simpa only [add_comm] using add_le_add_right (mul_le_mul_right hroot 2)
                (orderRootLeaves 3 (η 3) I B)
  rw [rootLeaves, Measure.sum_apply_of_countable, ← ENNReal.tsum_mul_left,
    occupation, Measure.fst_sum, Measure.sum_apply_of_countable]
  calc
    (∑' n, 3 * orderRootLeaves n (η n) I B) ≤
        ∑' n, ((orderOccupation n (η n)).fst B +
          if n = 3 then orderRootLeaves n (η n) I B else 0) :=
      ENNReal.tsum_le_tsum hord
    _ = (∑' n, (orderOccupation n (η n)).fst B) +
        orderRootLeaves 3 (η 3) I B := by
      rw [ENNReal.tsum_add]
      simp
end Erdos1017.PhysicalPrimal
namespace Erdos1017.CappedModel.SelectedHighLowStructure.UniversalPhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
theorem partner_rootLeaves (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    PhysicalPrimal.rootLeaves P.laws {x | S.ρ x = p.val} =
      μ {x | S.ρ x = p.val} • μ.restrict (S.rootNeighborhood p) := by
  have hE : MeasurableSet {z : Ω × Ω |
      PhysicalRepresentative.adjacency W m z.1 z.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hrow : ∀ᵐ z ∂(μ.restrict {x | S.ρ x = p.val}).prod μ,
      PhysicalRepresentative.adjacency W m z.1 z.2 = true ↔
        z.2 ∈ S.rootNeighborhood p := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
      (S.ae_root_adjacency p hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (S.hfibers p.val p.property).1)] with z hz hx
    exact hz hx
  exact PhysicalPrimal.rootLeaves_graphDemand_homogeneous P.laws μ _ hE P.feasible.2.2.2
    {x | S.ρ x = p.val} (S.rootNeighborhood p) (S.hfibers p.val p.property).1 hrow
theorem partner_unique_root (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i j, S.ρ (v i) = p.val → S.ρ (v j) = p.val → i = j := by
  have hind : (μ.prod μ) ({z : Ω × Ω |
      PhysicalRepresentative.adjacency W m z.1 z.2 = true} ∩
        ({x | S.ρ x = p.val} ×ˢ {x | S.ρ x = p.val})) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [S.ae_root_fiber_physical_independent p hW hd hgap] with z hz hm
    have hfalse := hz hm.2.1 hm.2.2
    have htrue : PhysicalRepresentative.adjacency W m z.1 z.2 = true := hm.1
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  exact PhysicalPrimal.ae_at_most_one_root_graphDemand P.laws μ _ P.feasible.2.2.2
    {x | S.ρ x = p.val} (S.hfibers p.val p.property).1 hind n
end Erdos1017.CappedModel.SelectedHighLowStructure.UniversalPhysicalPrimal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_rootChargeRow_lt_one_off_universalPartner
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ),
      S.rootChargeRow r x < 1 := by
  let : Countable S.I := S.hI.to_subtype
  let Ir := {x | S.ρ x = r.val}
  have hIr := S.hfibers r.val r.property
  have hnot (u : S.I) (hru : r ≠ u) (hpu : p ≠ u) :
      ¬S.IsSaturatedAtomPair r u := by
    intro hru'
    rcases hpair.unique hru' hW hd hgap hell with ⟨_, h⟩ | ⟨h, _⟩
    · exact hpu h
    · exact hru h
  have hatom : ∀ᵐ x ∂μ, ∀ u : S.I,
      S.ρ x = u.val →
        x ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ → S.rootChargeRow r x < 1 := by
    apply ae_all_iff.mpr
    intro u
    by_cases hru : r = u
    · subst u
      filter_upwards [S.rootChargeRow_zero_off_neighborhood r hW hd hgap] with x hx hxr hh
      exact False.elim (hh (Or.inl hxr))
    · by_cases hpu : p = u
      · subst u
        filter_upwards [S.rootChargeRow_zero_off_neighborhood r hW hd hgap] with x hx hxp hh
        exact False.elim (hh (Or.inr hxp))
      · exact (ae_restrict_iff' (S.hfibers u.val u.property).1).mp
          (S.ae_rootChargeRow_lt_one_of_not_saturated r u hru hW hd hgap
            (hnot u hru hpu)) |>.mono (fun _ hx hu hh => hx hu)
  have hdiff : ∀ᵐ x ∂μ, x ∈ S.D → S.rootChargeRow r x < 1 := by
    have hp : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ir → q.2 ∈ S.D →
        S.rootChargeRow r q.2 < 1 := by
      filter_upwards [S.ae_root_charge r hW hd hgap,
        PhysicalRepresentative.charge_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support,
        S.charge_lt_one_on_atom_diffuse hW hd hgap hell r] with q hr he hc hx hy
      rw [← hr hx, he]
      exact hc hx hy
    obtain ⟨x, hx, hrow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIr.2.1.ne' ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hp)).and
        (ae_restrict_mem hIr.1))
    exact hrow.1.mono (fun _ hy hD => hy hrow.2 hD)
  apply (ae_restrict_iff'
    (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl)).mpr
  filter_upwards [hatom, hdiff] with x ha hD hx
  by_cases hxD : x ∈ S.D
  · exact hD hxD
  · have hu : x ∈ ⋃ u ∈ S.I, {y | S.ρ y = u} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hxD
    obtain ⟨u, hxu⟩ := mem_iUnion.mp hu
    obtain ⟨huI, hxu⟩ := mem_iUnion.mp hxu
    exact ha ⟨u, huI⟩ hxu hx
theorem ae_universalPartner_exterior_degree_ge_twice_mass
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ),
      2 * μ.real {z | S.ρ z = r.val} ≤ ∫ z, adjacencyKernel W x z ∂μ := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hn := S.ae_universal_rootNeighborhood_iff r hW hd hgap hN
  have hsets : S.rootNeighborhood r =ᵐ[μ] Iᶜ := hn.mono (fun _ hx => hx)
  have hrow := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.neutral_atom_adjacency r hW hd hgap hN)
  have hsym := adjacencyKernel_symm W
  apply (ae_restrict_iff'
    (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl)).mpr
  filter_upwards [S.ae_original_root_degree_ge_mass r hW hd hgap, hn,
    (ae_restrict_iff'
      (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl)).mp
      (S.ae_rootChargeRow_lt_one_off_universalPartner r p hpair hW hd hgap hell),
    Measure.ae_ae_of_ae_prod (hrow.and hsym)] with x hl hn hs hr hH
  have hxI : S.ρ x ≠ r.val := by
    intro he
    exact hH (Or.inl he)
  have hbound := hl (hn.mpr hxI) (hs hH)
  rw [Measure.restrict_congr_set hsets] at hbound
  have hroot : (∫ z in I, adjacencyKernel W x z ∂μ) = μ.real I := by
    have heq : ∀ᵐ z ∂μ.restrict I, adjacencyKernel W x z = 1 := by
      filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem hI] with z hz hm
      have he := hz.1 hm
      change adjacencyKernel W z x = (if S.ρ x = r.val then 0 else 1) at he
      exact hz.2.trans (by simpa only [hxI, ite_false] using he)
    rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul, mul_one]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_add_compl hI hi
  rw [hroot] at he
  change μ.real I ≤ ∫ z in Iᶜ, adjacencyKernel W x z ∂μ at hbound
  linarith
namespace UniversalPhysicalPrimal
variable {S : SelectedHighLowStructure W m} {r : S.I} {c : ℝ}
theorem orderRootLeaves_two_off_partner_eq_zero
    (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (B : Set Ω) (hB : MeasurableSet B)
    (hBV : B ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ) :
    PhysicalPrimal.orderRootLeaves 2 (P.laws 2) {x | S.ρ x = r.val} B = 0 := by
  have hV : MeasurableSet ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ :=
    ((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl
  have hslack := P.ae_original_vertices _ ((ae_restrict_iff' hV).mp
    (S.ae_rootChargeRow_lt_one_off_universalPartner r p hpair hW hd hgap hell)) 2
  have hrow := P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) 2
  have hno : ∀ᵐ v ∂P.laws 2, ∀ i j, i ≠ j → S.ρ (v i) = r.val → v j ∈ B → False := by
    filter_upwards [hslack, hrow, P.tight_physical 2] with v hs hr ht i j hij hi hj
    have hcharge : PhysicalPrimal.charge
        (Function.uncurry (PhysicalRepresentative.charge W m)) v =
        PhysicalRepresentative.charge W m (v 0) (v 1) := by
      rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
      simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
        Fin.sum_univ_succ, PhysicalRepresentative.charge_symm W m (v 1) (v 0)]
    have hfull : ∀ i j : Fin 2, i ≠ j → PhysicalRepresentative.charge W m (v i) (v j) = 1 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hcharge.symm.trans ht
      · exact (PhysicalRepresentative.charge_symm W m (v 1) (v 0)).trans (hcharge.symm.trans ht)
      · exact False.elim (hij rfl)
    have hlt := hs j (hBV hj)
    have he := hr i j hij hi
    linarith [hfull i j hij]
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with v hv hm
  exact hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
theorem off_partner_triangle_mass_lower_bound
    (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (B : Set Ω) (hB : MeasurableSet B)
    (hBV : B ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ) :
    (3 * S.originalAtomMass r - 1) * μ.real B ≤
      (PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val}).real B := by
  have hI : MeasurableSet {x | S.ρ x = r.val} := (S.hfibers r.val r.property).1
  have hBI : B ⊆ {x | S.ρ x = r.val}ᶜ := fun x hx hi => hBV hx (Or.inl hi)
  have hcount := PhysicalPrimal.three_rootLeaves_le_degree_add_triangle P.laws _ hI
    P.unique_root B (P.orderRootLeaves_two_off_partner_eq_zero p hpair hW hd hgap hell B hB hBV)
  rw [P.leaves, Measure.smul_apply, Measure.restrict_apply hB] at hcount
  have hBext : B ∩ {x | S.ρ x ≠ r.val} = B := Set.inter_eq_left.mpr hBI
  rw [hBext, smul_eq_mul, P.feasible.2.2.2] at hcount
  have hraw : 3 * (μ {x | S.ρ x = r.val} * μ B) ≤
      μ B + PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val} B :=
    hcount.trans (add_le_add (PhysicalPrimal.graphDemand_fst_le μ _ B) le_rfl)
  have : IsFiniteMeasure (P.laws 3) := P.finite 3
  have hfinRoot : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val} B ≠ ∞ := by
    unfold PhysicalPrimal.orderRootLeaves
    exact measure_ne_top _ B
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, hfinRoot⟩) hraw
  rw [ENNReal.toReal_add (measure_ne_top μ B) hfinRoot] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change 3 * (S.originalAtomMass r * μ.real B) ≤ μ.real B +
    (PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val}).real B at hreal
  nlinarith
theorem ae_triangle_partner_score_zero
    (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ v ∂P.laws 3, ∀ e : Equiv.Perm (Fin 3),
      S.ρ (v (e 0)) = r.val → S.ρ (v (e 1)) = p.val →
        S.rootChargeRow r (v (e 2)) + S.rootChargeRow p (v (e 2)) = 0 := by
  have hsat : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val → S.ρ z.2 = p.val →
      PhysicalRepresentative.charge W m z.1 z.2 = 1 := by
    filter_upwards [hpair.2, PhysicalRepresentative.charge_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support] with z hz he hr hp
    exact he.trans (hz hr hp)
  filter_upwards [P.ae_original_pairs _ hsat 3,
    P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) 3,
    P.ae_original_pairs _ (S.ae_root_charge p hW hd hgap) 3,
    P.tight_physical 3] with v hs hr hp ht e hi hj
  have he01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have he02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have he12 : e 1 ≠ e 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
  have hcharge := (PhysicalTriangleExposure.charge_comp_equiv
    (Function.uncurry (PhysicalRepresentative.charge W m)) v e).trans ht
  have hvec : (fun i => v (e i)) = ![v (e 0), v (e 1), v (e 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec, PhysicalTriangleExposure.charge_three _
    (PhysicalRepresentative.charge_symm W m)] at hcharge
  change PhysicalRepresentative.charge W m (v (e 0)) (v (e 1)) +
    PhysicalRepresentative.charge W m (v (e 0)) (v (e 2)) +
    PhysicalRepresentative.charge W m (v (e 1)) (v (e 2)) = 1 at hcharge
  rw [hs _ _ he01 hi hj, hr _ _ he02 hi, hp _ _ he12 hj] at hcharge
  linarith
theorem ae_off_partner_of_triangle
    (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hA : 1 / 3 < S.originalAtomMass r)
    (F : Ω → Prop) (hF : MeasurableSet {x | F x})
    (htriangle : ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j →
      S.ρ (v i) = r.val →
        v j ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ → F (v j)) :
    ∀ᵐ x ∂μ.restrict ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ, F x := by
  classical
  let V := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ
  let B := V ∩ {x | ¬F x}
  have hV : MeasurableSet V :=
    ((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl
  have hB : MeasurableSet B := hV.inter hF.compl
  have hz : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val} B = 0 := by
    rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro ij _
    rw [Measure.map_apply (measurable_pi_apply _) hB,
      Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [htriangle] with v hv hm
    exact hm.1.2 (hv ij.val.1 ij.val.2 ij.property hm.2 hm.1.1)
  have hbound := P.off_partner_triangle_mass_lower_bound p hpair hW hd hgap hell B hB
    inter_subset_left
  have hzeroReal :
      (PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val}).real B = 0 := by
    change (PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val} B).toReal = 0
    rw [hz, ENNReal.toReal_zero]
  rw [hzeroReal] at hbound
  have hBzero : μ B = 0 := by
    by_contra hn
    have hpos : 0 < μ.real B := ENNReal.toReal_pos hn (measure_ne_top μ B)
    nlinarith
  apply (ae_restrict_iff' hV).mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBzero] with x hx hv
  by_contra hn
  exact hx ⟨hv, hn⟩
theorem ae_degree_lower_of_triangle_partner
    (P : S.UniversalPhysicalPrimal r c) (p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (B : Set Ω) (hB : MeasurableSet B)
    (hBV : B ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ)
    (hstock : ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j →
      S.ρ (v i) = r.val → v j ∈ B →
        ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ S.ρ (v k) = p.val) :
    ∀ᵐ x ∂μ.restrict B, 3 * S.originalAtomMass r - S.originalAtomMass p ≤
      (PhysicalPrimal.graphDegree μ
        {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true} x).toReal := by
  let E := {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hI : MeasurableSet {x | S.ρ x = r.val} := (S.hfibers r.val r.property).1
  have hquota (C : Set Ω) (hC : MeasurableSet C) :
      3 * μ {x | S.ρ x = r.val} * μ (C ∩ B) ≤
        (PhysicalPrimal.graphDemand μ E).fst (C ∩ B) +
          μ {x | S.ρ x = p.val} * μ (C ∩ B) := by
    have hCB := hC.inter hB
    have hCBV : C ∩ B ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ :=
      fun x hx => hBV hx.2
    have hcount := PhysicalPrimal.three_rootLeaves_le_degree_add_triangle P.laws _ hI
      P.unique_root (C ∩ B)
      (P.orderRootLeaves_two_off_partner_eq_zero p hpair hW hd hgap hell _ hCB hCBV)
    have hcharge := PhysicalPrimal.orderRootLeaves_three_le_partner_of_contains
      (P.laws 3) {x | S.ρ x = r.val} {x | S.ρ x = p.val} (C ∩ B) hCB
      (hstock.mono (fun _ hv i j hij hi hj => hv i j hij hi hj.2))
    have hstockAll : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = p.val} ≤
        PhysicalPrimal.rootLeaves P.laws {x | S.ρ x = p.val} :=
      Measure.le_sum (fun n => PhysicalPrimal.orderRootLeaves n (P.laws n)
        {x | S.ρ x = p.val}) 3
    have hstockCap :
        PhysicalPrimal.orderRootLeaves 3 (P.laws 3) {x | S.ρ x = r.val} (C ∩ B) ≤
          μ {x | S.ρ x = p.val} * μ (C ∩ B) := by
      apply (hcharge.trans (hstockAll (C ∩ B))).trans
      rw [P.partner_rootLeaves p hW hd hgap, Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self (C ∩ B)) zero_le
    rw [P.leaves, Measure.smul_apply, Measure.restrict_apply hCB] at hcount
    have hCBext : (C ∩ B) ∩ {x | S.ρ x ≠ r.val} = C ∩ B :=
      inter_eq_left.mpr (fun x hx hi => hCBV hx (Or.inl hi))
    rw [hCBext, smul_eq_mul, P.feasible.2.2.2] at hcount
    simpa only [E, mul_assoc] using hcount.trans (add_le_add le_rfl hstockCap)
  have hdegree : ∀ᵐ x ∂μ.restrict B,
      3 * μ {x | S.ρ x = r.val} ≤
        PhysicalPrimal.graphDegree μ E x + μ {x | S.ρ x = p.val} := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro C hC _
    rw [Measure.restrict_restrict hC,
      lintegral_add_left (PhysicalPrimal.measurable_graphDegree μ E hE)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    have hgraph : (PhysicalPrimal.graphDemand μ E).fst (C ∩ B) =
        ∫⁻ x in C ∩ B, PhysicalPrimal.graphDegree μ E x ∂μ := by
      rw [PhysicalPrimal.graphDemand_fst_eq_withDensity μ E hE,
        withDensity_apply _ (hC.inter hB)]
    simpa only [hgraph, mul_assoc] using hquota C hC
  filter_upwards [hdegree] with x hx
  have hfin : PhysicalPrimal.graphDegree μ E x ≠ ∞ := measure_ne_top μ _
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfin, measure_ne_top μ _⟩) hx
  rw [ENNReal.toReal_add hfin (measure_ne_top μ _)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  change 3 * S.originalAtomMass r ≤
    (PhysicalPrimal.graphDegree μ E x).toReal + S.originalAtomMass p at hreal
  linarith
end UniversalPhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
namespace Erdos1017.CappedModel.PhysicalRepresentative
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem ae_graphDegree_eq_original {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ, (PhysicalPrimal.graphDegree μ
      {z | adjacency W m z.1 z.2 = true} x).toReal =
        ∫ z, adjacencyKernel W x z ∂μ := by
  have hsections := Measure.ae_ae_of_ae_prod
    (adjacency_moment_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support)
  filter_upwards [hsections] with x hx
  let N := {z | adjacency W m x z = true}
  have hN : MeasurableSet N := (measurable_adjacency W m).comp
    (measurable_const.prodMk measurable_id) (measurableSet_singleton true)
  have heq : (fun z => adjacencyKernel W x z) =ᵐ[μ] N.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hx] with z hz
    change W.moment CappedColor.adjacency (x, z) = _
    rw [hz]
    by_cases hA : adjacency W m x z = true <;> simp [N, hA]
  change μ.real N = _
  rw [integral_congr_ae heq, integral_indicator hN, setIntegral_const, smul_eq_mul, mul_one]
end Erdos1017.CappedModel.PhysicalRepresentative
end
end
