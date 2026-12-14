import Conjectures.Erdos.P1017.Part045

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedPrivateBodyTrace
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
open scoped Classical
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem degree_on_independent_joined_cover (H : Set Ω) (hH : MeasurableSet H)
    (hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∈ H → adjacencyKernel W p.1 p.2 = 0)
    (hjoin : ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∉ H → adjacencyKernel W p.1 p.2 = 1) :
    ∀ᵐ x ∂μ, x ∈ H →
      adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x = 1 - μ.real H := by
  filter_upwards [Measure.ae_ae_of_ae_prod hind, Measure.ae_ae_of_ae_prod hjoin,
    KernelOperator.onL2_coe (adjacencyKernel W) (adjacencyKernel_measurable W)
      (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ))] with x hi hj hop hmem
  change KernelOperator.onL2 (adjacencyKernel W) (adjacencyKernel_measurable W)
    (adjacencyKernel_bound W) (Lp.const 2 μ (1 : ℝ)) x = _
  rw [hop, KernelOperator.applyKernel]
  have he : (fun y => adjacencyKernel W x y * Lp.const 2 μ (1 : ℝ) y) =ᵐ[μ]
      fun y => 1 - H.indicator (fun _ => (1 : ℝ)) y := by
    filter_upwards [hi, hj, Lp.coeFn_const 2 μ (1 : ℝ)] with y hi hj hone
    rw [hone]
    by_cases hyH : y ∈ H
    · simp only [hi hmem hyH, zero_mul, indicator_of_mem hyH, sub_self]
    · simp only [hj hmem hyH, one_mul, indicator_of_notMem hyH, sub_zero, Function.const_apply]
  rw [integral_congr_ae he,
    integral_sub (integrable_const 1) ((integrable_const 1).indicator hH),
    integral_const, integral_indicator hH, setIntegral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one]
theorem private_body_energy_pos (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    0 < ∫ p : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) p.1 p.2) ^ 2 ∂μ.prod μ := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = u.val}
  let H := I ∪ P
  let Y := PhysicalRepresentative.charge W m
  let K := IndependentAtomCopy.positiveBody Y H
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers u.val u.property).1
  have hH : MeasurableSet H := hI.union hP
  have hzero : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ P →
      adjacencyKernel W p.1 p.2 = 0 := by
    have h := (S.hfibers u.val u.property).2.2.1
    rw [Measure.prod_restrict] at h
    exact ((ae_restrict_iff' (hP.prod hP)).mp h).mono (fun _ hp hx hy => hp ⟨hx, hy⟩)
  have hreverse := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    hprivate
  have hind : ∀ᵐ p ∂μ.prod μ, p.1 ∈ H → p.2 ∈ H →
      adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [hprivate, hreverse, hzero, adjacencyKernel_symm W]
      with p hi hr hp hs hx hy
    rcases hx with hx | hx
    · exact (hi hx).trans (ite_eq_left hy)
    · rcases hy with hy | hy
      · exact hs.trans ((hr hy).trans (ite_eq_left (Or.inr hx)))
      · exact hp hx hy
  have hnonneg : 0 ≤ ∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  by_contra hnot
  have henergy : (∫ p : Ω × Ω, (K p.1 p.2) ^ 2 ∂μ.prod μ) = 0 :=
    le_antisymm (le_of_not_gt hnot) hnonneg
  have hbody : PhysicalPrimal.bodyPositiveEnergy μ (Function.uncurry Y) H = 0 := by
    rw [PhysicalPrimal.bodyPositiveEnergy, ← integral_indicator (hH.compl.prod hH.compl)]
    convert henergy using 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by
      by_cases hx : p.1 ∈ H <;> by_cases hy : p.2 ∈ H <;>
        simp [K, IndependentAtomCopy.positiveBody, Function.uncurry, hx, hy])
  have hcoverY := PhysicalPrimal.ae_nonpositive_of_bodyPositiveEnergy_zero μ
    (Function.uncurry Y) (PhysicalRepresentative.measurable_charge W m) 3
    (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2) H hH hbody
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∉ H → p.2 ∉ H →
      chargeKernel W p.1 p.2 ≤ 0 := by
    filter_upwards [hcoverY, PhysicalRepresentative.charge_ae_eq W m hs] with p hp he hx hy
    rw [← he]
    exact hp hx hy
  have hjoin := hW.no_missing_cross_on_independent_positive_cover hd.2 hgap H hH hind hcover
  have hdegree := degree_on_independent_joined_cover H hH hind hjoin
  have hgood : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict P), False := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hind,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hW.moment_mem,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hs,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) S.hdegreeNe,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hdegree),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae hdegree),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with p hi hm hs hn hd₁ hd₂ hx hy
    have hG : adjacencyKernel W p.1 p.2 = 0 := hi (Or.inl hx) (Or.inr hy)
    have hM : shiftedKernel W m p.1 p.2 = 0 := by
      change adjacencyKernel W p.1 p.2 =
        if 0 < shiftedKernel W m p.1 p.2 then 1 else 0 at hs
      have hnpos : ¬0 < shiftedKernel W m p.1 p.2 := by
        intro hpos
        rw [ite_eq_left hpos] at hs
        linarith
      exact le_antisymm (le_of_not_gt hnpos) hm.1
    have hne : S.ρ p.1 ≠ S.ρ p.2 := fun h => hru (Subtype.ext (hx.symm.trans (h.trans hy)))
    exact (hn ⟨hM, hne⟩) ((hd₁ (Or.inl hx)).trans (hd₂ (Or.inr hy)).symm)
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne' (Measure.ae_ae_of_ae_prod hgood)
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers u.val u.property).2.1.ne' hx
  exact hy
theorem private_body_strong_trace (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1)
    (hb : μ.real {x | S.ρ x = u.val} ≤ 2 * (c - m * d) + m) :
    let A := μ.real {x | S.ρ x = r.val}
    let b := μ.real {x | S.ρ x = u.val}
    let gamma := 2 * (c - m * d) + m
    let U := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u
    2 * (A + b) ^ 2 + (A + gamma - b) ^ 2 + 4 * b * μ.real U ≤ 2 * (1 - 2 * d) := by
  have htrace := S.private_positive_body_trace r u hru hW hd hgap hprivate hb
    (S.private_body_energy_pos r u hru hW hd hgap hprivate)
  have hinventory := S.private_body_missing_inventory r u hru hW hd hgap hprivate
  dsimp only at htrace hinventory ⊢
  nlinarith only [htrace, hinventory]
theorem private_body_strict_trace (S : SelectedHighLowStructure W m) (r u : S.I)
    (hru : r ≠ u) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1)
    (hb : μ.real {x | S.ρ x = u.val} ≤ 2 * (c - m * d) + m)
    (hgamma : 2 * (c - m * d) + m < μ.real {x | S.ρ x = r.val}) :
    3 * (μ.real {x | S.ρ x = r.val}) ^ 2 +
      2 * μ.real {x | S.ρ x = r.val} * (2 * (c - m * d) + m) +
      (2 * (c - m * d) + m) ^ 2 < 2 * (1 - 2 * d) := by
  exact S.private_positive_body_strict_trace r u hru hW hd hgap hprivate hb hgamma
    (S.private_body_energy_pos r u hru hW hd hgap hprivate)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWPrivateExclusion
section
noncomputable section
namespace Erdos1017.SmoothWScalar
private theorem private_partner_lt_intercept_of_fresh_cap
    {A b ell gamma : ℝ}
    (hA : 357 / 1000 < A) (hg : 103 / 1000 < gamma)
    (hell0 : 0 ≤ ell) (hell : ell < 5 / 8)
    (hcap : (1 + ell) * (A + b) ≤ ell + gamma) :
    b < gamma := by
  have hmargin : 0 < (1 + ell) * A - ell * (1 - gamma) := by
    by_cases hsum : 1 ≤ A + gamma
    · nlinarith [mul_nonneg hell0 (sub_nonneg.mpr hsum)]
    · have hsum' : A + gamma < 1 := lt_of_not_ge hsum
      have hprod := mul_pos (sub_pos.mpr hell) (sub_pos.mpr hsum')
      nlinarith
  by_contra h
  have hb : gamma ≤ b := le_of_not_gt h
  have hpos : 0 ≤ 1 + ell := by linarith
  have hmul := mul_le_mul_of_nonneg_left hb hpos
  nlinarith only [hcap, hmul, hmargin]
end Erdos1017.SmoothWScalar
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
open scoped Classical
private theorem smoothW_same_peak_sharp_guards
    (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r) :
    357 / 1000 < μ.real {x | S.ρ x = r.val} ∧
      103 / 1000 < 2 * (c - m * d) + m ∧
      2 * (c - m * d) + m < μ.real {x | S.ρ x = r.val} ∧
      -m < 5 / 8 ∧ 1 - 2 * d < 1163 / 5000 := by
  obtain ⟨hΔ, i, hA, hg, hγA, hi, _, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  have heq : i = r := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  change 357 / 1000 < μ.real {x | S.ρ x = r.val} at hA
  change 2 * (c - m * d) + m < μ.real {x | S.ρ x = r.val} at hγA
  obtain ⟨hm, hs, _, _, _, hh⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  let s := Benchmark.mixedInverse (1 / 2 - d)
  have hden : 0 < 3 * s := by dsimp [s]; linarith [hs.1]
  have hell : (s + 1) / (3 * s) < 5 / 8 := by
    apply (div_lt_iff₀ hden).mpr
    dsimp [s] at hs ⊢
    linarith [hs.1]
  have hell' : -m < 5 / 8 := by simpa only [hm, neg_neg] using hell
  exact ⟨hA, hg, hγA, hell', hh⟩
private theorem ae_private_union_independent
    (S : SelectedHighLowStructure W m) (r u : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) :
    ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) →
      p.2 ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val}) →
        adjacencyKernel W p.1 p.2 = 0 := by
  let hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [hprivate, hswap.ae hprivate,
    S.ae_root_fiber_physical_independent u hW hd hgap,
    PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support,
    adjacencyKernel_symm W] with p hi hir hp hphys hsym hx hy
  have hy' : S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val := hy
  have hx' : S.ρ p.1 = r.val ∨ S.ρ p.1 = u.val := hx
  rcases hx with hx | hx
  · simpa [hy'] using hi hx
  · rcases hy with hy | hy
    · have hz : adjacencyKernel W p.2 p.1 = 0 := by
        simpa [hx'] using hir hy
      exact hsym.trans hz
    · have hb := hp hx hy
      change adjacencyKernel W p.1 p.2 =
        (if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0) at hphys
      simpa [hb] using hphys
theorem no_smoothW_private_common_peak
    (S : SelectedHighLowStructure W m) (r u : S.I) (hru : r ≠ u)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (hprivate : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 =
        if S.ρ p.2 = r.val ∨ S.ρ p.2 = u.val then 0 else 1) : False := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = u.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers u.val u.property).1
  have hdis : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hru (Subtype.ext (hx.symm.trans hy)))
  have hmass : μ.real (I ∪ P) = μ.real I + μ.real P := measureReal_union hdis hP
  have hcap := hW.independent_set_mass_le_stationary hd hgap (I ∪ P)
    (hI.union hP) (S.ae_private_union_independent r u hW hd hgap hprivate)
  rw [hmass] at hcap
  obtain ⟨hA, hg, hγA, hell, hh⟩ :=
    S.smoothW_same_peak_sharp_guards r hW hd hgap he hactive hglobal hpeak
  obtain ⟨_, _, hellI, _, _, _⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  have hb : μ.real P < 2 * (c - m * d) + m :=
    SmoothWScalar.private_partner_lt_intercept_of_fresh_cap hA hg
      (by linarith [hellI.1]) hell
      (by dsimp only [I, P] at hcap ⊢; nlinarith only [hcap])
  have htrace := S.private_body_strict_trace r u hru hW hd hgap hprivate hb.le hγA
  exact SmoothWScalar.not_trace_of_sharp_guards hA hg hh htrace.le
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUniversalNeutral
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
open scoped Classical
theorem universal_atom_neutral (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (huniv : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N := by
  let F := {x | S.ρ x = r.val}
  let Z := actualZeroRelation W m S.ρ
  let g := fun x => adjacencyOperator W (Lp.const 2 μ (1 : ℝ)) x
  have hF : MeasurableSet F := (S.hfibers r.val r.property).1
  have hnone : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p ∉ Z := by
    filter_upwards [huniv, (hW.strict_gap_structure hd hgap).strict_support]
      with p hu hs hpr hZ
    have hne : S.ρ p.2 ≠ r.val := fun h => hZ.2 (hpr.trans h.symm)
    have hG : adjacencyKernel W p.1 p.2 = 1 := by
      simpa only [hne, ite_false] using hu hpr
    change adjacencyKernel W p.1 p.2 =
      if 0 < shiftedKernel W m p.1 p.2 then 1 else 0 at hs
    have hzero : adjacencyKernel W p.1 p.2 = 0 := by
      simpa only [hZ.1, lt_self_iff_false, ite_false] using hs
    linarith
  have hrows := ae_restrict_of_ae (s := F) (Measure.ae_ae_of_ae_prod hnone)
  have hsym := ae_restrict_of_ae (s := F)
    (Measure.ae_ae_of_ae_prod (actualZeroRelation_symm W m S.ρ))
  filter_upwards [hrows, hsym, ae_restrict_mem hF] with x hx hs hFx
  have hout : ∀ᵐ y ∂μ, (x, y) ∉ Z := hx.mono (fun _ hy => hy hFx)
  have hin : ∀ᵐ y ∂μ, (y, x) ∉ Z := by
    filter_upwards [hout, hs] with y hy hsym hyx
    exact hy (hsym.mpr hyx)
  have houtzero : μ {y | (x, y) ∈ Z} = 0 := by
    simpa only [not_not] using ae_iff.mp hout
  have hinzero : μ {y | (y, x) ∈ Z} = 0 := by
    simpa only [not_not] using ae_iff.mp hin
  have hleft : OrderedZeroRelation.leftNeighborMass μ Z g x = 0 :=
    measure_mono_null (fun _ h => h.1) hinzero
  have hright : OrderedZeroRelation.rightNeighborMass μ Z g x = 0 :=
    measure_mono_null (fun _ h => h.1) houtzero
  rw [S.hN]
  change x ∉ OrderedZeroRelation.highClass μ Z g ∪ OrderedZeroRelation.lowClass μ Z g
  rintro (hH | hL)
  · change 0 < OrderedZeroRelation.leftNeighborMass μ Z g x at hH
    rw [hleft] at hH
    exact (lt_irrefl _ hH)
  · have hpos := hL.1
    change 0 < OrderedZeroRelation.rightNeighborMass μ Z g x at hpos
    rw [hright] at hpos
    exact (lt_irrefl _ hpos)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSmoothWOneCenterExclusion
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem no_smoothW_one_center_nonempty_source (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau)) : False := by
  obtain ⟨_, k, _, _, _, hpeak, _, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  change S.IsCommonForwardPeak d c k at hpeak
  obtain ⟨p, _, hkp, hcase⟩ :=
    R.exists_smoothW_one_center_peak_geometry hW hd hgap he hactive hglobal
      hcard hsource k hpeak
  rcases hcase with hprivate | ⟨hpair, huniv⟩
  · exact S.no_smoothW_private_common_peak k p hkp hW hd hgap he hactive hglobal
      hpeak hprivate
  have hN := S.universal_atom_neutral k hW hd hgap huniv
  let I := {x | S.ρ x = k.val}
  have hI : MeasurableSet I := (S.hfibers k.val k.property).1
  have hnonnegative : 0 ≤ PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I :=
    integral_nonneg (fun z => sq_nonneg (max (chargeKernel W z.1 z.2) 0))
  by_cases hzero : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I = 0
  · exact S.no_smoothW_saturated_zero_body k p hW hd hgap he hactive hglobal
      hpair hzero
  have hcharge := PhysicalRepresentative.charge_ae_eq W m
    (hW.strict_gap_structure hd hgap).strict_support
  have henergy : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I =
      ∫ z : Ω × Ω,
        (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m) I z.1 z.2) ^ 2
          ∂μ.prod μ := by
    rw [PhysicalPrimal.bodyPositiveEnergy, ← integral_indicator (hI.compl.prod hI.compl)]
    apply integral_congr_ae
    filter_upwards [hcharge] with z hz
    by_cases h : z.1 ∉ I ∧ z.2 ∉ I
    · simp [IndependentAtomCopy.positiveBody, Function.uncurry, h, hz]
    · simp [IndependentAtomCopy.positiveBody, h]
  have hpositive := lt_of_le_of_ne hnonnegative (Ne.symm hzero)
  rw [henergy] at hpositive
  exact S.no_smoothW_universal_peak_positive_body k hW hd hgap he hactive hglobal
    hpeak hN hpositive
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedSmoothWNeutralPeak
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_neutral_common_peak
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c r)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) : False := by
  let I := {x | S.ρ x = r.val}
  by_cases hzero : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I = 0
  · exact S.no_smoothW_zero_body r hW hd hgap he hactive hglobal hzero
  · have hpositive := lt_of_le_of_ne (bodyPositiveEnergy_nonnegative W I) (Ne.symm hzero)
    rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I (S.hfibers r.val r.property).1]
      at hpositive
    exact S.no_smoothW_universal_peak_positive_body r hW hd hgap he hactive hglobal
      hpeak hN hpositive
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedPrivatePeakGeometry
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
def privatePeakCover (k r u : S.I) : Set Ω :=
  (S.twoCenterPrivate r u \ {x | S.ρ x = k.val}) ∪ R.outsidePlateauSource
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem measurableSet_privatePeakCover (k r u : S.I) (hp : R.plateau = {r, u}) :
    MeasurableSet (R.privatePeakCover k r u) :=
  (((R.measurableSet_twoCenter_patterns r u hp).1).diff
    (S.hfibers k.val k.property).1).union R.measurableSet_outsidePlateauSource
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem private_atom_ne_heads (k r u : S.I) (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) :
    k ≠ r ∧ k ≠ u := by
  obtain ⟨x, _, hc, hx, hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers k.val k.property).2.1.ne'
    (hprivate.and ((ae_restrict_mem (S.hfibers k.val k.property).1).and
      (ae_restrict_of_ae R.ae_plateau_not_high)))
  have hnot : x ∉ R.plateauRegion := fun h => hn h hc.1.1.1
  constructor
  · intro hkr
    apply hnot
    rw [R.plateauRegion_eq_pair r u hp]
    exact Or.inl (hx.trans (congrArg Subtype.val hkr))
  · intro hku
    apply hnot
    rw [R.plateauRegion_eq_pair r u hp]
    exact Or.inr (hx.trans (congrArg Subtype.val hku))
theorem private_atom_head_blocks (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) :
    (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = 0) ∧
    (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = u.val →
      adjacencyKernel W p.1 p.2 = 1) := by
  have hg := R.twoCenter_retained_geometry r u hru hW hd hgap hp
  have hf := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hprivate
  have hs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have he : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val →
      (S.ρ p.2 = r.val → adjacencyKernel W p.1 p.2 = 0) ∧
      (S.ρ p.2 = u.val → adjacencyKernel W p.1 p.2 = 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
      hs.ae hg.first_head_source, hs.ae hg.second_head_source,
      adjacencyKernel_symm W] with p hf hr hu hsym hk
    have hc := hf hk
    constructor
    · intro hpr
      have he := hr hpr hc.1.1
      change adjacencyKernel W p.2 p.1 =
        (if p.1 ∈ KernelOperator.wholeFiberMissingSet S.ρ r.val then 0 else 1) at he
      exact hsym.trans (by simpa only [hc.1.2, ite_true] using he)
    · intro hpu
      have he := hu hpu hc.1.1
      change adjacencyKernel W p.2 p.1 =
        (if p.1 ∈ KernelOperator.wholeFiberMissingSet S.ρ u.val then 0 else 1) at he
      exact hsym.trans (by simpa only [hc.2, ite_false] using he)
  exact ⟨he.mono (fun _ h hk => (h hk).1), he.mono (fun _ h hk => (h hk).2)⟩
theorem privatePeakCover_common_neighbors (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val → p.2 ∈ S.rootNeighborhood k →
      p.2 ∉ R.privatePeakCover k r u → adjacencyKernel W p.1 p.2 = 0 := by
  have hg := R.twoCenter_retained_geometry r u hru hW hd hgap hp
  have hb := R.private_atom_head_blocks k r u hru hW hd hgap hp hprivate
  have hn := S.ae_rootNeighborhood_on_constant_block k r hW hd hgap false hb.1
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hn,
    hg.zero_second_head, hg.second_head_source] with p hn huu hus hu hk hout
  have hnot : p.2 ∉ S.twoCenterPrivate r u \ {x | S.ρ x = k.val} :=
    fun h => hout (Or.inl h)
  have ho : p.2 ∉ R.outsidePlateauSource := fun h => hout (Or.inr h)
  have hinside : p.2 ∈ R.plateauRegion ∪ S.reverseCompulsorySource R.plateau := by
    by_contra h
    exact ho h
  rcases hinside with hhead | hsource
  · rw [R.plateauRegion_eq_pair r u hp] at hhead
    rcases hhead with hr | hr
    · have hfalse := (hn hr).mp hk
      simp at hfalse
    · exact huu hu hr
  · rw [hp, S.twoCenter_source_partition r u] at hsource
    rcases hsource with (hfirst | hsecond) | hshared
    · by_cases hi : S.ρ p.2 = k.val
      · exact False.elim ((S.rootNeighborhood_disjoint k).le_bot ⟨hi, hk⟩)
      · exact False.elim (hnot ⟨hfirst, hi⟩)
    · have hc : p.2 ∈ S.reverseCompulsorySource {r, u} := by
        simpa only [Finset.pair_comm] using hsecond.1.1
      rw [hus hu hc]
      simp only [hsecond.1.2, ite_true]
    · rw [hus hu hshared.1.1]
      simp only [hshared.2, ite_true]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem privatePeakCover_mass_le (k r u : S.I) (hru : r ≠ u)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) :
    μ.real (R.privatePeakCover k r u) ≤ μ.real (S.twoCenterPrivate r u) -
      μ.real {x | S.ρ x = k.val} + (1 - 2 * R.height) := by
  have hi := (S.hfibers k.val k.property).1
  have hsub := (ae_restrict_iff' hi).mp hprivate
  have hinter : μ.real (S.twoCenterPrivate r u ∩ {x | S.ρ x = k.val}) =
      μ.real {x | S.ρ x = k.val} := by
    apply measureReal_congr
    filter_upwards [hsub] with x hx
    exact ⟨fun h => h.2, fun h => ⟨hx h, h⟩⟩
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := S.twoCenterPrivate r u) hi
  rw [hinter] at hsplit
  have hle := measureReal_union_le (μ := μ)
    (s₁ := S.twoCenterPrivate r u \ {x | S.ρ x = k.val}) (s₂ := R.outsidePlateauSource)
  rw [R.outsidePlateauSource_mass r u hru hp] at hle
  change μ.real ((S.twoCenterPrivate r u \ {x | S.ρ x = k.val}) ∪ R.outsidePlateauSource) ≤ _
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedPrivatePeakBound
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem private_atom_mass_bound_of_unsaturated_head (k r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u)
    (hslack : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x < 1) :
    μ.real {x | S.ρ x = k.val} ≤ μ.real (S.twoCenterPrivate r u) -
      μ.real {x | S.ρ x = k.val} + (1 - 2 * R.height) := by
  have hblock := (R.private_atom_head_blocks k r u hru hW hd hgap hp hprivate).2
  have hjoined : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, x ∈ S.rootNeighborhood k := by
    have h := S.ae_rootNeighborhood_on_constant_block k u hW hd hgap true hblock
    filter_upwards [ae_restrict_of_ae h,
      ae_restrict_mem (S.hfibers u.val u.property).1] with x hx hm
    exact (hx hm).mpr rfl
  exact (S.root_mass_le_cover_of_unsaturated_head k hW hd hgap
    {x | S.ρ x = u.val} (R.privatePeakCover k r u)
    (S.hfibers u.val u.property).1 (S.hfibers u.val u.property).2.1
    (R.measurableSet_privatePeakCover k r u hp) hjoined hslack
    (R.privatePeakCover_common_neighbors k r u hru hW hd hgap hp hprivate)).trans
      (R.privatePeakCover_mass_le k r u hru hp hprivate)
theorem private_atom_mass_lt_third_of_unsaturated_head (k r u : S.I) (hru : r ≠ u)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u}) (ht : 1 / 3 < R.height)
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u)
    (hslack : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x < 1) :
    μ.real {x | S.ρ x = k.val} < 1 / 3 := by
  have hb := R.twoCenter_receipt_balances r u hru hp
  apply CliqueStarVariation.private_mass_lt_third
    (R.private_atom_mass_bound_of_unsaturated_head k r u hru hW hd hgap hp hprivate hslack)
    hb.2.2.2.1
  · exact ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  · exact hb.1
  · exact ht
theorem private_atom_mass_lt_third_of_intercept_and_unsaturated_head
    (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u)
    (hslack : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, S.rootChargeRow k x < 1) :
    μ.real {x | S.ρ x = k.val} < 1 / 3 := by
  have hc : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  exact R.private_atom_mass_lt_third_of_unsaturated_head k r u hru hW hd hgap hp
    (R.two_center_parameters hW hd hgap hc hintercept).2.2.1 hprivate hslack
theorem private_atom_mass_lt_third_of_intercept_and_not_saturated
    (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u)
    (hnot : ¬S.IsSaturatedAtomPair k u) :
    μ.real {x | S.ρ x = k.val} < 1 / 3 := by
  exact R.private_atom_mass_lt_third_of_intercept_and_unsaturated_head
    k r u hru hW hd hgap hp hintercept hprivate
    (S.ae_rootChargeRow_lt_one_of_not_saturated k u
      (R.private_atom_ne_heads k r u hp hprivate).2 hW hd hgap hnot)
theorem private_atom_mass_lt_third (k r u : S.I) (hru : r ≠ u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {r, u})
    (hintercept : (1 + m) / 4 < 2 * (c - m * d) + m)
    (hprivate : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.twoCenterPrivate r u) :
    μ.real {x | S.ρ x = k.val} < 1 / 3 := by
  have hc : R.plateau.card = 2 := by rw [hp, Finset.card_pair hru]
  have hell := (R.two_center_parameters hW hd hgap hc hintercept).2.1
  have hnot : ¬S.IsSaturatedAtomPair k u := by
    intro hpair
    have hz := hpair.high_head_null hW hd hgap hell
    have hhigh := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hprivate
    have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
      apply measure_congr
      filter_upwards [hhigh] with x hx
      exact ⟨fun h => h.1, fun h => ⟨h, (hx h).1.1.1⟩⟩
    rw [heq] at hz
    exact (S.hfibers k.val k.property).2.1.ne' hz
  exact R.private_atom_mass_lt_third_of_intercept_and_not_saturated
    k r u hru hW hd hgap hp hintercept hprivate hnot
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedSmoothWTwoCenterLocations
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
theorem smoothW_common_peak_mem_plateau
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    k ∈ R.plateau := by
  obtain ⟨hΔ, i, hA, _, _, hi, _, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  obtain ⟨_, _, hell, heta, hgamma, _⟩ :=
    hW.smoothW_contact_parameters hd hgap he hactive hglobal
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  have hintercept : (1 + m) / 4 < 2 * (c - m * d) + m := by linarith
  have ht := (R.two_center_parameters hW hd hgap hcard hintercept).2.2.1
  change 357 / 1000 < μ.real {x | S.ρ x = k.val} at hA
  have hlarge : 1 - 2 * R.height < μ.real {x | S.ρ x = k.val} := by linarith
  rcases R.original_atom_twoCenter_location k r u hru hW hp hlarge with
    hr | hu | hprivateFirst | hprivateSecond | hshared
  · obtain ⟨x, hx, hrx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hr
    have hkr : k = r := Subtype.ext (hx.symm.trans hrx)
    rw [hkr, hp]
    simp
  · obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hu
    have hku : k = u := Subtype.ext (hx.symm.trans hux)
    rw [hku, hp]
    simp
  · have hb := R.private_atom_mass_lt_third k r u hru hW hd hgap hp hintercept hprivateFirst
    linarith
  · have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
    have hb := R.private_atom_mass_lt_third k u r hru.symm hW hd hgap hp'
      hintercept hprivateSecond
    linarith
  · have hb := R.twoCenter_shared_mass_lt r u hru hW hd hgap hp hintercept hell.1
    have hsub := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hshared
    have hm : S.originalAtomMass k ≤ μ.real (S.twoCenterShared r u) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    change μ.real {x | S.ρ x = k.val} ≤ μ.real (S.twoCenterShared r u) at hm
    linarith
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedSmoothWTwoCenter
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem no_smoothW_two_center (R : S.ReverseRecovery)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) : False := by
  obtain ⟨_, r, _, _, _, hpeak, _⟩ :=
    S.exists_sharp_smoothW_peak hW hd hgap he hactive hglobal
  have hr := R.smoothW_common_peak_mem_plateau hW hd hgap he hactive hglobal hcard r hpeak
  exact S.no_smoothW_neutral_common_peak r hW hd hgap he hactive hglobal hpeak
    (R.common_peak_head_neutral r hr hpeak)
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedSmoothWExclusion
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem no_smoothW_contact
    (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Ioo Benchmark.epsilonStar Benchmark.epsilonD)
    (hactive : Benchmark.twoHeadCurve (1 / 2 - d) < Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  rcases R.smoothW_plateau_card_eq_one_or_two hW hd hgap he hactive hglobal with hcard | hcard
  · by_cases hnull : μ (S.reverseCompulsorySource R.plateau) = 0
    · exact R.no_smoothW_one_center_empty_source hW hd hgap he hactive hglobal hcard hnull
    · exact R.no_smoothW_one_center_nonempty_source hW hd hgap he hactive hglobal hcard
        (pos_iff_ne_zero.mpr hnull)
  · exact R.no_smoothW_two_center hW hd hgap he hactive hglobal hcard
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedRemainingContact
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel
def RemainingBenchmarkContact (d m : ℝ) : Prop :=
  (∃ q ∈ Ioo (0 : ℝ) (213 / 1000),
    1 / 2 - d ∈ Ioo Benchmark.epsilonC (1 / 4) ∧
    Benchmark.mixedCurve (1 / 2 - d) < Benchmark.twoHeadCurve (1 / 2 - d) ∧
    d = (1 - LowerE2Scalar.missingMass q) / 2 ∧
    benchmark d = Benchmark.twoHeadValue ((q + 2) / 3) ∧
    HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d ∧
    m = -LowerE2Scalar.multiplier q) ∨
  (1 / 2 - d ∈ Ioo Benchmark.epsilonC Benchmark.epsilonD ∧
    Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d)) ∨
  (∃ k : ℕ, 3 ≤ k ∧ Real.sqrt (1 - 2 * d) = 1 / (k : ℝ) ∧
    d = (1 - 1 / (k : ℝ) ^ 2) / 2)
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m : ℝ}
theorem SelectedHighLowStructure.remaining_benchmark_contact
    (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : RemainingBenchmarkContact d m := by
  rcases lt_trichotomy (1 / 2 - d) Benchmark.epsilonStar with hsplit | heq | hfamily
  · exact Or.inr (Or.inr (hW.split_contact_is_reciprocal hgap hglobal
      ⟨by linarith, hd.2⟩))
  · exact (hW.no_mixed_split_junction_contact hgap hglobal (by linarith)).elim
  · rcases Benchmark.family_contact_caseSplits
      ⟨hfamily, show 1 / 2 - d < 1 / 4 by linarith [hd.1]⟩ with hWbranch | hE2 | hcorner
    · exact (S.no_smoothW_contact hW hd hgap hWbranch.1 hWbranch.2 hglobal).elim
    · obtain ⟨q, hq, hdq, hvalue, hder⟩ :=
        Benchmark.strict_twoHead_contact_parameters hd hE2.1.1 hE2.2
      have hm := full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal
        (show HasDerivAt benchmark (-LowerE2Scalar.multiplier q) (density W) by
          rwa [hW.density_eq]) m _ hW.stationary
        (hW.strict_gap_structure hd hgap).nonconstant_degree
      exact Or.inl ⟨q, hq, hE2.1, hE2.2, hdq, hvalue, hder, hm⟩
    · exact Or.inr (Or.inl hcorner)
theorem exists_selected_remaining_contact
    (hfailure : ∃ d ∈ Icc (0 : ℝ) (1 / 2),
      benchmark d < FractionalGraph.densityLimit d) :
    ∃ (d : ℝ) (W : Model Ω μ) (m : ℝ), d ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      FullStationaryClass d (FractionalGraph.densityLimit d) W m ∧
      benchmark d < FractionalGraph.densityLimit d ∧
      (∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
        FullFeasible V → objective V - benchmark (density V) ≤
          objective W - benchmark (density W)) ∧
      ∃ _S : SelectedHighLowStructure W m, RemainingBenchmarkContact d m := by
  obtain ⟨d, W, m, hd, hW, hpositive, hglobal, hmin, hmax⟩ :=
    exists_selected_full_positive_global_excess (Ω := Ω) (μ := μ) hfailure
  have hgap : benchmark d < FractionalGraph.densityLimit d := by
    rw [hW.objective_eq, hW.density_eq] at hpositive
    linarith
  obtain ⟨S⟩ := hW.exists_selected_high_low_structure hd hgap hmin hmax
  exact ⟨d, W, m, hd, hW, hgap, hglobal, S, S.remaining_benchmark_contact hW hd hgap hglobal⟩
end Erdos1017.CappedModel
end
end
-- ProductRectangleLocalization
section
noncomputable section
open MeasureTheory symmDiff Filter ENNReal
namespace Erdos1017.ProductRectangleLocalization
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem norm_setIntegral_sub_le (f : Ω → ℝ) (hf : Integrable f μ)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (U V : Set Ω)
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    ‖(∫ x in U, f x ∂μ) - (∫ x in V, f x ∂μ)‖ ≤ C * μ.real (U ∆ V) := by
  have hUV : MeasurableSet (U ∆ V) := hU.symmDiff hV
  have hpoint (x : Ω) :
      ‖U.indicator f x - V.indicator f x‖ ≤ (U ∆ V).indicator (fun _ => C) x := by
    by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V
    · have hnot : x ∉ U ∆ V := by simp [Set.mem_symmDiff, hxU, hxV]
      simp [Set.indicator, hxU, hxV, hnot]
    · simpa [Set.indicator, Set.mem_symmDiff, hxU, hxV] using hC x
    · simpa [Set.indicator, Set.mem_symmDiff, hxU, hxV] using hC x
    · have hnot : x ∉ U ∆ V := by simp [Set.mem_symmDiff, hxU, hxV]
      simp [Set.indicator, hxU, hxV, hnot]
  calc
    ‖(∫ x in U, f x ∂μ) - (∫ x in V, f x ∂μ)‖ =
        ‖∫ x, U.indicator f x - V.indicator f x ∂μ‖ := by
      rw [integral_sub (hf.indicator hU) (hf.indicator hV),
        integral_indicator hU, integral_indicator hV]
    _ ≤ ∫ x, (U ∆ V).indicator (fun _ => C) x ∂μ :=
      norm_integral_le_of_norm_le ((integrable_const C).indicator hUV)
        (Eventually.of_forall hpoint)
    _ = C * μ.real (U ∆ V) := by
      rw [integral_indicator_const C hUV, smul_eq_mul, mul_comm]
private theorem setIntegral_nonpos_of_measureDense (f : Ω → ℝ) (hf : Integrable f μ)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C)
    {𝒜 : Set (Set Ω)} (hDense : μ.MeasureDense 𝒜)
    (hTest : ∀ U ∈ 𝒜, ∫ x in U, f x ∂μ ≤ 0)
    (U : Set Ω) (hU : MeasurableSet U) : ∫ x in U, f x ∂μ ≤ 0 := by
  by_contra hnot
  have hpos : 0 < ∫ x in U, f x ∂μ := lt_of_not_ge hnot
  let ε : ℝ := (∫ x in U, f x ∂μ) / (C + 1)
  have hε : 0 < ε := div_pos hpos (by linarith)
  obtain ⟨V, hVmem, hδ⟩ := hDense.approx U hU (measure_ne_top μ U) ε hε
  have hV : MeasurableSet V := hDense.measurable V hVmem
  have hδreal : μ.real (U ∆ V) < ε :=
    (lt_ofReal_iff_toReal_lt (measure_ne_top μ (U ∆ V))).1 hδ
  have hdiff := norm_setIntegral_sub_le f hf C hC U V hU hV
  have hstrict : C * ε < ∫ x in U, f x ∂μ := by
    dsimp [ε]
    rw [show C * ((∫ x in U, f x ∂μ) / (C + 1)) =
      C * (∫ x in U, f x ∂μ) / (C + 1) by ring]
    apply (div_lt_iff₀ (by linarith : 0 < C + 1)).2
    nlinarith
  have hbound : C * μ.real (U ∆ V) < ∫ x in U, f x ∂μ :=
    (mul_le_mul_of_nonneg_left hδreal.le hC0).trans_lt hstrict
  have hVnonpos := hTest V hVmem
  have hle : (∫ x in U, f x ∂μ) - (∫ x in V, f x ∂μ) ≤
      C * μ.real (U ∆ V) := le_trans (le_abs_self _) hdiff
  linarith
theorem ae_nonpos_of_forall_rectangle_integral_nonpos [MeasurableSpace.CountablyGenerated Ω]
    (f : Ω × Ω → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ p, ‖f p‖ ≤ C)
    (hrect : ∀ U V, MeasurableSet U → MeasurableSet V →
      ∫ p in U ×ˢ V, f p ∂μ.prod μ ≤ 0) :
    ∀ᵐ p ∂μ.prod μ, f p ≤ 0 := by
  have hfInt : Integrable f (μ.prod μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  obtain ⟨𝒜, hcount, hDense⟩ := exists_countable_measureDense μ
  have hcols (U : Set Ω) (hUmem : U ∈ 𝒜) :
      ∀ᵐ y ∂μ, (∫ x in U, f (x, y) ∂μ) ≤ 0 := by
    have hU : MeasurableSet U := hDense.measurable U hUmem
    let F : Ω × Ω → ℝ := (Prod.fst ⁻¹' U).indicator f
    have hF : Integrable F (μ.prod μ) :=
      hfInt.indicator (hU.preimage measurable_fst)
    have hFeq (y : Ω) : (∫ x, F (x, y) ∂μ) = ∫ x in U, f (x, y) ∂μ := by
      change (∫ x, U.indicator (fun x => f (x, y)) x ∂μ) = _
      exact integral_indicator hU
    have hg : Integrable (fun y => ∫ x in U, f (x, y) ∂μ) μ := by
      simpa only [hFeq] using hF.integral_prod_right
    apply ae_le_of_forall_setIntegral_le hg (integrable_const (0 : ℝ))
    intro V hV _
    have hInt : IntegrableOn (fun p : Ω × Ω => f p.swap) (V ×ˢ U) (μ.prod μ) :=
      hfInt.swap.integrableOn
    have hFubini : (∫ y in V, ∫ x in U, f (x, y) ∂μ ∂μ) =
        ∫ p in U ×ˢ V, f p ∂μ.prod μ := by
      calc
        _ = ∫ p in V ×ˢ U, f p.swap ∂μ.prod μ :=
          (setIntegral_prod (fun p : Ω × Ω => f p.swap) hInt).symm
        _ = _ := setIntegral_prod_swap U V f
    simpa only [integral_zero] using hFubini.le.trans (hrect U V hU hV)
  have hcolsAll : ∀ᵐ y ∂μ, ∀ U ∈ 𝒜, (∫ x in U, f (x, y) ∂μ) ≤ 0 :=
    (ae_ball_iff hcount).2 hcols
  have hsec (y : Ω) : Integrable (fun x => f (x, y)) μ :=
    Integrable.of_bound (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      C (Eventually.of_forall (fun x => hC (x, y)))
  have hrectAE : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, f (x, y) ≤ 0 := by
    filter_upwards [hcolsAll] with y hy
    have hset (U : Set Ω) (hU : MeasurableSet U) :
        ∫ x in U, f (x, y) ∂μ ≤ 0 :=
      setIntegral_nonpos_of_measureDense (fun x => f (x, y)) (hsec y) C
        ((norm_nonneg _).trans (hC (y, y)))
        (fun x => hC (x, y)) hDense hy U hU
    apply ae_le_of_forall_setIntegral_le (hsec y) (integrable_const (0 : ℝ))
    intro U hU _
    simpa only [integral_zero] using hset U hU
  have hp : MeasurableSet {p : Ω × Ω | f p ≤ 0} :=
    measurableSet_le hf measurable_const
  exact (Measure.ae_prod_iff_ae_ae hp).2 ((Measure.ae_ae_comm hp).2 hrectAE)
theorem ae_le_of_forall_rectangle_integral_le [MeasurableSpace.CountablyGenerated Ω]
    (K : Ω × Ω → ℝ) (hK : Measurable K) (B : ℝ)
    (hB : ∀ p, ‖K p‖ ≤ B) (a : ℝ)
    (hrect : ∀ U V, MeasurableSet U → MeasurableSet V →
      ∫ p in U ×ˢ V, K p ∂μ.prod μ ≤ a * μ.real U * μ.real V) :
    ∀ᵐ p ∂μ.prod μ, K p ≤ a := by
  have hKInt : Integrable K (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable B (Eventually.of_forall hB)
  have hBound (p : Ω × Ω) : ‖K p - a‖ ≤ max B 0 + |a| := by
    calc
      ‖K p - a‖ ≤ ‖K p‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ B + |a| := by simpa only [Real.norm_eq_abs] using add_le_add_left (hB p) |a|
      _ ≤ max B 0 + |a| := add_le_add_left (le_max_left B 0) _
  have hrect0 (U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V) :
      ∫ p in U ×ˢ V, K p - a ∂μ.prod μ ≤ 0 := by
    have hsub : (∫ p in U ×ˢ V, K p - a ∂μ.prod μ) =
        (∫ p in U ×ˢ V, K p ∂μ.prod μ) -
          (∫ _ in U ×ˢ V, a ∂μ.prod μ) :=
      integral_sub' hKInt.integrableOn (integrable_const (a : ℝ)).integrableOn
    rw [hsub, setIntegral_const, smul_eq_mul, measureReal_prod_prod]
    linarith [hrect U V hU hV]
  have h := ae_nonpos_of_forall_rectangle_integral_nonpos
    (fun p => K p - a) (hK.sub measurable_const) (max B 0 + |a|) hBound hrect0
  exact h.mono (fun p hp => by linarith)
end Erdos1017.ProductRectangleLocalization
end
end
-- SelectedAtomDiffuseCharge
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
theorem charge_le_half_one_sub_multiplier_on_atom_diffuse
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (r : S.I) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.D →
      chargeKernel W p.1 p.2 ≤ (1 - m) / 2 := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let I : Set Ω := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  let f := S.rootChargeRow r
  let B : Set Ω := {y | y ∈ S.D ∧ y ∈ N ∧ (1 - m) / 2 < f y}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hIpos : 0 < μ I := (S.hfibers r.val r.property).2.1
  have hB : MeasurableSet B := by
    have h : MeasurableSet (S.D ∩ N ∩ {y | (1 - m) / 2 < f y}) :=
      (S.hD.inter (S.measurableSet_rootNeighborhood r)).inter
        (measurableSet_lt measurable_const (S.measurable_rootChargeRow r))
    convert h using 1
    ext y
    simp only [B, N, f, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  have hs := hW.strict_gap_structure hd hgap
  have hfull := PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  have hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D → m ≤ Y p.1 p.2 := by
    filter_upwards [S.hDcomplete, hW.moment_mem,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hA hK hY hx hy
    change m ≤ PhysicalRepresentative.charge W m p.1 p.2
    rw [hY]
    have hA' := hA hx hy
    rw [shiftedMoment_eq] at hK
    change m ≤ W.moment CappedColor.charge p
    rw [hA'] at hK
    nlinarith [hK.1]
  have hcomplete : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      A p.1 p.2 = true := by
    filter_upwards [S.hDcomplete,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support] with p hp hA hx hy
    have h := hp hx hy
    rw [hA] at h
    by_contra hn
    have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
    change (if A p.1 p.2 = true then (1 : ℝ) else 0) = 1 at h
    simp [hf] at h
  have hroot : ∀ᵐ p ∂μ.prod μ, p.1 ∈ I →
      (A p.1 p.2 = true ↔ p.2 ∈ N) ∧ Y p.1 p.2 = f p.2 := by
    filter_upwards [S.ae_root_adjacency r hW hd hgap,
      S.ae_root_charge r hW hd hgap] with p ha hy hi
    exact ⟨ha hi, hy hi⟩
  have htriple : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      FiniteArity.TupleClique A v → FiniteArity.tupleCharge Y v ≤ 1 := hfull 3
  have hpair : ∀ᵐ v ∂Measure.pi (fun _ : Fin 3 => μ),
      (∀ i j, i ≠ j →
        (v i ∈ I → (A (v i) (v j) = true ↔ v j ∈ N) ∧ Y (v i) (v j) = f (v j))) ∧
      (∀ i j, i ≠ j → v i ∈ S.D → v j ∈ S.D →
        A (v i) (v j) = true ∧ m ≤ Y (v i) (v j)) := by
    have hd : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
        A p.1 p.2 = true ∧ m ≤ Y p.1 p.2 := by
      filter_upwards [hcomplete, hfloor] with p hc hf hi hj
      exact ⟨hc hi hj, hf hi hj⟩
    filter_upwards [FiniteArity.ae_all_pairs μ 3 _ hroot,
      FiniteArity.ae_all_pairs μ 3 _ hd] with v hr hdiff
    exact ⟨fun i j hij hi => hr i j hij hi,
      fun i j hij hi hj => hdiff i j hij hi hj⟩
  have hbad : μ B = 0 := by
    by_contra hne
    have hBpos : 0 < μ B := pos_iff_ne_zero.mpr hne
    have hsection := FiniteArity.ae_root_sections μ 2 _ (htriple.and hpair)
    obtain ⟨x, hxI, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIpos.ne'
      (ae_restrict_of_ae hsection)
    have hpairSection : ∀ᵐ p ∂μ.prod μ,
        (FiniteArity.TupleClique A ![x, p.1, p.2] →
          FiniteArity.tupleCharge Y ![x, p.1, p.2] ≤ 1) ∧
        (∀ i j, i ≠ j →
          (![x, p.1, p.2] i ∈ I →
            (A (![x, p.1, p.2] i) (![x, p.1, p.2] j) = true ↔
              ![x, p.1, p.2] j ∈ N) ∧
            Y (![x, p.1, p.2] i) (![x, p.1, p.2] j) =
              f (![x, p.1, p.2] j))) ∧
        (∀ i j, i ≠ j → ![x, p.1, p.2] i ∈ S.D →
          ![x, p.1, p.2] j ∈ S.D →
          A (![x, p.1, p.2] i) (![x, p.1, p.2] j) = true ∧
            m ≤ Y (![x, p.1, p.2] i) (![x, p.1, p.2] j)) := by
      have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
        (measurePreserving_finTwoArrow μ)
      have hvec (p : Ω × Ω) :
          Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
            ![x, p.1, p.2] := by
        ext i
        fin_cases i <;> rfl
      filter_upwards [hmp.quasiMeasurePreserving.ae hx] with p hp
      simpa only [hvec] using hp
    obtain ⟨y, hyB, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBpos.ne'
      (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpairSection))
    obtain ⟨z, hzB, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hBpos.ne'
      (ae_restrict_of_ae hy)
    have hyN : y ∈ N := hyB.2.1
    have hzN : z ∈ N := hzB.2.1
    have hxy := (hz.2.1 0 1 (by decide) (by simpa using hxI)).1.mpr hyN
    have hxz := (hz.2.1 0 2 (by decide) (by simpa using hxI)).1.mpr hzN
    have hyz := (hz.2.2 1 2 (by decide) hyB.1 hzB.1).1
    have hzy := (hz.2.2 2 1 (by decide) hzB.1 hyB.1).1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hxy hxz hyz hzy
    have hyx : A y x = true := by
      simpa [A, PhysicalRepresentative.adjacency_symm] using hxy
    have hzx : A z x = true := by
      simpa [A, PhysicalRepresentative.adjacency_symm] using hxz
    have hclique : FiniteArity.TupleClique A ![x, y, z] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp at * <;>
        first | exact hxy | exact hxz | exact hyx | exact hyz | exact hzx | exact hzy
    have hbound := hz.1 hclique
    have hxyY := (hz.2.1 0 1 (by decide) (by simpa using hxI)).2
    have hxzY := (hz.2.1 0 2 (by decide) (by simpa using hxI)).2
    have hfloor' := (hz.2.2 1 2 (by decide) hyB.1 hzB.1).2
    have hxyY' : Y x y = f y := by simpa using hxyY
    have hxzY' : Y x z = f z := by simpa using hxzY
    have hfloor'' : m ≤ Y y z := by simpa using hfloor'
    rw [tupleCharge_three Y x y z (PhysicalRepresentative.charge_symm W m x y)
      (PhysicalRepresentative.charge_symm W m x z)
      (PhysicalRepresentative.charge_symm W m y z)] at hbound
    have hylarge := hyB.2.2
    have hzlarge := hzB.2.2
    linarith
  have hrowcap : ∀ᵐ y ∂μ, y ∈ S.D → y ∈ N → f y ≤ (1 - m) / 2 := by
    rw [ae_iff]
    have hsub : {y | ¬(y ∈ S.D → y ∈ N → f y ≤ (1 - m) / 2)} ⊆ B := by
      intro y hy
      simp only [not_forall, not_le] at hy
      exact ⟨hy.choose, hy.choose_spec.choose, hy.choose_spec.choose_spec⟩
    exact (measure_mono_null hsub hbad)
  filter_upwards [S.ae_root_charge r hW hd hgap,
    S.ae_root_adjacency r hW hd hgap,
    Measure.quasiMeasurePreserving_snd.ae hrowcap,
    PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with p hpY hpA hcap hphys hx hy
  by_cases hn : p.2 ∈ N
  · rw [← hphys, hpY hx]
    exact hcap hy hn
  · have hfalse : A p.1 p.2 = false := by
      cases h : A p.1 p.2 with
      | false => rfl
      | true => exact False.elim (hn ((hpA hx).mp h))
    rw [← hphys, PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hfalse]
    have hm : m < 0 := hs.multiplier_neg
    linarith
theorem charge_lt_one_on_atom_diffuse
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (r : S.I) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.D →
      chargeKernel W p.1 p.2 < 1 := by
  filter_upwards [S.charge_le_half_one_sub_multiplier_on_atom_diffuse hW hd hgap r]
    with p hp hi hj
  have h := hp hi hj
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturationAtomic
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem tupleCharge_two_blocks {Ω : Type*} (k : ℕ) (Y : Ω → Ω → ℝ)
    (v : Fin (k + k) → Ω) (hsym : ∀ i j, Y (v i) (v j) = Y (v j) (v i)) :
    FiniteArity.tupleCharge Y v =
      FiniteArity.tupleCharge Y (fun i : Fin k => v (Fin.castAdd k i)) +
      FiniteArity.tupleCharge Y (fun j : Fin k => v (Fin.natAdd k j)) +
      ∑ i : Fin k, ∑ j : Fin k, Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j)) := by
  have hcross (i j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd k j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  have hcrosssym (i j : Fin k) :
      Y (v (Fin.natAdd k i)) (v (Fin.castAdd k j)) =
        Y (v (Fin.castAdd k j)) (v (Fin.natAdd k i)) := hsym _ _
  unfold FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  simp only [Fin.sum_univ_add, Fin.castAdd_inj, Fin.natAdd_inj]
  simp only [hcross, Ne.symm (hcross _ _), ↓reduceIte]
  simp only [Finset.sum_add_distrib]
  simp_rw [hcrosssym]
  rw [Finset.sum_comm (f := fun i j : Fin k => Y (v (Fin.castAdd k j)) (v (Fin.natAdd k i)))]
  ring
private theorem tupleCharge_ge_choose {Ω : Type*} (k : ℕ) (Y : Ω → Ω → ℝ)
    (v : Fin k → Ω) (m : ℝ) (hlower : ∀ i j, i ≠ j → m ≤ Y (v i) (v j)) :
    (k.choose 2 : ℝ) * m ≤ FiniteArity.tupleCharge Y v := by
  let y : Fin k → Fin k → ℝ := fun i j => if i = j then 0 else Y (v i) (v j)
  have hy (i : Fin k) : y i i = 0 := by simp [y]
  change (k.choose 2 : ℝ) * m ≤ FiniteArity.pairCharge Finset.univ y
  rw [FiniteArity.pairCharge_eq_sum_pairs Finset.univ y hy]
  calc
    (k.choose 2 : ℝ) * m = ∑ _ ∈ (Finset.univ : Finset (Fin k)).powersetCard 2, m := by
      simp [Finset.card_powersetCard, mul_comm]
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard 2,
        FiniteArity.pairCharge t y := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
      subst t
      rw [FiniteArity.pairCharge_pair i j hij y hy]
      have h1 := hlower i j hij
      have h2 := hlower j i hij.symm
      simp only [y, hij, hij.symm, ↓reduceIte]
      linarith
private theorem measurePreserving_pair_pi {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun v : Fin n → Ω => (v i, v j))
      (Measure.pi ν) ((ν i).prod (ν j)) := by
  have hind : iIndepFun (fun i (v : Fin n → Ω) => v i) (Measure.pi ν) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
  rw [(hind.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
    (measurePreserving_eval ν i).map_eq, (measurePreserving_eval ν j).map_eq]
private theorem integral_two_block_cross {Ω : Type*} [MeasurableSpace Ω]
    (k : ℕ) (ν : Fin (k + k) → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] (νU νV : Measure Ω)
    (hU : ∀ i : Fin k, ν (Fin.castAdd k i) = νU)
    (hV : ∀ j : Fin k, ν (Fin.natAdd k j) = νV)
    (Y : Ω → Ω → ℝ) (hY : Measurable (Function.uncurry Y))
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B) :
    (∫ v, (∑ i : Fin k, ∑ j : Fin k,
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) ∂Measure.pi ν) =
      (k : ℝ) ^ 2 * ∫ p, Y p.1 p.2 ∂νU.prod νV := by
  have hpair (i j : Fin k) :
      (∫ v, Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j)) ∂Measure.pi ν) =
        ∫ p, Y p.1 p.2 ∂νU.prod νV := by
    have hij : Fin.castAdd k i ≠ Fin.natAdd k j := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hp := measurePreserving_pair_pi ν _ _ hij
    have hm : (∫ p, Y p.1 p.2
        ∂Measure.map (fun v : Fin (k + k) → Ω =>
          (v (Fin.castAdd k i), v (Fin.natAdd k j))) (Measure.pi ν)) =
        ∫ v, Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j)) ∂Measure.pi ν :=
      integral_map hp.measurable.aemeasurable hY.aestronglyMeasurable
    rw [hp.map_eq, hU i, hV j] at hm
    exact hm.symm
  have hint (i j : Fin k) : Integrable
      (fun v : Fin (k + k) → Ω => Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j)))
      (Measure.pi ν) := by
    have hpairmeas : Measurable (fun v : Fin (k + k) → Ω =>
        (v (Fin.castAdd k i), v (Fin.natAdd k j))) :=
      (measurable_pi_apply (Fin.castAdd k i)).prodMk
        (measurable_pi_apply (Fin.natAdd k j))
    have hmeas := hY.comp hpairmeas
    change Measurable (fun v : Fin (k + k) → Ω =>
      Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) at hmeas
    apply Integrable.of_bound hmeas.aestronglyMeasurable B
    exact Filter.Eventually.of_forall (fun v => hB
      (v (Fin.castAdd k i), v (Fin.natAdd k j)))
  have hintsum (i : Fin k) : Integrable
      (fun v : Fin (k + k) → Ω => ∑ j : Fin k,
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) (Measure.pi ν) :=
    integrable_finsetSum _ (fun j _ => hint i j)
  rw [integral_finsetSum Finset.univ (fun i _ => hintsum i)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ => hint _ j), hpair]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring
private theorem two_block_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (D U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hUpos : 0 < μ U) (hVpos : 0 < μ V)
    (m : ℝ)
    (hclique : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = true)
    (hlower : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → m ≤ Y p.1 p.2)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (k : ℕ) :
    (k : ℝ) ^ 2 *
      (∫ p, Y p.1 p.2
        ∂(ProbabilityTheory.cond μ U).prod (ProbabilityTheory.cond μ V)) ≤
      1 - 2 * (k.choose 2 : ℝ) * m := by
  let ν : Fin (k + k) → Measure Ω := fun i =>
    if i.val < k then ProbabilityTheory.cond μ U else ProbabilityTheory.cond μ V
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ U) :=
    ProbabilityTheory.cond_isProbabilityMeasure hUpos.ne'
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ V) :=
    ProbabilityTheory.cond_isProbabilityMeasure hVpos.ne'
  have : ∀ i, IsProbabilityMeasure (ν i) := by
    intro i
    dsimp [ν]
    split_ifs <;> infer_instance
  have hνU (i : Fin k) : ν (Fin.castAdd k i) = ProbabilityTheory.cond μ U := by
    simp only [ν, Fin.val_castAdd, i.isLt, ↓reduceIte]
  have hνV (j : Fin k) : ν (Fin.natAdd k j) = ProbabilityTheory.cond μ V := by
    have hj : ¬(Fin.natAdd k j).val < k := by simp only [Fin.val_natAdd]; omega
    simp only [ν, hj, ↓reduceIte]
  have hac : Measure.pi ν ≪ Measure.pi (fun _ : Fin (k + k) => μ) :=
    Erdos1017.PhysicalCliqueRepresentative.pi_absolutelyContinuous μ ν (fun i => by
      dsimp [ν]
      split_ifs <;> exact ProbabilityTheory.cond_absolutelyContinuous)
  have hinside : ∀ᵐ v ∂Measure.pi ν, ∀ i : Fin (k + k), v i ∈ D := by
    apply ae_all_iff.mpr
    intro i
    have hi : ∀ᵐ x ∂ν i, x ∈ D := by
      dsimp [ν]
      split_ifs with h
      · exact (ProbabilityTheory.ae_cond_mem hU).mono (fun _ hx => hUD hx)
      · exact (ProbabilityTheory.ae_cond_mem hV).mono (fun _ hx => hVD hx)
    exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae hi
  have hpairs : ∀ᵐ v ∂Measure.pi ν, ∀ i j : Fin (k + k), i ≠ j →
      (A (v i) (v j) = true ∧ m ≤ Y (v i) (v j)) := by
    have hbase := FiniteArity.ae_all_pairs μ (k + k) _ (hclique.and hlower)
    filter_upwards [hac.ae_le hbase, hinside] with v hv hmem i j hij
    have hp := hv i j hij
    exact ⟨hp.1 (hmem i) (hmem j), hp.2 (hmem i) (hmem j)⟩
  have htest := hac.ae_le (hfull (k + k))
  have hcross : ∀ᵐ v ∂Measure.pi ν,
      (∑ i : Fin k, ∑ j : Fin k,
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) ≤
      1 - 2 * (k.choose 2 : ℝ) * m := by
    filter_upwards [hpairs, htest] with v hp ht
    have hclq : FiniteArity.TupleClique A v := fun i j hij => (hp i j hij).1
    have hleft : (k.choose 2 : ℝ) * m ≤
        FiniteArity.tupleCharge Y (fun i : Fin k => v (Fin.castAdd k i)) := by
      apply tupleCharge_ge_choose
      intro i j hij
      exact (hp _ _ (fun heq => hij ((Fin.castAdd_injective k k) heq))).2
    have hright : (k.choose 2 : ℝ) * m ≤
        FiniteArity.tupleCharge Y (fun j : Fin k => v (Fin.natAdd k j)) := by
      apply tupleCharge_ge_choose
      intro i j hij
      exact (hp _ _ (fun heq => hij ((Fin.natAdd_injective k k) heq))).2
    have hcharge := ht hclq
    rw [tupleCharge_two_blocks k Y v (fun i j => hYsym _ _)] at hcharge
    linarith
  have hint : Integrable (fun v : Fin (k + k) → Ω =>
      ∑ i : Fin k, ∑ j : Fin k,
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) (Measure.pi ν) := by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    have hmeas : Measurable (fun v : Fin (k + k) → Ω =>
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) := by
      have hpairmeas : Measurable (fun v : Fin (k + k) → Ω =>
          (v (Fin.castAdd k i), v (Fin.natAdd k j))) :=
        (measurable_pi_apply (Fin.castAdd k i)).prodMk
          (measurable_pi_apply (Fin.natAdd k j))
      have h := hY.comp hpairmeas
      change Measurable (fun v : Fin (k + k) → Ω =>
        Y (v (Fin.castAdd k i)) (v (Fin.natAdd k j))) at h
      exact h
    apply Integrable.of_bound hmeas.aestronglyMeasurable B
    exact Filter.Eventually.of_forall (fun v => hB
      (v (Fin.castAdd k i), v (Fin.natAdd k j)))
  have hbound := integral_mono_ae hint (integrable_const _)
    hcross
  rw [integral_two_block_cross k ν _ _ hνU hνV Y hY B hB] at hbound
  simpa using hbound
private theorem two_block_cond_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (D U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hUpos : 0 < μ U) (hVpos : 0 < μ V)
    (m : ℝ)
    (hclique : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = true)
    (hlower : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → m ≤ Y p.1 p.2)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    (∫ p, Y p.1 p.2
      ∂(ProbabilityTheory.cond μ U).prod (ProbabilityTheory.cond μ V)) ≤ -m := by
  let I : ℝ := ∫ p, Y p.1 p.2
    ∂(ProbabilityTheory.cond μ U).prod (ProbabilityTheory.cond μ V)
  have hseq (n : ℕ) :
      I ≤ -m + m / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hk : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h := two_block_integral_bound μ A Y hY hYsym B hB D U V hU hV
      hUD hVD hUpos hVpos m hclique hlower hfull (n + 1)
    rw [Nat.cast_choose_two ℝ] at h
    change ((↑(n + 1) : ℝ) ^ 2) * I ≤
      1 - 2 * (((↑(n + 1) : ℝ) * (↑(n + 1) - 1)) / 2) * m at h
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hk.ne'
    have heq :
        (-m + m / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          ((n + 1 : ℕ) : ℝ) ^ 2 =
          1 - 2 * (((↑(n + 1) : ℝ) * (↑(n + 1) - 1)) / 2) * m := by
      field_simp
      ring
    rw [← heq] at h
    exact le_of_mul_le_mul_right (by simpa only [mul_comm] using h)
      (sq_pos_of_pos hk)
  have ht : Filter.Tendsto
      (fun n : ℕ => -m + m / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (-m)) := by
    have hzero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_const_nhds.add (hzero.const_mul m)).add (hzero.pow 2)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Filter.Eventually.of_forall hseq)
private theorem two_block_rectangle_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y)) (hYsym : ∀ x y, Y x y = Y y x)
    (B : ℝ) (hB : ∀ p : Ω × Ω, ‖Y p.1 p.2‖ ≤ B)
    (D U V : Set Ω) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hUD : U ⊆ D) (hVD : V ⊆ D) (hUpos : 0 < μ U) (hVpos : 0 < μ V)
    (m : ℝ)
    (hclique : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → A p.1 p.2 = true)
    (hlower : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D → m ≤ Y p.1 p.2)
    (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n) :
    (∫ p in U ×ˢ V, Y p.1 p.2 ∂μ.prod μ) ≤
      (-m) * μ.real U * μ.real V := by
  have h := two_block_cond_bound μ A Y hY hYsym B hB D U V hU hV
    hUD hVD hUpos hVpos m hclique hlower hfull
  change (∫ p, Y p.1 p.2
      ∂(Erdos1017.PhysicalCliqueRepresentative.cellLaw μ U).prod
        (Erdos1017.PhysicalCliqueRepresentative.cellLaw μ V)) ≤ -m at h
  rw [Erdos1017.PhysicalCliqueRepresentative.integral_cellLaw_prod μ U V
    hUpos.ne' hVpos.ne'] at h
  have hmass : (μ.prod μ).real (U ×ˢ V) = μ.real U * μ.real V := by
    change ((μ.prod μ) (U ×ˢ V)).toReal = (μ U).toReal * (μ V).toReal
    rw [Measure.prod_prod, ENNReal.toReal_mul]
  have hscale := measure_smul_average ((μ.prod μ).restrict (U ×ˢ V))
    (fun p : Ω × Ω => Y p.1 p.2)
  simp only [smul_eq_mul] at hscale
  have hreal : ((μ.prod μ).restrict (U ×ˢ V)).real univ =
      (μ.prod μ).real (U ×ˢ V) := by
    change (((μ.prod μ).restrict (U ×ˢ V)) univ).toReal =
      ((μ.prod μ) (U ×ˢ V)).toReal
    simp
  rw [← hscale, hreal, hmass]
  have hnonneg : 0 ≤ μ.real U * μ.real V :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left h hnonneg]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
variable {W : Model Ω μ} {m : ℝ}
theorem charge_le_neg_multiplier_on_diffuse_sq
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      chargeKernel W p.1 p.2 ≤ -m := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  have hs := hW.strict_gap_structure hd hgap
  have hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n :=
    PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
  have hclique : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      A p.1 p.2 = true := by
    filter_upwards [S.hDcomplete,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support]
      with p hc ha hx hy
    have h := hc hx hy
    rw [ha] at h
    split_ifs at h with hA
    · exact hA
    · norm_num at h
  have hlower : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      m ≤ Y p.1 p.2 := by
    filter_upwards [S.hDcomplete, hW.moment_mem,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support]
      with p hc hk hy hx hz
    have hA := hc hx hz
    have hK := hk.1
    rw [shiftedMoment_eq] at hK
    change 0 ≤ chargeKernel W p.1 p.2 - m * adjacencyKernel W p.1 p.2 at hK
    change adjacencyKernel W p.1 p.2 = 1 at hA
    rw [hA] at hK
    dsimp [Y]
    rw [hy]
    linarith
  by_cases hDpos : 0 < μ S.D
  · let ν := ProbabilityTheory.cond μ S.D
    have : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hDpos.ne'
    have hνac : ν ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have hνmem : ∀ᵐ x ∂ν, x ∈ S.D := ProbabilityTheory.ae_cond_mem S.hD
    have hνpair : ∀ᵐ p ∂ν.prod ν, p.1 ∈ S.D ∧ p.2 ∈ S.D :=
      (Measure.quasiMeasurePreserving_fst.ae hνmem).and
        (Measure.quasiMeasurePreserving_snd.ae hνmem)
    have hcliqueν : ∀ᵐ p ∂ν.prod ν, p.1 ∈ univ → p.2 ∈ univ →
        A p.1 p.2 = true := by
      filter_upwards [(hνac.prod hνac).ae_le hclique, hνpair]
        with p hp hD _ _
      exact hp hD.1 hD.2
    have hlowerν : ∀ᵐ p ∂ν.prod ν, p.1 ∈ univ → p.2 ∈ univ →
        m ≤ Y p.1 p.2 := by
      filter_upwards [(hνac.prod hνac).ae_le hlower, hνpair]
        with p hp hD _ _
      exact hp hD.1 hD.2
    have hfullν : ∀ n, FiniteArity.FeasibleOrder ν A Y n := by
      intro n
      exact (DecoratedKernel.pi_absolutelyContinuous hνac n).ae_le (hfull n)
    have hrect : ∀ U V, MeasurableSet U → MeasurableSet V →
        (∫ p in U ×ˢ V, Y p.1 p.2 ∂ν.prod ν) ≤
          (-m) * ν.real U * ν.real V := by
      intro U V hU hV
      by_cases hUpos : 0 < ν U
      · by_cases hVpos : 0 < ν V
        · exact two_block_rectangle_bound ν A Y
            (PhysicalRepresentative.measurable_charge W m)
            (PhysicalRepresentative.charge_symm W m) 3
            (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
            univ U V hU hV (subset_univ _) (subset_univ _) hUpos hVpos
            m hcliqueν hlowerν hfullν
        · have hVzero : ν V = 0 := le_antisymm (le_of_not_gt hVpos) bot_le
          have hVreal : ν.real V = 0 := by change (ν V).toReal = 0; simp [hVzero]
          have hrectzero : (ν.prod ν) (U ×ˢ V) = 0 := by
            rw [Measure.prod_prod, hVzero]
            simp
          rw [setIntegral_measure_zero (fun p : Ω × Ω => Y p.1 p.2) hrectzero,
            hVreal]
          norm_num
      · have hUzero : ν U = 0 := le_antisymm (le_of_not_gt hUpos) bot_le
        have hUreal : ν.real U = 0 := by change (ν U).toReal = 0; simp [hUzero]
        have hrectzero : (ν.prod ν) (U ×ˢ V) = 0 := by
          rw [Measure.prod_prod, hUzero]
          simp
        rw [setIntegral_measure_zero (fun p : Ω × Ω => Y p.1 p.2) hrectzero,
          hUreal]
        norm_num
    have hYν : ∀ᵐ p ∂ν.prod ν, Y p.1 p.2 ≤ -m :=
      ProductRectangleLocalization.ae_le_of_forall_rectangle_integral_le
        (Function.uncurry Y) (PhysicalRepresentative.measurable_charge W m)
        3 (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2) (-m) hrect
    have hνD : μ.restrict S.D ≪ ν := by
      change μ.restrict S.D ≪ ProbabilityTheory.cond μ S.D
      rw [ProbabilityTheory.cond]
      exact Measure.absolutelyContinuous_smul (by simp [measure_ne_top])
    have hrestricted : ∀ᵐ p ∂(μ.restrict S.D).prod (μ.restrict S.D),
        chargeKernel W p.1 p.2 ≤ -m := by
      filter_upwards [(hνD.prod hνD).ae_le hYν,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          (PhysicalRepresentative.charge_ae_eq W m hs.strict_support)]
        with p hp heq
      rw [← heq]
      exact hp
    rw [Measure.prod_restrict] at hrestricted
    have hraw := (ae_restrict_iff' (S.hD.prod S.hD)).mp hrestricted
    filter_upwards [hraw] with p hp hx hy
    exact hp ⟨hx, hy⟩
  · have hDzero : μ S.D = 0 := le_antisymm (le_of_not_gt hDpos) bot_le
    have hrect : (μ.prod μ) (S.D ×ˢ S.D) = 0 := by
      rw [Measure.prod_prod, hDzero]
      simp
    have hzero : (μ.prod μ).restrict (S.D ×ˢ S.D) = 0 :=
      Measure.restrict_eq_zero.mpr hrect
    have hraw : ∀ᵐ p ∂μ.prod μ, p ∈ S.D ×ˢ S.D →
        chargeKernel W p.1 p.2 ≤ -m := by
      apply (ae_restrict_iff' (S.hD.prod S.hD)).mp
      rw [hzero]
      simp
    filter_upwards [hraw] with p hp hx hy
    exact hp ⟨hx, hy⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace ↥(Lp ℝ 2 μ)] in
private theorem saturation_atoms_of_caps (S : SelectedHighLowStructure W m)
    (a b : ℝ) (ha : a < 1) (hb : b < 1)
    (hDD : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      chargeKernel W p.1 p.2 ≤ a)
    (hID : ∀ r : S.I, ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → p.2 ∈ S.D →
      chargeKernel W p.1 p.2 ≤ b) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 = 1 →
      ∃ r s : S.I, r ≠ s ∧ S.ρ p.1 = r.val ∧ S.ρ p.2 = s.val := by
  let : Countable S.I := S.hI.to_subtype
  have hII (r : S.I) : ∀ᵐ p ∂μ.prod μ,
      S.ρ p.1 = r.val → S.ρ p.2 = r.val → chargeKernel W p.1 p.2 = 0 := by
    have h := (S.hfibers r.val r.property).2.2.1
    rw [Measure.prod_restrict] at h
    have hg := (ae_restrict_iff' ((S.hfibers r.val r.property).1.prod
      (S.hfibers r.val r.property).1)).mp h
    filter_upwards [hg] with p hp hx hy
    have he := hp ⟨hx, hy⟩
    have hlo := neg_three_adjacency_moment_le_charge W p
    have hhi := charge_moment_le_adjacency W p
    change W.moment CappedColor.adjacency p = 0 at he
    change W.moment CappedColor.charge p = 0
    rw [he] at hlo hhi
    linarith
  have hIIs : ∀ᵐ p ∂μ.prod μ, ∀ r : S.I,
      S.ρ p.1 = r.val → S.ρ p.2 = r.val → chargeKernel W p.1 p.2 = 0 :=
    ae_all_iff.mpr hII
  have hIDs : ∀ᵐ p ∂μ.prod μ, ∀ r : S.I,
      S.ρ p.1 = r.val → p.2 ∈ S.D → chargeKernel W p.1 p.2 ≤ b :=
    ae_all_iff.mpr hID
  have hDIs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hIDs
  have hAtomOfNotD (x : Ω) (hx : x ∉ S.D) : ∃ r : S.I, S.ρ x = r.val := by
    have hu : x ∈ ⋃ r ∈ S.I, {x | S.ρ x = r} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp hu
    obtain ⟨hrI, hxr⟩ := mem_iUnion.mp hr
    exact ⟨⟨r, hrI⟩, hxr⟩
  filter_upwards [hDD, hIDs, hDIs, hIIs, chargeKernel_symm W] with p hdd hid hdi hii hsym hsat
  have hx : p.1 ∉ S.D := by
    intro hx
    by_cases hy : p.2 ∈ S.D
    · have hc := hdd hx hy
      rw [hsat] at hc
      linarith
    · obtain ⟨s, hs⟩ := hAtomOfNotD p.2 hy
      have hc := hdi s hs hx
      change chargeKernel W p.2 p.1 ≤ b at hc
      rw [← hsym, hsat] at hc
      linarith
  obtain ⟨r, hr⟩ := hAtomOfNotD p.1 hx
  have hy : p.2 ∉ S.D := by
    intro hy
    have hc := hid r hr hy
    rw [hsat] at hc
    linarith
  obtain ⟨s, hs⟩ := hAtomOfNotD p.2 hy
  refine ⟨r, s, ?_, hr, hs⟩
  intro heq
  have hz := hii r hr (heq ▸ hs)
  rw [hsat] at hz
  norm_num at hz
theorem ae_saturated_pair_between_distinct_original_atoms
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 = 1 →
      ∃ r s : S.I, r ≠ s ∧ S.ρ p.1 = r.val ∧ S.ρ p.2 = s.val := by
  apply S.saturation_atoms_of_caps (-m) ((1 - m) / 2) hell (by linarith)
  · exact S.charge_le_neg_multiplier_on_diffuse_sq hW hd hgap
  · intro r
    exact S.charge_le_half_one_sub_multiplier_on_atom_diffuse hW hd hgap r
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairBlocks
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
theorem exists_charge_cross_constant (S : SelectedHighLowStructure W m) (r u : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    ∃ b : ℝ,
      (∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
        chargeKernel W p.1 p.2 = b) ∧
      (S.IsSaturatedAtomPair r u ↔ r ≠ u ∧ b = 1) := by
  have hIr := S.hfibers r.val r.property
  have hIu := S.hfibers u.val u.property
  obtain ⟨q, _, _, _, hblock⟩ := KernelOperator.exists_whole_row_cross_block
    (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
    r.val u.val hIr.2.1 hIu.2.1 hIr.2.2.2 hIu.2.2.2
    (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
    (chargeKernel_measurable W)
    ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm)) hW.moment_mem
  let b := q + m * (if 0 < q then 1 else 0)
  have hb : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = u.val →
      chargeKernel W p.1 p.2 = b := by
    rw [Measure.prod_restrict] at hblock
    have hraw := (ae_restrict_iff' (hIr.1.prod hIu.1)).mp hblock
    filter_upwards [hraw] with p hp hr hu
    exact (hp ⟨hr, hu⟩).2.2
  refine ⟨b, hb, ?_⟩
  constructor
  · intro hpair
    refine ⟨hpair.1, ?_⟩
    have hconst : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod
        (μ.restrict {x | S.ρ x = u.val}), b = 1 := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hb,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hpair.2,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hIr.1),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hIu.1)] with p hp hs hr hu
      exact (hp hr hu).symm.trans (hs hr hu)
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIr.2.1.ne'
      (Measure.ae_ae_of_ae_prod hconst)
    obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIu.2.1.ne' hx
    exact hy
  · rintro ⟨hru, hb1⟩
    refine ⟨hru, ?_⟩
    filter_upwards [hb] with p hp hr hu
    exact (hp hr hu).trans hb1
theorem ae_saturated_pair_has_saturated_atom_block
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 = 1 →
      ∃ r u : S.I, S.IsSaturatedAtomPair r u ∧ S.ρ p.1 = r.val ∧ S.ρ p.2 = u.val := by
  let : Countable S.I := S.hI.to_subtype
  have hblocks : ∀ᵐ p ∂μ.prod μ, ∀ r u : S.I,
      r ≠ u → S.ρ p.1 = r.val → S.ρ p.2 = u.val →
        chargeKernel W p.1 p.2 = 1 → S.IsSaturatedAtomPair r u := by
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    intro u
    obtain ⟨b, hb, hsat⟩ := S.exists_charge_cross_constant r u hW
    filter_upwards [hb] with p hp hru hr hu hy
    exact hsat.mpr ⟨hru, (hp hr hu).symm.trans hy⟩
  filter_upwards [S.ae_saturated_pair_between_distinct_original_atoms hW hd hgap hell,
    hblocks] with p ha hb hy
  obtain ⟨r, u, hru, hr, hu⟩ := ha hy
  exact ⟨r, u, hb r u hru hr hu hy, hr, hu⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairMatching
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : Model Ω μ} {m : ℝ}
omit [IsProbabilityMeasure μ] in
private theorem inner_eq_integral_mul (f g : Lp ℝ 2 μ) :
    ⟪f, g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by simp only [RCLike.inner_apply, conj_trivial]; ring)
private theorem normalized_atom_inner_one (S : SelectedHighLowStructure W m) (r : S.I) :
    ⟪Lp.const 2 μ (1 : ℝ), KernelOperator.normalizedSetL2 {x | S.ρ x = r.val}
      (S.hfibers r.val r.property).1⟫ = 1 := by
  rw [KernelOperator.inner_constant_one]
  exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers r.val r.property).2.1
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
private theorem shared_head_mixed_energy
    {S : SelectedHighLowStructure W m} {r u v : S.I}
    (hru : S.IsSaturatedAtomPair r u) (huv : S.IsSaturatedAtomPair u v)
    (hrv : r ≠ v) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ⟪shiftedOperator W m (S.saturatedDirection r u), S.saturatedDirection u v⟫ =
      2 * (1 - m - 2 * (2 * (c - m * d))) := by
  have houter := hru.outer_block_zero huv hrv hW hd hgap hell
  let n (k : S.I) : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = k.val}
    (S.hfibers k.val k.property).1
  have hru' : ⟪r.val, n u⟫ = 1 - m := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers u.val u.property).2.1 r.val (1 - m) hru.row_on_other
  have hrv' : ⟪r.val, n v⟫ = 0 := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers v.val v.property).2.1 r.val 0 houter.1
  have huu : ⟪u.val, n u⟫ = 0 := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers u.val u.property).2.1 u.val 0 (S.root_row_zero_on_fiber u)
  have huv' : ⟪u.val, n v⟫ = 1 - m := by
    rw [real_inner_comm]
    exact KernelOperator.normalizedSetL2_inner_of_constant _ _
      (S.hfibers v.val v.property).2.1 u.val (1 - m) huv.row_on_other
  have hro : ⟪r.val, Lp.const 2 μ (1 : ℝ)⟫ = 2 * (c - m * d) := by
    rw [real_inner_comm, KernelOperator.inner_constant_one]
    exact S.row_integral_of_stationary r hW
  have huo : ⟪u.val, Lp.const 2 μ (1 : ℝ)⟫ = 2 * (c - m * d) := by
    rw [real_inner_comm, KernelOperator.inner_constant_one]
    exact S.row_integral_of_stationary u hW
  have hoo : ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  have honu : ⟪Lp.const 2 μ (1 : ℝ), n u⟫ = 1 := S.normalized_atom_inner_one u
  have honv : ⟪Lp.const 2 μ (1 : ℝ), n v⟫ = 1 := S.normalized_atom_inner_one v
  rw [S.shiftedOperator_saturatedDirection r u hW, saturatedDirection]
  change ⟪r.val + u.val - (2 * (2 * (c - m * d))) • Lp.const 2 μ (1 : ℝ),
    n u + n v - (2 : ℝ) • Lp.const 2 μ (1 : ℝ)⟫ = _
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hru', hrv', huu, huv', hro, huo,
    hoo, honu, honv]
  ring
theorem IsSaturatedAtomPair.other_head_eq
    {S : SelectedHighLowStructure W m} {r u v : S.I}
    (hru : S.IsSaturatedAtomPair r u) (huv : S.IsSaturatedAtomPair u v)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    r = v := by
  by_contra hrv
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let h₁ := S.saturatedDirection r u
  let h₂ := S.saturatedDirection u v
  let U₁ := ⟪g, h₁⟫
  let U₂ := ⟪g, h₂⟫
  let f := U₂ • h₁ - U₁ • h₂
  have hf : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      ((KernelOperator.boundedL2Submodule μ).smul_mem U₂ (S.saturatedDirection_bounded r u))
      ((KernelOperator.boundedL2Submodule μ).smul_mem U₁ (S.saturatedDirection_bounded u v))
  have hmean : (∫ x, f x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪Lp.const 2 μ (1 : ℝ), U₂ • h₁ - U₁ • h₂⟫ = 0
    simp only [inner_sub_right, real_inner_smul_right, KernelOperator.inner_constant_one,
      S.saturatedDirection_integral, h₁, h₂, mul_zero, sub_self]
  have hdegree : ⟪g, f⟫ = 0 := by
    change ⟪g, U₂ • h₁ - U₁ • h₂⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change U₂ * U₁ - U₁ * U₂ = 0
    ring
  have hn := hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
    f hf hmean hdegree
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric :=
    KernelOperator.operator_symmetric (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
      ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm))
  have hcross := shared_head_mixed_energy hru huv hrv hW hd hgap hell
  have hcross' : ⟪shiftedOperator W m h₂, h₁⟫ =
      2 * (1 - m - 2 * (2 * (c - m * d))) := by
    exact (hsym h₂ h₁).trans ((real_inner_comm _ _).trans hcross)
  change ⟪shiftedOperator W m (U₂ • h₁ - U₁ • h₂), U₂ • h₁ - U₁ • h₂⟫ ≤ 0 at hn
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at hn
  have he₁ := hru.shifted_energy hW
  have he₂ := huv.shifted_energy hW
  change ⟪shiftedOperator W m h₁, h₁⟫ = _ at he₁
  change ⟪shiftedOperator W m h₂, h₂⟫ = _ at he₂
  rw [he₁, he₂, hcross, hcross'] at hn
  have hDelta := hru.gap_pos hW hd hgap hell
  have hU : U₁ = U₂ := by
    have hsq : (U₁ - U₂) ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (U₁ - U₂)]
    nlinarith [sq_nonneg (U₁ - U₂)]
  have hfirst := hru.adjacency_first_variation hW
  have hsecond := huv.adjacency_first_variation hW
  rw [← inner_eq_integral_mul] at hfirst hsecond
  change U₁ = _ at hfirst
  change U₂ = _ at hsecond
  have heq : wholeRowDegree r.val = wholeRowDegree v.val := by linarith
  have hIr := S.hfibers r.val r.property
  have hIv := S.hfibers v.val v.property
  have hrows := hru.outer_block_zero huv hrv hW hd hgap hell
  have hfalse : ∀ᵐ p ∂(μ.restrict {x | S.ρ x = r.val}).prod
      (μ.restrict {x | S.ρ x = v.val}), False := by
    filter_upwards [hrows.2.2,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) S.hdegreeNe,
      Measure.quasiMeasurePreserving_fst.ae
        (wholeRowFiber_degree W m S.ρ r.val hIr.2.2.2),
      Measure.quasiMeasurePreserving_snd.ae
        (wholeRowFiber_degree W m S.ρ v.val hIv.2.2.2),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hIr.1),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hIv.1)] with p hz hn hgr hgv hr hv
    have hrel : p ∈ actualZeroRelation W m S.ρ := by
      exact ⟨hz.1, by simpa only [hr, hv] using (Subtype.coe_ne_coe.mpr hrv)⟩
    exact (hn hrel) (hgr.trans (heq.trans hgv.symm))
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIr.2.1.ne'
    (Measure.ae_ae_of_ae_prod hfalse)
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIv.2.1.ne' hx
  exact hy
theorem IsSaturatedAtomPair.eq_or_disjoint
    {S : SelectedHighLowStructure W m} {r u v w : S.I}
    (hru : S.IsSaturatedAtomPair r u) (hvw : S.IsSaturatedAtomPair v w)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (r = v ∧ u = w) ∨ (r = w ∧ u = v) ∨ (r ≠ v ∧ r ≠ w ∧ u ≠ v ∧ u ≠ w) := by
  by_cases hrv : r = v
  · subst v
    exact Or.inl ⟨rfl, hru.symm.other_head_eq hvw hW hd hgap hell⟩
  by_cases hrw : r = w
  · subst w
    exact Or.inr (Or.inl ⟨rfl, hru.symm.other_head_eq hvw.symm hW hd hgap hell⟩)
  by_cases huv : u = v
  · subst v
    exact False.elim (hrw (hru.other_head_eq hvw hW hd hgap hell))
  by_cases huw : u = w
  · subst w
    exact False.elim (hrv (hru.other_head_eq hvw.symm hW hd hgap hell))
  exact Or.inr (Or.inr ⟨hrv, hrw, huv, huw⟩)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairStrictScore
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem exists_triple_in_positive_fibers {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ir Iu Iv : Set Ω) (hr : 0 < μ Ir) (hu : 0 < μ Iu) (hv : 0 < μ Iv)
    (P : (Fin 3 → Ω) → Prop)
    (hP : ∀ᵐ w ∂Measure.pi (fun _ : Fin 3 => μ), P w) :
    ∃ x ∈ Ir, ∃ y ∈ Iu, ∃ z ∈ Iv, P ![x, y, z] := by
  have hroot := FiniteArity.ae_root_sections μ 2 P hP
  obtain ⟨x, hx, hxroot⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hr.ne'
    (ae_restrict_of_ae hroot)
  have hsection : ∀ᵐ p ∂μ.prod μ, P ![x, p.1, p.2] := by
    have hmp := MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := Ω))
      (measurePreserving_finTwoArrow μ)
    have hvec (p : Ω × Ω) :
        Fin.cons x ((MeasurableEquiv.finTwoArrow (α := Ω)).symm p) =
          ![x, p.1, p.2] := by
      ext i
      fin_cases i <;> rfl
    filter_upwards [hmp.quasiMeasurePreserving.ae hxroot] with p hp
    simpa only [hvec] using hp
  have hys := Measure.ae_ae_of_ae_prod hsection
  obtain ⟨y, hy, hysection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hu.ne'
    (ae_restrict_of_ae hys)
  obtain ⟨z, hz, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hv.ne'
    (ae_restrict_of_ae hysection)
  exact ⟨x, hx, y, hy, z, hz, hp⟩
private theorem tupleCharge_three_local2 {Ω : Type*} (Y : Ω → Ω → ℝ)
    (x y z : Ω) (hxy : Y x y = Y y x) (hxz : Y x z = Y z x)
    (hyz : Y y z = Y z y) :
    FiniteArity.tupleCharge Y ![x, y, z] = Y x y + Y x z + Y y z := by
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge,
    FiniteArity.crossSum, Fin.sum_univ_succ, hxy, hxz, hyz]
  ring
private theorem triangle_cross_sum_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Ω → Bool) (Y : Ω → Ω → ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hYsym : ∀ x y, Y x y = Y y x)
    (Ir Iu Iv : Set Ω) (hr : 0 < μ Ir) (hu : 0 < μ Iu) (hv : 0 < μ Iv)
    (qrv quv m : ℝ) (hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n)
    (hru : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iu →
      A p.1 p.2 = true ∧ Y p.1 p.2 = 1)
    (hrv : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iv →
      A p.1 p.2 = true ∧ Y p.1 p.2 = qrv + m)
    (huv : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Iu → p.2 ∈ Iv →
      A p.1 p.2 = true ∧ Y p.1 p.2 = quv + m) :
    qrv + quv ≤ -2 * m := by
  have hpair := hru.and (hrv.and huv)
  have htrip : ∀ᵐ w ∂Measure.pi (fun _ : Fin 3 => μ),
      (FiniteArity.TupleClique A w → FiniteArity.tupleCharge Y w ≤ 1) ∧
      ∀ i j : Fin 3, i ≠ j →
        (w i ∈ Ir → w j ∈ Iu → A (w i) (w j) = true ∧ Y (w i) (w j) = 1) ∧
        (w i ∈ Ir → w j ∈ Iv →
          A (w i) (w j) = true ∧ Y (w i) (w j) = qrv + m) ∧
        (w i ∈ Iu → w j ∈ Iv →
          A (w i) (w j) = true ∧ Y (w i) (w j) = quv + m) :=
    (hfull 3).and (FiniteArity.ae_all_pairs μ 3 _ hpair)
  obtain ⟨x, hx, y, hy, z, hz, ht⟩ :=
    exists_triple_in_positive_fibers μ Ir Iu Iv hr hu hv _ htrip
  have hxy := ht.2 0 1 (by decide)
  have hxz := ht.2 0 2 (by decide)
  have hyz := ht.2 1 2 (by decide)
  have hAxy : A x y = true := (hxy.1 hx hy).1
  have hAxz : A x z = true := (hxz.2.1 hx hz).1
  have hAyz : A y z = true := (hyz.2.2 hy hz).1
  have hAyx : A y x = true := by simpa [hAsym] using hAxy
  have hAzx : A z x = true := by simpa [hAsym] using hAxz
  have hAzy : A z y = true := by simpa [hAsym] using hAyz
  have hclique : FiniteArity.TupleClique A ![x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact hAxy | exact hAyx | exact hAxz | exact hAyz |
        exact hAzx | exact hAzy | exact False.elim (hij rfl)
  have hbound := ht.1 hclique
  rw [tupleCharge_three_local2 Y x y z (hYsym x y) (hYsym x z) (hYsym y z)] at hbound
  have hYxy : Y x y = 1 := (hxy.1 hx hy).2
  have hYxz : Y x z = qrv + m := (hxz.2.1 hx hz).2
  have hYyz : Y y z = quv + m := (hyz.2.2 hy hz).2
  linarith
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem IsSaturatedAtomPair.score_lt_on_other_atom
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (v : S.I)
    (hrv : r ≠ v) (huv : u ≠ v)
    (hnorv : ¬S.IsSaturatedAtomPair r v)
    (hnouv : ¬S.IsSaturatedAtomPair u v)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = v.val}, r.val x + u.val x < 1 - m := by
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  let Iv : Set Ω := {x | S.ρ x = v.val}
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have hIv : MeasurableSet Iv := (S.hfibers v.val v.property).1
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hIupos : 0 < μ Iu := (S.hfibers u.val u.property).2.1
  have hIvpos : 0 < μ Iv := (S.hfibers v.val v.property).2.1
  obtain ⟨qrv, hqrv, hrq, _, hcrossrv⟩ :=
    KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
      r.val v.val hIrpos hIvpos
      (S.hfibers r.val r.property).2.2.2 (S.hfibers v.val v.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun p hp => hp.symm)) hW.moment_mem
  obtain ⟨quv, hquv, huq, _, hcrossuv⟩ :=
    KernelOperator.exists_whole_row_cross_block
      (shiftedKernel W m) (adjacencyKernel W) (chargeKernel W) 4 m S.ρ
      u.val v.val hIupos hIvpos
      (S.hfibers u.val u.property).2.2.2 (S.hfibers v.val v.property).2.2.2
      (shiftedKernel_measurable W m) (adjacencyKernel_measurable W)
      (chargeKernel_measurable W)
      ((shiftedMoment_symm W m).mono (fun p hp => hp.symm)) hW.moment_mem
  have hrvraw : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iv →
      shiftedKernel W m p.1 p.2 = qrv ∧
      adjacencyKernel W p.1 p.2 = (if 0 < qrv then 1 else 0) ∧
      chargeKernel W p.1 p.2 = qrv + m * (if 0 < qrv then 1 else 0) := by
    rw [Measure.prod_restrict] at hcrossrv
    have hraw := (ae_restrict_iff' (hIr.prod hIv)).mp hcrossrv
    filter_upwards [hraw] with p hp hr hv
    exact hp ⟨hr, hv⟩
  have huvraw : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Iu → p.2 ∈ Iv →
      shiftedKernel W m p.1 p.2 = quv ∧
      adjacencyKernel W p.1 p.2 = (if 0 < quv then 1 else 0) ∧
      chargeKernel W p.1 p.2 = quv + m * (if 0 < quv then 1 else 0) := by
    rw [Measure.prod_restrict] at hcrossuv
    have hraw := (ae_restrict_iff' (hIu.prod hIv)).mp hcrossuv
    filter_upwards [hraw] with p hp hu hv
    exact hp ⟨hu, hv⟩
  have hscore := S.ae_saturated_head_score_le hW hd hgap hell r u hpair.1 hpair.2
  have hsum : qrv + quv ≤ 1 - m := by
    obtain ⟨x, _, hs, hr, hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hIvpos.ne' ((ae_restrict_of_ae hscore).and (hrq.and huq))
    linarith
  have hstrict : qrv + quv < 1 - m := by
    by_contra hn
    have heq : qrv + quv = 1 - m := le_antisymm hsum (le_of_not_gt hn)
    by_cases hqr : 0 < qrv
    · by_cases hqu : 0 < quv
      · have hs := hW.strict_gap_structure hd hgap
        have hfull : ∀ n, FiniteArity.FeasibleOrder μ A Y n :=
          PhysicalRepresentative.full_feasible W hW.full m hs.strict_support hW.deterministic
        have hphysA := PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support
        have hphysY := PhysicalRepresentative.charge_ae_eq W m hs.strict_support
        have hru : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iu →
            A p.1 p.2 = true ∧ Y p.1 p.2 = 1 := by
          filter_upwards [hpair.shifted_block, hpair.2, hphysA, hphysY]
            with p hp ha hA hY hr hu
          have hG := (hp hr hu).1
          have hAy : A p.1 p.2 = true := by
            by_contra hn
            have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
            change adjacencyKernel W p.1 p.2 =
              (if A p.1 p.2 = true then (1 : ℝ) else 0) at hA
            rw [hf] at hA
            norm_num at hA
            linarith
          exact ⟨hAy, hY.trans (ha hr hu)⟩
        have hrv : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → p.2 ∈ Iv →
            A p.1 p.2 = true ∧ Y p.1 p.2 = qrv + m := by
          filter_upwards [hrvraw, hphysA, hphysY] with p hp hA hY hr hv
          have h := hp hr hv
          have hG : adjacencyKernel W p.1 p.2 = 1 := by simpa [hqr] using h.2.1
          have hAy : A p.1 p.2 = true := by
            by_contra hn
            have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
            change adjacencyKernel W p.1 p.2 =
              (if A p.1 p.2 = true then (1 : ℝ) else 0) at hA
            rw [hf] at hA
            norm_num at hA
            linarith
          refine ⟨hAy, ?_⟩
          change PhysicalRepresentative.charge W m p.1 p.2 = qrv + m
          rw [hY]
          simpa [hqr] using h.2.2
        have huv : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Iu → p.2 ∈ Iv →
            A p.1 p.2 = true ∧ Y p.1 p.2 = quv + m := by
          filter_upwards [huvraw, hphysA, hphysY] with p hp hA hY hu hv
          have h := hp hu hv
          have hG : adjacencyKernel W p.1 p.2 = 1 := by simpa [hqu] using h.2.1
          have hAy : A p.1 p.2 = true := by
            by_contra hn
            have hf : A p.1 p.2 = false := Bool.eq_false_iff.mpr hn
            change adjacencyKernel W p.1 p.2 =
              (if A p.1 p.2 = true then (1 : ℝ) else 0) at hA
            rw [hf] at hA
            norm_num at hA
            linarith
          refine ⟨hAy, ?_⟩
          change PhysicalRepresentative.charge W m p.1 p.2 = quv + m
          rw [hY]
          simpa [hqu] using h.2.2
        have htriangle := triangle_cross_sum_le μ A Y
          (PhysicalRepresentative.adjacency_symm W m)
          (PhysicalRepresentative.charge_symm W m)
          Ir Iu Iv hIrpos hIupos hIvpos qrv quv m hfull hru hrv huv
        linarith
      · have hqu0 : quv = 0 := le_antisymm (le_of_not_gt hqu) hquv.1
        have hinc : S.IsSaturatedAtomPair r v := by
          refine ⟨hrv, ?_⟩
          filter_upwards [hrvraw] with p hp hr hv
          have h := hp hr hv
          have hy : chargeKernel W p.1 p.2 = qrv + m := by
            simpa [hqr] using h.2.2
          linarith
        exact hnorv hinc
    · by_cases hqu : 0 < quv
      · have hqr0 : qrv = 0 := le_antisymm (le_of_not_gt hqr) hqrv.1
        have hinc : S.IsSaturatedAtomPair u v := by
          refine ⟨huv, ?_⟩
          filter_upwards [huvraw] with p hp hu hv
          have h := hp hu hv
          have hy : chargeKernel W p.1 p.2 = quv + m := by
            simpa [hqu] using h.2.2
          linarith
        exact hnouv hinc
      · have hm : m < 0 := (hW.strict_gap_structure hd hgap).multiplier_neg
        have hqr0 : qrv = 0 := le_antisymm (le_of_not_gt hqr) hqrv.1
        have hqu0 : quv = 0 := le_antisymm (le_of_not_gt hqu) hquv.1
        linarith
  filter_upwards [hrq, huq] with x hr hu
  linarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedSaturatedPairUniqueness
section
noncomputable section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem outside_heads_mixed_energy_lt
    {S : SelectedHighLowStructure W m} {r u v w : S.I}
    (hru : S.IsSaturatedAtomPair r u)
    (hrv : r ≠ v) (hrw : r ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ⟪shiftedOperator W m (S.saturatedDirection r u), S.saturatedDirection v w⟫ <
      2 * (1 - m - 2 * (2 * (c - m * d))) := by
  have hnorv : ¬S.IsSaturatedAtomPair r v :=
    fun h => huv (hru.symm.other_head_eq h hW hd hgap hell)
  have hnorw : ¬S.IsSaturatedAtomPair r w :=
    fun h => huw (hru.symm.other_head_eq h hW hd hgap hell)
  have hnouv : ¬S.IsSaturatedAtomPair u v :=
    fun h => hrv (hru.other_head_eq h hW hd hgap hell)
  have hnouw : ¬S.IsSaturatedAtomPair u w :=
    fun h => hrw (hru.other_head_eq h hW hd hgap hell)
  let n (k : S.I) : Lp ℝ 2 μ := KernelOperator.normalizedSetL2 {x | S.ρ x = k.val}
    (S.hfibers k.val k.property).1
  have hscore (k : S.I) (hrk : r ≠ k) (huk : u ≠ k)
      (hnork : ¬S.IsSaturatedAtomPair r k) (hnouk : ¬S.IsSaturatedAtomPair u k) :
      ⟪r.val + u.val, n k⟫ < 1 - m := by
    apply KernelOperator.normalizedSetL2_inner_lt_of_ae_lt _ _
      (S.hfibers k.val k.property).2.1
    filter_upwards [hru.score_lt_on_other_atom k hrk huk hnork hnouk hW hd hgap hell,
      ae_restrict_of_ae (Lp.coeFn_add r.val u.val)] with x hx ha
    simpa only [ha, Pi.add_apply] using hx
  have hscorev := hscore v hrv huv hnorv hnouv
  have hscorew := hscore w hrw huw hnorw hnouw
  have hrowo : ⟪r.val + u.val, Lp.const 2 μ (1 : ℝ)⟫ = 2 * (2 * (c - m * d)) := by
    rw [real_inner_comm, KernelOperator.inner_constant_one]
    have hr : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
    have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
    rw [integral_congr_ae (Lp.coeFn_add r.val u.val)]
    simp only [Pi.add_apply]
    rw [integral_add hr hu,
      S.row_integral_of_stationary r hW, S.row_integral_of_stationary u hW]
    ring
  have hon (k : S.I) : ⟪Lp.const 2 μ (1 : ℝ), n k⟫ = 1 := by
    rw [KernelOperator.inner_constant_one]
    exact KernelOperator.normalizedSetL2_integral _ _ (S.hfibers k.val k.property).2.1
  have hoo : ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, KernelOperator.constant_one_norm]
    norm_num
  rw [S.shiftedOperator_saturatedDirection r u hW, saturatedDirection]
  change ⟪r.val + u.val - (2 * (2 * (c - m * d))) • Lp.const 2 μ (1 : ℝ),
    n v + n w - (2 : ℝ) • Lp.const 2 μ (1 : ℝ)⟫ < _
  simp only [inner_sub_left, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hrowo, hon, hoo]
  linarith
theorem IsSaturatedAtomPair.unique
    {S : SelectedHighLowStructure W m} {r u v w : S.I}
    (hru : S.IsSaturatedAtomPair r u) (hvw : S.IsSaturatedAtomPair v w)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (r = v ∧ u = w) ∨ (r = w ∧ u = v) := by
  rcases hru.eq_or_disjoint hvw hW hd hgap hell with heq | heq | ⟨hrv, hrw, huv, huw⟩
  · exact Or.inl heq
  · exact Or.inr heq
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  let h₁ := S.saturatedDirection r u
  let h₂ := S.saturatedDirection v w
  let U₁ := ⟪g, h₁⟫
  let U₂ := ⟪g, h₂⟫
  let f := U₂ • h₁ - U₁ • h₂
  have hf : f ∈ KernelOperator.boundedL2Submodule μ :=
    (KernelOperator.boundedL2Submodule μ).sub_mem
      ((KernelOperator.boundedL2Submodule μ).smul_mem U₂ (S.saturatedDirection_bounded r u))
      ((KernelOperator.boundedL2Submodule μ).smul_mem U₁ (S.saturatedDirection_bounded v w))
  have hmean : (∫ x, f x ∂μ) = 0 := by
    rw [← KernelOperator.inner_constant_one]
    change ⟪Lp.const 2 μ (1 : ℝ), U₂ • h₁ - U₁ • h₂⟫ = 0
    simp only [inner_sub_right, real_inner_smul_right, KernelOperator.inner_constant_one,
      S.saturatedDirection_integral, h₁, h₂, mul_zero, sub_self]
  have hdegree : ⟪g, f⟫ = 0 := by
    change ⟪g, U₂ • h₁ - U₁ • h₂⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change U₂ * U₁ - U₁ * U₂ = 0
    ring
  have hn := hW.bounded_tangent_nonpositive (hW.strict_gap_structure hd hgap).regular
    f hf hmean hdegree
  have hsym : (shiftedOperator W m).toLinearMap.IsSymmetric :=
    KernelOperator.operator_symmetric (shiftedKernel W m) (by positivity)
      (shiftedKernel_measurable W m) (shiftedKernel_bound W m)
      ((shiftedMoment_symm W m).mono (fun _ hx => hx.symm))
  have hcross := outside_heads_mixed_energy_lt hru hrv hrw huv huw hW hd hgap hell
  have hcrosssym : ⟪shiftedOperator W m h₂, h₁⟫ = ⟪shiftedOperator W m h₁, h₂⟫ :=
    (hsym h₂ h₁).trans (real_inner_comm _ _)
  have he₁ := hru.shifted_energy hW
  have he₂ := hvw.shifted_energy hW
  change ⟪shiftedOperator W m h₁, h₁⟫ = _ at he₁
  change ⟪shiftedOperator W m h₂, h₂⟫ = _ at he₂
  have hU₁ : U₁ < 0 := hru.degree_inner_neg hW hd hgap hell
  have hU₂ : U₂ < 0 := hvw.degree_inner_neg hW hd hgap hell
  have hDelta := hru.gap_pos hW hd hgap hell
  have hprod : 0 < U₁ * U₂ := mul_pos_of_neg_of_neg hU₁ hU₂
  have hpositive : 0 < (U₁ * U₂) *
      (2 * (1 - m - 2 * (2 * (c - m * d))) - ⟪shiftedOperator W m h₁, h₂⟫) :=
    mul_pos hprod (sub_pos.mpr hcross)
  change ⟪shiftedOperator W m (U₂ • h₁ - U₁ • h₂), U₂ • h₁ - U₁ • h₂⟫ ≤ 0 at hn
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right] at hn
  rw [he₁, he₂, hcrosssym] at hn
  have hsquare : 0 ≤ (1 - m - 2 * (2 * (c - m * d))) * (U₁ - U₂) ^ 2 :=
    mul_nonneg hDelta.le (sq_nonneg _)
  exact False.elim (by nlinarith)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- PhysicalPrimalSaturatedMass
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.saturated_charge_mass_lower_bound
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hdhalf : d < 1 / 2) (hgap : benchmark d < c) :
    (3 * c - d) / 2 ≤ (μ.prod μ).real {p | W.moment CappedColor.charge p = 1} / 2 := by
  let A : Ω × Ω → ℝ := W.moment CappedColor.adjacency
  let Y : Ω × Ω → ℝ := W.moment CappedColor.charge
  let Λ := (μ.prod μ).withDensity (fun p => ENNReal.ofReal (A p))
  let T : Set (Ω × Ω) := {p | Y p = 1}
  have hA0 (p : Ω × Ω) : 0 ≤ A p := (adjacency_moment_mem W p).1
  have hA1 (p : Ω × Ω) : A p ≤ 1 := (adjacency_moment_mem W p).2
  have hY1 (p : Ω × Ω) : Y p ≤ 1 :=
    (charge_moment_le_adjacency W p).trans (hA1 p)
  have hsat (p : Ω × Ω) (hp : p ∈ T) : A p = 1 := by
    have hYA := charge_moment_le_adjacency W p
    change Y p = 1 at hp
    exact le_antisymm (hA1 p) (by change 1 ≤ A p; linarith)
  have hYm : Measurable Y :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).measurable
  have hT : MeasurableSet T := measurableSet_eq_fun hYm measurable_const
  have hdom : Λ ≤ μ.prod μ := by
    calc
      Λ ≤ (μ.prod μ).withDensity (fun _ => (1 : ℝ≥0∞)) :=
        withDensity_mono (Eventually.of_forall (fun p => by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hA1 p)))
      _ = μ.prod μ := withDensity_one
  let : IsFiniteMeasure Λ := isFiniteMeasure_of_le (μ.prod μ) hdom
  have hmass : Λ.real univ = 2 * d := by
    have heq : Λ.real univ = ∫ p, A p ∂μ.prod μ := by
      rw [measureReal_def, show Λ = (μ.prod μ).withDensity (fun p => ENNReal.ofReal (A p)) from rfl,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hA0)
        (adjacencyKernel_measurable W)).symm
    have hd := hW.density_eq
    change (∫ p, A p ∂μ.prod μ) / 2 = d at hd
    rw [heq]
    linarith
  have hsatmass : Λ T = (μ.prod μ) T := by
    rw [show Λ = (μ.prod μ).withDensity (fun p => ENNReal.ofReal (A p)) from rfl,
      withDensity_apply _ hT]
    have heq : (fun p => ENNReal.ofReal (A p)) =ᵐ[(μ.prod μ).restrict T] 1 := by
      filter_upwards [ae_restrict_mem hT] with p hp
      rw [hsat p hp]
      exact ENNReal.ofReal_one
    rw [lintegral_congr_ae heq]
    change (∫⁻ _p, (1 : ℝ≥0∞) ∂(μ.prod μ).restrict T) = (μ.prod μ) T
    simp
  obtain ⟨_, _, _, η, hfinite, _, _, hfeasible, hcost, _, htight⟩ :=
    hW.exists_physical_primal_of_strict_gap hdhalf hgap
  let : ∀ n, IsFiniteMeasure (η n) := hfinite
  have hbalance : PhysicalPrimal.occupation η = Λ := hfeasible.2.2.2
  have hcount := PhysicalPrimal.three_cost_le_pair_mass η Λ
    hfeasible.1 hfeasible.2.1 hbalance
  rw [hcost, hmass] at hcount
  let ρ := PhysicalPrimal.orderOccupation 2 (η 2)
  have hρdom : ρ ≤ Λ := by
    rw [← hbalance]
    exact Measure.le_sum (fun n => PhysicalPrimal.orderOccupation n (η n)) 2
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le Λ hρdom
  have hρmass : ρ.real univ = 2 * (η 2).real univ := by
    rw [show ρ = PhysicalPrimal.orderOccupation 2 (η 2) from rfl,
      PhysicalPrimal.orderOccupation_mass]
    norm_num [show Fintype.card (PhysicalPrimal.PairIndex 2) = 2 by decide]
  have hYi : Integrable Y (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hYρ : Integrable Y ρ := hYi.mono_measure (hρdom.trans hdom)
  have hcharge := (PhysicalPrimal.integral_charge 2 (η 2) Y hYρ).2
  have ht : (∫ v, PhysicalPrimal.charge Y v ∂η 2) = (η 2).real univ := by
    have hYeq : Function.uncurry (chargeKernel W) = Y := by
      funext p
      rcases p with ⟨a, b⟩
      rfl
    have htight : ∀ᵐ v ∂η 2, PhysicalPrimal.charge Y v = 1 := by
      simpa only [hYeq] using htight 2
    rw [integral_congr_ae htight]
    simp only [integral_const, smul_eq_mul, mul_one]
  have hslack : (∫ p, 1 - Y p ∂ρ) = 0 := by
    rw [integral_sub (integrable_const 1) hYρ, integral_const, smul_eq_mul, mul_one,
      hρmass]
    change (∫ v, PhysicalPrimal.charge Y v ∂η 2) = (∫ p, Y p ∂ρ) / 2 at hcharge
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun p => sub_nonneg.mpr (hY1 p)))
    ((integrable_const 1).sub hYρ)).mp hslack
  have hconull : T =ᵐ[ρ] univ := by
    filter_upwards [hzero] with p hp
    change 1 - Y p = 0 at hp
    exact ⟨fun _ => mem_univ p, fun _ => by change Y p = 1; linarith⟩
  have hρsat : ρ.real univ ≤ (μ.prod μ).real T := by
    rw [measureReal_def, ← measure_congr hconull, measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← hsatmass]
    exact hρdom T
  change (3 * c - d) / 2 ≤ (μ.prod μ).real T / 2
  rw [hρmass] at hρsat
  linarith
end Erdos1017.CappedModel
end
end
-- SelectedSaturatedPairCapacity
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem exists_saturated_atom_pair_of_positive_mass
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hpos : 0 < (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1}) :
    ∃ r u : S.I, S.IsSaturatedAtomPair r u := by
  have hne : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} ≠ 0 := by
    intro hz
    have hreal : (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} = 0 := by
      simp only [measureReal_def, hz, ENNReal.toReal_zero]
    linarith
  obtain ⟨p, hp, hblock⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hne
      (ae_restrict_of_ae (S.ae_saturated_pair_has_saturated_atom_block hW hd hgap hell))
  obtain ⟨r, u, hru, _, _⟩ := hblock hp
  exact ⟨r, u, hru⟩
theorem IsSaturatedAtomPair.ae_charge_one_iff_between_heads
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    ∀ᵐ p ∂μ.prod μ, chargeKernel W p.1 p.2 = 1 ↔
      (S.ρ p.1 = r.val ∧ S.ρ p.2 = u.val) ∨
        (S.ρ p.1 = u.val ∧ S.ρ p.2 = r.val) := by
  filter_upwards [S.ae_saturated_pair_has_saturated_atom_block hW hd hgap hell,
    hpair.2, hpair.symm.2] with p hp hru hur
  constructor
  · intro hy
    obtain ⟨v, w, hvw, hv, hw⟩ := hp hy
    rcases hpair.unique hvw hW hd hgap hell with ⟨hr, hu⟩ | ⟨hr, hu⟩
    · subst v
      subst w
      exact Or.inl ⟨hv, hw⟩
    · subst w
      subst v
      exact Or.inr ⟨hv, hw⟩
  · rintro (⟨hr, hu⟩ | ⟨hu, hr⟩)
    · exact hru hr hu
    · exact hur hu hr
theorem IsSaturatedAtomPair.saturated_mass_eq
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} =
      2 * μ.real {x | S.ρ x = r.val} * μ.real {x | S.ρ x = u.val} := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  let Iu : Set Ω := {x | S.ρ x = u.val}
  have hIr : MeasurableSet Ir := (S.hfibers r.val r.property).1
  have hIu : MeasurableSet Iu := (S.hfibers u.val u.property).1
  have heq : {p | chargeKernel W p.1 p.2 = 1} =ᵐ[μ.prod μ]
      (Ir ×ˢ Iu) ∪ (Iu ×ˢ Ir) := by
    filter_upwards [hpair.ae_charge_one_iff_between_heads hW hd hgap hell] with p hp
    exact hp
  have hdis : Disjoint (Ir ×ˢ Iu) (Iu ×ˢ Ir) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact hpair.1 (Subtype.ext (hp.1.symm.trans hq.1))
  rw [measureReal_congr heq, measureReal_union hdis (hIu.prod hIr),
    measureReal_prod_prod, measureReal_prod_prod]
  ring
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem IsSaturatedAtomPair.capacity_lower_bound
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (3 * c - d) / 2 ≤ μ.real {x | S.ρ x = r.val} * μ.real {x | S.ρ x = u.val} := by
  have hmass := hW.saturated_charge_mass_lower_bound hd.2 hgap
  change (3 * c - d) / 2 ≤ (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} / 2 at hmass
  rw [hpair.saturated_mass_eq hW hd hgap hell] at hmass
  linarith
theorem exists_saturated_atom_pair_with_capacity
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hreserve : d < 3 * c) :
    ∃ r u : S.I, S.IsSaturatedAtomPair r u ∧
      (3 * c - d) / 2 ≤ μ.real {x | S.ρ x = r.val} * μ.real {x | S.ρ x = u.val} := by
  have hmass := hW.saturated_charge_mass_lower_bound hd.2 hgap
  change (3 * c - d) / 2 ≤ (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} / 2 at hmass
  have hpos : 0 < (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} := by linarith
  obtain ⟨r, u, hru⟩ := S.exists_saturated_atom_pair_of_positive_mass hW hd hgap hell hpos
  exact ⟨r, u, hru, hru.capacity_lower_bound hW hd hgap hell⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CountableCollisionEnvelope
section
noncomputable section
open Filter Set
open scoped BigOperators
namespace Erdos1017.MultipartiteCountableDual
theorem value_le_split_add_square (p : ℕ → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) :
    value p s ≤ (1 + (∑' i, p i) + s) ^ 2 *
      Benchmark.splitValue (1 / (1 + (∑' i, p i) + s)) + (∑' i, (p i) ^ 2) / 2 := by
  obtain ⟨D, hD, hvalue⟩ := exists_value_eq p (fun i => (hp i).1) hsum s
  rw [hvalue]
  let M : ℝ := 1 + (∑' i, p i) + s
  let Mₙ : ℕ → ℝ := fun n => 1 + (∑ i : Fin n, p i.val) + s
  have hM : 1 ≤ M := by
    have htotal : 0 ≤ ∑' i, p i := tsum_nonneg (fun i => (hp i).1)
    dsimp only [M]
    linarith
  have hMₙ (n : ℕ) : 1 ≤ Mₙ n := by
    have htotal : 0 ≤ ∑ i : Fin n, p i.val := Finset.sum_nonneg (fun i _ => (hp i.val).1)
    dsimp only [Mₙ]
    linarith
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hMₙpos (n : ℕ) : 0 < Mₙ n := zero_lt_one.trans_le (hMₙ n)
  have hpLimit : Tendsto (fun n => ∑ i : Fin n, p i.val) atTop (nhds (∑' i, p i)) := by
    simpa only [Fin.sum_univ_eq_sum_range] using hsum.hasSum.tendsto_sum_nat
  have hMLimit : Tendsto Mₙ atTop (nhds M) :=
    (tendsto_const_nhds.add hpLimit).add_const s
  have hInvLimit : Tendsto (fun n => 1 / Mₙ n) atTop (nhds (1 / M)) :=
    tendsto_const_nhds.div hMLimit hMpos.ne'
  have hInvMem : 1 / M ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hMpos).mpr hM⟩
  have hInvMemₙ (n : ℕ) : 1 / Mₙ n ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one (hMₙpos n).le, (div_le_one (hMₙpos n)).mpr (hMₙ n)⟩
  have hSplitLimit : Tendsto (fun n => Benchmark.splitValue (1 / Mₙ n)) atTop
      (nhds (Benchmark.splitValue (1 / M))) := by
    have hc : Tendsto Benchmark.splitValue (nhdsWithin (1 / M) (Icc (0 : ℝ) 1))
        (nhds (Benchmark.splitValue (1 / M))) := Benchmark.splitValue_continuousOn _ hInvMem
    exact hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hInvLimit, Eventually.of_forall hInvMemₙ⟩)
  have hsq : Summable (fun i => (p i) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hsum
    intro i
    nlinarith [(hp i).1, (hp i).2]
  have hSqLimit : Tendsto (fun n => ∑ i : Fin n, (p i.val) ^ 2) atTop
      (nhds (∑' i, (p i) ^ 2)) := by
    convert hsq.hasSum.tendsto_sum_nat using 1
    funext n
    exact Fin.sum_univ_eq_sum_range (fun i => (p i) ^ 2) n
  have hboundLimit := ((hMLimit.pow 2).mul hSplitLimit).add (hSqLimit.div_const 2)
  apply le_of_tendsto_of_tendsto
    (objective_restrict_tendsto p (fun i => (hp i).1) hsum s hD.1) hboundLimit
  apply Eventually.of_forall
  intro n
  exact (MultipartiteDust.objective_le_value (fun i : Fin n => p i.val) s (restrict n D)
    (restrict_mem_feasible hD n)).trans
    (MultipartiteDust.value_le_split_add_square (fun i : Fin n => p i.val) (fun i => hp i.val) s hs)
end Erdos1017.MultipartiteCountableDual
end
end
