import Conjectures.Erdos.P1017.Part047
import Conjectures.Erdos.P1017.Part048

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUniversalDeficitAtoms
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_universalPartnerHole_atom_of_missing_mass_pos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      0 < S.universalPartnerHoleMissingMass r p x →
        ∃ i : S.I, S.ρ x = i.val ∧
          (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val},
            z ∈ S.universalPartnerHoleRegion r p) ∧
          S.universalPartnerHoleMissingMass r p x = S.originalAtomMass i ∧
          (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val},
            S.universalRootDeficit r z = S.universalRootDeficit r x) := by
  let H := S.universalPartnerHoleRegion r p
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hmissing := Measure.ae_ae_of_ae_prod
    (S.ae_universalPartnerHole_missing_iff_sameAtom r p hpair hW hd hgap hell)
  have hD := Measure.ae_ae_of_ae_prod
    (S.ae_universalRootDeficit_eq_on_sameAtom r hW hd hgap)
  have hs := Measure.ae_ae_of_ae_prod
    (hW.strict_gap_structure hd hgap).strict_support
  apply (ae_restrict_iff' hH).mpr
  filter_upwards [hmissing, hD, hs] with x hx hDx hsx hxH hpos
  let A : Set Ω := {z | (x, z) ∈ S.sameAtomRelation}
  have hA : MeasurableSet A :=
    S.measurableSet_sameAtomRelation.preimage (measurable_const.prodMk measurable_id)
  have hrow : ∀ᵐ z ∂μ.restrict H,
      1 - adjacencyKernel W x z = A.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_of_ae hsx,
      ae_restrict_mem hH] with z hzero hsupport hz
    have heq := hzero hxH hz
    by_cases ha : z ∈ A
    · have hG : adjacencyKernel W x z = 0 := heq.mpr ha
      simp [indicator_of_mem ha, hG]
    · have hG : adjacencyKernel W x z = 1 := by
        have hn : adjacencyKernel W x z ≠ 0 := fun h => ha (heq.mp h)
        change adjacencyKernel W x z =
          if 0 < shiftedKernel W m x z then 1 else 0 at hsupport
        by_cases hk : 0 < shiftedKernel W m x z
        · simpa only [ite_eq_left hk] using hsupport
        · have hz : adjacencyKernel W x z = 0 := by
            simpa only [ite_eq_right hk] using hsupport
          exact False.elim (hn hz)
      simp [indicator_of_notMem ha, hG]
  have hmass : S.universalPartnerHoleMissingMass r p x = μ.real (H ∩ A) := by
    change (∫ z in H, 1 - adjacencyKernel W x z ∂μ) = _
    rw [integral_congr_ae hrow, setIntegral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one]
  by_cases hi : S.ρ x ∈ S.I
  · let i : S.I := ⟨S.ρ x, hi⟩
    have hxI : S.ρ x = i.val := rfl
    have hAeq : A = {z | S.ρ z = i.val} := by
      ext z
      change (S.ρ x = S.ρ z ∧ S.ρ x ∈ S.I) ↔ S.ρ z = i.val
      constructor
      · exact fun h => h.1.symm.trans hxI
      · exact fun h => ⟨hxI.trans h.symm, hi⟩
    rw [hAeq] at hmass
    have hI : MeasurableSet {z | S.ρ z = i.val} := (S.hfibers i.val i.property).1
    have hposI : 0 < μ (H ∩ {z | S.ρ z = i.val}) := by
      have hm : 0 < μ.real (H ∩ {z | S.ρ z = i.val}) := hmass ▸ hpos
      exact ENNReal.toReal_pos_iff.mp hm |>.1
    have hne_r : i ≠ r := by
      intro he
      have hnull : H ∩ {z | S.ρ z = i.val} = ∅ := by
        ext z
        constructor
        · intro hz
          exact False.elim (hz.1 (Or.inl (Or.inl
            (hz.2.trans (congrArg Subtype.val he)))))
        · intro hz
          exact hz.elim
      rw [hnull, measure_empty] at hposI
      exact (lt_irrefl 0) hposI
    have hne_p : i ≠ p := by
      intro he
      have hnull : H ∩ {z | S.ρ z = i.val} = ∅ := by
        ext z
        constructor
        · intro hz
          exact False.elim (hz.1 (Or.inl (Or.inr
            (hz.2.trans (congrArg Subtype.val he)))))
        · intro hz
          exact hz.elim
      rw [hnull, measure_empty] at hposI
      exact (lt_irrefl 0) hposI
    rcases S.ae_fiber_missing_or_not i p hW with hmiss | hjoined
    · have hwhole : ∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, z ∈ H := by
        filter_upwards [hmiss, ae_restrict_mem hI] with z hz hzi
        change z ∉ {z | S.ρ z = r.val} ∪ {z | S.ρ z = p.val} ∪
          S.rootNeighborhood p
        intro hbad
        rcases hbad with (hr | hp) | hN
        · exact hne_r (Subtype.ext (hzi.symm.trans hr))
        · exact hne_p (Subtype.ext (hzi.symm.trans hp))
        · exact (not_lt_of_ge hz.2) hN.2
      have hfull : μ.real (H ∩ {z | S.ρ z = i.val}) = S.originalAtomMass i := by
        change μ.real (H ∩ {z | S.ρ z = i.val}) = μ.real {z | S.ρ z = i.val}
        apply measureReal_congr
        filter_upwards [(ae_restrict_iff' hI).mp hwhole] with z hz
        exact ⟨fun h => h.2, fun h => ⟨hz h, h⟩⟩
      have hconst : ∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val},
          S.universalRootDeficit r z = S.universalRootDeficit r x := by
        apply (ae_restrict_iff' hI).mpr
        filter_upwards [hDx] with z hz hzi
        exact (hz ⟨hxI.trans hzi.symm, hi⟩).symm
      exact ⟨i, hxI, hwhole, hmass.trans hfull, hconst⟩
    · have hnull : μ (H ∩ {z | S.ρ z = i.val}) = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        have hjoined' := (ae_restrict_iff' hI).mp hjoined
        have hpzero := (ae_restrict_iff' hH).mp
          (S.ae_partner_row_zero_on_universalHole r p hW)
        filter_upwards [hjoined', hpzero] with z hz hpz hbad
        have hzI := hbad.2
        have hH' := hbad.1
        have hN : z ∈ KernelOperator.wholeFiberMissingSet S.ρ p.val := by
          have hnotp : S.ρ z ≠ p.val := by
            intro he
            exact hH' (Or.inl (Or.inr he))
          exact ⟨hnotp, by rw [hpz hH']⟩
        exact hz hzI hN
      rw [hnull] at hposI
      exact False.elim ((lt_irrefl 0) hposI)
  · have hAempty : A = ∅ := by
      ext z
      constructor
      · intro hz
        exact False.elim (hi hz.2)
      · intro hz
        exact hz.elim
    rw [hAempty, inter_empty, measureReal_empty] at hmass
    exact False.elim ((lt_irrefl 0) (hmass ▸ hpos))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedEmptySatE2Inventory
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.EmptySatE2
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
theorem integrated_deficit_bounds (H : Set Ω) (d a k : Ω → ℝ)
    {δ L E y D : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hE : 0 ≤ E) (hEL : E < L)
    (hdint : IntegrableOn d H μ)
    (hparts : ∀ᵐ x ∂μ.restrict H,
      0 ≤ a x ∧ a x < L ∧ 0 ≤ k x ∧ 0 ≤ d x ∧
        δ * (L - a x) ≤ (L + E - 2 * a x - k x) * d x)
    (hbudget : (∫ x in H, d x ∂μ) ≤ δ * y)
    (hmass : μ.real H = L + y) (hyD : y ≤ D) :
    L ^ 2 ≤ E * y ∧ E * L + L ^ 2 ≤ E * μ.real H ∧ L ^ 2 ≤ E * D := by
  have hfloor : ∀ᵐ x ∂μ.restrict H, δ * L ≤ (L + E) * d x := by
    filter_upwards [hparts] with x hx
    exact small_atom_deficit_floor hδ hL hE hEL hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
      hx.2.2.2.2
  have hbound := integral_mono_ae (integrable_const (δ * L))
    (hdint.const_mul (L + E)) hfloor
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hbound
  rw [integral_const_mul] at hbound
  have hupper := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ L + E by linarith)
  have hprod : δ * (L ^ 2 - E * y) ≤ 0 := by
    rw [hmass] at hbound
    nlinarith only [hbound, hupper]
  have hsquare : L ^ 2 ≤ E * y :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right hprod hδ)
  have hstrong : E * L + L ^ 2 ≤ E * μ.real H := by rw [hmass]; nlinarith only [hsquare]
  exact ⟨hsquare, hstrong, hsquare.trans (mul_le_mul_of_nonneg_left hyD hE)⟩
theorem bounded_symmetric_complement_inventory (K : Ω × Ω → ℝ)
    (hK : Measurable K) (B : ℝ) (hB : ∀ p, ‖K p‖ ≤ B)
    (hsym : ∀ᵐ p ∂μ.prod μ, K p = K p.swap)
    (I : Set Ω) (hI : MeasurableSet I) :
    (∫ p, K p ∂(μ.restrict Iᶜ).prod (μ.restrict Iᶜ)) =
      (∫ p, K p ∂μ.prod μ) - 2 * (∫ p, K p ∂(μ.restrict I).prod μ) +
        ∫ p, K p ∂(μ.restrict I).prod (μ.restrict I) := by
  have hi (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable K ν :=
    Integrable.of_bound hK.aestronglyMeasurable B (Eventually.of_forall hB)
  have hm : μ = μ.restrict I + μ.restrict Iᶜ :=
    (Measure.restrict_add_restrict_compl hI).symm
  have hfirst : (∫ p, K p ∂(μ.restrict I).prod μ) =
      (∫ p, K p ∂(μ.restrict I).prod (μ.restrict I)) +
        ∫ p, K p ∂(μ.restrict I).prod (μ.restrict Iᶜ) := by
    calc
      _ = ∫ p, K p ∂(μ.restrict I).prod (μ.restrict I + μ.restrict Iᶜ) := by
        rw [← hm]
      _ = _ := by rw [Measure.prod_add, integral_add_measure (hi _) (hi _)]
  have hsecond : (∫ p, K p ∂(μ.restrict Iᶜ).prod μ) =
      (∫ p, K p ∂(μ.restrict Iᶜ).prod (μ.restrict I)) +
        ∫ p, K p ∂(μ.restrict Iᶜ).prod (μ.restrict Iᶜ) := by
    calc
      _ = ∫ p, K p ∂(μ.restrict Iᶜ).prod (μ.restrict I + μ.restrict Iᶜ) := by
        rw [← hm]
      _ = _ := by rw [Measure.prod_add, integral_add_measure (hi _) (hi _)]
  have htotal : (∫ p, K p ∂μ.prod μ) =
      (∫ p, K p ∂(μ.restrict I).prod μ) + ∫ p, K p ∂(μ.restrict Iᶜ).prod μ := by
    calc
      _ = ∫ p, K p ∂(μ.restrict I + μ.restrict Iᶜ).prod μ := by rw [← hm]
      _ = _ := by rw [Measure.add_prod, integral_add_measure (hi _) (hi _)]
  have hcross : (∫ p, K p ∂(μ.restrict Iᶜ).prod (μ.restrict I)) =
      ∫ p, K p ∂(μ.restrict I).prod (μ.restrict Iᶜ) := by
    calc
      _ = ∫ p, K p.swap ∂(μ.restrict Iᶜ).prod (μ.restrict I) :=
        integral_congr_ae ((Measure.absolutelyContinuous_restrict.prod
          Measure.absolutelyContinuous_restrict).ae_le hsym)
      _ = _ := integral_prod_swap K
  rw [hcross] at hsecond
  linarith only [hfirst, hsecond, htotal]
private theorem integral_union_fst (K : Ω × Ω → ℝ)
    (I J : Set Ω) (hJ : MeasurableSet J) (hdis : Disjoint I J)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (hIint : Integrable K ((μ.restrict I).prod ρ))
    (hJint : Integrable K ((μ.restrict J).prod ρ)) :
    (∫ p, K p ∂(μ.restrict (I ∪ J)).prod ρ) =
      (∫ p, K p ∂(μ.restrict I).prod ρ) + ∫ p, K p ∂(μ.restrict J).prod ρ := by
  rw [Measure.restrict_union hdis hJ, Measure.add_prod, integral_add_measure hIint hJint]
private theorem integral_union_snd (K : Ω × Ω → ℝ)
    (I J : Set Ω) (hJ : MeasurableSet J) (hdis : Disjoint I J)
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (hIint : Integrable K (ρ.prod (μ.restrict I)))
    (hJint : Integrable K (ρ.prod (μ.restrict J))) :
    (∫ p, K p ∂ρ.prod (μ.restrict (I ∪ J))) =
      (∫ p, K p ∂ρ.prod (μ.restrict I)) + ∫ p, K p ∂ρ.prod (μ.restrict J) := by
  rw [Measure.restrict_union hdis hJ, Measure.prod_add, integral_add_measure hIint hJint]
private theorem square_union_integral (K : Ω × Ω → ℝ) (hK : Measurable K)
    (B : ℝ) (hB : ∀ p, ‖K p‖ ≤ B) (hsym : ∀ p, K p = K p.swap)
    (I J : Set Ω) (_hI : MeasurableSet I) (hJ : MeasurableSet J) (hdis : Disjoint I J) :
    (∫ p, K p ∂(μ.restrict (I ∪ J)).prod (μ.restrict (I ∪ J))) =
      (∫ p, K p ∂(μ.restrict I).prod (μ.restrict I)) +
        2 * (∫ p, K p ∂(μ.restrict I).prod (μ.restrict J)) +
          ∫ p, K p ∂(μ.restrict J).prod (μ.restrict J) := by
  have hi (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable K ν :=
    Integrable.of_bound hK.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [integral_union_fst K I J hJ hdis _ (hi _) (hi _),
    integral_union_snd K I J hJ hdis _ (hi _) (hi _),
    integral_union_snd K I J hJ hdis _ (hi _) (hi _)]
  have hswap : (∫ p, K p ∂(μ.restrict J).prod (μ.restrict I)) =
      ∫ p, K p ∂(μ.restrict I).prod (μ.restrict J) := by
    calc
      _ = ∫ p, K p.swap ∂(μ.restrict J).prod (μ.restrict I) :=
        integral_congr_ae (Eventually.of_forall hsym)
      _ = _ := integral_prod_swap K
  rw [hswap]
  ring
private theorem integral_const_block (K : Ω × Ω → ℝ) (I J : Set Ω) (c : ℝ)
    (hblock : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict J), K p = c) :
    (∫ p, K p ∂(μ.restrict I).prod (μ.restrict J)) = μ.real I * μ.real J * c := by
  rw [integral_congr_ae hblock, integral_const]
  simp only [smul_eq_mul]
  rw [← Set.univ_prod_univ, measureReal_prod_prod,
    measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
end Erdos1017.EmptySatE2
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem physical_restricted_row_mean (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (E : Set Ω) :
    (∫ p, PhysicalRepresentative.charge W m p.1 p.2 ∂(μ.restrict E).prod μ) =
      μ.real E * (2 * (c - m * d)) + m *
        ∫ p, (if PhysicalRepresentative.adjacency W m p.1 p.2 = true
          then (1 : ℝ) else 0) ∂(μ.restrict E).prod μ := by
  let Y : Ω × Ω → ℝ := fun p => PhysicalRepresentative.charge W m p.1 p.2
  let G : Ω × Ω → ℝ := fun p =>
    if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0
  have hY : Integrable Y ((μ.restrict E).prod μ) := Integrable.of_bound
    (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
    (Eventually.of_forall (fun p => by simpa only [Y, Real.norm_eq_abs] using
      PhysicalRepresentative.charge_bound W m p.1 p.2))
  have hG : Integrable G ((μ.restrict E).prod μ) := Integrable.of_bound
    ((measurable_of_countable (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      (PhysicalRepresentative.measurable_adjacency W m)).aestronglyMeasurable 1
    (Eventually.of_forall (fun p => by dsimp only [G]; split_ifs <;> norm_num))
  have hflat : (∫ p, Y p - m * G p ∂(μ.restrict E).prod μ) =
      μ.real E * (2 * (c - m * d)) := by
    rw [integral_prod (fun p => Y p - m * G p) (hY.sub (hG.const_mul m))]
    have heq : (fun x => ∫ z, Y (x, z) - m * G (x, z) ∂μ) =ᵐ[μ.restrict E]
        fun _ => 2 * (c - m * d) :=
      ae_restrict_of_ae (S.ae_physical_shifted_stationary hW hd hgap)
    rw [integral_congr_ae heq, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [integral_sub hY (hG.const_mul m), integral_const_mul] at hflat
  change (∫ p, Y p ∂(μ.restrict E).prod μ) = _
  linarith only [hflat]
theorem physical_whole_fiber_missing_star (S : SelectedHighLowStructure W m)
    (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∫ p, (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true
      then (1 : ℝ) else 0) ∂(μ.restrict {x | S.ρ x = r.val}).prod μ) =
      μ.real {x | S.ρ x = r.val} * (1 - μ.real (S.rootNeighborhood r)) := by
  let I := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hpoint : ∀ᵐ p ∂(μ.restrict I).prod μ,
      (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true then (1 : ℝ) else 0) =
        1 - N.indicator (fun _ => 1) p.2 := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
        (S.ae_root_adjacency r hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)] with p hp hx
    have he := hp hx
    by_cases hy : p.2 ∈ N
    · have ha : PhysicalRepresentative.adjacency W m p.1 p.2 = true := he.mpr hy
      simp only [ha, ite_true, indicator_of_mem hy]
    · have ha : PhysicalRepresentative.adjacency W m p.1 p.2 = false :=
        Bool.eq_false_iff.mpr (fun ha => hy (he.mp ha))
      simp only [ha, Bool.false_eq_true, ite_false, indicator_of_notMem hy]
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) (μ.restrict I) := integrable_const 1
  have hind : Integrable (N.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hN
  have hindprod : Integrable (fun p : Ω × Ω => N.indicator (fun _ => (1 : ℝ)) p.2)
      ((μ.restrict I).prod μ) := by simpa only [one_mul] using hone.mul_prod hind
  have hfi : Integrable (fun p : Ω × Ω => 1 - N.indicator (fun _ => (1 : ℝ)) p.2)
      ((μ.restrict I).prod μ) := (integrable_const 1).sub hindprod
  rw [integral_congr_ae hpoint, integral_prod _ hfi]
  have hinner : (∫ z, 1 - N.indicator (fun _ => (1 : ℝ)) z ∂μ) = 1 - μ.real N := by
    rw [integral_sub (integrable_const 1) ((integrable_const 1).indicator hN),
      integral_indicator hN, integral_const, setIntegral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
  simp only [hinner, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  rfl
theorem universal_partner_neighborhood_mass (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    μ.real (S.rootNeighborhood p) = 1 - S.originalAtomMass p -
      μ.real (S.universalPartnerHoleRegion r p) := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let N := S.rootNeighborhood p
  let H := S.universalPartnerHoleRegion r p
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood p
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hIin : ∀ᵐ x ∂μ, x ∈ I → x ∈ N := by
    filter_upwards [(ae_restrict_iff' hI).mp hpair.symm.row_on_other] with x hx hxi
    refine ⟨?_, ?_⟩
    · intro he
      exact hpair.1 (Subtype.ext (hxi.symm.trans he))
    · change 0 < p.val x
      rw [hx hxi]
      linarith
  have heq : H =ᵐ[μ] (P ∪ N)ᶜ := by
    filter_upwards [hIin] with x hx

    change (x ∉ I ∪ P ∪ N) ↔ x ∉ P ∪ N
    constructor
    · intro h hp
      exact h (hp.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    · intro h hp
      rcases hp with (hi | hp) | hn
      · exact h (Or.inr (hx hi))
      · exact h (Or.inl hp)
      · exact h (Or.inr hn)
  have hmass : μ.real H = 1 - μ.real P - μ.real N := by
    rw [measureReal_congr heq, measureReal_compl (hP.union hN), probReal_univ,
      measureReal_union (S.rootNeighborhood_disjoint p) hN]
    ring
  change μ.real N = 1 - μ.real P - μ.real H
  linarith only [hmass]
theorem neutral_rootNeighborhood_mass (S : SelectedHighLowStructure W m)
    (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    μ.real (S.rootNeighborhood r) = 1 - S.originalAtomMass r := by
  have heq : S.rootNeighborhood r =ᵐ[μ] {x | S.ρ x = r.val}ᶜ :=
    (S.ae_universal_rootNeighborhood_iff r hW hd hgap hN).mono (fun _ h => h)
  rw [measureReal_congr heq, measureReal_compl (S.hfibers r.val r.property).1, probReal_univ]
  rfl
theorem physical_saturated_two_head_squares (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    let E := {x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val}
    (∫ q, PhysicalRepresentative.charge W m q.1 q.2
      ∂(μ.restrict E).prod (μ.restrict E)) =
        2 * μ.real {x | S.ρ x = r.val} * μ.real {x | S.ρ x = p.val} ∧
    (∫ q, (1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true then (1 : ℝ) else 0)
      ∂(μ.restrict E).prod (μ.restrict E)) =
        (μ.real {x | S.ρ x = r.val}) ^ 2 + (μ.real {x | S.ρ x = p.val}) ^ 2 := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let Y : Ω × Ω → ℝ := fun q => PhysicalRepresentative.charge W m q.1 q.2
  let M : Ω × Ω → ℝ := fun q =>
    1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true then 1 else 0
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hdis : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb (q : Ω × Ω) : ‖Y q‖ ≤ 3 := by
    simpa only [Y, Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m q.1 q.2
  have hM : Measurable M := measurable_const.sub
    ((measurable_of_countable (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      (PhysicalRepresentative.measurable_adjacency W m))
  have hMb (q : Ω × Ω) : ‖M q‖ ≤ 1 := by dsimp only [M]; split_ifs <;> norm_num
  have hYY := EmptySatE2.square_union_integral (μ := μ) Y hY 3 hYb
    (fun q => PhysicalRepresentative.charge_symm W m q.1 q.2) I P hI hP hdis
  have hMM := EmptySatE2.square_union_integral (μ := μ) M hM 1 hMb
    (fun q => by dsimp only [M]; rw [PhysicalRepresentative.adjacency_symm W m q.1 q.2]; rfl)
    I P hI hP hdis
  have hself (u : S.I) :
      (∀ᵐ q ∂(μ.restrict {x | S.ρ x = u.val}).prod (μ.restrict {x | S.ρ x = u.val}),
        Y q = 0) ∧
      (∀ᵐ q ∂(μ.restrict {x | S.ρ x = u.val}).prod (μ.restrict {x | S.ρ x = u.val}),
        M q = 1) := by
    have hu : MeasurableSet {x | S.ρ x = u.val} := (S.hfibers u.val u.property).1
    have heq : ∀ᵐ q ∂(μ.restrict {x | S.ρ x = u.val}).prod
        (μ.restrict {x | S.ρ x = u.val}), Y q = 0 ∧ M q = 1 := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) (S.ae_root_adjacency u hW hd hgap),
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hu),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hu)] with q hq hx hy
      have hf : PhysicalRepresentative.adjacency W m q.1 q.2 = false :=
        Bool.eq_false_iff.mpr (fun he => ((hq hx).mp he).1 hy)
      constructor
      · exact PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 hf
      · simp only [M, hf, Bool.false_eq_true, ite_false, sub_zero]
    exact ⟨heq.mono (fun _ h => h.1), heq.mono (fun _ h => h.2)⟩
  have hcross : ∀ᵐ q ∂(μ.restrict I).prod (μ.restrict P), Y q = 1 ∧ M q = 0 := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hpair.2,
      ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
        (PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with q hq hy hx hp
    have hYone : Y q = 1 := hy.trans (hq hx hp)
    have hA : PhysicalRepresentative.adjacency W m q.1 q.2 = true := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · have hz := PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 he
        change Y q = 0 at hz
        linarith only [hYone, hz]
      · rfl
    exact ⟨hYone, by simp only [M, hA, ite_true, sub_self]⟩
  have hIIY := EmptySatE2.integral_const_block (μ := μ) Y I I 0 (hself r).1
  have hPPY := EmptySatE2.integral_const_block (μ := μ) Y P P 0 (hself p).1
  have hIPY := EmptySatE2.integral_const_block (μ := μ) Y I P 1
    (hcross.mono (fun _ h => h.1))
  have hIIM := EmptySatE2.integral_const_block (μ := μ) M I I 1 (hself r).2
  have hPPM := EmptySatE2.integral_const_block (μ := μ) M P P 1 (hself p).2
  have hIPM := EmptySatE2.integral_const_block (μ := μ) M I P 0
    (hcross.mono (fun _ h => h.2))
  rw [hIIY, hPPY, hIPY] at hYY
  rw [hIIM, hPPM, hIPM] at hMM
  constructor
  · change (∫ q, Y q ∂(μ.restrict (I ∪ P)).prod (μ.restrict (I ∪ P))) = _
    linarith only [hYY]
  · change (∫ q, M q ∂(μ.restrict (I ∪ P)).prod (μ.restrict (I ∪ P))) = _
    nlinarith only [hMM]
theorem physical_complement_cost_balance (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (E : Set Ω) (hE : MeasurableSet E) :
    FiniteCappedSamplingCost.physicalObjective (μ.restrict Eᶜ)
      (PhysicalRepresentative.charge W m) = c - μ.real E * (2 * (c - m * d)) -
        m * (∫ p, (if PhysicalRepresentative.adjacency W m p.1 p.2 = true
          then (1 : ℝ) else 0) ∂(μ.restrict E).prod μ) +
        (∫ p, PhysicalRepresentative.charge W m p.1 p.2
          ∂(μ.restrict E).prod (μ.restrict E)) / 2 := by
  have hcomp := EmptySatE2.bounded_symmetric_complement_inventory (μ := μ)
    (fun p : Ω × Ω => PhysicalRepresentative.charge W m p.1 p.2)
    (PhysicalRepresentative.measurable_charge W m) 3
    (fun p => by simpa only [Real.norm_eq_abs] using
      PhysicalRepresentative.charge_bound W m p.1 p.2)
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2)) E hE
  have hrow := S.physical_restricted_row_mean hW hd hgap E
  have htotal := (PhysicalRepresentative.objective_eq W m
    (hW.strict_gap_structure hd hgap).strict_support).trans hW.objective_eq
  unfold FiniteCappedSamplingCost.physicalObjective at htotal ⊢
  linarith only [hcomp, hrow, htotal]
theorem physical_complement_missing_balance (_S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (E : Set Ω) (hE : MeasurableSet E) :
    (∫ p, (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true
      then (1 : ℝ) else 0) ∂(μ.restrict Eᶜ).prod (μ.restrict Eᶜ)) =
      1 - 2 * d - 2 * (∫ p, (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true
        then (1 : ℝ) else 0) ∂(μ.restrict E).prod μ) +
        ∫ p, (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true
          then (1 : ℝ) else 0) ∂(μ.restrict E).prod (μ.restrict E) := by
  let G : Ω × Ω → ℝ := fun p =>
    if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0
  have hGm : Measurable G :=
    (measurable_of_countable (fun b : Bool => if b = true then (1 : ℝ) else 0)).comp
      (PhysicalRepresentative.measurable_adjacency W m)
  have hGb (p : Ω × Ω) : ‖G p‖ ≤ 1 := by dsimp only [G]; split_ifs <;> norm_num
  have hMb (p : Ω × Ω) : ‖1 - G p‖ ≤ 1 := by dsimp only [G]; split_ifs <;> norm_num
  have hMi : Integrable G (μ.prod μ) := Integrable.of_bound hGm.aestronglyMeasurable 1
    (Eventually.of_forall hGb)
  have htotal : (∫ p, 1 - G p ∂μ.prod μ) = 1 - 2 * d := by
    have hdensity := (PhysicalRepresentative.density_eq W m
      (hW.strict_gap_structure hd hgap).strict_support).trans hW.density_eq
    change (∫ p, G p ∂μ.prod μ) / 2 = d at hdensity
    rw [integral_sub (integrable_const 1) hMi, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    linarith only [hdensity]
  have hcomp := EmptySatE2.bounded_symmetric_complement_inventory (μ := μ)
    (fun p => 1 - G p) (measurable_const.sub hGm) 1 hMb
    (Eventually.of_forall (fun p => by
      dsimp only [G]
      rw [PhysicalRepresentative.adjacency_symm W m p.1 p.2]
      rfl)) E hE
  rw [htotal] at hcomp
  exact hcomp
theorem empty_sat_deleted_partner_inventory (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let s := μ.real (S.universalPartnerHoleRegion r p)
    let O := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ
    let HI := (∫ q, PhysicalRepresentative.charge W m q.1 q.2
      ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict O)) / A
    let CO := FiniteCappedSamplingCost.physicalObjective (μ.restrict O)
      (PhysicalRepresentative.charge W m)
    let QO := ∫ q, (1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true
      then (1 : ℝ) else 0) ∂(μ.restrict O).prod (μ.restrict O)
    HI = 2 * (c - m * d) + m - b - m * A ∧
      CO = c - (A + b) * (2 * (c - m * d)) -
        m * (A + b - A ^ 2 - b ^ 2 - b * s) + A * b ∧
      QO = 1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * s ∧ μ.real O = 1 - A - b := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let O := Eᶜ
  let A := μ.real I
  let b := μ.real P
  let s := μ.real (S.universalPartnerHoleRegion r p)
  let Y : Ω × Ω → ℝ := fun q => PhysicalRepresentative.charge W m q.1 q.2
  let G : Ω × Ω → ℝ := fun q =>
    if PhysicalRepresentative.adjacency W m q.1 q.2 = true then 1 else 0
  let M : Ω × Ω → ℝ := fun q => 1 - G q
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hdis : Disjoint I P := Set.disjoint_left.mpr (fun _ hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hEmass : μ.real E = A + b := measureReal_union hdis hP
  have hOmass : μ.real O = 1 - A - b := by
    rw [measureReal_compl hE, probReal_univ, hEmass]
    ring
  have hYm : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hGm : Measurable G :=
    (measurable_of_countable (fun v : Bool => if v = true then (1 : ℝ) else 0)).comp
      (PhysicalRepresentative.measurable_adjacency W m)
  have hYint (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable Y ν :=
    Integrable.of_bound hYm.aestronglyMeasurable 3 (Eventually.of_forall (fun q => by
      simpa only [Y, Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m q.1 q.2))
  have hGint (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable G ν :=
    Integrable.of_bound hGm.aestronglyMeasurable 1
      (Eventually.of_forall (fun q => by dsimp only [G]; split_ifs <;> norm_num))
  have hMint (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν] : Integrable M ν :=
    (integrable_const 1).sub (hGint ν)
  have hMrel (C : Set Ω) : (∫ q, M q ∂(μ.restrict C).prod μ) =
      μ.real C - ∫ q, G q ∂(μ.restrict C).prod μ := by
    have hone := EmptySatE2.integral_const_block (μ := μ)
      (fun _ : Ω × Ω => (1 : ℝ)) C univ 1 (Eventually.of_forall (fun _ => rfl))
    simp only [Measure.restrict_univ, probReal_univ, mul_one] at hone
    dsimp only [M]
    rw [integral_sub (integrable_const 1) (hGint _), hone]
  have hMI := S.physical_whole_fiber_missing_star r hW hd hgap
  rw [S.neutral_rootNeighborhood_mass r hW hd hgap hN] at hMI
  have hMP := S.physical_whole_fiber_missing_star p hW hd hgap
  rw [S.universal_partner_neighborhood_mass r p hpair hW hd hgap] at hMP
  change (∫ q, M q ∂(μ.restrict I).prod μ) = A * (1 - (1 - A)) at hMI
  change (∫ q, M q ∂(μ.restrict P).prod μ) = b * (1 - (1 - b - s)) at hMP
  have hME : (∫ q, M q ∂(μ.restrict E).prod μ) = A ^ 2 + b ^ 2 + b * s := by
    rw [EmptySatE2.integral_union_fst M I P hP hdis μ (hMint _) (hMint _), hMI, hMP]
    ring
  have hGI : (∫ q, G q ∂(μ.restrict I).prod μ) = A - A ^ 2 := by
    have h := hMrel I
    nlinarith only [h, hMI]
  have hGE : (∫ q, G q ∂(μ.restrict E).prod μ) = A + b - A ^ 2 - b ^ 2 - b * s := by
    have h := hMrel E
    rw [hEmass, hME] at h
    linarith only [h]
  obtain ⟨hYE, hMM⟩ := S.physical_saturated_two_head_squares r p hpair hW hd hgap
  change (∫ q, Y q ∂(μ.restrict E).prod (μ.restrict E)) = 2 * A * b at hYE
  change (∫ q, M q ∂(μ.restrict E).prod (μ.restrict E)) = A ^ 2 + b ^ 2 at hMM
  have hCO := S.physical_complement_cost_balance hW hd hgap E hE
  have hQO := S.physical_complement_missing_balance hW hd hgap E hE
  change FiniteCappedSamplingCost.physicalObjective (μ.restrict O)
    (PhysicalRepresentative.charge W m) = c - μ.real E * (2 * (c - m * d)) -
      m * (∫ q, G q ∂(μ.restrict E).prod μ) +
        (∫ q, Y q ∂(μ.restrict E).prod (μ.restrict E)) / 2 at hCO
  change (∫ q, M q ∂(μ.restrict O).prod (μ.restrict O)) =
    1 - 2 * d - 2 * (∫ q, M q ∂(μ.restrict E).prod μ) +
      ∫ q, M q ∂(μ.restrict E).prod (μ.restrict E) at hQO
  rw [hEmass, hGE, hYE] at hCO
  rw [hME, hMM] at hQO
  have hII : (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict I)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) (S.ae_root_fiber_physical_independent r hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI)] with q hq hx hy
    exact PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 (hq hx hy)
  have hIP : (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict P)) = A * b := by
    have hc : ∀ᵐ q ∂(μ.restrict I).prod (μ.restrict P), Y q = 1 := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hpair.2,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          (PhysicalRepresentative.charge_ae_eq W m
            (hW.strict_gap_structure hd hgap).strict_support),
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with q hq hy hx hp
      exact hy.trans (hq hx hp)
    simpa only [mul_one] using EmptySatE2.integral_const_block (μ := μ) Y I P 1 hc
  have hIsplit : (∫ q, Y q ∂(μ.restrict I).prod μ) =
      A * b + ∫ q, Y q ∂(μ.restrict I).prod (μ.restrict O) := by
    have hm : μ = μ.restrict E + μ.restrict O :=
      (Measure.restrict_add_restrict_compl hE).symm
    calc
      _ = ∫ q, Y q ∂(μ.restrict I).prod (μ.restrict E + μ.restrict O) := by rw [← hm]
      _ = _ := by
        rw [Measure.prod_add, integral_add_measure (hYint _) (hYint _),
          EmptySatE2.integral_union_snd Y I P hP hdis _ (hYint _) (hYint _), hII, hIP]
        ring
  have hImean := S.physical_restricted_row_mean hW hd hgap I
  change (∫ q, Y q ∂(μ.restrict I).prod μ) = A * (2 * (c - m * d)) +
    m * (∫ q, G q ∂(μ.restrict I).prod μ) at hImean
  rw [hGI] at hImean
  have hApos : 0 < A := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne'
    (measure_ne_top μ I)
  have hHI : (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict O)) / A =
      2 * (c - m * d) + m - b - m * A := by
    apply (div_eq_iff hApos.ne').mpr
    nlinarith only [hIsplit, hImean]
  refine ⟨hHI, ?_, ?_, hOmass⟩
  · change FiniteCappedSamplingCost.physicalObjective (μ.restrict O)
      (PhysicalRepresentative.charge W m) = c - (A + b) * (2 * (c - m * d)) -
        m * (A + b - A ^ 2 - b ^ 2 - b * s) + A * b
    nlinarith only [hCO]
  · change (∫ q, M q ∂(μ.restrict O).prod (μ.restrict O)) =
      1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * s
    nlinarith only [hQO]
theorem empty_sat_exceptional_inventory (S : SelectedHighLowStructure W m)
    (r p i : S.I) (hpair : S.IsSaturatedAtomPair r p) (hir : i ≠ r) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (di : ℝ) (hdef : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      S.universalRootDeficit r x = di)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val → adjacencyKernel W q.1 q.2 =
      if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let a := S.originalAtomMass i
    let s := μ.real (S.universalPartnerHoleRegion r p)
    let K := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val} ∪ {x | S.ρ x = i.val})ᶜ
    let HI := (∫ q, PhysicalRepresentative.charge W m q.1 q.2
      ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict K)) / A
    let CK := FiniteCappedSamplingCost.physicalObjective (μ.restrict K)
      (PhysicalRepresentative.charge W m)
    let QK := ∫ q, (1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true
      then (1 : ℝ) else 0) ∂(μ.restrict K).prod (μ.restrict K)
    HI = 2 * (c - m * d) + m - a - b - m * A + a * di ∧
      CK = c - (A + b + a) * (2 * (c - m * d)) -
        m * (A + b + a - A ^ 2 - b ^ 2 - b * s - a * (a + b)) +
          A * b + A * a * (1 - di) ∧
      QK = 1 - 2 * d - A ^ 2 - b ^ 2 - a ^ 2 - 2 * b * s ∧
        μ.real K = 1 - A - b - a := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let C := {x | S.ρ x = i.val}
  let F := I ∪ P
  let O := Fᶜ
  let K := (F ∪ C)ᶜ
  let ν := μ.restrict O
  let A := μ.real I
  let b := μ.real P
  let a := μ.real C
  let s := μ.real (S.universalPartnerHoleRegion r p)
  let Y : Ω × Ω → ℝ := fun q => PhysicalRepresentative.charge W m q.1 q.2
  let G : Ω × Ω → ℝ := fun q =>
    if PhysicalRepresentative.adjacency W m q.1 q.2 = true then 1 else 0
  let M : Ω × Ω → ℝ := fun q => 1 - G q
  let CO := FiniteCappedSamplingCost.physicalObjective ν (PhysicalRepresentative.charge W m)
  let QO := ∫ q, M q ∂ν.prod ν
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hC : MeasurableSet C := (S.hfibers i.val i.property).1
  have hF : MeasurableSet F := hI.union hP
  have hIP : Disjoint I P := disjoint_left.mpr (fun _ hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hCP : Disjoint C P := disjoint_left.mpr (fun _ hx hy => hip (Subtype.ext (hx.symm.trans hy)))
  have hFC : Disjoint F C := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases hx with hr | hp
    · exact hir (Subtype.ext (hy.symm.trans hr))
    · exact hip (Subtype.ext (hy.symm.trans hp))
  have hCsub : C ⊆ O := fun _ hc hf => Set.disjoint_left.mp hFC hf hc
  have hνC : ν.restrict C = μ.restrict C := by
    rw [Measure.restrict_restrict hC, inter_eq_left.mpr hCsub]
  have hνK : ν.restrict Cᶜ = μ.restrict K := by
    rw [Measure.restrict_restrict hC.compl]
    congr 1
    ext x
    simp only [K, O, mem_inter_iff, mem_compl_iff, mem_union]
    tauto
  have hνmassC : ν.real C = a := by
    calc
      _ = (ν.restrict C).real univ := (measureReal_restrict_apply_univ C).symm
      _ = a := by rw [hνC, measureReal_restrict_apply_univ]
  have hmassK : μ.real K = 1 - A - b - a := by
    rw [measureReal_compl (hF.union hC), probReal_univ, measureReal_union hFC hC,
      measureReal_union hIP hP]
    ring
  have hYm : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb (q : Ω × Ω) : ‖Y q‖ ≤ 3 := by
    simpa only [Y, Real.norm_eq_abs] using PhysicalRepresentative.charge_bound W m q.1 q.2
  have hGm : Measurable G :=
    (measurable_of_countable (fun v : Bool => if v = true then (1 : ℝ) else 0)).comp
      (PhysicalRepresentative.measurable_adjacency W m)
  have hMm : Measurable M := measurable_const.sub hGm
  have hMb (q : Ω × Ω) : ‖M q‖ ≤ 1 := by dsimp only [M, G]; split_ifs <;> norm_num
  have hYint (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ] : Integrable Y ρ :=
    Integrable.of_bound hYm.aestronglyMeasurable 3 (Eventually.of_forall hYb)
  have hGint (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ] : Integrable G ρ :=
    Integrable.of_bound hGm.aestronglyMeasurable 1
      (Eventually.of_forall (fun q => by dsimp only [G]; split_ifs <;> norm_num))
  have hpoint : ∀ᵐ q ∂(μ.restrict C).prod μ, M q = (C ∪ P).indicator (fun _ => 1) q.2 := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hprivate,
      ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
        (PhysicalRepresentative.adjacency_moment_ae_eq W m
          (hW.strict_gap_structure hd hgap).strict_support),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hC)] with q hq hm hx
    have hr := hq hx
    change adjacencyKernel W q.1 q.2 = (if q.2 ∈ C ∪ P then 0 else 1) at hr
    change adjacencyKernel W q.1 q.2 = G q at hm
    have he := hm.symm.trans hr
    by_cases hz : q.2 ∈ C ∪ P
    · have hf : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
        cases ha : PhysicalRepresentative.adjacency W m q.1 q.2 <;> simp_all [G]
      simp only [M, G, hf, Bool.false_eq_true, ite_false, sub_zero, indicator_of_mem hz]
    · have ht : PhysicalRepresentative.adjacency W m q.1 q.2 = true := by
        cases ha : PhysicalRepresentative.adjacency W m q.1 q.2 <;> simp_all [G]
      simp only [M, G, ht, ite_true, sub_self, indicator_of_notMem hz]
  have hMC : (∫ q, M q ∂(μ.restrict C).prod μ) = a * (a + b) := by
    rw [integral_congr_ae hpoint, integral_fun_snd, integral_indicator (hC.union hP),
      setIntegral_const, measureReal_restrict_apply_univ, measureReal_union hCP hP]
    simp only [smul_eq_mul, mul_one, a, b]
  have hMCν : (∫ q, M q ∂(μ.restrict C).prod ν) = a ^ 2 := by
    have hp : ∀ᵐ q ∂(μ.restrict C).prod ν, M q = C.indicator (fun _ => 1) q.2 := by
      filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hpoint,
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hF.compl)] with q hq hz
      have hnP : q.2 ∉ P := fun hp => hz (Or.inr hp)
      have he : (C ∪ P).indicator (fun _ : Ω => (1 : ℝ)) q.2 =
          C.indicator (fun _ => 1) q.2 := by
        by_cases hc : q.2 ∈ C <;> simp [hc, hnP]
      exact hq.trans he
    rw [integral_congr_ae hp, integral_fun_snd, integral_indicator hC, setIntegral_const,
      measureReal_restrict_apply_univ, hνmassC]
    simp only [smul_eq_mul, mul_one]
    change a * a = a ^ 2
    ring
  have hCC : ∀ᵐ q ∂(μ.restrict C).prod (μ.restrict C), Y q = 0 ∧ M q = 1 := by
    filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hpoint,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hC)] with q hq hz
    have hMone : M q = 1 := by
      have hm : q.2 ∈ C ∪ P := Or.inl hz
      rwa [indicator_of_mem hm] at hq
    have hf : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases ha : PhysicalRepresentative.adjacency W m q.1 q.2 <;> simp_all [M, G]
    exact ⟨PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 hf, hMone⟩
  have hCCY := EmptySatE2.integral_const_block (μ := μ) Y C C 0 (hCC.mono (fun _ h => h.1))
  have hCCM := EmptySatE2.integral_const_block (μ := μ) M C C 1 (hCC.mono (fun _ h => h.2))
  have hCPY : (∫ q, Y q ∂(μ.restrict C).prod (μ.restrict P)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hpoint,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with q hq hz
    have hMone : M q = 1 := by
      have hm : q.2 ∈ C ∪ P := Or.inr hz
      rwa [indicator_of_mem hm] at hq
    have hf : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases ha : PhysicalRepresentative.adjacency W m q.1 q.2 <;> simp_all [M, G]
    exact PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2 hf
  have hIC : (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict C)) = A * a * (1 - di) := by
    have hc : ∀ᵐ q ∂(μ.restrict I).prod (μ.restrict C), Y q = 1 - di := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) (S.ae_root_charge r hW hd hgap),
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae hdef] with q hq hx hdq
      have he := hq hx
      change 1 - S.rootChargeRow r q.2 = di at hdq
      change Y q = _ at he
      linarith only [he, hdq]
    exact EmptySatE2.integral_const_block (μ := μ) Y I C (1 - di) hc
  have hCI : (∫ q, Y q ∂(μ.restrict C).prod (μ.restrict I)) = A * a * (1 - di) := by
    calc
      _ = ∫ q, Y q.swap ∂(μ.restrict C).prod (μ.restrict I) :=
        integral_congr_ae (Eventually.of_forall (fun q =>
          PhysicalRepresentative.charge_symm W m q.1 q.2))
      _ = ∫ q, Y q ∂(μ.restrict I).prod (μ.restrict C) := integral_prod_swap Y
      _ = _ := hIC
  have hGC : (∫ q, G q ∂(μ.restrict C).prod μ) = a - a * (a + b) := by
    have hMrel : (∫ q, M q ∂(μ.restrict C).prod μ) =
        a - ∫ q, G q ∂(μ.restrict C).prod μ := by
      dsimp only [M]
      rw [integral_sub (integrable_const 1) (hGint _), integral_const]
      rw [← Set.univ_prod_univ, measureReal_prod_prod,
        measureReal_restrict_apply_univ, probReal_univ, smul_eq_mul, mul_one]
      simp only [mul_one, a]
    linarith only [hMC, hMrel]
  have hCmean := S.physical_restricted_row_mean hW hd hgap C
  change (∫ q, Y q ∂(μ.restrict C).prod μ) = a * (2 * (c - m * d)) +
    m * (∫ q, G q ∂(μ.restrict C).prod μ) at hCmean
  rw [hGC] at hCmean
  have hCν : (∫ q, Y q ∂(μ.restrict C).prod ν) =
      a * (2 * (c - m * d)) + m * (a - a * (a + b)) - A * a * (1 - di) := by
    have hm : μ = μ.restrict F + ν := (Measure.restrict_add_restrict_compl hF).symm
    have hsplit : (∫ q, Y q ∂(μ.restrict C).prod μ) =
        (∫ q, Y q ∂(μ.restrict C).prod (μ.restrict F)) +
          ∫ q, Y q ∂(μ.restrict C).prod ν := by
      calc
        _ = ∫ q, Y q ∂(μ.restrict C).prod (μ.restrict F + ν) := by rw [← hm]
        _ = _ := by rw [Measure.prod_add, integral_add_measure (hYint _) (hYint _)]
    rw [EmptySatE2.integral_union_snd Y I P hP hIP _ (hYint _) (hYint _), hCI, hCPY] at hsplit
    linarith only [hsplit, hCmean]
  obtain ⟨hHI0, hCO0, hQO0, _⟩ := S.empty_sat_deleted_partner_inventory r p hpair hW hd hgap hN
  change (∫ q, Y q ∂(μ.restrict I).prod ν) / A =
    2 * (c - m * d) + m - b - m * A at hHI0
  change CO = c - (A + b) * (2 * (c - m * d)) -
    m * (A + b - A ^ 2 - b ^ 2 - b * s) + A * b at hCO0
  change QO = 1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * s at hQO0
  have hYs := EmptySatE2.bounded_symmetric_complement_inventory (μ := ν) Y hYm 3 hYb
    (Eventually.of_forall (fun q => PhysicalRepresentative.charge_symm W m q.1 q.2)) C hC
  have hMs := EmptySatE2.bounded_symmetric_complement_inventory (μ := ν) M hMm 1 hMb
    (Eventually.of_forall (fun q => by
      dsimp only [M, G]
      rw [PhysicalRepresentative.adjacency_symm W m q.1 q.2]
      rfl)) C hC
  rw [hνK, hνC, hCν, hCCY] at hYs
  rw [hνK, hνC, hMCν, hCCM] at hMs
  have hApos : 0 < A := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne'
    (measure_ne_top μ I)
  have hHI0' := (div_eq_iff hApos.ne').mp hHI0
  have hIK : (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict K)) / A =
      2 * (c - m * d) + m - a - b - m * A + a * di := by
    have hm : ν = μ.restrict C + μ.restrict K := by
      rw [← hνC, ← hνK]
      exact (Measure.restrict_add_restrict_compl hC).symm
    have hsplit : (∫ q, Y q ∂(μ.restrict I).prod ν) =
        (∫ q, Y q ∂(μ.restrict I).prod (μ.restrict C)) +
          ∫ q, Y q ∂(μ.restrict I).prod (μ.restrict K) := by
      calc
        _ = ∫ q, Y q ∂(μ.restrict I).prod (μ.restrict C + μ.restrict K) := by rw [← hm]
        _ = _ := by rw [Measure.prod_add, integral_add_measure (hYint _) (hYint _)]
    rw [hIC] at hsplit
    apply (div_eq_iff hApos.ne').mpr
    nlinarith only [hsplit, hHI0']
  refine ⟨hIK, ?_, ?_, hmassK⟩
  · change FiniteCappedSamplingCost.physicalObjective (μ.restrict K)
      (PhysicalRepresentative.charge W m) = c - (A + b + a) * (2 * (c - m * d)) -
        m * (A + b + a - A ^ 2 - b ^ 2 - b * s - a * (a + b)) +
          A * b + A * a * (1 - di)
    change (∫ q, Y q ∂(μ.restrict K).prod (μ.restrict K)) / 2 = _
    change (∫ q, Y q ∂ν.prod ν) / 2 = c - (A + b) * (2 * (c - m * d)) -
      m * (A + b - A ^ 2 - b ^ 2 - b * s) + A * b at hCO0
    nlinarith only [hYs, hCO0]
  · change (∫ q, M q ∂(μ.restrict K).prod (μ.restrict K)) =
      1 - 2 * d - A ^ 2 - b ^ 2 - a ^ 2 - 2 * b * s
    change (∫ q, M q ∂(μ.restrict K).prod (μ.restrict K)) = QO - 2 * a ^ 2 + a * a * 1
      at hMs
    nlinarith only [hMs, hQO0]
theorem empty_sat_small_parts_integrated_bounds (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hholes : 0 < μ (S.universalPartnerHoleRegion r p)) :
    let H := S.universalPartnerHoleRegion r p
    let U := S.universalPartnerCommonRegion r p
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real U - D
    let E := D - S.originalAtomMass r
    0 < L → E < L →
      (∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      L ^ 2 ≤ E * (D - μ.real U) ∧ E * L + L ^ 2 ≤ E * μ.real H ∧ L ^ 2 ≤ E * D := by
  dsimp only
  intro hL hEL hsmall
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real H + μ.real U - D
  let E := D - S.originalAtomMass r
  have hδ : 0 < 1 + m := by linarith only [hell]
  have hratio : (1 + m) * D = 1 - m - 4 * (c - m * d) := by
    dsimp only [D]
    exact mul_div_cancel₀ _ hδ.ne'
  have hAD := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell hN hholes
  have hE : 0 ≤ E := sub_nonneg.mpr hAD
  have hbudget : (∫ x in H, S.universalRootDeficit r x ∂μ) ≤
      (1 + m) * (D - μ.real U) := by
    have hcap := S.universalPartnerHole_deficit_cap r p hpair hW hd hgap hN
    change (∫ x in H, S.universalRootDeficit r x ∂μ) ≤
      1 - m - 4 * (c - m * d) - (1 + m) * μ.real U at hcap
    nlinarith only [hcap, hratio]
  have hparts : ∀ᵐ x ∂μ.restrict H,
      0 ≤ S.universalPartnerHoleMissingMass r p x ∧
        S.universalPartnerHoleMissingMass r p x < L ∧
        0 ≤ S.universalPartnerCommonMissingMass r p x ∧
        0 ≤ S.universalRootDeficit r x ∧
        (1 + m) * (L - S.universalPartnerHoleMissingMass r p x) ≤
          (L + E - 2 * S.universalPartnerHoleMissingMass r p x -
            S.universalPartnerCommonMissingMass r p x) * S.universalRootDeficit r x := by
    filter_upwards [S.ae_universalPartnerHole_deficit_row r p hpair hW hd hgap hell hN,
      hsmall] with x hx hs
    refine ⟨S.universalPartnerHoleMissingMass_nonneg r p x, hs,
      S.universalPartnerCommonMissingMass_nonneg r p x,
      (S.universalRootDeficit_mem_Icc r x).1, ?_⟩
    have hBx := S.universalPartnerCommonMissingDeficit_ge_floor r p hpair hW hd hgap hell hN x
    dsimp only [L, E, H, U]
    nlinarith only [hx, hBx, hratio]
  have hmass : μ.real H = L + (D - μ.real U) := by dsimp only [L]; ring
  exact EmptySatE2.integrated_deficit_bounds H (S.universalRootDeficit r)
    (S.universalPartnerHoleMissingMass r p) (S.universalPartnerCommonMissingMass r p)
    hδ hL hE hEL (S.integrable_universalRootDeficit r).integrableOn hparts hbudget hmass
    (by linarith only [measureReal_nonneg (μ := μ) (s := U)])
theorem empty_sat_exceptional_atom (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hholes : 0 < μ (S.universalPartnerHoleRegion r p)) :
    let H := S.universalPartnerHoleRegion r p
    let D := (1 - m - 4 * (c - m * d)) / (1 + m)
    let L := μ.real H + μ.real (S.universalPartnerCommonRegion r p) - D
    let E := D - S.originalAtomMass r
    E < L → (¬∀ᵐ x ∂μ.restrict H, S.universalPartnerHoleMissingMass r p x < L) →
      ∃ (i : S.I) (di : ℝ), i ≠ r ∧ i ≠ p ∧
        (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, z ∈ H) ∧
        L ≤ S.originalAtomMass i ∧ S.originalAtomMass i ≤ L + E ∧
        0 ≤ di ∧ di < (1 + m) / 2 ∧
        (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, S.universalRootDeficit r z = di) ∧
        (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val},
          S.universalPartnerCommonMissingMass r p z = 0) ∧
        S.originalAtomMass i * di ≤ (1 + m) * (E + (S.originalAtomMass i - L)) / 2 := by
  dsimp only
  intro hEL hlarge
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  let D := (1 - m - 4 * (c - m * d)) / (1 + m)
  let L := μ.real H + μ.real U - D
  let E := D - S.originalAtomMass r
  let a := S.universalPartnerHoleMissingMass r p
  let k := S.universalPartnerCommonMissingMass r p
  let f := S.universalRootDeficit r
  let δ := 1 + m
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hell]
  have hratio : δ * D = 1 - m - 4 * (c - m * d) := by
    dsimp only [D, δ]
    exact mul_div_cancel₀ _ hδ.ne'
  have hAD := S.universal_atom_mass_le_saturated_deficit_ratio
    r p hpair hW hd hgap hell hN hholes
  have hE : 0 ≤ E := sub_nonneg.mpr hAD
  have hL : 0 < L := lt_of_le_of_lt hE hEL
  let : Countable S.I := S.hI.to_subtype
  have hrows : ∀ᵐ x ∂μ, ∀ i : S.I, S.ρ x = i.val →
      adjacencyKernel W x =ᵐ[μ] fun z => if 0 < i.val z then 1 else 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (ae_restrict_iff' (S.hfibers i.val i.property).1).mp
      ((S.hfibers i.val i.property).2.2.2.rows.mono (fun _ hx => hx.2.1))
  have hex : ∃ x, L ≤ a x ∧ a x + k x ≤ L + E ∧
      δ * (L - a x) ≤ (L + E - 2 * a x - k x) * f x ∧
      (0 < k x → δ < f x) ∧
      (∀ i : S.I, S.ρ x = i.val → adjacencyKernel W x =ᵐ[μ]
        fun z => if 0 < i.val z then 1 else 0) ∧
      ∃ i : S.I, S.ρ x = i.val ∧
        (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, z ∈ H) ∧ a x = S.originalAtomMass i ∧
        (∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, f z = f x) := by
    by_contra hn
    apply hlarge
    filter_upwards [S.ae_universalPartnerHole_missing_capacity r p hpair hW hd hgap hell hN,
      S.ae_universalPartnerHole_deficit_row r p hpair hW hd hgap hell hN,
      S.ae_universalPartnerHole_commonMissing_pos_deficit_gt r p hpair hW hd hgap hell hN,
      S.ae_universalPartnerHole_atom_of_missing_mass_pos r p hpair hW hd hgap hell,
      ae_restrict_of_ae hrows] with x hc hr hf ha hxrows
    by_contra hnot
    have hxL : L ≤ a x := le_of_not_gt hnot
    have hapos : 0 < a x := lt_of_lt_of_le hL hxL
    have hcap : a x + k x ≤ L + E := by
      dsimp only [L, E, H, U, a, k]
      nlinarith only [hc]
    have hrow : δ * (L - a x) ≤ (L + E - 2 * a x - k x) * f x := by
      have hBx := S.universalPartnerCommonMissingDeficit_ge_floor
        r p hpair hW hd hgap hell hN x
      dsimp only [L, E, H, U, a, k, f, δ]
      nlinarith only [hr, hBx, hratio]
    exact hn ⟨x, hxL, hcap, hrow, hf, hxrows, ha hapos⟩
  obtain ⟨x, hxL, hcap, hrow, hfloor, hxrows, i, hxi, hwhole, hmass, hconst⟩ := hex
  let di := f x
  let e := S.originalAtomMass i - L
  have he : 0 ≤ e := by dsimp only [e]; linarith only [hxL, hmass]
  have heE : e ≤ E := by
    have hk := S.universalPartnerCommonMissingMass_nonneg r p x
    dsimp only [e]
    change 0 ≤ k x at hk
    linarith only [hcap, hmass, hk]
  have hdi : 0 ≤ di := (S.universalRootDeficit_mem_Icc r x).1
  have hk : 0 ≤ k x := S.universalPartnerCommonMissingMass_nonneg r p x
  have hrow' : δ * (L - (L + e)) ≤ (L + E - 2 * (L + e) - k x) * di := by
    dsimp only [e, di]
    rw [hmass] at hrow
    nlinarith only [hrow]
  obtain ⟨hdiHalf, hkzero, hcredit⟩ :=
    EmptySatE2.exceptional_deficit_bounds hδ hEL he heE hk hdi hrow' hfloor
  have hki : ∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val}, k z = 0 := by
    have hrowx := hxrows i hxi
    filter_upwards [(S.hfibers i.val i.property).2.2.2.rows] with z hz
    have heq : k z = k x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hz.2.1, ae_restrict_of_ae hrowx] with y hy hx
      rw [hy, hx]
    exact heq.trans hkzero
  obtain ⟨z, hz, hzH⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne' hwhole
  have hir : i ≠ r := by
    intro hi
    exact hzH (Or.inl (Or.inl (hz.trans (congrArg Subtype.val hi))))
  have hip : i ≠ p := by
    intro hi
    exact hzH (Or.inl (Or.inr (hz.trans (congrArg Subtype.val hi))))
  refine ⟨i, di, hir, hip, hwhole, ?_, ?_, hdi, hdiHalf, hconst, hki, ?_⟩
  · linarith only [hxL, hmass]
  · dsimp only [e] at heE
    linarith only [heE]
  · dsimp only [e] at hcredit
    nlinarith only [hcredit]
theorem empty_sat_exceptional_private_row (S : SelectedHighLowStructure W m)
    (r p i : S.I) (hpair : S.IsSaturatedAtomPair r p) (hir : i ≠ r)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hwhole : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.universalPartnerHoleRegion r p)
    (hkzero : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      S.universalPartnerCommonMissingMass r p x = 0) :
    ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val → adjacencyKernel W q.1 q.2 =
      if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1 := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let C := {x | S.ρ x = i.val}
  let H := S.universalPartnerHoleRegion r p
  let U := S.universalPartnerCommonRegion r p
  have hC : MeasurableSet C := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hU : MeasurableSet U := S.measurableSet_universalPartnerCommonRegion r p
  have hGm : Measurable (Function.uncurry (adjacencyKernel W)) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).measurable
  have hUrows : ∀ᵐ x ∂μ.restrict C, ∀ᵐ z ∂μ.restrict U, adjacencyKernel W x z = 1 := by
    filter_upwards [hkzero] with x hx
    have hmeas : Measurable (fun z => 1 - adjacencyKernel W x z) :=
      measurable_const.sub (hGm.comp (measurable_const.prodMk measurable_id))
    have hnonneg : ∀ z, 0 ≤ 1 - adjacencyKernel W x z := by
      intro z
      exact sub_nonneg.mpr (adjacency_moment_mem W (x, z)).2
    have hi : IntegrableOn (fun z => 1 - adjacencyKernel W x z) U μ := by
      apply Integrable.of_bound hmeas.aestronglyMeasurable 1
      exact Eventually.of_forall (fun z => by
        have hg := adjacency_moment_mem W (x, z)
        change 0 ≤ adjacencyKernel W x z ∧ adjacencyKernel W x z ≤ 1 at hg
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg z)]
        linarith only [hg.1])
    change (∫ z in U, 1 - adjacencyKernel W x z ∂μ) = 0 at hx
    have heq := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnonneg) hi).mp hx
    filter_upwards [heq] with z hz
    change 1 - adjacencyKernel W x z = 0 at hz
    linarith only [hz]
  have hUglobal : ∀ᵐ x ∂μ.restrict C, ∀ᵐ z ∂μ,
      z ∈ U → adjacencyKernel W x z = 1 :=
    hUrows.mono (fun _ hx => (ae_restrict_iff' hU).mp hx)
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hroot : ∀ᵐ q ∂μ.prod μ, q.1 ∉ I → q.2 ∈ I → adjacencyKernel W q.1 q.2 = 1 := by
    filter_upwards [hswap.ae (S.neutral_atom_adjacency r hW hd hgap hN),
      adjacencyKernel_symm W] with q hq hs hx hz
    have he := hq hz
    change adjacencyKernel W q.2 q.1 = (if S.ρ q.1 = r.val then 0 else 1) at he
    rw [hs, he]
    simp only [show S.ρ q.1 ≠ r.val from hx, ite_false]
  have hpartner : ∀ᵐ q ∂μ.prod μ, q.1 ∈ H → q.2 ∈ P →
      adjacencyKernel W q.1 q.2 = 0 := by
    filter_upwards [hswap.ae (S.ae_root_adjacency p hW hd hgap),
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support] with q hq hmoment hx hz
    have hn : q.1 ∉ S.rootNeighborhood p := fun hn => hx (Or.inr hn)
    have hf : PhysicalRepresentative.adjacency W m q.2 q.1 = false :=
      Bool.eq_false_iff.mpr (fun ha => hn ((hq hz).mp ha))
    change adjacencyKernel W q.1 q.2 =
      (if PhysicalRepresentative.adjacency W m q.1 q.2 = true then (1 : ℝ) else 0) at hmoment
    rw [PhysicalRepresentative.adjacency_symm W m q.1 q.2, hf] at hmoment
    simpa only [Bool.false_eq_true, ite_false] using hmoment
  have hwholeGlobal : ∀ᵐ z ∂μ, z ∈ C → z ∈ H := (ae_restrict_iff' hC).mp hwhole
  have hsections : ∀ᵐ x ∂μ.restrict C, ∀ᵐ z ∂μ,
      adjacencyKernel W x z = if S.ρ z = i.val ∨ S.ρ z = p.val then 0 else 1 := by
    filter_upwards [hwhole, ae_restrict_mem hC, hUglobal,
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod
        (S.ae_universalPartnerHole_missing_iff_sameAtom r p hpair hW hd hgap hell)),
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod
        (hW.strict_gap_structure hd hgap).strict_support),
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hroot),
      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpartner)]
      with x hxH hxi hxU hxmissing hxsupport hxroot hxpartner
    have hxnotr : x ∉ I := fun hx => hir (Subtype.ext (hxi.symm.trans hx))
    filter_upwards [hxU, hxmissing, hxsupport, hxroot, hxpartner, hwholeGlobal]
      with z hzU hzmissing hzsupport hzroot hzpartner hzwhole
    by_cases hzp : S.ρ z = p.val
    · rw [ite_eq_left (Or.inr hzp)]
      exact hzpartner hxH hzp
    by_cases hzi : S.ρ z = i.val
    · rw [ite_eq_left (Or.inl hzi)]
      apply (hzmissing hxH (hzwhole hzi)).mpr
      exact ⟨hxi.trans hzi.symm, by rw [hxi]; exact i.property⟩
    rw [ite_eq_right (not_or.mpr ⟨hzi, hzp⟩)]
    by_cases hzI : z ∈ I
    · exact hzroot hxnotr hzI
    by_cases hzH : z ∈ H
    · have hnzero : adjacencyKernel W x z ≠ 0 := by
        intro hz
        have hsame := (hzmissing hxH hzH).mp hz
        exact hzi (hsame.1.symm.trans hxi)
      change adjacencyKernel W x z = if 0 < shiftedKernel W m x z then 1 else 0 at hzsupport
      by_cases hp : 0 < shiftedKernel W m x z
      · simpa only [ite_eq_left hp] using hzsupport
      · have hz : adjacencyKernel W x z = 0 := by simpa only [ite_eq_right hp] using hzsupport
        exact False.elim (hnzero hz)
    · have hzUmem : z ∈ U := by
        intro h
        rcases h with (hr | hp) | hh
        · exact hzI hr
        · exact hzp hp
        · exact hzH hh
      exact hzU hzUmem
  have htarget : Measurable (fun q : Ω × Ω =>
      if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then (0 : ℝ) else 1) :=
    Measurable.ite ((hC.union hP).preimage measurable_snd) measurable_const measurable_const
  have hprod : ∀ᵐ q ∂(μ.restrict C).prod μ, adjacencyKernel W q.1 q.2 =
      if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hGm htarget)).mpr hsections
  have hrestrict : (μ.restrict C).prod μ = (μ.prod μ).restrict (C ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hrestrict] at hprod
  have hglobal := (ae_restrict_iff' (hC.prod MeasurableSet.univ)).mp hprod
  exact hglobal.mono (fun q hq hx => hq ⟨hx, mem_univ _⟩)
theorem universal_restriction_support_price (S : SelectedHighLowStructure W m)
    (r : S.I) {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (O : Set Ω) (hO : MeasurableSet O) (hdis : Disjoint {x | S.ρ x = r.val} O) :
    let HI := (∫ p, PhysicalRepresentative.charge W m p.1 p.2
      ∂(μ.restrict {x | S.ρ x = r.val}).prod (μ.restrict O)) / μ.real {x | S.ρ x = r.val}
    let Q := ∫ p, (1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true
      then (1 : ℝ) else 0) ∂(μ.restrict O).prod (μ.restrict O)
    FiniteCappedSamplingCost.physicalObjective (μ.restrict O)
      (PhysicalRepresentative.charge W m) ≤
      (μ.real O) ^ 2 / 48 + Q / 2 - (12 / 25) * max (HI - μ.real O / 24) 0 ^ 2 := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hphysical := S.neutral_atom_physical_adjacency r hW hd hgap hN
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I),
      PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hphysical,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI)] with p hp hx hy
    exact Bool.eq_false_iff.mpr (fun he => (hp hx).mp he hy)
  have hjoin : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict O),
      PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hphysical,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hO)] with p hp hx hy
    exact (hp hx).mpr (fun he => Set.disjoint_left.mp hdis he hy)
  exact FiniteCappedSamplingCost.independent_head_support_optimized
    (PhysicalRepresentative.adjacency W m) (PhysicalRepresentative.adjacency_symm W m)
    (PhysicalRepresentative.measurable_adjacency W m) (PhysicalRepresentative.charge W m)
    (PhysicalRepresentative.measurable_charge W m) 3
    (fun p => by simpa only [Real.norm_eq_abs] using
      PhysicalRepresentative.charge_bound W m p.1 p.2)
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2))
    (Eventually.of_forall (fun p hp =>
      PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hp))
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
    I O hI hO (S.hfibers r.val r.property).2.1 hdis hind hjoin
theorem empty_sat_deleted_partner_support (S : SelectedHighLowStructure W m)
    (r p : S.I) (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let s := μ.real (S.universalPartnerHoleRegion r p)
    let U := A + b
    let v := A - b
    let T := (1 + m) * U - 2 * (2 * (c - m * d) + m)
    (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T -
      (1 - U) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - U) / 12) 0 ^ 2 +
        4 * (1 + m) * b * s ≤ 0 := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let O := (I ∪ P)ᶜ
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let s := μ.real (S.universalPartnerHoleRegion r p)
  let U := A + b
  let v := A - b
  let T := (1 + m) * U - 2 * (2 * (c - m * d) + m)
  let HI := (∫ q, PhysicalRepresentative.charge W m q.1 q.2
    ∂(μ.restrict I).prod (μ.restrict O)) / A
  let CO := FiniteCappedSamplingCost.physicalObjective (μ.restrict O)
    (PhysicalRepresentative.charge W m)
  let Q := ∫ q, (1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true
    then (1 : ℝ) else 0) ∂(μ.restrict O).prod (μ.restrict O)
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hO : MeasurableSet O := (hI.union hP).compl
  obtain ⟨hHI, hCO, hQ, hmass⟩ := S.empty_sat_deleted_partner_inventory r p hpair hW hd hgap hN
  change HI = 2 * (c - m * d) + m - b - m * A at hHI
  change CO = c - (A + b) * (2 * (c - m * d)) -
    m * (A + b - A ^ 2 - b ^ 2 - b * s) + A * b at hCO
  change Q = 1 - 2 * d - A ^ 2 - b ^ 2 - 2 * b * s at hQ
  change μ.real O = 1 - A - b at hmass
  have hdis : Disjoint I O := disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  have hsupport := S.universal_restriction_support_price r hW hd hgap hN O hO hdis
  change CO ≤ (μ.real O) ^ 2 / 48 + Q / 2 - (12 / 25) *
    max (HI - μ.real O / 24) 0 ^ 2 at hsupport
  have hmass' : μ.real O = 1 - U := by dsimp only [U]; linarith only [hmass]
  rw [hmass'] at hsupport
  have henergy : 4 * (CO - Q / 2) =
      (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T +
        4 * (1 + m) * b * s := by
    rw [hCO, hQ]
    dsimp only [U, v, T]
    ring
  have harg : (1 - m) * v - T - (1 - U) / 12 = 2 * (HI - (1 - U) / 24) := by
    rw [hHI]
    dsimp only [U, v, T]
    ring
  have hmax : max ((1 - m) * v - T - (1 - U) / 12) 0 =
      2 * max (HI - (1 - U) / 24) 0 := by
    rw [harg]
    by_cases hx : 0 ≤ HI - (1 - U) / 24
    · rw [max_eq_left hx, max_eq_left (mul_nonneg (by norm_num) hx)]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_right (by linarith only [le_of_not_ge hx])]
      ring
  change (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T -
    (1 - U) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - U) / 12) 0 ^ 2 +
      4 * (1 + m) * b * s ≤ 0
  rw [hmax]
  nlinarith only [hsupport, henergy]
theorem empty_sat_exceptional_support (S : SelectedHighLowStructure W m)
    (r p i : S.I) (hpair : S.IsSaturatedAtomPair r p) (hir : i ≠ r) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hwhole : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∈ S.universalPartnerHoleRegion r p)
    (di : ℝ) (hdef : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      S.universalRootDeficit r x = di)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val → adjacencyKernel W q.1 q.2 =
      if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    let A := S.originalAtomMass r
    let b := S.originalAtomMass p
    let a := S.originalAtomMass i
    let U := A + a + b
    let v := A - a - b
    let T := (1 + m) * U - 2 * (2 * (c - m * d) + m)
    let Z := a * di
    (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T -
      (1 - U) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - U) / 12 + 2 * Z) 0 ^ 2 -
        4 * A * Z ≤ 0 := by
  let I := {x | S.ρ x = r.val}
  let P := {x | S.ρ x = p.val}
  let C := {x | S.ρ x = i.val}
  let K := (I ∪ P ∪ C)ᶜ
  let A := S.originalAtomMass r
  let b := S.originalAtomMass p
  let a := S.originalAtomMass i
  let s := μ.real (S.universalPartnerHoleRegion r p)
  let U := A + a + b
  let v := A - a - b
  let T := (1 + m) * U - 2 * (2 * (c - m * d) + m)
  let Z := a * di
  let HI := (∫ q, PhysicalRepresentative.charge W m q.1 q.2
    ∂(μ.restrict I).prod (μ.restrict K)) / A
  let CK := FiniteCappedSamplingCost.physicalObjective (μ.restrict K)
    (PhysicalRepresentative.charge W m)
  let Q := ∫ q, (1 - if PhysicalRepresentative.adjacency W m q.1 q.2 = true
    then (1 : ℝ) else 0) ∂(μ.restrict K).prod (μ.restrict K)
  obtain ⟨hHI, hCK, hQ, hmass⟩ :=
    S.empty_sat_exceptional_inventory r p i hpair hir hip hW hd hgap hN di hdef hprivate
  change HI = 2 * (c - m * d) + m - a - b - m * A + a * di at hHI
  change CK = c - (A + b + a) * (2 * (c - m * d)) -
    m * (A + b + a - A ^ 2 - b ^ 2 - b * s - a * (a + b)) +
      A * b + A * a * (1 - di) at hCK
  change Q = 1 - 2 * d - A ^ 2 - b ^ 2 - a ^ 2 - 2 * b * s at hQ
  change μ.real K = 1 - A - b - a at hmass
  have hK : MeasurableSet K :=
    (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).union
      (S.hfibers i.val i.property).1).compl
  have hdis : Disjoint I K := disjoint_left.mpr (fun _ hx hy => hy (Or.inl (Or.inl hx)))
  have hsupport := S.universal_restriction_support_price r hW hd hgap hN K hK hdis
  change CK ≤ (μ.real K) ^ 2 / 48 + Q / 2 - (12 / 25) *
    max (HI - μ.real K / 24) 0 ^ 2 at hsupport
  have hmass' : μ.real K = 1 - U := by dsimp only [U]; linarith only [hmass]
  rw [hmass'] at hsupport
  have henergy : 4 * (CK - Q / 2) =
      (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T +
        4 * (1 + m) * b * (s - a) - 4 * A * Z := by
    rw [hCK, hQ]
    dsimp only [U, v, T, Z]
    ring
  have harg : (1 - m) * v - T - (1 - U) / 12 + 2 * Z =
      2 * (HI - (1 - U) / 24) := by
    rw [hHI]
    dsimp only [U, v, T, Z]
    ring
  have hmax : max ((1 - m) * v - T - (1 - U) / 12 + 2 * Z) 0 =
      2 * max (HI - (1 - U) / 24) 0 := by
    rw [harg]
    by_cases hx : 0 ≤ HI - (1 - U) / 24
    · rw [max_eq_left hx, max_eq_left (mul_nonneg (by norm_num) hx)]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_right (by linarith only [le_of_not_ge hx])]
      ring
  have has : a ≤ s := ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono_ae ((ae_restrict_iff' (S.hfibers i.val i.property).1).mp hwhole))
  have hdebit : 0 ≤ 4 * (1 + m) * b * (s - a) := by
    have hδ : 0 ≤ 1 + m := by linarith only [hell]
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    have hsa : 0 ≤ s - a := sub_nonneg.mpr has
    positivity
  change (1 + m) * (U - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * U - 1) * T -
    (1 - U) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - U) / 12 + 2 * Z) 0 ^ 2 -
      4 * A * Z ≤ 0
  rw [hmax]
  nlinarith only [hsupport, henergy, hdebit]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UniversalDeficitCompleteParts
section
noncomputable section
open MeasureTheory
namespace Erdos1017.UniversalDeficit
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
private theorem null_side_of_ae_product_exclusion
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hexclude : ∀ᵐ p ∂ν.prod ν, p.1 ∈ A → p.2 ∈ B → False) :
    ν A = 0 ∨ ν B = 0 := by
  by_cases hApos : ν A = 0
  · exact Or.inl hApos
  by_cases hBpos : ν B = 0
  · exact Or.inr hBpos
  exfalso
  have hexclude' : ∀ᵐ p ∂ν.prod ν, p ∉ A ×ˢ B := by
    filter_upwards [hexclude] with p hp
    intro hpAB
    exact hp hpAB.1 hpAB.2
  have hsec := (Measure.ae_prod_iff_ae_ae
    (hA.prod hB).compl).1 hexclude'
  obtain ⟨x, hxA, hxsec⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hApos (ae_restrict_of_ae hsec)
  obtain ⟨y, hyB, hxy⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hBpos (ae_restrict_of_ae hxsec)
  exact hxy ⟨hxA, hyB⟩
private theorem low_pair_null (label : Ω → ℕ) (f : Ω → ℝ)
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : ∀ x ∈ A, f x < 1 / 2) (hb : ∀ x ∈ B, f x < 1 / 2)
    (hcross : ∀ x ∈ A, ∀ y ∈ B,
      label x = 0 ∨ label y = 0 ∨ label x ≠ label y)
    (hpair : ∀ᵐ p ∂ν.prod ν,
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        1 ≤ f p.1 + f p.2) : ν A = 0 ∨ ν B = 0 := by
  apply null_side_of_ae_product_exclusion A B hA hB
  filter_upwards [hpair] with p hp hx hy
  have h := hp (hcross p.1 hx p.2 hy)
  have h₁ := ha p.1 hx
  have h₂ := hb p.2 hy
  linarith
private theorem exists_positive_low_cell (label : Ω → ℕ) (hlabel : Measurable label)
    (f : Ω → ℝ) (hf : Measurable f)
    (hpair : ∀ᵐ p ∂ν.prod ν,
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        1 ≤ f p.1 + f p.2)
    (hlow : 0 < ν {x | f x < 1 / 2}) :
    ∃ i : ℕ, 0 < ν {x | f x < 1 / 2 ∧ label x = i + 1} := by
  let L : Set Ω := {x | f x < 1 / 2}
  let D : Set Ω := {x | label x = 0}
  have hLm : MeasurableSet L := measurableSet_lt hf measurable_const
  have hDm : MeasurableSet D := measurableSet_eq_fun hlabel measurable_const
  have hLD : ν (L ∩ D) = 0 := by
    have h := low_pair_null label f (L ∩ D) L (hLm.inter hDm) hLm
      (by intro x hx; exact hx.1) (by intro x hx; exact hx)
      (by intro x hx y hy; exact Or.inl hx.2) hpair
    exact h.resolve_right hlow.ne'
  have hpositive : ν (L ∩ Dᶜ) ≠ 0 := by
    intro hz
    have hcover : L ⊆ (L ∩ D) ∪ (L ∩ Dᶜ) := by
      intro x hx
      by_cases hd : x ∈ D
      · exact Or.inl ⟨hx, hd⟩
      · exact Or.inr ⟨hx, hd⟩
    exact hlow.ne' (measure_mono_null hcover (measure_union_null hLD hz))
  have hcover : L ∩ Dᶜ ⊆ ⋃ i : ℕ, {x | f x < 1 / 2 ∧ label x = i + 1} := by
    intro x hx
    have hne : label x ≠ 0 := hx.2
    cases hval : label x with
    | zero => exact False.elim (hne hval)
    | succ i =>
        exact Set.mem_iUnion.mpr ⟨i, hx.1, by simpa only [Nat.succ_eq_add_one] using hval⟩
  have hne : ν (⋃ i : ℕ, {x | f x < 1 / 2 ∧ label x = i + 1}) ≠ 0 := by
    intro hz
    exact hpositive (measure_mono_null hcover hz)
  exact exists_measure_pos_of_not_measure_iUnion_null hne
private theorem integral_ge_half_of_low_null (f : Ω → ℝ) (hf : Integrable f ν)
    (hlow : ν {x | f x < 1 / 2} = 0) :
    ν.real Set.univ / 2 ≤ ∫ x, f x ∂ν := by
  have hae : ∀ᵐ x ∂ν, 1 / 2 ≤ f x := by
    have hnot : ∀ᵐ x ∂ν, ¬ f x < 1 / 2 :=
      ae_iff.mpr (by simpa only [not_not] using hlow)
    filter_upwards [hnot] with x hx
    exact le_of_not_gt hx
  have hint := integral_mono_ae (integrable_const (1 / 2 : ℝ)) hf hae
  simpa [integral_const, smul_eq_mul, div_eq_mul_inv] using hint
private theorem integral_lower_of_positive_low_cell
    (label : Ω → ℕ) (hlabel : Measurable label)
    (f : Ω → ℝ) (hfInt : Integrable f ν)
    (hfn : ∀ᵐ x ∂ν, 0 ≤ f x) (i : ℕ)
    (hlow : 0 < ν {x | f x < 1 / 2 ∧ label x = i + 1})
    (C : ℝ) (hcellmass : ν.real {x | label x = i + 1} ≤ C)
    (hconst : ∃ t : ℝ, ∀ᵐ x ∂ν.restrict {x | label x = i + 1}, f x = t)
    (hpair : ∀ᵐ p ∂ν.prod ν,
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        1 ≤ f p.1 + f p.2) :
    min (ν.real Set.univ / 2) (ν.real Set.univ - C) ≤ ∫ x, f x ∂ν := by
  let cell : Set Ω := {x | label x = i + 1}
  let lowcell : Set Ω := {x | f x < 1 / 2 ∧ label x = i + 1}
  have hcell : MeasurableSet cell := measurableSet_eq_fun hlabel measurable_const
  obtain ⟨t, ht⟩ := hconst
  have htlow : ∀ᵐ x ∂ν.restrict lowcell, f x = t :=
    ae_restrict_of_ae_restrict_of_subset (by intro x hx; exact hx.2) ht
  have hpairsec := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxlow, ⟨hxt, hxpair⟩, hxnonneg⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hlow.ne'
      ((htlow.and (ae_restrict_of_ae hpairsec)).and (ae_restrict_of_ae hfn))
  have ht0 : 0 ≤ t := by rw [← hxt]; exact hxnonneg
  have ht2 : t < 1 / 2 := by rw [← hxt]; exact hxlow.1
  have hout : ∀ᵐ y ∂ν.restrict cellᶜ, 1 - t ≤ f y := by
    filter_upwards [ae_restrict_of_ae hxpair, ae_restrict_mem hcell.compl] with y hy hyc
    have hdiff : label x ≠ label y := by
      rw [hxlow.2]
      exact (show label y ≠ i + 1 from hyc).symm
    have h := hy (Or.inr (Or.inr hdiff))
    linarith
  have hbound : ∀ᵐ y ∂ν,
      (if y ∈ cell then t else 1 - t) ≤ f y := by
    apply ae_of_ae_restrict_of_ae_restrict_compl cell
    · filter_upwards [ht, ae_restrict_mem hcell] with y hy hyc
      simp [hyc, hy]
    · filter_upwards [hout, ae_restrict_mem hcell.compl] with y hy hyc
      simpa [show y ∉ cell from hyc] using hy
  have hpieceInt : Integrable (fun y => if y ∈ cell then t else 1 - t) ν :=
    Integrable.piecewise hcell.nullMeasurableSet (integrable_const t).integrableOn
      (integrable_const (1 - t)).integrableOn
  have hint := integral_mono_ae hpieceInt hfInt hbound
  have hmeasure : ν.real cellᶜ = ν.real Set.univ - ν.real cell := by
    rw [measureReal_compl hcell]
  have hpiece : (∫ y, if y ∈ cell then t else 1 - t ∂ν) =
      t * ν.real cell + (1 - t) * (ν.real Set.univ - ν.real cell) := by
    change (∫ y, cell.piecewise (fun _ => t) (fun _ => 1 - t) y ∂ν) = _
    rw [integral_piecewise hcell (integrable_const t).integrableOn
      (integrable_const (1 - t)).integrableOn]
    simp only [setIntegral_const, smul_eq_mul]
    rw [hmeasure]
    ring
  have ha0 : 0 ≤ ν.real cell := measureReal_nonneg
  have has : ν.real cell ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
  have halg : min (ν.real Set.univ / 2) (ν.real Set.univ - C) ≤
      t * ν.real cell + (1 - t) * (ν.real Set.univ - ν.real cell) := by
    by_cases hhalf : ν.real cell ≤ ν.real Set.univ / 2
    · apply le_trans (min_le_left _ _)
      nlinarith
    · apply le_trans (min_le_right _ _)
      nlinarith [hcellmass]
  linarith [hpiece]
private theorem normalized_complete_part_deficit_lower
    (label : Ω → ℕ) (hlabel : Measurable label)
    (f : Ω → ℝ) (hf : Measurable f) (B : ℝ)
    (hbound : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) (hfn : ∀ᵐ x ∂ν, 0 ≤ f x)
    (C : ℝ) (hcellmass : ∀ i : ℕ, ν.real {x | label x = i + 1} ≤ C)
    (hconst : ∀ i : ℕ, ∃ t : ℝ,
      ∀ᵐ x ∂ν.restrict {x | label x = i + 1}, f x = t)
    (hpair : ∀ᵐ p ∂ν.prod ν,
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        1 ≤ f p.1 + f p.2) :
    min (ν.real Set.univ / 2) (ν.real Set.univ - C) ≤ ∫ x, f x ∂ν := by
  have hfInt : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B hbound
  by_cases hlow : ν {x | f x < 1 / 2} = 0
  · exact (min_le_left _ _).trans (integral_ge_half_of_low_null f hfInt hlow)
  · have hlowpos : 0 < ν {x | f x < 1 / 2} := (pos_iff_ne_zero).2 hlow
    obtain ⟨i, hi⟩ := exists_positive_low_cell label hlabel f hf hpair hlowpos
    exact integral_lower_of_positive_low_cell label hlabel f hfInt hfn i hi
      C (hcellmass i) (hconst i) hpair
theorem complete_part_deficit_integral_lower
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Set Ω) (_hR : MeasurableSet R)
    (label : Ω → ℕ) (hlabel : Measurable label)
    (D : Ω → ℝ) (hD : Measurable D) (B : ℝ)
    (hDnonneg : ∀ᵐ x ∂μ.restrict R, 0 ≤ D x)
    (hDbound : ∀ᵐ x ∂μ.restrict R, D x ≤ B)
    (δ C : ℝ) (hδ : 0 < δ)
    (hcellmass : ∀ i : ℕ,
      (μ.restrict R).real {x | label x = i + 1} ≤ C)
    (hconst : ∀ i : ℕ, ∃ t : ℝ,
      ∀ᵐ x ∂(μ.restrict R).restrict {x | label x = i + 1}, D x = t)
    (hpair : ∀ᵐ p ∂(μ.restrict R).prod (μ.restrict R),
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        δ ≤ D p.1 + D p.2) :
    min (μ.real R / 2) (μ.real R - C) ≤
      (∫ x in R, D x ∂μ) / δ := by
  have hnormbound : ∀ᵐ x ∂μ.restrict R, ‖D x / δ‖ ≤ B / δ := by
    filter_upwards [hDnonneg, hDbound] with x hxnonneg hxbound
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hxnonneg, abs_of_pos hδ]
    exact (div_le_div_iff_of_pos_right hδ).2 hxbound
  have hpairnorm : ∀ᵐ p ∂(μ.restrict R).prod (μ.restrict R),
      (label p.1 = 0 ∨ label p.2 = 0 ∨ label p.1 ≠ label p.2) →
        1 ≤ D p.1 / δ + D p.2 / δ := by
    filter_upwards [hpair] with p hp hcross
    rw [← add_div]
    exact (le_div_iff₀ hδ).2 (by simpa using hp hcross)
  have hconstnorm (i : ℕ) : ∃ t : ℝ,
      ∀ᵐ x ∂(μ.restrict R).restrict {x | label x = i + 1}, D x / δ = t := by
    obtain ⟨t, ht⟩ := hconst i
    refine ⟨t / δ, ?_⟩
    filter_upwards [ht] with x hx
    rw [hx]
  have hmeasure : (μ.restrict R).real Set.univ = μ.real R := by
    exact measureReal_restrict_apply_univ R
  have h := normalized_complete_part_deficit_lower label hlabel
    (fun x => D x / δ) (hD.div_const δ) (B / δ) hnormbound
    (hDnonneg.mono (fun x hx => div_nonneg hx hδ.le)) C hcellmass hconstnorm hpairnorm
  rw [hmeasure, integral_div] at h
  exact h
end Erdos1017.UniversalDeficit
end
end
-- SelectedTwoUniversalGeometry
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
private theorem three_region_measure (I J : Set Ω) (hI : MeasurableSet I)
    (hJ : MeasurableSet J) (hdis : Disjoint I J) :
    μ.restrict I + μ.restrict J + μ.restrict (I ∪ J)ᶜ = μ := by
  rw [← Measure.restrict_union hdis hJ, Measure.restrict_add_restrict_compl (hI.union hJ)]
private theorem integral_split_regions (K : Ω × Ω → ℝ) (hK : Measurable K)
    (B : ℝ) (hB : ∀ p, ‖K p‖ ≤ B) (I J : Set Ω)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hdis : Disjoint I J)
    (ν : Measure Ω) [IsFiniteMeasure ν] :
    (∫ p, K p ∂ν.prod μ) =
      (∫ p, K p ∂ν.prod (μ.restrict I)) +
        (∫ p, K p ∂ν.prod (μ.restrict J)) +
        ∫ p, K p ∂ν.prod (μ.restrict (I ∪ J)ᶜ) := by
  have hi (ρ : Measure (Ω × Ω)) [IsFiniteMeasure ρ] : Integrable K ρ :=
    Integrable.of_bound hK.aestronglyMeasurable B (Eventually.of_forall hB)
  calc
    _ = ∫ p, K p ∂ν.prod
        (μ.restrict I + μ.restrict J + μ.restrict (I ∪ J)ᶜ) := by
      rw [three_region_measure I J hI hJ hdis]
    _ = _ := by
      rw [Measure.prod_add, Measure.prod_add, integral_add_measure (hi _) (hi _),
        integral_add_measure (hi _) (hi _)]
private theorem integral_pair_swap (K : Ω × Ω → ℝ) (hsym : ∀ p, K p = K p.swap)
    (ν ρ : Measure Ω) [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    (∫ p, K p ∂ν.prod ρ) = ∫ p, K p ∂ρ.prod ν := by
  calc
    _ = ∫ p, K p.swap ∂ν.prod ρ := integral_congr_ae (Eventually.of_forall hsym)
    _ = _ := integral_prod_swap K
private theorem integral_three_region_partition (K : Ω × Ω → ℝ) (hK : Measurable K)
    (B : ℝ) (hB : ∀ p, ‖K p‖ ≤ B) (hsym : ∀ p, K p = K p.swap)
    (I J : Set Ω) (hI : MeasurableSet I) (hJ : MeasurableSet J) (hdis : Disjoint I J) :
    (∫ p, K p ∂μ.prod μ) =
      2 * (∫ p, K p ∂(μ.restrict I).prod μ) +
        2 * (∫ p, K p ∂(μ.restrict J).prod μ) -
        (∫ p, K p ∂(μ.restrict I).prod (μ.restrict I)) -
        (∫ p, K p ∂(μ.restrict J).prod (μ.restrict J)) -
        2 * (∫ p, K p ∂(μ.restrict I).prod (μ.restrict J)) +
        ∫ p, K p ∂(μ.restrict (I ∪ J)ᶜ).prod (μ.restrict (I ∪ J)ᶜ) := by
  have h := integral_split_regions (μ := μ) K hK B hB I J hI hJ hdis μ
  have hi := integral_split_regions (μ := μ) K hK B hB I J hI hJ hdis (μ.restrict I)
  have hj := integral_split_regions (μ := μ) K hK B hB I J hI hJ hdis (μ.restrict J)
  have hr := integral_split_regions (μ := μ) K hK B hB I J hI hJ hdis (μ.restrict (I ∪ J)ᶜ)
  rw [integral_pair_swap K hsym μ (μ.restrict I),
    integral_pair_swap K hsym μ (μ.restrict J),
    integral_pair_swap K hsym μ (μ.restrict (I ∪ J)ᶜ)] at h
  rw [integral_pair_swap K hsym (μ.restrict J) (μ.restrict I)] at hj
  rw [integral_pair_swap K hsym (μ.restrict (I ∪ J)ᶜ) (μ.restrict I),
    integral_pair_swap K hsym (μ.restrict (I ∪ J)ᶜ) (μ.restrict J)] at hr
  linarith only [h, hi, hj, hr]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem ae_neutral_row_positive (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ y ∂μ, S.ρ y ≠ r.val → 0 < r.val y := by
  have hrow := Measure.ae_ae_of_ae_prod (S.ae_root_adjacency r hW hd hgap)
  have huniv := Measure.ae_ae_of_ae_prod (S.neutral_atom_physical_adjacency r hW hd hgap hN)
  obtain ⟨x, hx, hr, hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    ((ae_restrict_of_ae hrow).and (ae_restrict_of_ae huniv))
  filter_upwards [hr, hu] with y hr hu hy
  exact ((hr hx).mp ((hu hx).mpr hy)).2
private def physicalMissing (W : Model Ω μ) (m : ℝ) (p : Ω × Ω) : ℝ :=
  1 - if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0
omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [MeasurableEq Ω]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem physicalMissing_measurable : Measurable (physicalMissing W m) :=
  measurable_const.sub (Measurable.ite (measurableSet_eq_fun
    (PhysicalRepresentative.measurable_adjacency W m) measurable_const)
      measurable_const measurable_const)
omit [IsProbabilityMeasure μ] [StandardBorelSpace Ω] [MeasurableEq Ω]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem physicalMissing_mem (p : Ω × Ω) : physicalMissing W m p ∈ Icc (0 : ℝ) 1 := by
  unfold physicalMissing
  split_ifs <;> norm_num
private theorem neutral_missing_row (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      physicalMissing W m p = {x | S.ρ x = r.val}.indicator (fun _ => 1) p.2 := by
  filter_upwards [S.neutral_atom_physical_adjacency r hW hd hgap hN] with p hp hx
  unfold physicalMissing
  by_cases hy : S.ρ p.2 = r.val
  · have hA : PhysicalRepresentative.adjacency W m p.1 p.2 ≠ true :=
      fun h => (hp hx).mp h hy
    simp [hA, hy]
  · have hA := (hp hx).mpr hy
    simp [hA, hy]
private theorem neutral_row_integrals (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    let I := {x | S.ρ x = r.val}
    let a := μ.real I
    (∫ p, PhysicalRepresentative.charge W m p.1 p.2 ∂(μ.restrict I).prod μ) =
        a * (2 * (c - m * d) + m * (1 - a)) ∧
      (∫ p, physicalMissing W m p ∂(μ.restrict I).prod μ) = a ^ 2 ∧
      (∫ p, PhysicalRepresentative.charge W m p.1 p.2
        ∂(μ.restrict I).prod (μ.restrict I)) = 0 ∧
      (∫ p, physicalMissing W m p ∂(μ.restrict I).prod (μ.restrict I)) = a ^ 2 := by
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  let Y := PhysicalRepresentative.charge W m
  let G : Ω × Ω → ℝ := fun p =>
    if PhysicalRepresentative.adjacency W m p.1 p.2 = true then 1 else 0
  have hGi (x : Ω) : Integrable (fun z => G (x, z)) μ := by
    apply Integrable.of_bound
      ((Measurable.ite (measurableSet_eq_fun
        (PhysicalRepresentative.measurable_adjacency W m) measurable_const)
          measurable_const measurable_const).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      change ‖(if PhysicalRepresentative.adjacency W m x z = true then (1 : ℝ) else 0)‖ ≤ 1
      split_ifs <;> norm_num)
  have hYi (x : Ω) : Integrable (Y x) μ := Integrable.of_bound
    ((PhysicalRepresentative.measurable_charge W m).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 3
    (Eventually.of_forall (PhysicalRepresentative.charge_bound W m x))
  have hYprod : Integrable (Function.uncurry Y) ((μ.restrict I).prod μ) :=
    Integrable.of_bound (PhysicalRepresentative.measurable_charge W m).aestronglyMeasurable 3
      (Eventually.of_forall (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2))
  have hrow := neutral_missing_row S r hW hd hgap hN
  have hrestricted : ∀ᵐ p ∂(μ.restrict I).prod μ,
      physicalMissing W m p = I.indicator (fun _ => 1) p.2 := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hrow,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)] with p hp hx
    exact hp hx
  have hrowY : ∀ᵐ x ∂μ.restrict I,
      (∫ z, Y x z ∂μ) = 2 * (c - m * d) + m * (1 - μ.real I) := by
    filter_upwards [ae_restrict_of_ae (S.ae_physical_shifted_stationary hW hd hgap),
      Measure.ae_ae_of_ae_prod hrestricted] with x hs hx
    have hG : (∫ z, G (x, z) ∂μ) = 1 - μ.real I := by
      have he : (fun z => G (x, z)) =ᵐ[μ] fun z => 1 - I.indicator (fun _ => 1) z := by
        filter_upwards [hx] with z hz
        change 1 - G (x, z) = I.indicator (fun _ => 1) z at hz
        linarith only [hz]
      rw [integral_congr_ae he,
        integral_sub (integrable_const 1) ((integrable_const 1).indicator hI),
        integral_indicator hI, setIntegral_const, integral_const]
      simp only [probReal_univ, smul_eq_mul, mul_one]
    change (∫ z, Y x z - m * G (x, z) ∂μ) = _ at hs
    rw [integral_sub (hYi x) ((hGi x).const_mul m), integral_const_mul, hG] at hs
    linarith only [hs]
  have htotal : (∫ p, Y p.1 p.2 ∂(μ.restrict I).prod μ) =
      μ.real I * (2 * (c - m * d) + m * (1 - μ.real I)) := by
    change (∫ p, Function.uncurry Y p ∂(μ.restrict I).prod μ) = _
    rw [integral_prod _ hYprod]
    change (∫ x in I, ∫ z, Y x z ∂μ ∂μ) = _
    rw [integral_congr_ae hrowY, integral_const]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul]
  have hmissing : (∫ p, physicalMissing W m p ∂(μ.restrict I).prod μ) = (μ.real I) ^ 2 := by
    rw [integral_congr_ae hrestricted, integral_fun_snd, integral_indicator hI,
      setIntegral_const]
    simp only [measureReal_restrict_apply_univ, smul_eq_mul, mul_one, pow_two]
  have hself : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I),
      physicalMissing W m p = 1 := by
    filter_upwards [ae_mono (Measure.prod_mono le_rfl Measure.restrict_le_self) hrestricted,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI)] with p hp hx
    simpa only [indicator_of_mem hx] using hp
  have hYself : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), Y p.1 p.2 = 0 := by
    filter_upwards [hself] with p hp
    have hA : PhysicalRepresentative.adjacency W m p.1 p.2 = false := by
      unfold physicalMissing at hp
      split_ifs at hp with h
      · norm_num at hp
      · exact Bool.eq_false_iff.mpr h
    exact PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hA
  refine ⟨htotal, hmissing, integral_eq_zero_of_ae hYself, ?_⟩
  change (∫ p, physicalMissing W m p ∂(μ.restrict I).prod (μ.restrict I)) = (μ.real I) ^ 2
  rw [integral_congr_ae hself, integral_const]
  simp only [smul_eq_mul, mul_one, ← univ_prod_univ, measureReal_prod_prod,
    measureReal_restrict_apply_univ, pow_two]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem integral_one_rectangle (I J : Set Ω) :
    (∫ _p : Ω × Ω, (1 : ℝ) ∂(μ.restrict I).prod (μ.restrict J)) =
      μ.real I * μ.real J := by
  rw [integral_const]
  simp only [smul_eq_mul, mul_one, ← univ_prod_univ, measureReal_prod_prod,
    measureReal_restrict_apply_univ]
theorem IsSaturatedAtomPair.two_universal_support_geometry
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) {d c : ℝ}
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hNr : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hNu : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, x ∈ S.N)
    (horder : μ.real {x | S.ρ x = u.val} ≤ μ.real {x | S.ρ x = r.val}) :
    let a := μ.real {x | S.ρ x = r.val}
    let b := μ.real {x | S.ρ x = u.val}
    let s := a + b
    let v := a - b
    let h := 1 - 2 * d
    let gamma := 2 * c + m * h
    let T := (1 + m) * s - 2 * gamma
    s < 1 ∧ 0 ≤ v ∧ s ^ 2 + v ^ 2 ≤ 2 * h ∧ 0 ≤ T ∧
      (1 + m) * (s - 2 * h) + 2 * m * v ^ 2 + (2 * s - 1) * T -
        (1 - s) ^ 2 / 12 +
        (12 / 25) * max ((1 - m) * v - T - (1 - s) / 12) 0 ^ 2 ≤ 0 := by
  classical
  let I := {x | S.ρ x = r.val}
  let J := {x | S.ρ x = u.val}
  let R := (I ∪ J)ᶜ
  let a := μ.real I
  let b := μ.real J
  let s := a + b
  let v := a - b
  let h := 1 - 2 * d
  let gamma := 2 * c + m * h
  let T := (1 + m) * s - 2 * gamma
  let A := PhysicalRepresentative.adjacency W m
  let Y := PhysicalRepresentative.charge W m
  let K : Ω × Ω → ℝ := fun p => Y p.1 p.2
  let M := physicalMissing W m
  let Q := ∫ p, M p ∂(μ.restrict R).prod (μ.restrict R)
  let C₀ := FiniteCappedSamplingCost.physicalObjective (μ.restrict R) Y
  let HI := (∫ p, K p ∂(μ.restrict I).prod (μ.restrict R)) / a
  let HP := (∫ p, K p ∂(μ.restrict J).prod (μ.restrict R)) / b
  change s < 1 ∧ 0 ≤ v ∧ s ^ 2 + v ^ 2 ≤ 2 * h ∧ 0 ≤ T ∧ _
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hJ : MeasurableSet J := (S.hfibers u.val u.property).1
  have hR : MeasurableSet R := (hI.union hJ).compl
  have hdis : Disjoint I J := Set.disjoint_left.mpr (fun x hx hy =>
    hpair.1 (Subtype.ext (hx.symm.trans hy)))
  have hIR : Disjoint I R := Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  have ha : 0 < a := ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top _ _)
  have hb : 0 < b := ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne' (measure_ne_top _ _)
  have hRmass : μ.real R = 1 - s := by
    dsimp only [R, s, a, b]
    rw [measureReal_compl (hI.union hJ), probReal_univ, measureReal_union hdis hJ]
  have hA := PhysicalRepresentative.measurable_adjacency W m
  have hY := PhysicalRepresentative.measurable_charge W m
  have hK : Measurable K := hY
  have hKb (p : Ω × Ω) : ‖K p‖ ≤ 3 := PhysicalRepresentative.charge_bound W m p.1 p.2
  have hM : Measurable M := physicalMissing_measurable
  have hMb (p : Ω × Ω) : ‖M p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (physicalMissing_mem p).1]
    exact (physicalMissing_mem p).2
  have hKsym (p : Ω × Ω) : K p = K p.swap := PhysicalRepresentative.charge_symm W m p.1 p.2
  have hMsym (p : Ω × Ω) : M p = M p.swap := by
    dsimp only [M, physicalMissing]
    rw [PhysicalRepresentative.adjacency_symm W m p.1 p.2]
    rfl
  obtain ⟨hIY, hIM, hIIY, hIIM⟩ := neutral_row_integrals S r hW hd hgap hNr
  obtain ⟨hJY, hJM, hJJY, hJJM⟩ := neutral_row_integrals S u hW hd hgap hNu
  have hIJY : (∫ p, K p ∂(μ.restrict I).prod (μ.restrict J)) = a * b := by
    have he : K =ᵐ[(μ.restrict I).prod (μ.restrict J)] fun _ => 1 := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hpair.2,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          (PhysicalRepresentative.charge_ae_eq W m
            (hW.strict_gap_structure hd hgap).strict_support),
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hJ)] with p hp hy hi hj
      exact hy.trans (hp hi hj)
    rw [integral_congr_ae he, integral_one_rectangle]
  have hIJM : (∫ p, M p ∂(μ.restrict I).prod (μ.restrict J)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) (neutral_missing_row S r hW hd hgap hNr),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hJ)] with p hp hi hj
    have hn : p.2 ∉ I := fun hx => Set.disjoint_left.mp hdis hx hj
    have he : M p = I.indicator (fun _ => 1) p.2 := hp hi
    rw [indicator_of_notMem hn] at he
    exact he
  have htotalY : (∫ p, K p ∂μ.prod μ) = 2 * c := by
    have he := (PhysicalRepresentative.objective_eq W m
      (hW.strict_gap_structure hd hgap).strict_support).trans hW.objective_eq
    change (∫ p, K p ∂μ.prod μ) / 2 = c at he
    linarith only [he]
  have htotalM : (∫ p, M p ∂μ.prod μ) = h := by
    let G : Ω × Ω → ℝ := fun p => if A p.1 p.2 = true then 1 else 0
    have hGb (p : Ω × Ω) : ‖G p‖ ≤ 1 := by
      change ‖(if A p.1 p.2 = true then (1 : ℝ) else 0)‖ ≤ 1
      split_ifs <;> norm_num
    have hGi : Integrable G (μ.prod μ) := Integrable.of_bound
      (Measurable.ite (measurableSet_eq_fun hA measurable_const)
        measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall hGb)
    have he := (PhysicalRepresentative.density_eq W m
      (hW.strict_gap_structure hd hgap).strict_support).trans hW.density_eq
    change (∫ p, G p ∂μ.prod μ) / 2 = d at he
    change (∫ p, 1 - G p ∂μ.prod μ) = h
    rw [integral_sub (integrable_const 1) hGi, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    dsimp only [h]
    linarith only [he]
  have hpartitionM := integral_three_region_partition (μ := μ) M hM 1 hMb hMsym I J hI hJ hdis
  rw [htotalM, hIM, hJM, hIIM, hJJM, hIJM] at hpartitionM
  have hmissing : h = a ^ 2 + b ^ 2 + Q := by
    change h = 2 * a ^ 2 + 2 * b ^ 2 - a ^ 2 - b ^ 2 - 2 * 0 + Q at hpartitionM
    linarith only [hpartitionM]
  have hQ : 0 ≤ Q := integral_nonneg (fun p => (physicalMissing_mem p).1)
  have hcircle : s ^ 2 + v ^ 2 ≤ 2 * h := by
    dsimp only [s, v]
    nlinarith only [hmissing, hQ]
  have hs : s < 1 := by
    dsimp only [h] at hcircle
    nlinarith only [hcircle, hd.1, sq_nonneg v]
  have hv : 0 ≤ v := sub_nonneg.mpr horder
  have hsplitI := integral_split_regions (μ := μ) K hK 3 hKb I J hI hJ hdis (μ.restrict I)
  have hsplitJ := integral_split_regions (μ := μ) K hK 3 hKb I J hI hJ hdis (μ.restrict J)
  rw [hIY, hIIY, hIJY] at hsplitI
  rw [hJY, hJJY, integral_pair_swap K hKsym (μ.restrict J) (μ.restrict I), hIJY] at hsplitJ
  have hHI : HI = gamma - b - m * a := by
    apply (div_eq_iff ha.ne').mpr
    dsimp only [gamma, h]
    change a * (2 * (c - m * d) + m * (1 - a)) =
      0 + a * b + ∫ p, K p ∂(μ.restrict I).prod (μ.restrict R) at hsplitI
    nlinarith only [hsplitI]
  have hHP : HP = gamma - a - m * b := by
    apply (div_eq_iff hb.ne').mpr
    dsimp only [gamma, h]
    change b * (2 * (c - m * d) + m * (1 - b)) =
      a * b + 0 + ∫ p, K p ∂(μ.restrict J).prod (μ.restrict R) at hsplitJ
    nlinarith only [hsplitJ]
  have hpartitionY := integral_three_region_partition (μ := μ) K hK 3 hKb hKsym I J hI hJ hdis
  rw [htotalY, hIY, hJY, hIIY, hJJY, hIJY] at hpartitionY
  have hcharge : c = a * b + a * HI + b * HP + C₀ := by
    rw [hHI, hHP]
    change 2 * c = 2 * (a * (2 * (c - m * d) + m * (1 - a))) +
      2 * (b * (2 * (c - m * d) + m * (1 - b))) - 0 - 0 - 2 * (a * b) +
        ∫ p, K p ∂(μ.restrict R).prod (μ.restrict R) at hpartitionY
    dsimp only [C₀, FiniteCappedSamplingCost.physicalObjective, gamma, h, Y, K] at *
    nlinarith only [hpartitionY]
  have hcommon : {x | 0 < r.val x ∧ 0 < u.val x} =ᵐ[μ] R := by
    have hzeroR := (ae_restrict_iff' hI).mp (S.root_row_zero_on_fiber r)
    have hzeroU := (ae_restrict_iff' hJ).mp (S.root_row_zero_on_fiber u)
    filter_upwards [ae_neutral_row_positive S r hW hd hgap hNr,
      ae_neutral_row_positive S u hW hd hgap hNu, hzeroR, hzeroU] with x hr hu hzR hzU

    constructor
    · intro hx
      rintro (hxI | hxJ)
      · have he := hzR hxI
        linarith only [hx.1, he]
      · have he := hzU hxJ
        linarith only [hx.2, he]
    · intro hx
      exact ⟨hr (fun hi => hx (Or.inl hi)), hu (fun hj => hx (Or.inr hj))⟩
  have hcommonMass := hpair.common_neighbor_mass_bound hW hd hgap hell
  rw [measureReal_congr hcommon, hRmass] at hcommonMass
  have hT : 0 ≤ T := by
    dsimp only [T, gamma, h]
    nlinarith only [hcommonMass]
  have hphysical := S.neutral_atom_physical_adjacency r hW hd hgap hNr
  have hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), A p.1 p.2 = false := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hphysical,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI)] with p hp hx hy
    exact Bool.eq_false_iff.mpr (fun he => (hp hx).mp he hy)
  have hjoin : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict R), A p.1 p.2 = true := by
    filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
        Measure.restrict_le_self) hphysical,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hR)] with p hp hx hy
    exact (hp hx).mpr (fun he => hy (Or.inl he))
  have hsupport := FiniteCappedSamplingCost.independent_head_support_optimized A
    (PhysicalRepresentative.adjacency_symm W m) hA Y hY 3 hKb
    (Eventually.of_forall (fun p => PhysicalRepresentative.charge_symm W m p.1 p.2))
    (Eventually.of_forall (fun p hp =>
      PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2 hp))
    (PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic)
    I R hI hR (S.hfibers r.val r.property).2.1 hIR hind hjoin
  change C₀ ≤ (μ.real R) ^ 2 / 48 + Q / 2 - (12 / 25) * max (HI - μ.real R / 24) 0 ^ 2
    at hsupport
  rw [hRmass] at hsupport
  have henergy : 4 * (C₀ - Q / 2) =
      (1 + m) * (s - 2 * h) + 2 * m * v ^ 2 + (2 * s - 1) * T := by
    have heC : C₀ = c - a * b - a * HI - b * HP := by linarith only [hcharge]
    have heQ : Q = h - a ^ 2 - b ^ 2 := by linarith only [hmissing]
    rw [heC, heQ, hHI, hHP]
    dsimp only [s, v, T, gamma]
    ring
  have harg : (1 - m) * v - T - (1 - s) / 12 = 2 * (HI - (1 - s) / 24) := by
    rw [hHI]
    dsimp only [s, v, T]
    ring
  have hmax : max ((1 - m) * v - T - (1 - s) / 12) 0 =
      2 * max (HI - (1 - s) / 24) 0 := by
    rw [harg]
    by_cases hx : 0 ≤ HI - (1 - s) / 24
    · rw [max_eq_left hx, max_eq_left (mul_nonneg (by norm_num) hx)]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_right (by linarith only [le_of_not_ge hx])]
      ring
  refine ⟨hs, hv, hcircle, hT, ?_⟩
  change (1 + m) * (s - 2 * h) + 2 * m * v ^ 2 + (2 * s - 1) * T -
    (1 - s) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - s) / 12) 0 ^ 2 ≤ 0
  rw [hmax, ← henergy]
  nlinarith only [hsupport]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- TwoUniversalE2Scalar
section
noncomputable section
open Set
namespace Erdos1017.TwoUniversalE2Scalar
def width (q c : ℝ) : ℝ :=
  2 * (2 * c - LowerE2Scalar.multiplier q * LowerE2Scalar.missingMass q) /
    (1 - LowerE2Scalar.multiplier q)
def supportPolynomial (q s v T : ℝ) : ℝ :=
  (1 - LowerE2Scalar.multiplier q) * (s - 2 * LowerE2Scalar.missingMass q) -
    2 * LowerE2Scalar.multiplier q * v ^ 2 + (2 * s - 1) * T - (1 - s) ^ 2 / 12 +
      (12 / 25) *
        max ((1 + LowerE2Scalar.multiplier q) * v - T - (1 - s) / 12) 0 ^ 2
private def referenceRemainder (q : ℝ) : ℝ := 9 * q / (2 * LowerE2Scalar.denominator q)
private def referenceDifference (q : ℝ) : ℝ :=
  3 * q * (q + 2) / (2 * LowerE2Scalar.denominator q)
private def squareExpression (ell h s v T : ℝ) : ℝ :=
  (1 - ell) * (s - 2 * h) - 2 * ell * v ^ 2 + (2 * s - 1) * T -
    (1 - s) ^ 2 / 12 + (12 / 25) * ((1 + ell) * v - T - (1 - s) / 12) ^ 2
private def circleWeight (ell : ℝ) : ℝ := 2 * ell - 9 * (1 + ell) ^ 2 / 20
private def truncatedExpression (ell h s v T : ℝ) : ℝ :=
  (1 - ell) * (s - 2 * h) - 2 * ell * v ^ 2 + (2 * s - 1) * T -
    (1 - s) ^ 2 / 12 + (12 / 25) * max ((1 + ell) * v - T - (1 - s) / 12) 0 ^ 2
private theorem reference_circle {q : ℝ} (hq : 0 ≤ q) :
    (1 - referenceRemainder q) ^ 2 + referenceDifference q ^ 2 =
      2 * LowerE2Scalar.missingMass q := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  unfold referenceRemainder referenceDifference LowerE2Scalar.missingMass
  field_simp [hR]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem reference_difference {q : ℝ} (hq : 0 ≤ q) :
    (1 + LowerE2Scalar.multiplier q) * referenceDifference q =
      4 * referenceRemainder q / 3 := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold referenceRemainder referenceDifference LowerE2Scalar.multiplier
  field_simp [hR, hq2]
  ring
private theorem reference_width {q : ℝ} (hq : 0 ≤ q) :
    2 * LowerE2Scalar.gapFloor q =
      (1 - LowerE2Scalar.multiplier q) * (1 - referenceRemainder q) := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold referenceRemainder LowerE2Scalar.gapFloor LowerE2Scalar.multiplier
  field_simp [hR, hq2]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem reference_zero {q : ℝ} (hq : 0 ≤ q) :
    squareExpression (LowerE2Scalar.multiplier q) (LowerE2Scalar.missingMass q)
      (1 - referenceRemainder q) (referenceDifference q) 0 = 0 := by
  have hR := (LowerE2Scalar.denominator_pos hq).ne'
  have hq2 : q + 2 ≠ 0 := by linarith
  unfold squareExpression referenceRemainder referenceDifference
    LowerE2Scalar.multiplier LowerE2Scalar.missingMass
  field_simp [hR, hq2]
  simp only [LowerE2Scalar.denominator]
  ring
private theorem squareExpression_sos (ell r v₀ h s v T : ℝ) (hm : 0 < 1 + ell)
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h) :
    squareExpression ell h s v T - circleWeight ell * (2 * h - s ^ 2 - v ^ 2) =
      squareExpression ell h (1 - r) v₀ 0 +
        (4 * r / 15 + 2 * circleWeight ell * (1 - r)) * (s - (1 - r)) +
        (2 - 16 * r / 5) * T + ((1 - ell) * (s - (1 - r)) - T) +
        (3 / 100) * ((1 + ell) * (v₀ - v) - (4 / 3) * (s - (1 - r))) ^ 2 +
        (circleWeight ell - 2 / 15) * (s - (1 - r)) ^ 2 + (12 / 25) * T ^ 2 +
        (24 / 25) * (1 + ell) * T * (v₀ - v) + (48 / 25) * (s - (1 - r)) * T := by
  have hv : v₀ = 4 * r / (3 * (1 + ell)) := by
    apply (eq_div_iff (by positivity : 3 * (1 + ell) ≠ 0)).mpr
    nlinarith only [hv₀]
  have he : h = ((1 - r) ^ 2 + v₀ ^ 2) / 2 := by linarith only [hh]
  rw [he, hv]
  unfold squareExpression circleWeight
  field_simp [hm.ne']
  ring
private theorem circleWeight_lower {ell : ℝ} (hell : ell ∈ Icc (9 / 11 : ℝ) 1) :
    2 / 15 ≤ circleWeight ell := by
  have hp : 0 ≤ (ell - 9 / 11) * (2 - 9 * (ell + 31 / 11) / 20) :=
    mul_nonneg (sub_nonneg.mpr hell.1) (by linarith only [hell.2])
  unfold circleWeight
  nlinarith only [hp]
private theorem squareExpression_strict_lower (ell r v₀ h s v T : ℝ)
    (hell : ell ∈ Icc (9 / 11 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) (1 / 2))
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h)
    (hbase : squareExpression ell h (1 - r) v₀ 0 = 0)
    (hs : 1 - r < s) (hvv : v ≤ v₀) (hT : 0 ≤ T)
    (hupper : T ≤ (1 - ell) * (s - (1 - r))) :
    0 < squareExpression ell h s v T - circleWeight ell * (2 * h - s ^ 2 - v ^ 2) := by
  have hm : 0 < 1 + ell := by linarith only [hell.1]
  have hweight := circleWeight_lower hell
  have hweight0 : 0 ≤ circleWeight ell := by linarith only [hweight]
  have hweight' : 0 ≤ circleWeight ell - 2 / 15 := sub_nonneg.mpr hweight
  have hr' : 0 ≤ 1 - r := by linarith only [hr.2]
  have hs' : 0 ≤ s - (1 - r) := (sub_pos.mpr hs).le
  have hv' : 0 ≤ v₀ - v := sub_nonneg.mpr hvv
  have hfirst : 0 < (4 * r / 15 + 2 * circleWeight ell * (1 - r)) * (s - (1 - r)) := by
    apply mul_pos _ (sub_pos.mpr hs)
    have hprod : 0 ≤ 2 * circleWeight ell * (1 - r) := by positivity
    linarith only [hr.1, hprod]
  have hsecond : 0 ≤ (2 - 16 * r / 5) * T :=
    mul_nonneg (by linarith only [hr.2]) hT
  have hgap : 0 ≤ (1 - ell) * (s - (1 - r)) - T := sub_nonneg.mpr hupper
  have hsq : 0 ≤ (3 / 100 : ℝ) *
      ((1 + ell) * (v₀ - v) - (4 / 3) * (s - (1 - r))) ^ 2 := by positivity
  have hsq' : 0 ≤ (circleWeight ell - 2 / 15) * (s - (1 - r)) ^ 2 := by positivity
  have hT₂ : 0 ≤ (12 / 25 : ℝ) * T ^ 2 := by positivity
  have hcross : 0 ≤ (24 / 25 : ℝ) * (1 + ell) * T * (v₀ - v) := by positivity
  have hcross' : 0 ≤ (48 / 25 : ℝ) * (s - (1 - r)) * T := by positivity
  rw [squareExpression_sos ell r v₀ h s v T hm hv₀ hh, hbase]
  linarith only [hfirst, hsecond, hgap, hsq, hsq', hT₂, hcross, hcross']
private theorem truncatedExpression_pos (ell r v₀ h s v T : ℝ)
    (hell : ell ∈ Icc (9 / 11 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) (1 / 2))
    (hv₀ : (1 + ell) * v₀ = 4 * r / 3)
    (hh : (1 - r) ^ 2 + v₀ ^ 2 = 2 * h)
    (hbase : squareExpression ell h (1 - r) v₀ 0 = 0)
    (hs : 1 - r < s) (hs1 : s < 1) (hv : 0 ≤ v)
    (hcircle : s ^ 2 + v ^ 2 ≤ 2 * h) (hT : 0 ≤ T)
    (hupper : T ≤ (1 - ell) * (s - (1 - r))) :
    0 < truncatedExpression ell h s v T := by
  have hm : 0 < 1 + ell := by linarith only [hell.1]
  have hweight := circleWeight_lower hell
  have hweight0 : 0 ≤ circleWeight ell := by linarith only [hweight]
  have hcircle' : 0 ≤ 2 * h - s ^ 2 - v ^ 2 := by linarith only [hcircle]
  have hslack : 0 ≤ circleWeight ell * (2 * h - s ^ 2 - v ^ 2) := by positivity
  have hvpos : 0 < v₀ := (mul_pos_iff_of_pos_left hm).mp (by linarith only [hv₀, hr.1])
  by_cases hactive : 0 ≤ (1 + ell) * v - T - (1 - s) / 12
  · have hvv : v ≤ v₀ := by
      have hsquare : (1 - r) ^ 2 ≤ s ^ 2 := by
        simpa only [pow_two] using
          mul_self_le_mul_self (by linarith only [hr.2] : 0 ≤ 1 - r) hs.le
      nlinarith only [hh, hcircle, hsquare, hv, hvpos]
    have hpos := squareExpression_strict_lower ell r v₀ h s v T hell hr hv₀ hh
      hbase hs hvv hT hupper
    have he : truncatedExpression ell h s v T = squareExpression ell h s v T := by
      unfold truncatedExpression squareExpression
      rw [max_eq_left hactive]
    rw [he]
    linarith only [hpos, hslack]
  · let v₁ := (T + (1 - s) / 12) / (1 + ell)
    have hv₁ : (1 + ell) * v₁ = T + (1 - s) / 12 := by
      dsimp only [v₁]
      exact mul_div_cancel₀ _ hm.ne'
    have hvv₁ : v ≤ v₁ := by
      apply (le_div_iff₀ hm).mpr
      nlinarith only [le_of_not_ge hactive]
    have hsmallT : T ≤ s - (1 - r) := by
      have hp := mul_le_mul_of_nonneg_right
        (show 1 - ell ≤ 1 by linarith only [hell.1]) (sub_pos.mpr hs).le
      linarith only [hupper, hp]
    have hv₁v : v₁ ≤ v₀ := by
      apply (div_le_iff₀ hm).mpr
      nlinarith only [hv₀, hsmallT, hs1, hr.1]
    have hpos := squareExpression_strict_lower ell r v₀ h s v₁ T hell hr hv₀ hh
      hbase hs hv₁v hT hupper
    have hzero : (1 + ell) * v₁ - T - (1 - s) / 12 = 0 := by
      linarith only [hv₁]
    have he : truncatedExpression ell h s v T -
        circleWeight ell * (2 * h - s ^ 2 - v ^ 2) =
      squareExpression ell h s v₁ T - circleWeight ell * (2 * h - s ^ 2 - v₁ ^ 2) +
        (9 / 20) * (1 + ell) ^ 2 * (v₁ ^ 2 - v ^ 2) := by
      unfold truncatedExpression squareExpression
      rw [max_eq_right (le_of_not_ge hactive), hzero]
      unfold circleWeight
      ring
    have hremaining : 0 ≤ (9 / 20 : ℝ) * (1 + ell) ^ 2 * (v₁ ^ 2 - v ^ 2) := by
      have hsq : v ^ 2 ≤ v₁ ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self hv hvv₁
      have hd : 0 ≤ v₁ ^ 2 - v ^ 2 := sub_nonneg.mpr hsq
      positivity
    linarith only [he, hpos, hslack, hremaining]
theorem supportPolynomial_pos_of_twoHeadValue_lt {q c s v T : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hs : width q c ≤ s) (hs1 : s < 1) (hv : 0 ≤ v)
    (hcircle : s ^ 2 + v ^ 2 ≤ 2 * LowerE2Scalar.missingMass q)
    (hT : T = (1 - LowerE2Scalar.multiplier q) * (s - width q c)) :
    0 < supportPolynomial q s v T := by
  have hR := LowerE2Scalar.denominator_pos hq.1.le
  have hq2 : 0 < 2 + q := by linarith only [hq.1]
  have hell : LowerE2Scalar.multiplier q ∈ Icc (9 / 11 : ℝ) 1 := by
    unfold LowerE2Scalar.multiplier
    constructor
    · apply (le_div_iff₀ hq2).mpr
      linarith only [hq.2]
    · apply (div_le_one hq2).mpr
      linarith only [hq.1]
  have hdelta : 0 < 1 - LowerE2Scalar.multiplier q := by
    unfold LowerE2Scalar.multiplier
    have he : (2 - q) / (2 + q) < 1 := (div_lt_one hq2).mpr (by linarith only [hq.1])
    linarith only [he]
  have hr : referenceRemainder q ∈ Ioc (0 : ℝ) (1 / 2) := by
    unfold referenceRemainder
    constructor
    · exact div_pos (by linarith only [hq.1]) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2 * LowerE2Scalar.denominator q)).mpr
      unfold LowerE2Scalar.denominator
      nlinarith only [sq_nonneg (q - 1)]
  have hw : 1 - referenceRemainder q < width q c := by
    unfold width
    apply (lt_div_iff₀ hdelta).mpr
    have hreference := reference_width hq.1.le
    have hvalue := LowerE2Scalar.gapFloor_eq_twoHeadValue hq.1.le
    nlinarith only [hc, hreference, hvalue]
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact mul_nonneg hdelta.le (sub_nonneg.mpr hs)
  have hupper : T ≤ (1 - LowerE2Scalar.multiplier q) *
      (s - (1 - referenceRemainder q)) := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left (by linarith only [hw]) hdelta.le
  change 0 < truncatedExpression (LowerE2Scalar.multiplier q)
    (LowerE2Scalar.missingMass q) s v T
  exact truncatedExpression_pos _ _ _ _ _ _ _ hell hr (reference_difference hq.1.le)
    (reference_circle hq.1.le) (reference_zero hq.1.le) (hw.trans_le hs) hs1 hv hcircle hT0 hupper
theorem supportPolynomial_pos {q c s v T : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hc : benchmark ((1 - LowerE2Scalar.missingMass q) / 2) < c)
    (hs : width q c ≤ s) (hs1 : s < 1) (hv : 0 ≤ v)
    (hcircle : s ^ 2 + v ^ 2 ≤ 2 * LowerE2Scalar.missingMass q)
    (hT : T = (1 - LowerE2Scalar.multiplier q) * (s - width q c)) :
    0 < supportPolynomial q s v T := by
  rw [Benchmark.benchmark_e2_q hq] at hc
  exact supportPolynomial_pos_of_twoHeadValue_lt hq hc hs hs1 hv hcircle hT
end Erdos1017.TwoUniversalE2Scalar
end
end
-- SelectedTwoUniversalE2
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
open scoped Classical
private theorem no_ordered_two_universal_e2 {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c) (hm : m = -LowerE2Scalar.multiplier q) (hell : -m < 1)
    (hNr : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hNu : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, x ∈ S.N)
    (horder : μ.real {x | S.ρ x = u.val} ≤ μ.real {x | S.ρ x = r.val}) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  let s := μ.real {x | S.ρ x = r.val} + μ.real {x | S.ρ x = u.val}
  let v := μ.real {x | S.ρ x = r.val} - μ.real {x | S.ρ x = u.val}
  let T := (1 + m) * s - 2 * (2 * c + m * (1 - 2 * d))
  have hgeometry := hpair.two_universal_support_geometry hW hd hgap hell hNr hNu horder
  change s < 1 ∧ 0 ≤ v ∧ s ^ 2 + v ^ 2 ≤ 2 * (1 - 2 * d) ∧ 0 ≤ T ∧
    (1 + m) * (s - 2 * (1 - 2 * d)) + 2 * m * v ^ 2 + (2 * s - 1) * T -
      (1 - s) ^ 2 / 12 + (12 / 25) * max ((1 - m) * v - T - (1 - s) / 12) 0 ^ 2 ≤ 0
    at hgeometry
  obtain ⟨hs1, hv, hcircle, hT, hupper⟩ := hgeometry
  have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by
    rw [hdq]
    ring
  have hdelta : 0 < 1 - LowerE2Scalar.multiplier q := by
    rw [hm, neg_neg] at hell
    linarith
  have hcorrelation : T = (1 - LowerE2Scalar.multiplier q) *
      (s - TwoUniversalE2Scalar.width q c) := by
    dsimp only [T]
    rw [hm, hmissing]
    unfold TwoUniversalE2Scalar.width
    field_simp [hdelta.ne']
    ring
  have hs : TwoUniversalE2Scalar.width q c ≤ s := by
    rw [hcorrelation] at hT
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hdelta).mp hT)
  have hc : benchmark ((1 - LowerE2Scalar.missingMass q) / 2) < c := by
    simpa only [hdq] using hgap
  rw [hmissing] at hcircle
  have hpositive := TwoUniversalE2Scalar.supportPolynomial_pos hq hc hs hs1 hv hcircle
    hcorrelation
  have hnonpositive : TwoUniversalE2Scalar.supportPolynomial q s v T ≤ 0 := by
    unfold TwoUniversalE2Scalar.supportPolynomial
    rw [hm, hmissing] at hupper
    have harg : (1 - -LowerE2Scalar.multiplier q) * v - T - (1 - s) / 12 =
        (1 + LowerE2Scalar.multiplier q) * v - T - (1 - s) / 12 := by ring
    rw [harg] at hupper
    nlinarith only [hupper]
  exact (not_lt_of_ge hnonpositive) hpositive
theorem IsSaturatedAtomPair.not_both_neutral_e2
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hNr : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hNu : ∀ᵐ x ∂μ.restrict {x | S.ρ x = u.val}, x ∈ S.N) : False := by
  obtain ⟨hm, hell, _⟩ := hW.e2_gamma_floor hq hdq hgap hglobal
  rcases le_total (μ.real {x | S.ρ x = u.val}) (μ.real {x | S.ρ x = r.val}) with horder | horder
  · exact no_ordered_two_universal_e2 hpair hW hq hdq hgap hm hell.2 hNr hNu horder
  · exact no_ordered_two_universal_e2 (IsSaturatedAtomPair.symm hpair)
      hW hq hdq hgap hm hell.2 hNu hNr horder
theorem IsSaturatedAtomPair.not_both_universal_e2
    {S : SelectedHighLowStructure W m} {r u : S.I}
    (hpair : S.IsSaturatedAtomPair r u) (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = r.val then 0 else 1)
    (hu : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = u.val →
      adjacencyKernel W p.1 p.2 = if S.ρ p.2 = u.val then 0 else 1) : False := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    exact Benchmark.e2_density_mem hq
  exact hpair.not_both_neutral_e2 hW hq hdq hgap hglobal
    (S.universal_atom_neutral r hW hd hgap hr) (S.universal_atom_neutral u hW hd hgap hu)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
