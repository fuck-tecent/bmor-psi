import Conjectures.Erdos.P1017.Part051

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedPrivatePositiveStars
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
private theorem PrivatePhysicalPrimal.ae_triangle_exposure
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ v ∂P.laws 3, ∀ e : Equiv.Perm (Fin 3), S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1))) := by
  have : IsFiniteMeasure (P.laws 3) := P.finite 3
  have hdemand : PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ a b : Fin 3, a ≠ b →
      (P.laws 3).map (fun v => (v a, v b)) ≪ μ.prod μ := by
    intro a b hab
    exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 3 ⟨(a, b), hab⟩).trans hdemand
  exact S.ae_permuted_private_triangle_exposure i p P.distinct_roots hW hd hgap
    hpeak hhigh hprivate hA hell hmargin (P.laws 3) hpairs
    (P.feasible.2.2.1 3) (P.tight_physical 3)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem orderRootLeaves_three_eq_zero_of_private_exposure
    (P : S.PrivatePhysicalPrimal i p c) (B : Set Ω) (hB : MeasurableSet B)
    (hbad : ∀ x ∈ B, S.rootChargeRow i x ≤ 0 ∨
      (x ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) ∧
        S.rootChargeRow i x ≤ 1 + m))
    (htriangle : ∀ᵐ v ∂P.laws 3, ∀ e : Equiv.Perm (Fin 3),
      S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1)))) :
    PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
      {x | S.ρ x = i.val} B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ab _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hperm : ∀ a b : Fin 3, a ≠ b →
      ∃ e : Equiv.Perm (Fin 3), e 0 = a ∧ e 1 = b := by decide
  filter_upwards [htriangle] with v hv hab
  obtain ⟨e, he0, he1⟩ := hperm ab.val.1 ab.val.2 ab.property
  have hs := hv e (by simpa only [he0, Set.mem_ofPred_eq] using hab.2)
  simp only [he1] at hs
  rcases hbad (v ab.val.2) hab.1 with hb | ⟨hk, hb⟩
  · exact (not_lt_of_ge hb) hs.1
  · exact (not_lt_of_ge hb) (hs.2 hk)
theorem PrivatePhysicalPrimal.ae_positive_private_stars
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m)) :
    (∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ),
      0 < S.rootChargeRow i x) ∧
    (∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
      1 + m < S.rootChargeRow i x) := by
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let V := (I ∪ Pset)ᶜ
  let K := V \ S.rootNeighborhood p
  let B := V ∩ {x | S.rootChargeRow i x ≤ 0}
  let C := K ∩ {x | S.rootChargeRow i x ≤ 1 + m}
  have hV : MeasurableSet V :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl
  have hK : MeasurableSet K := hV.diff (S.measurableSet_rootNeighborhood p)
  have hB : MeasurableSet B := hV.inter
    (measurableSet_le (S.measurable_rootChargeRow i) measurable_const)
  have hC : MeasurableSet C := hK.inter
    (measurableSet_le (S.measurable_rootChargeRow i) measurable_const)
  have htriangle := P.ae_triangle_exposure hW hd hgap hpeak hhigh hprivate hA hell hmargin
  have hcoef : 0 < 3 * μ.real I + μ.real Pset - 1 := by
    have hp : 0 ≤ μ.real Pset := measureReal_nonneg
    linarith only [hA, hp]
  have hnull (E : Set Ω) (hE : MeasurableSet E) (hEV : E ⊆ V)
      (hbad : ∀ x ∈ E, S.rootChargeRow i x ≤ 0 ∨
        (x ∈ K ∧ S.rootChargeRow i x ≤ 1 + m)) : μ E = 0 := by
    have hroot : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I E = 0 :=
      orderRootLeaves_three_eq_zero_of_private_exposure P E hE hbad htriangle
    have hinc := P.private_root_incidence_bound hW hd hgap hell.2 hhigh E hE hEV
    have hroot' : PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
        {x | S.ρ x = i.val} E = 0 := by simpa only [I] using hroot
    have hrootReal : (PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
        {x | S.ρ x = i.val}).real E = 0 := by
      simp only [Measure.real_def, hroot', ENNReal.toReal_zero]
    rw [hrootReal] at hinc
    have hnonneg : 0 ≤ μ.real E := measureReal_nonneg
    have hzero : μ.real E = 0 := by
      have hle : μ.real E ≤ 0 := by nlinarith only [hinc, hcoef, hnonneg]
      exact le_antisymm hle hnonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp hzero
  have hBzero : μ B = 0 := hnull B hB inter_subset_left (by
    intro x hx
    exact Or.inl hx.2)
  have hCzero : μ C = 0 := hnull C hC (Set.Subset.trans inter_subset_left sdiff_subset) (by
    intro x hx
    exact Or.inr ⟨hx.1, hx.2⟩)
  constructor
  · apply (ae_restrict_iff' hV).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBzero] with x hx hVx
    exact lt_of_not_ge (fun h => hx ⟨hVx, h⟩)
  · apply (ae_restrict_iff' hK).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hCzero] with x hx hKx
    exact lt_of_not_ge (fun h => hx ⟨hKx, h⟩)
private theorem ae_rootChargeRow_eq_shifted_row_plus
    (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y =
      r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ir →
      PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow r q.2 ∧
      PhysicalRepresentative.charge W m q.1 q.2 = chargeKernel W q.1 q.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with q hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
theorem PrivatePhysicalPrimal.private_hole_exposure_gt_mass
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m)) :
    μ.real (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) <
      ∫ x in (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
          (i.val : Ω → ℝ) x ∂μ := by
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let V := (I ∪ Pset)ᶜ
  let K := V \ S.rootNeighborhood p
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union
      (S.hfibers p.val p.property).1).compl.diff
        (S.measurableSet_rootNeighborhood p)
  have hKpos : 0 < μ K := S.private_hole_measure_pos i p P.distinct_roots
    hW hd hgap hprivate
  have hstars := P.ae_positive_private_stars hW hd hgap hpeak hhigh
    hprivate hA hell hmargin
  have hV : ∀ᵐ x ∂μ, x ∈ V ↔ x ∈ S.rootNeighborhood i := by
    filter_upwards [S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate]
      with x hx
    simpa only [V, I, Pset, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
      not_or] using hx.symm
  have hrow : ∀ᵐ x ∂μ.restrict K,
      S.rootChargeRow i x = i.val x + m := by
    filter_upwards [ae_restrict_of_ae (S.ae_rootChargeRow_eq_shifted_row_plus i hW hd hgap),
      ae_restrict_of_ae hV,
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff i), ae_restrict_mem hK]
      with x hr hVx hN hx
    have hpos : 0 < i.val x := hN.mp (hVx.mp hx.1)
    simpa only [ite_eq_left hpos, mul_one] using hr
  have hgt : ∀ᵐ x ∂μ.restrict K, 1 < i.val x := by
    filter_upwards [hstars.2, hrow] with x hs hr
    linarith only [hs, hr]
  have hmem : Integrable (fun x => i.val x - 1) (μ.restrict K) := by
    exact ((Lp.memLp i.val).integrable (by norm_num)).restrict.sub (integrable_const _)
  have hpos : 0 < ∫ x in K, (i.val x - 1) ∂μ := by
    have hnonneg : ∀ᵐ x ∂μ.restrict K, 0 ≤ i.val x - 1 :=
      hgt.mono (fun _ hx => le_of_lt (by linarith only [hx]))
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hmem]
    have hsupport : Function.support (fun x => i.val x - 1) =ᵐ[μ.restrict K] Set.univ :=
      hgt.mono (fun x hx => by
        change (i.val x - 1 ≠ 0) ↔ True

        constructor
        · intro _
          trivial
        · intro _
          linarith only [hx])
    rw [measure_congr hsupport]
    simpa [Measure.restrict_apply hK] using hKpos
  have hfi : Integrable (fun x => i.val x) (μ.restrict K) :=
    ((Lp.memLp i.val).integrable (by norm_num)).restrict
  rw [integral_sub hfi (integrable_const _), setIntegral_const, smul_eq_mul,
    mul_one] at hpos
  simpa only [sub_pos, K, V, I, Pset] using hpos
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2PrivateExposure
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem triangle_integral_le_private_cover
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ)
    (hbound : ∀ p, |Y p| ≤ B)
    (ell ν : ℝ) (v : Fin 3 → Ω) (C : Set Ω) (hC : MeasurableSet C)
    (hmean : ∀ i : Fin 3, (∫ z, Y (z, v i) +
      ell * (if G (z, v i) then 1 else 0) ∂μ) = ν)
    (hinsertion : ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) +
          (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
          TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
            (Y (v 0, v 1) + Y (v 1, v 2))
            (Y (v 0, v 2) + Y (v 1, v 2))
            (G (z, v 0)) (G (z, v 1)) (G (z, v 2)))
    (hcover : ∀ᵐ z ∂μ,
      TriangleInsertion.majorant ell
        (Y (v 0, v 1) + Y (v 0, v 2))
        (Y (v 0, v 1) + Y (v 1, v 2))
        (Y (v 0, v 2) + Y (v 1, v 2))
        (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) ≤
          C.indicator (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
            {z | G (z, v 1) = false}.indicator
              (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
            {z | G (z, v 2) = false}.indicator
              (fun _ => 1 - ell - Y (v 0, v 1)) z) :
    3 * (ν - ell) ≤
      μ.real C * (Y (v 0, v 1) + Y (v 0, v 2) - ell) +
        μ.real {z | G (z, v 1) = false} *
          max (1 - ell - Y (v 0, v 2)) 0 +
        μ.real {z | G (z, v 2) = false} *
          (1 - ell - Y (v 0, v 1)) := by
  let F1 := {z | G (z, v 1) = false}
  let F2 := {z | G (z, v 2) = false}
  have hF1 : MeasurableSet F1 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  have hF2 : MeasurableSet F2 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  let L := fun z => Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
    ell * ((if G (z, v 0) then 0 else 1) +
      (if G (z, v 1) then 0 else 1) +
      (if G (z, v 2) then 0 else 1))
  let R := fun z => C.indicator
    (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
    F1.indicator (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
    F2.indicator (fun _ => 1 - ell - Y (v 0, v 1)) z
  have hle : L ≤ᵐ[μ] R := by
    filter_upwards [hinsertion, hcover] with z hi hc
    exact hi.trans hc
  let f := fun i : Fin 3 => fun z => Y (z, v i) +
    ell * (if G (z, v i) then 1 else 0)
  have hf (i : Fin 3) : Integrable (f i) μ := by
    have hy : Integrable (fun z => Y (z, v i)) μ := Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs] using hbound (z, v i)))
    have hg : Integrable (fun z => if G (z, v i) then (1 : ℝ) else 0) μ :=
      Integrable.of_bound
        (Measurable.ite ((hG.comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall (fun z => by cases G (z, v i) <;> norm_num))
    exact hy.add (hg.const_mul ell)
  have hL : L = fun z => f 0 z + f 1 z + f 2 z - 3 * ell := by
    funext z
    cases h0 : G (z, v 0) <;> cases h1 : G (z, v 1) <;>
      cases h2 : G (z, v 2) <;>
      simp [L, f, h0, h1, h2] <;> ring
  have hiL : Integrable L μ := by
    rw [hL]
    exact (((hf 0).add (hf 1)).add (hf 2)).sub (integrable_const (3 * ell))
  have hmeanL : (∫ z, L z ∂μ) = 3 * (ν - ell) := by
    rw [hL, integral_sub, integral_add, integral_add]
    change (∫ z, f 0 z ∂μ) + (∫ z, f 1 z ∂μ) +
      (∫ z, f 2 z ∂μ) - _ = _
    rw [show (∫ z, f 0 z ∂μ) = ν from hmean 0,
      show (∫ z, f 1 z ∂μ) = ν from hmean 1,
      show (∫ z, f 2 z ∂μ) = ν from hmean 2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
    all_goals first
      | exact integrable_const _
      | exact hf 0
      | exact hf 1
      | exact hf 2
      | exact (hf 0).add (hf 1)
      | exact ((hf 0).add (hf 1)).add (hf 2)
  have hi0 : Integrable (C.indicator
      (fun _ : Ω => Y (v 0, v 1) + Y (v 0, v 2) - ell)) μ :=
    (integrable_const _).indicator hC
  have hi1 : Integrable (F1.indicator
      (fun _ : Ω => max (1 - ell - Y (v 0, v 2)) 0)) μ :=
    (integrable_const _).indicator hF1
  have hi2 : Integrable (F2.indicator
      (fun _ : Ω => 1 - ell - Y (v 0, v 1))) μ :=
    (integrable_const _).indicator hF2
  have hiR : Integrable R μ := (hi0.add hi1).add hi2
  have hmeanR : (∫ z, R z ∂μ) =
      μ.real C * (Y (v 0, v 1) + Y (v 0, v 2) - ell) +
        μ.real F1 * max (1 - ell - Y (v 0, v 2)) 0 +
        μ.real F2 * (1 - ell - Y (v 0, v 1)) := by
    rw [show R = fun z => C.indicator
      (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
      F1.indicator (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
      F2.indicator (fun _ => 1 - ell - Y (v 0, v 1)) z from rfl,
      integral_add, integral_add,
      integral_indicator hC, integral_indicator hF1, integral_indicator hF2]
    simp only [setIntegral_const, smul_eq_mul]
    all_goals first
      | exact hi0
      | exact hi1
      | exact hi2
      | exact hi0.add hi1
  have hh := integral_mono_ae hiL hiR hle
  rw [hmeanL, hmeanR] at hh
  exact hh
private theorem private_NN_root_charge_pos
    (A b ell ν u v F1 F2 : ℝ)
    (hb : 0 ≤ b) (hsector : 1 < 3 * A + b)
    (hell : ell ∈ Ioo (1 / 2 : ℝ) 1)
    (hNN : (1 - ell) * (1 - A) < 3 * (ν - ell))
    (hv : v ≤ 1) (hF1 : F1 ≤ 1 - 2 * A - b)
    (hF2 : F2 ≤ 1 - 2 * A - b)
    (hint : 3 * (ν - ell) ≤
      (A + b) * (u + v - ell) +
        F1 * max (1 - ell - v) 0 + F2 * (1 - ell - u)) :
    0 < u := by
  by_contra hu
  have hu' : u ≤ 0 := le_of_not_gt hu
  have hR : 1 - 2 * A - b ≤ A + b := by linarith
  have hα : 0 ≤ A + b := by linarith
  have hc1 := mul_le_mul_of_nonneg_right hF1 (le_max_right (1 - ell - v) 0)
  have hc2 := mul_le_mul_of_nonneg_right hF2
    (show 0 ≤ 1 - ell - u by linarith [hell.2, hu'])
  have hcap := TriangleInsertion.private_NN_star_capacity hα hR
    (show 0 ≤ ell by linarith [hell.1]) hu' hv
  nlinarith
private theorem private_K_root_charge_gt
    (A ell ν u v F1 F2 : ℝ)
    (hA : 0 ≤ A) (hell : 0 ≤ ell)
    (hmargin : 2 * (1 - ell) * A < 3 * (ν - ell))
    (hv : v ≤ 1)
    (hF1 : F1 * max (1 - ell - v) 0 ≤
      A * max (1 - ell - v) 0)
    (hF2 : F2 * (1 - ell - u) ≤ A * (1 - ell - u))
    (hint : 3 * (ν - ell) ≤
      A * (u + v - ell) +
        F1 * max (1 - ell - v) 0 + F2 * (1 - ell - u)) :
    1 - ell < u := by
  by_contra hu
  have hu' : u ≤ 1 - ell := le_of_not_gt hu
  have hcap := TriangleInsertion.private_K_star_capacity
    (A := A) (ell := ell) (u := u) (v := v) hA hell hv
  nlinarith
private theorem majorant_le_private_second_K_cover
    (ell u v : ℝ) (b0 b1 b2 : Bool)
    (i p : Prop) [Decidable i] [Decidable p]
    (h0 : b0 = false ↔ i ∨ p)
    (hI1 : i → b1 = true) (hI2 : i → b2 = true)
    (hP2 : p → b2 = false)
    (hell : (1 / 2 : ℝ) ≤ ell) (hu : u ≤ 0) :
    TriangleInsertion.majorant ell (u + v) (1 - v) (1 - u) b0 b1 b2 ≤
      (if i then u + v - ell else 0) +
        (if b1 = false then max (1 - ell - v) 0 else 0) +
        (if b2 = false then 1 - ell - u else 0) := by
  by_cases hi : i
  · have hb0 := h0.mpr (Or.inl hi)
    simp [TriangleInsertion.majorant, hi, hb0, hI1 hi, hI2 hi]
  · by_cases hp : p
    · have hb0 := h0.mpr (Or.inr hp)
      have hb2 := hP2 hp
      cases b1 <;>
        simp [TriangleInsertion.majorant, hi, hb0, hb2] <;>
        linarith [le_max_right (1 - ell - v) 0]
    · have hb0 : b0 = true := by cases b0 <;> simp_all
      cases b1 <;> cases b2 <;>
        simp only [TriangleInsertion.majorant, hb0, hi,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          zero_add, add_zero] <;>
        linarith [le_max_left (1 - ell - v) 0,
          le_max_right (1 - ell - v) 0]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_all_pairs_private {n : ℕ} (τ : Measure (Fin n → Ω))
    (hpairs : ∀ a b, a ≠ b → τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (P : Ω × Ω → Prop) (hP : ∀ᵐ p ∂μ.prod μ, P p) :
    ∀ᵐ v ∂τ, ∀ a b, a ≠ b → P (v a, v b) := by
  simp only [ae_all_iff]
  intro a b hab
  exact ae_of_ae_map ((measurable_pi_apply a).prodMk
    (measurable_pi_apply b)).aemeasurable ((hpairs a b hab).ae_le hP)
omit [StandardBorelSpace Ω] [MeasurableEq Ω]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_all_coordinates_private {n : ℕ} (hn : 2 ≤ n)
    (τ : Measure (Fin n → Ω))
    (hpairs : ∀ a b, a ≠ b → τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (P : Ω → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ v ∂τ, ∀ a, P (v a) := by
  simp only [ae_all_iff]
  intro a
  exact ae_of_ae_map (measurable_pi_apply a).aemeasurable
    ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs
      μ hn τ hpairs a).ae_le hP)
private theorem ae_private_physical_columns
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ,
      (S.ρ x = i.val → ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m z x = false ↔
          S.ρ z = i.val ∨ S.ρ z = p.val) ∧
      (S.ρ x ≠ i.val ∧ S.ρ x ≠ p.val → ∀ᵐ z ∂μ,
        S.ρ z = i.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∈ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∉ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = false) := by
  have hroot : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      (PhysicalRepresentative.adjacency W m q.1 q.2 = false ↔
        S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val) := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)]
      with q hg hmem hi
    have he : PhysicalRepresentative.adjacency W m q.1 q.2 = true ↔
        S.ρ q.2 ≠ i.val ∧ S.ρ q.2 ≠ p.val := (hg hi).trans hmem
    constructor
    · intro hfalse
      by_contra hnot
      have hn : S.ρ q.2 ≠ i.val ∧ S.ρ q.2 ≠ p.val := by
        simpa only [not_or, not_not] using hnot
      have ht := he.mpr hn
      rw [hfalse] at ht
      contradiction
    · intro hor
      cases hh : PhysicalRepresentative.adjacency W m q.1 q.2 with
      | false => rfl
      | true =>
        have hn := he.mp hh
        exact False.elim (hor.elim hn.1 hn.2)
  have hsecond : ∀ᵐ q ∂μ.prod μ, S.ρ q.2 = p.val →
      (PhysicalRepresentative.adjacency W m q.2 q.1 = true ↔
        q.1 ∈ S.rootNeighborhood p) := by
    have hsw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_adjacency p hW hd hgap)
    filter_upwards [hsw] with q hq hp
    exact hq hp
  filter_upwards [Measure.ae_ae_of_ae_prod hroot,
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot),
    Measure.ae_ae_of_ae_prod hsecond] with x hr hi hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hi
    exact hr.mono (fun z hz => by
      have hh := hz hi
      rw [PhysicalRepresentative.adjacency_symm W m x z] at hh
      exact hh)
  · intro hx
    exact hi.mono (fun z hz hzI => by
      have hh := hz hzI
      change PhysicalRepresentative.adjacency W m z x = false ↔
        S.ρ x = i.val ∨ S.ρ x = p.val at hh
      cases hg : PhysicalRepresentative.adjacency W m z x with
      | false =>
        exact False.elim ((hh.mp hg).elim hx.1 hx.2)
      | true => rfl)
  · intro hx
    exact hp.mono (fun z hz hpz => (hz hpz).mpr hx)
  · intro hnot
    exact hp.mono (fun z hz hpz => by
      cases he : PhysicalRepresentative.adjacency W m z x with
      | false => rfl
      | true => exact False.elim (hnot ((hz hpz).mp he)))
private theorem ae_private_physical_vertex_data
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ,
      (∫ z, PhysicalRepresentative.charge W m z x +
        (-m) * (if PhysicalRepresentative.adjacency W m z x then 1 else 0) ∂μ) =
          2 * (c - m * d) ∧
      (S.ρ x = i.val → ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m z x = false ↔
          S.ρ z = i.val ∨ S.ρ z = p.val) ∧
      (S.ρ x ≠ i.val ∧ S.ρ x ≠ p.val → ∀ᵐ z ∂μ,
        S.ρ z = i.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∈ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∉ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = false) ∧
      (x ∈ (({z | S.ρ z = i.val} ∪ {z | S.ρ z = p.val})ᶜ ∩
        S.rootNeighborhood p) →
        μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
          1 - 2 * μ.real {z | S.ρ z = i.val} -
            μ.real {z | S.ρ z = p.val}) ∧
      (x ∈ (({z | S.ρ z = i.val} ∪ {z | S.ρ z = p.val})ᶜ \
        S.rootNeighborhood p) → x ∉ S.D →
        μ.real {z | PhysicalRepresentative.adjacency W m x z = false} <
          μ.real {z | S.ρ z = i.val}) := by
  filter_upwards [S.ae_physical_shifted_column_stationary hW hd hgap,
    S.ae_private_physical_columns i p hW hd hgap hprivate,
    S.ae_private_neighbor_missing_capacity i p hip hW hd hgap hell hhigh hprivate,
    S.ae_private_hole_atomic_missing_lt_common_peak i p hip
      hW hd hgap hpeak hhigh hprivate] with x hmean hcolumns hN hK
  exact ⟨by
      convert hmean using 1
      congr 1
      funext z
      cases PhysicalRepresentative.adjacency W m z x <;> simp
      ring,
    hcolumns.1, hcolumns.2.1, hcolumns.2.2.1,
    hcolumns.2.2.2, hN, hK⟩
theorem ae_permuted_private_triangle_exposure_sector
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hsector : 1 < 3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m))
    (hNNmargin : (1 + m) * (1 - μ.real {x | S.ρ x = i.val}) <
      3 * (2 * (c - m * d) + m))
    (τ : Measure (Fin 3 → Ω)) [IsFiniteMeasure τ]
    (hpairs : ∀ a b : Fin 3, a ≠ b →
      τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂τ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂τ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂τ, ∀ e : Equiv.Perm (Fin 3), S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1))) := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let V := Eᶜ
  let N := V ∩ S.rootNeighborhood p
  let K := V \ S.rootNeighborhood p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hdis : Disjoint I P :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hip (Subtype.ext (hx.symm.trans hy)))
  have hEreal : μ.real E = μ.real I + μ.real P := by
    exact measureReal_union hdis hP
  have htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro n _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic n] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hins := PhysicalTriangleExposure.ae_insertion_le_majorant_permutations G
    (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) Y
    (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_symm W m) 3 (by norm_num)
    (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
    (fun q => (PhysicalRepresentative.charge_mem_Icc W m q.1 q.2).2)
    (fun q => PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2)
    htest (-m) τ hpairs hclique htight
  have hvertex := S.ae_private_physical_vertex_data i p hip hW hd hgap
    hpeak hhigh hprivate hell.2
  have hcoords := ae_all_coordinates_private (by norm_num : 2 ≤ 3)
    τ hpairs _ hvertex
  have hrootPairs := ae_all_pairs_private τ hpairs _
    (S.ae_root_adjacency i hW hd hgap)
  have hchargePairs := ae_all_pairs_private τ hpairs _
    (S.ae_root_charge i hW hd hgap)
  have hVevent := ae_all_coordinates_private (by norm_num : 2 ≤ 3)
    τ hpairs _ (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)
  have hdiff := S.ae_permuted_diffuse_triangle_star_le hW hd hgap
    τ hpairs hclique htight
  filter_upwards [hins, hcoords, hrootPairs, hchargePairs, hVevent, hdiff,
    hclique, htight] with v hi hc hr hY hV hdif hv ht e hv0
  have he01 : e 0 ≠ e 1 :=
    fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have he02 : e 0 ≠ e 2 :=
    fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have hv1 : v (e 1) ∈ V := by
    have hn := (hr (e 0) (e 1) he01 hv0).mp (hv _ _ he01)
    simpa [V, E, I, P, not_or] using (hV (e 1)).mp hn
  have hv2 : v (e 2) ∈ V := by
    have hn := (hr (e 0) (e 2) he02 hv0).mp (hv _ _ he02)
    simpa [V, E, I, P, not_or] using (hV (e 2)).mp hn
  have hv1' : S.ρ (v (e 1)) ≠ i.val ∧ S.ρ (v (e 1)) ≠ p.val := by
    simpa [V, E, I, P, not_or] using hv1
  have hv2' : S.ρ (v (e 2)) ≠ i.val ∧ S.ρ (v (e 2)) ≠ p.val := by
    simpa [V, E, I, P, not_or] using hv2
  have hold : Y (v (e 0), v (e 1)) +
      Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) = 1 := by
    have ht' := (PhysicalTriangleExposure.charge_comp_equiv Y v e).trans ht
    have he : (fun j => v (e j)) = ![v (e 0), v (e 1), v (e 2)] := by
      funext j
      fin_cases j <;> rfl
    rw [he, PhysicalTriangleExposure.charge_three Y
      (PhysicalRepresentative.charge_symm W m)] at ht'
    exact ht'
  have hmean (j : Fin 3) :
      (∫ z, Y (z, v (e j)) +
        (-m) * (if G (z, v (e j)) then 1 else 0) ∂μ) =
          2 * (c - m * d) := (hc (e j)).1
  have hstar1D : v (e 1) ∈ S.D →
      Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) ≤ -m := by
    intro hD
    have hh := hdif ((Equiv.swap 0 1).trans e) hD
    change Y (v (e 1), v (e 0)) + Y (v (e 1), v (e 2)) ≤ -m at hh
    rw [show Y (v (e 1), v (e 0)) = Y (v (e 0), v (e 1)) from
      PhysicalRepresentative.charge_symm W m _ _] at hh
    exact hh
  have hstar2D : v (e 2) ∈ S.D →
      Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) ≤ -m := by
    intro hD
    have hh := hdif ((Equiv.swap 0 2).trans e) hD
    change Y (v (e 2), v (e 1)) + Y (v (e 2), v (e 0)) ≤ -m at hh
    rw [show Y (v (e 2), v (e 1)) = Y (v (e 1), v (e 2)) from
      PhysicalRepresentative.charge_symm W m _ _,
      show Y (v (e 2), v (e 0)) = Y (v (e 0), v (e 2)) from
      PhysicalRepresentative.charge_symm W m _ _] at hh
    linarith
  have hFsym (j : Fin 3) :
      μ.real {z | G (z, v (e j)) = false} =
        μ.real {z | PhysicalRepresentative.adjacency W m (v (e j)) z = false} := by
    congr 1
    ext z
    change (PhysicalRepresentative.adjacency W m z (v (e j)) = false) ↔
      (PhysicalRepresentative.adjacency W m (v (e j)) z = false)
    rw [PhysicalRepresentative.adjacency_symm W m z (v (e j))]
  have hFcap (j : Fin 3) (hvj : v (e j) ∈ V) (hnotD : v (e j) ∉ S.D) :
      μ.real {z | G (z, v (e j)) = false} ≤ μ.real I := by
    rw [hFsym]
    by_cases hn : v (e j) ∈ S.rootNeighborhood p
    · have hh := (hc (e j)).2.2.2.2.2.1 ⟨hvj, hn⟩
      linarith [hsector]
    · exact le_of_lt ((hc (e j)).2.2.2.2.2.2 ⟨hvj, hn⟩ hnotD)
  have hcoef1 :
      μ.real {z | G (z, v (e 1)) = false} *
          max (1 + m - Y (v (e 0), v (e 2))) 0 ≤
        μ.real I * max (1 + m - Y (v (e 0), v (e 2))) 0 := by
    by_cases hD : v (e 1) ∈ S.D
    · have hz : max (1 + m - Y (v (e 0), v (e 2))) 0 = 0 :=
        max_eq_right (by linarith [hold, hstar1D hD])
      simp only [hz, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hFcap 1 hv1 hD)
        (le_max_right _ _)
  have hcoef2 (hu : Y (v (e 0), v (e 1)) ≤ 1 + m) :
      μ.real {z | G (z, v (e 2)) = false} *
          (1 + m - Y (v (e 0), v (e 1))) ≤
        μ.real I * (1 + m - Y (v (e 0), v (e 1))) := by
    by_cases hD : v (e 2) ∈ S.D
    · have hz : 1 + m - Y (v (e 0), v (e 1)) = 0 := by
        linarith [hold, hstar2D hD]
      simp only [hz, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hFcap 2 hv2 hD) (by linarith)
  have hNN : v (e 1) ∈ N → v (e 2) ∈ N →
      0 < Y (v (e 0), v (e 1)) := by
    intro hN1 hN2
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 0 := le_of_not_gt hu
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          E.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 1)).2.2.2.1 hN1.2,
        (hc (e 2)).2.2.2.1 hN2.2] with z hroot hI1 hI2 hP1 hP2
      have hr : G (z, v (e 0)) = false ↔ z ∈ E := by
        simpa [G, E, I, P] using hroot
      have hleaf1 : z ∈ E → G (z, v (e 1)) = true := by
        rintro (hzI | hzP)
        · exact hI1 hzI
        · exact hP1 hzP
      have hleaf2 : z ∈ E → G (z, v (e 2)) = true := by
        rintro (hzI | hzP)
        · exact hI2 hzI
        · exact hP2 hzP
      have hh := TriangleInsertion.majorant_le_universal_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ E) hr hleaf1 hleaf2 (by linarith [hell.1]) hu'
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) E hE hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hF1 := (hc (e 1)).2.2.2.2.2.1 hN1
    have hF2 := (hc (e 2)).2.2.2.2.2.1 hN2
    have hF1' : μ.real {z | G (z, v (e 1)) = false} ≤
        1 - 2 * μ.real I - μ.real P := by
      convert hF1 using 1
      congr 1
      ext z
      change (PhysicalRepresentative.adjacency W m z (v (e 1)) = false) ↔
        (PhysicalRepresentative.adjacency W m (v (e 1)) z = false)
      rw [PhysicalRepresentative.adjacency_symm W m z (v (e 1))]
    have hF2' : μ.real {z | G (z, v (e 2)) = false} ≤
        1 - 2 * μ.real I - μ.real P := by
      convert hF2 using 1
      congr 1
      ext z
      change (PhysicalRepresentative.adjacency W m z (v (e 2)) = false) ↔
        (PhysicalRepresentative.adjacency W m (v (e 2)) z = false)
      rw [PhysicalRepresentative.adjacency_symm W m z (v (e 2))]
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hb : 0 ≤ μ.real P := measureReal_nonneg
    have hh := private_NN_root_charge_pos (μ.real I) (μ.real P) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      hb hsector hell
      (by simpa only [sub_neg_eq_add] using hNNmargin)
      hv' hF1' hF2' (by
        rw [hEreal] at hint
        simpa only [sub_neg_eq_add] using hint)
    exact hu hh
  have hKfirst : v (e 1) ∈ K →
      1 + m < Y (v (e 0), v (e 1)) := by
    intro hK1
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 1 + m := le_of_not_gt hu
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          I.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 1)).2.2.2.2.1 hK1.2] with z hroot hI1 hI2 hP1
      have hr : G (z, v (e 0)) = false ↔ z ∈ I ∨ z ∈ P := by
        simpa [G, I, P] using hroot
      have hh := TriangleInsertion.majorant_le_private_K_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ I) (z ∈ P) hr hI1 hI2 hP1
        (by linarith [hell.1])
        (by simpa only [sub_neg_eq_add] using hu')
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) I hI hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hh := private_K_root_charge_gt (μ.real I) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      (measureReal_nonneg) (by linarith [hell.1])
      (by simpa only [sub_neg_eq_add] using hmargin)
      hv' (by simpa only [sub_neg_eq_add] using hcoef1)
      (by simpa only [sub_neg_eq_add] using hcoef2 hu')
      (by simpa only [sub_neg_eq_add] using hint)
    exact hu (by simpa only [sub_neg_eq_add] using hh)
  have hKsecond : v (e 2) ∈ K →
      0 < Y (v (e 0), v (e 1)) := by
    intro hK2
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 0 := le_of_not_gt hu
    have huδ : Y (v (e 0), v (e 1)) ≤ 1 + m := by
      linarith [hell.2]
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          I.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 2)).2.2.2.2.1 hK2.2] with z hroot hI1 hI2 hP2
      have hr : G (z, v (e 0)) = false ↔ z ∈ I ∨ z ∈ P := by
        simpa [G, I, P] using hroot
      have hh := majorant_le_private_second_K_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ I) (z ∈ P) hr hI1 hI2 hP2
        (by linarith [hell.1]) hu'
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) I hI hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hh := private_K_root_charge_gt (μ.real I) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      (measureReal_nonneg) (by linarith [hell.1])
      (by simpa only [sub_neg_eq_add] using hmargin)
      hv' (by simpa only [sub_neg_eq_add] using hcoef1)
      (by simpa only [sub_neg_eq_add] using hcoef2 huδ)
      (by simpa only [sub_neg_eq_add] using hint)
    exact (not_lt_of_ge hu') (lt_of_le_of_lt (by linarith [hell.2]) hh)
  have hrow : Y (v (e 0), v (e 1)) = S.rootChargeRow i (v (e 1)) :=
    hY (e 0) (e 1) he01 hv0
  have hpositive : 0 < Y (v (e 0), v (e 1)) := by
    by_cases hk1 : v (e 1) ∈ K
    · exact lt_trans (by linarith [hell.2]) (hKfirst hk1)
    have hn1 : v (e 1) ∈ N := by
      refine ⟨hv1, ?_⟩
      by_contra hnot
      exact hk1 ⟨hv1, hnot⟩
    by_cases hk2 : v (e 2) ∈ K
    · exact hKsecond hk2
    have hn2 : v (e 2) ∈ N := by
      refine ⟨hv2, ?_⟩
      by_contra hnot
      exact hk2 ⟨hv2, hnot⟩
    exact hNN hn1 hn2
  rw [← hrow]
  refine ⟨hpositive, ?_⟩
  intro hk
  exact hKfirst hk
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2PrivateStars
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p : S.I} {c d : ℝ}
private theorem PrivatePhysicalPrimal.ae_triangle_exposure_sector
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hsector : 1 < 3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m))
    (hNNmargin : (1 + m) * (1 - μ.real {x | S.ρ x = i.val}) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ v ∂P.laws 3, ∀ e : Equiv.Perm (Fin 3), S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1))) := by
  have : IsFiniteMeasure (P.laws 3) := P.finite 3
  have hdemand : PhysicalPrimal.graphDemand μ
      {q | PhysicalRepresentative.adjacency W m q.1 q.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ a b : Fin 3, a ≠ b →
      (P.laws 3).map (fun v => (v a, v b)) ≪ μ.prod μ := by
    intro a b hab
    exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 3 ⟨(a, b), hab⟩).trans hdemand
  exact S.ae_permuted_private_triangle_exposure_sector i p P.distinct_roots hW hd hgap
    hpeak hhigh hprivate hsector hell hmargin hNNmargin (P.laws 3) hpairs
    (P.feasible.2.2.1 3) (P.tight_physical 3)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem orderRootLeaves_three_eq_zero_of_private_exposure_local2
    (P : S.PrivatePhysicalPrimal i p c) (B : Set Ω) (hB : MeasurableSet B)
    (hbad : ∀ x ∈ B, S.rootChargeRow i x ≤ 0 ∨
      (x ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) ∧
        S.rootChargeRow i x ≤ 1 + m))
    (htriangle : ∀ᵐ v ∂P.laws 3, ∀ e : Equiv.Perm (Fin 3),
      S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1)))) :
    PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
      {x | S.ρ x = i.val} B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ab _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have hperm : ∀ a b : Fin 3, a ≠ b →
      ∃ e : Equiv.Perm (Fin 3), e 0 = a ∧ e 1 = b := by decide
  filter_upwards [htriangle] with v hv hab
  obtain ⟨e, he0, he1⟩ := hperm ab.val.1 ab.val.2 ab.property
  have hs := hv e (by simpa only [he0, Set.mem_ofPred_eq] using hab.2)
  simp only [he1] at hs
  rcases hbad (v ab.val.2) hab.1 with hb | ⟨hk, hb⟩
  · exact (not_lt_of_ge hb) hs.1
  · exact (not_lt_of_ge hb) (hs.2 hk)
theorem PrivatePhysicalPrimal.ae_positive_private_stars_sector
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hsector : 1 < 3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m))
    (hNNmargin : (1 + m) * (1 - μ.real {x | S.ρ x = i.val}) <
      3 * (2 * (c - m * d) + m)) :
    (∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ),
      0 < S.rootChargeRow i x) ∧
    (∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
      1 + m < S.rootChargeRow i x) := by
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let V := (I ∪ Pset)ᶜ
  let K := V \ S.rootNeighborhood p
  let B := V ∩ {x | S.rootChargeRow i x ≤ 0}
  let C := K ∩ {x | S.rootChargeRow i x ≤ 1 + m}
  have hV : MeasurableSet V :=
    ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1).compl
  have hK : MeasurableSet K := hV.diff (S.measurableSet_rootNeighborhood p)
  have hB : MeasurableSet B := hV.inter
    (measurableSet_le (S.measurable_rootChargeRow i) measurable_const)
  have hC : MeasurableSet C := hK.inter
    (measurableSet_le (S.measurable_rootChargeRow i) measurable_const)
  have htriangle := P.ae_triangle_exposure_sector hW hd hgap hpeak hhigh hprivate
    hsector hell hmargin hNNmargin
  have hcoef : 0 < 3 * μ.real I + μ.real Pset - 1 := by
    linarith only [hsector]
  have hnull (E : Set Ω) (hE : MeasurableSet E) (hEV : E ⊆ V)
      (hbad : ∀ x ∈ E, S.rootChargeRow i x ≤ 0 ∨
        (x ∈ K ∧ S.rootChargeRow i x ≤ 1 + m)) : μ E = 0 := by
    have hroot : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I E = 0 :=
      orderRootLeaves_three_eq_zero_of_private_exposure_local2 P E hE hbad htriangle
    have hinc := P.private_root_incidence_bound hW hd hgap hell.2 hhigh E hE hEV
    have hroot' : PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
        {x | S.ρ x = i.val} E = 0 := by simpa only [I] using hroot
    have hrootReal : (PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
        {x | S.ρ x = i.val}).real E = 0 := by
      simp only [Measure.real_def, hroot', ENNReal.toReal_zero]
    rw [hrootReal] at hinc
    have hnonneg : 0 ≤ μ.real E := measureReal_nonneg
    have hzero : μ.real E = 0 := by
      have hle : μ.real E ≤ 0 := by nlinarith only [hinc, hcoef, hnonneg]
      exact le_antisymm hle hnonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp hzero
  have hBzero : μ B = 0 := hnull B hB inter_subset_left (by
    intro x hx
    exact Or.inl hx.2)
  have hCzero : μ C = 0 := hnull C hC (Set.Subset.trans inter_subset_left sdiff_subset) (by
    intro x hx
    exact Or.inr ⟨hx.1, hx.2⟩)
  constructor
  · apply (ae_restrict_iff' hV).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBzero] with x hx hVx
    exact lt_of_not_ge (fun h => hx ⟨hVx, h⟩)
  · apply (ae_restrict_iff' hK).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hCzero] with x hx hKx
    exact lt_of_not_ge (fun h => hx ⟨hKx, h⟩)
private theorem ae_rootChargeRow_eq_shifted_row_plus_local2
    (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y =
      r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ir →
      PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow r q.2 ∧
      PhysicalRepresentative.charge W m q.1 q.2 = chargeKernel W q.1 q.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with q hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
theorem PrivatePhysicalPrimal.private_hole_exposure_gt_mass_sector
    (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hsector : 1 < 3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m))
    (hNNmargin : (1 + m) * (1 - μ.real {x | S.ρ x = i.val}) <
      3 * (2 * (c - m * d) + m)) :
    μ.real (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) <
      ∫ x in (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p),
          (i.val : Ω → ℝ) x ∂μ := by
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let V := (I ∪ Pset)ᶜ
  let K := V \ S.rootNeighborhood p
  have hK : MeasurableSet K :=
    ((S.hfibers i.val i.property).1.union
      (S.hfibers p.val p.property).1).compl.diff
        (S.measurableSet_rootNeighborhood p)
  have hKpos : 0 < μ K := S.private_hole_measure_pos i p P.distinct_roots
    hW hd hgap hprivate
  have hstars := P.ae_positive_private_stars_sector hW hd hgap hpeak hhigh
    hprivate hsector hell hmargin hNNmargin
  have hV : ∀ᵐ x ∂μ, x ∈ V ↔ x ∈ S.rootNeighborhood i := by
    filter_upwards [S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate]
      with x hx
    simpa only [V, I, Pset, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
      not_or] using hx.symm
  have hrow : ∀ᵐ x ∂μ.restrict K,
      S.rootChargeRow i x = i.val x + m := by
    filter_upwards [ae_restrict_of_ae (ae_rootChargeRow_eq_shifted_row_plus_local2 S i hW hd hgap),
      ae_restrict_of_ae hV,
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff i), ae_restrict_mem hK]
      with x hr hVx hN hx
    have hpos : 0 < i.val x := hN.mp (hVx.mp hx.1)
    simpa only [ite_eq_left hpos, mul_one] using hr
  have hgt : ∀ᵐ x ∂μ.restrict K, 1 < i.val x := by
    filter_upwards [hstars.2, hrow] with x hs hr
    linarith only [hs, hr]
  have hmem : Integrable (fun x => i.val x - 1) (μ.restrict K) := by
    exact ((Lp.memLp i.val).integrable (by norm_num)).restrict.sub (integrable_const _)
  have hpos : 0 < ∫ x in K, (i.val x - 1) ∂μ := by
    have hnonneg : ∀ᵐ x ∂μ.restrict K, 0 ≤ i.val x - 1 :=
      hgt.mono (fun _ hx => le_of_lt (by linarith only [hx]))
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hmem]
    have hsupport : Function.support (fun x => i.val x - 1) =ᵐ[μ.restrict K] Set.univ :=
      hgt.mono (fun x hx => by
        change (i.val x - 1 ≠ 0) ↔ True

        constructor
        · intro _
          trivial
        · intro _
          linarith only [hx])
    rw [measure_congr hsupport]
    simpa [Measure.restrict_apply hK] using hKpos
  have hfi : Integrable (fun x => i.val x) (μ.restrict K) :=
    ((Lp.memLp i.val).integrable (by norm_num)).restrict
  rw [integral_sub hfi (integrable_const _), setIntegral_const, smul_eq_mul,
    mul_one] at hpos
  simpa only [sub_pos, K, V, I, Pset] using hpos
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2Scalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleE2Parameter
open LowerE2Scalar
theorem multiplier_mem {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    multiplier q ∈ Ioo (9 / 11 : ℝ) (19 / 21) := by
  have hden : 0 < 2 + q := by linarith [hq.1]
  unfold multiplier
  constructor
  · rw [lt_div_iff₀ hden]
    linarith [hq.2]
  · rw [div_lt_iff₀ hden]
    linarith [hq.1]
theorem missingMass_lt_third {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    missingMass q < 1 / 3 := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have h2 : (1 / 10 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1.le 2
  have h3 : q ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq.2.le 3
  have h4 : q ^ 4 ≤ (1 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hq0 hq.2.le 4
  have hpoly : 0 < -4 + 52 * q + 201 * q ^ 2 - 56 * q ^ 3 - 31 * q ^ 4 := by
    norm_num at h2 h3 h4
    linarith [hq.1]
  have hid : 8 * denominator q ^ 2 - 3 * ((q + 2) ^ 2 * (1 + 4 * q + 13 * q ^ 2)) =
      -4 + 52 * q + 201 * q ^ 2 - 56 * q ^ 3 - 31 * q ^ 4 := by
    unfold denominator
    ring
  unfold missingMass
  rw [div_lt_iff₀ (by positivity)]
  linarith
theorem twoHeadValue_gt_eighth {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    1 / 8 < Benchmark.twoHeadValue ((q + 2) / 3) := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : q ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq.2.le 2
  have hfactor : 0 ≤ 7 * q ^ 3 - (133 / 5) * q ^ 2 + (242 / 25) * q + 1242 / 125 := by
    have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0 3
    nlinarith only [hq0, hq2, hq3]
  have hprod := mul_nonneg (show 0 ≤ 1 / 5 - q by linarith only [hq.2]) hfactor
  have hid : 4 + 20 * q + 87 * q ^ 2 + 56 * q ^ 3 - 5 * q ^ 4 -
      2 * denominator q ^ 2 = 8 / 625 + (1 / 5 - q) *
        (7 * q ^ 3 - (133 / 5) * q ^ 2 + (242 / 25) * q + 1242 / 125) := by
    unfold denominator
    ring
  rw [Erdos1017.EmptySatE2.contact_value_eq hq0]
  apply (lt_div_iff₀ (show 0 < 16 * denominator q ^ 2 by positivity)).mpr
  nlinarith only [hid, hprod]
private theorem gapFloor_ge {q : ℝ} (g : ℝ) (hq0 : 0 ≤ q)
    (hpoly : 0 ≤ q * (1 + 2 * q) - 2 * g * denominator q) : g ≤ gapFloor q := by
  have hR := denominator_pos hq0
  unfold gapFloor
  rw [le_div_iff₀ (by positivity)]
  linarith
theorem not_extra_hole {q ell gamma c A t : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hell : ell = multiplier q) (hgamma : gapFloor q < gamma)
    (hc : Benchmark.twoHeadValue ((q + 2) / 3) < c)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hct : c ≤ t ^ 2)
    (hreserve : gamma ≤ (2 - ell) * A ^ 2)
    (hrow : (1 + ell) * (A + t) ≤ 1 - gamma) : False := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hl := multiplier_mem hq
  rw [← hell] at hl
  have hB := twoHeadValue_gt_eighth hq
  have htlow : 353 / 1000 < t := by
    by_contra h
    have h2 := pow_le_pow_left₀ ht (le_of_not_gt h) 2
    norm_num at h2
    linarith
  have hscale : (2 - ell) * A ^ 2 ≤ 13 / 11 * A ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [hl.1]) (sq_nonneg A)
  have hlow (g : ℝ) (hg : g ≤ gapFloor q) (a : ℝ) (ha : 0 ≤ a)
      (hag : 13 / 11 * a ^ 2 < g) : a < A := by
    have hA2 : a ^ 2 < A ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hA hA2
  have hfinal (ell0 a : ℝ) (hell0 : ell0 ≤ ell) (ha : a < A) (ha0 : 0 ≤ a) (hl0 : 0 ≤ ell0) :
      (1 + ell0) * (a + 353 / 1000) ≤ 1 - gamma :=
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)).trans hrow
  by_cases hsplit : q ≤ 3 / 20
  · have hg := gapFloor_ge (7 / 200) hq0
      (by unfold denominator; nlinarith [hq.1])
    have hell' : 86 / 100 ≤ ell := by
      rw [hell]
      unfold multiplier
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h := hfinal _ _ hell' (hlow _ hg (172 / 1000) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    linarith
  · have hg := gapFloor_ge (46 / 1000) hq0
      (by unfold denominator; nlinarith [hq.1])
    have h := hfinal _ _ hl.1.le (hlow _ hg (197 / 1000) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    linarith
end Erdos1017.MiddleE2Parameter
end
end
-- SelectedE2AtomGuards
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.LowerE2Scalar
theorem contact_density_mem {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    (1 - missingMass q) / 2 ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  have hqpos := hq.1
  have hR := denominator_pos hqpos.le
  have hq1 : q < 1 := by linarith [hq.2]
  have hq3 : q ^ 3 < 1 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0 < 1 + q + q ^ 2 by positivity)]
  have hpos : 0 < missingMass q := by unfold missingMass; positivity
  have hid : (1 / 2 - missingMass q) * (8 * denominator q ^ 2) =
      9 * q * (4 + 15 * q - q ^ 3) := by
    unfold missingMass
    field_simp
    unfold denominator
    ring
  have hbrace : 0 < 4 + 15 * q - q ^ 3 := by linarith
  have hpositive : 0 < 9 * q * (4 + 15 * q - q ^ 3) := by positivity
  have hsmall : missingMass q < 1 / 2 := by
    rw [← hid] at hpositive
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (by positivity)).mp hpositive)
  constructor <;> linarith
theorem contact_multiplier_mem {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    multiplier q ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hden : 0 < 2 + q := by linarith [hq.1]
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith [hq.2]
  · apply (div_lt_one hden).mpr
    linarith [hq.1]
theorem contact_gapFloor_pos {q : ℝ} (hq : 0 < q) : 0 < gapFloor q := by
  unfold gapFloor
  exact div_pos (mul_pos hq (by linarith)) (mul_pos (by norm_num) (denominator_pos hq.le))
theorem contact_phi_sq {q : ℝ} (hq : 0 < q) :
    missingMass q * (1 - multiplier q) ^ 2 / (gapFloor q) ^ 2 =
      2 * (1 + 4 * q + 13 * q ^ 2) / (1 + 2 * q) ^ 2 := by
  have hR := (denominator_pos hq.le).ne'
  have hq0 := hq.ne'
  have hq2 : 2 + q ≠ 0 := by linarith
  have hq1 : 1 + 2 * q ≠ 0 := by linarith
  unfold missingMass multiplier gapFloor
  field_simp
  ring
theorem contact_phi_sq_lt_four {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    2 * (1 + 4 * q + 13 * q ^ 2) / (1 + 2 * q) ^ 2 < 4 := by
  have hqpos := hq.1
  have hq1 : q < 1 := by linarith [hq.2]
  have hden : 0 < (1 + 2 * q) ^ 2 := by positivity
  have hden0 : 1 + 2 * q ≠ 0 := by positivity
  have hid : 4 - 2 * (1 + 4 * q + 13 * q ^ 2) / (1 + 2 * q) ^ 2 =
      2 * (1 - q) * (1 + 5 * q) / (1 + 2 * q) ^ 2 := by
    field_simp [hden0]
    ring
  have hp : 0 < 2 * (1 - q) * (1 + 5 * q) / (1 + 2 * q) ^ 2 := by positivity
  linarith only [hid, hp]
theorem contact_squared_bonus {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    missingMass q * (1 - multiplier q) ^ 2 < 4 * (gapFloor q) ^ 2 := by
  have hfloor := contact_gapFloor_pos hq.1
  apply (div_lt_iff₀ (sq_pos_of_pos hfloor)).mp
  rw [contact_phi_sq hq.1]
  exact contact_phi_sq_lt_four hq
theorem contact_atom_bonus {q b gamma : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hb : 0 ≤ b) (hsquare : b ^ 2 ≤ missingMass q) (hgamma : gapFloor q < gamma) :
    b * (1 - multiplier q) < 2 * gamma := by
  have hell := contact_multiplier_mem hq
  have hfloor := contact_gapFloor_pos hq.1
  have hs := contact_squared_bonus hq
  have hprod := mul_nonneg (sub_nonneg.mpr hsquare) (sq_nonneg (1 - multiplier q))
  have hnonneg := mul_nonneg hb (show 0 ≤ 1 - multiplier q by linarith [hell.2])
  have hgammapos := hfloor.trans hgamma
  nlinarith
end Erdos1017.LowerE2Scalar
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem independent_set_mass_sq_le_missing_density (W : Model Ω μ) (I : Set Ω)
    (hI : MeasurableSet I)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), adjacencyKernel W p.1 p.2 = 0) :
    (μ.real I) ^ 2 ≤ 1 - 2 * density W := by
  have hzero := hind
  rw [Measure.prod_restrict] at hzero
  have hz := (ae_restrict_iff' (hI.prod hI)).mp hzero
  have hi := integrable_bounded_moment W CappedColor.adjacency
    CappedColor.continuous_adjacency.measurable.stronglyMeasurable 1 (fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (CappedColor.adjacency_mem c).1]
      exact (CappedColor.adjacency_mem c).2)
  have hle : (∫ p, (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, 1 - W.moment CappedColor.adjacency p ∂μ.prod μ := by
    apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator (hI.prod hI))
      ((integrable_const 1).sub hi)
    filter_upwards [hz] with p hp
    change (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ≤ 1 - W.moment CappedColor.adjacency p
    by_cases hm : p ∈ I ×ˢ I
    · have hzero : W.moment CappedColor.adjacency p = 0 := hp hm
      simp only [indicator_of_mem hm, hzero, sub_zero, le_refl]
    · simp only [indicator_of_notMem hm]
      exact sub_nonneg.mpr (adjacency_moment_mem W p).2
  rw [integral_indicator (hI.prod hI), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_prod_prod, integral_sub (integrable_const 1) hi] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  unfold density
  nlinarith only [hle]
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
theorem FullStationaryClass.e2_general_contact_parameters
    {d c m q : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (1 / 2 : ℝ) 1 ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m := by
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq
  have hm := full_stationary_multiplier_eq_benchmark_deriv W hW.full hglobal
    (by simpa only [hW.density_eq] using hderiv) m _ hW.stationary
    (hW.strict_gap_structure hd hgap).nonconstant_degree
  refine ⟨hm, by simpa only [hm, neg_neg] using LowerE2Scalar.contact_multiplier_mem hq, ?_⟩
  have hid := LowerE2Scalar.gapFloor_eq_twoHeadValue hq.1.le
  rw [hvalue] at hgap
  rw [hm, hdq]
  nlinarith only [hid, hgap]
theorem FullStationaryClass.e2_independent_set_contact_guards
    {d c m q : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (I : Set Ω) (hI : MeasurableSet I)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), adjacencyKernel W p.1 p.2 = 0) :
    m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (1 / 2 : ℝ) 1 ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m ∧
      (μ.real I) ^ 2 ≤ 1 - 2 * d ∧
      μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      μ.real I * (1 + m) / (2 * (c - m * d) + m) < 2 := by
  obtain ⟨hm, hell, hfloor⟩ := hW.e2_general_contact_parameters hq hdq hvalue hderiv hgap hglobal
  have hsq := independent_set_mass_sq_le_missing_density W I hI hind
  rw [hW.density_eq] at hsq
  have hsq' : (μ.real I) ^ 2 ≤ LowerE2Scalar.missingMass q := by rw [hdq] at hsq; linarith
  have hb := LowerE2Scalar.contact_atom_bonus hq measureReal_nonneg hsq' hfloor
  have hbonus : μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) := by
    simpa only [hm, sub_eq_add_neg] using hb
  have hgamma : 0 < 2 * (c - m * d) + m := (LowerE2Scalar.contact_gapFloor_pos hq.1).trans hfloor
  exact ⟨hm, hell, hfloor, hsq, hbonus, (div_lt_iff₀ hgamma).mpr (by linarith only [hbonus])⟩
end Erdos1017.CappedModel
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] {W : Model Ω μ} {m : ℝ}
theorem e2_atom_contact_guards (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    m = -LowerE2Scalar.multiplier q ∧ -m ∈ Ioo (1 / 2 : ℝ) 1 ∧
      LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m ∧
      (S.originalAtomMass r) ^ 2 ≤ 1 - 2 * d ∧
      S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      S.originalAtomMass r * (1 + m) / (2 * (c - m * d) + m) < 2 :=
  hW.e2_independent_set_contact_guards hq hdq hvalue hderiv hgap hglobal
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.2.1
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleE2PrivateSector
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.MiddleE2PrivateScalar
open LowerE2Scalar
private theorem middle_facts {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    0 < q ∧ 0 < denominator q ∧ 0 < 2 + q :=
  ⟨by linarith [hq.1], denominator_pos (by linarith [hq.1]), by linarith [hq.1]⟩
theorem missingMass_lt {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    missingMass q < 29 / 100 := by
  obtain ⟨hq0, hR, _⟩ := middle_facts hq
  have h2 : (1 / 10 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1.le 2
  have h3 : q ^ 3 ≤ q ^ 2 / 5 := by nlinarith [sq_nonneg q, hq.2]
  have h4 : q ^ 4 ≤ q ^ 2 / 25 := by nlinarith [sq_nonneg q, hq.2, h3]
  have hid : 232 * denominator q ^ 2 - 100 * ((q + 2) ^ 2 * (1 + 4 * q + 13 * q ^ 2)) =
      -168 + 1248 * q + 4932 * q ^ 2 - 2352 * q ^ 3 - 1068 * q ^ 4 := by
    unfold denominator
    ring
  unfold missingMass
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [hq.1]
theorem trace_margin {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    8 * (1 - multiplier q) ^ 2 * missingMass q < 27 * gapFloor q ^ 2 := by
  obtain ⟨hq0, hR, hq2⟩ := middle_facts hq
  have hRne := hR.ne'
  have hq2ne := hq2.ne'
  have hid : 27 * gapFloor q ^ 2 - 8 * (1 - multiplier q) ^ 2 * missingMass q =
      q ^ 2 * (11 + 44 * q - 100 * q ^ 2) / (4 * denominator q ^ 2) := by
    unfold gapFloor multiplier missingMass
    field_simp
    ring
  have hpoly : 0 < 11 + 44 * q - 100 * q ^ 2 := by nlinarith [hq.2]
  have hpos : 0 < q ^ 2 * (11 + 44 * q - 100 * q ^ 2) / (4 * denominator q ^ 2) := by
    positivity
  linarith
theorem inventory_margin {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    4 * (1 - multiplier q) ^ 2 * missingMass q <
      (3 + 2 * (1 - multiplier q)) ^ 2 * gapFloor q ^ 2 := by
  obtain ⟨hq0, hR, hq2⟩ := middle_facts hq
  have hRne := hR.ne'
  have hq2ne := hq2.ne'
  have hid : (3 + 2 * (1 - multiplier q)) ^ 2 * gapFloor q ^ 2 -
      4 * (1 - multiplier q) ^ 2 * missingMass q =
      q ^ 2 * (4 + 68 * q - 23 * q ^ 2 + 84 * q ^ 3 + 92 * q ^ 4) /
        (4 * denominator q ^ 2 * (2 + q) ^ 2) := by
    unfold gapFloor multiplier missingMass
    field_simp
    ring
  have hpoly : 0 < 4 + 68 * q - 23 * q ^ 2 + 84 * q ^ 3 + 92 * q ^ 4 := by
    nlinarith [hq.2, pow_pos hq0 3, pow_pos hq0 4]
  have hpos : 0 < q ^ 2 * (4 + 68 * q - 23 * q ^ 2 + 84 * q ^ 3 + 92 * q ^ 4) /
      (4 * denominator q ^ 2 * (2 + q) ^ 2) := by
    positivity
  linarith
theorem NN_margin {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    9 / 10 * (1 - multiplier q) < 3 * gapFloor q := by
  obtain ⟨hq0, hR, hq2⟩ := middle_facts hq
  have hRne := hR.ne'
  have hq2ne := hq2.ne'
  have hid : 3 * gapFloor q - 9 / 10 * (1 - multiplier q) =
      q * (12 - 51 * q + 12 * q ^ 2) / (10 * denominator q * (2 + q)) := by
    unfold gapFloor multiplier denominator
    field_simp
    ring
  have hpoly : 0 < 12 - 51 * q + 12 * q ^ 2 := by nlinarith [hq.2]
  have hpos : 0 < q * (12 - 51 * q + 12 * q ^ 2) / (10 * denominator q * (2 + q)) := by
    positivity
  linarith
theorem row_margin {q : ℝ} (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5)) :
    19 / 40 * (1 + multiplier q) < gapFloor q + multiplier q := by
  obtain ⟨hq0, hR, hq2⟩ := middle_facts hq
  have hRne := hR.ne'
  have hq2ne := hq2.ne'
  have hid : gapFloor q + multiplier q - 19 / 40 * (1 + multiplier q) =
      (1 + 7 * q - 44 * q ^ 2) / (10 * denominator q * (2 + q)) := by
    unfold gapFloor multiplier denominator
    field_simp
    ring
  have hpoly : 0 < 1 + 7 * q - 44 * q ^ 2 := by nlinarith [hq.2]
  have hpos : 0 < (1 + 7 * q - 44 * q ^ 2) / (10 * denominator q * (2 + q)) := by
    positivity
  linarith
theorem sector_false {z h k A ν C : ℝ}
    (hz : z ≤ 21 / 40) (hh : h < 29 / 100) (hk : 0 ≤ k) (hk1 : k < z - 1 / 3)
    (hAk : A + k ≤ z) (hν0 : 0 ≤ ν) (hν : ν ≤ 2 * (1 - z))
    (hC : 0 < C) (hC6 : C < 6)
    (hcov : (z - h) ^ 2 < ν * (2 * k * (A + k) - 1 / C)) : False := by
  have hz3 : 1 / 3 < z := by linarith
  have hX : 2 * k * (A + k) ≤ 2 * z * (z - 1 / 3) := by
    have h1 := mul_le_mul_of_nonneg_left hAk hk
    have h2 := mul_le_mul_of_nonneg_right hk1.le (show 0 ≤ z by linarith)
    nlinarith
  have hinv : 1 / 6 < 1 / C := one_div_lt_one_div_of_lt hC hC6
  by_cases hpos : 2 * k * (A + k) - 1 / C ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos hν0 hpos
    nlinarith [sq_nonneg (z - h)]
  · have hXpos : 0 < 2 * k * (A + k) - 1 / C := lt_of_not_ge hpos
    have hhalf : 1 / 2 < z := by nlinarith
    have hν1 : ν ≤ 1 := by linarith
    have hXup : 2 * k * (A + k) - 1 / C ≤ 83 / 2400 := by
      nlinarith
    have hνX : ν * (2 * k * (A + k) - 1 / C) ≤ 2 * k * (A + k) - 1 / C := by
      nlinarith
    have hD : (21 / 100 : ℝ) ^ 2 ≤ (z - h) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    norm_num at hD
    linarith
theorem sector_contradiction {A b k h ell g γ ν m C : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hk : 0 < k) (hsector : 1 < 3 * A + b)
    (hm : m = -ell) (hl : ell ∈ Ioo (9 / 11 : ℝ) (19 / 21))
    (hγ : γ = ν + m) (hg : 0 < g) (hgγ : g < γ) (hν0 : 0 ≤ ν)
    (hh : h < 29 / 100) (hinv : (A + b) ^ 2 ≤ h)
    (htrace : b ≤ γ → 2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤ 2 * h)
    (htm : 8 * (1 - ell) ^ 2 * h < 27 * g ^ 2)
    (hinm : 4 * (1 - ell) ^ 2 * h < (3 + 2 * (1 - ell)) ^ 2 * g ^ 2)
    (hNN : 9 / 10 * (1 - ell) < 3 * g) (hrm : 19 / 40 * (1 + ell) < g + ell)
    (hrow : ν ≤ (1 - m) * (1 - A - b - k))
    (hC : 0 < C) (hC6 : C < 6)
    (hcov : 2 * (1 + m) * A < 3 * γ → (1 + m) * (1 - A) < 3 * γ →
      (A + b + k - h) ^ 2 < ν * (2 * k * (A + k) - 1 / C)) : False := by
  subst hm hγ
  have hδ : 0 < 1 - ell := by linarith [hl.2]
  have hα : A + b < 54 / 100 := by
    by_contra hge
    have h2 := pow_le_pow_left₀ (by norm_num) (le_of_not_gt hge) 2
    norm_num at h2
    linarith
  have hδm : 1 + -ell = 1 - ell := by ring
  have hmargin : 2 * (1 + -ell) * A < 3 * (ν + -ell) := by
    rw [hδm]
    by_cases hbg : b ≤ ν + -ell
    · have ht := htrace hbg
      have e1 : A ^ 2 ≤ (A + b) ^ 2 := pow_le_pow_left₀ hA (by linarith) 2
      have e2 : A ^ 2 ≤ (A + (ν + -ell) - b) ^ 2 := pow_le_pow_left₀ hA (by linarith) 2
      have e3 : 0 ≤ 4 * b * k := by positivity
      have hA2 : 3 * A ^ 2 ≤ 2 * h := by linarith
      have h1 : (2 * (1 - ell) * A) ^ 2 ≤ 8 / 3 * (1 - ell) ^ 2 * h := by
        have := mul_le_mul_of_nonneg_left hA2 (sq_nonneg (1 - ell))
        have heq : (2 * (1 - ell) * A) ^ 2 = 4 / 3 * ((1 - ell) ^ 2 * (3 * A ^ 2)) := by
          ring
        rw [heq]
        linarith
      have h2 : (3 * g) ^ 2 < (3 * (ν + -ell)) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      have hsq : (2 * (1 - ell) * A) ^ 2 < (3 * (ν + -ell)) ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
    · have hbg' : ν + -ell < b := lt_of_not_ge hbg
      by_contra hge
      have hge' : 3 * (ν + -ell) ≤ 2 * (1 - ell) * A := le_of_not_gt hge
      have hδb := mul_le_mul_of_nonneg_left hbg'.le (show 0 ≤ 2 * (1 - ell) by linarith)
      have hlin : (3 + 2 * (1 - ell)) * (ν + -ell) ≤ 2 * (1 - ell) * (A + b) := by
        linarith
      have hsq1 : ((3 + 2 * (1 - ell)) * (ν + -ell)) ^ 2 ≤
          (2 * (1 - ell) * (A + b)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hlin 2
      have hsq2 : ((3 + 2 * (1 - ell)) * g) ^ 2 <
          ((3 + 2 * (1 - ell)) * (ν + -ell)) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hgγ (by linarith))
          (mul_nonneg (by linarith) hg.le) (by norm_num)
      have h3 : (2 * (1 - ell) * (A + b)) ^ 2 ≤ 4 * (1 - ell) ^ 2 * h := by
        have := mul_le_mul_of_nonneg_left hinv (sq_nonneg (1 - ell))
        have heq : (2 * (1 - ell) * (A + b)) ^ 2 = 4 * ((1 - ell) ^ 2 * (A + b) ^ 2) := by
          ring
        rw [heq]
        linarith
      have heq2 : ((3 + 2 * (1 - ell)) * g) ^ 2 = (3 + 2 * (1 - ell)) ^ 2 * g ^ 2 := by
        ring
      linarith
  have hNNmargin : (1 + -ell) * (1 - A) < 3 * (ν + -ell) := by
    rw [hδm]
    have h1 := mul_le_mul_of_nonneg_left (show 1 - A ≤ 9 / 10 by linarith) hδ.le
    linarith
  have hc := hcov hmargin hNNmargin
  have h1m : 1 - -ell = 1 + ell := by ring
  rw [h1m] at hrow
  have hz : A + b + k ≤ 21 / 40 := by
    by_contra hz
    have h2 : (1 + ell) * (1 - A - b - k) ≤ (1 + ell) * (19 / 40) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hl.1])
    linarith
  have hνz : ν ≤ 2 * (1 - (A + b + k)) := by
    have hnn : 0 ≤ 1 - A - b - k := by linarith
    have h2 := mul_le_mul_of_nonneg_right (show 1 + ell ≤ 2 by linarith [hl.2]) hnn
    linarith
  exact sector_false hz hh hk.le (by linarith) (by linarith) hν0 hνz hC hC6 hc
end Erdos1017.MiddleE2PrivateScalar
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem sector_whole_row_le (S : SelectedHighLowStructure W m) (r : S.I)
    (hm : m ≤ 1) : ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem sector_stationary_row_le_neighborhood
    (S : SelectedHighLowStructure W m) {d c : ℝ}
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤
      (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (sector_whole_row_le S r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
private theorem sector_private_peak_high
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H := by
  obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have heq : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  rcases hside with hH | hN
  · exact hH
  · let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hP : MeasurableSet P := (S.hfibers p.val p.property).1
    have hprob : 0 < (μ.restrict I).prod (μ.restrict P) Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hi : 0 < μ I := (S.hfibers i.val i.property).2.1
      have hp : 0 < μ P := (S.hfibers p.val p.property).2.1
      simpa only [Measure.restrict_apply_univ, show (⊥ : ENNReal) = 0 from rfl] using
        (mul_ne_zero hi.ne' hp.ne').bot_lt
    have hneutral := S.neutral_atom_adjacency i hW hd hgap hN
    have hboth : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict P), False := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hprivate,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hneutral,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with z hp hn hi hj
      have hzero := hp hi
      have hone := hn hi
      have hpi : S.ρ z.2 = p.val := hj
      have hneq : S.ρ z.2 ≠ i.val := by
        intro he
        exact hip (Subtype.ext (he.symm.trans hpi))
      simp only [hpi, or_true, ite_true] at hzero
      simp only [hneq, ite_false] at hone
      exact zero_ne_one (hzero.symm.trans hone)
    have hzero : (μ.restrict I).prod (μ.restrict P) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, ofPred_true] using hboth
    exact False.elim ((ne_of_gt hprob) hzero)
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem private_peak_large_sector
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val} ≤ 1 := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hq5 : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hcurv := (hW.e2_contact_curvature hq5 hdq hgap hglobal).2
  have hCq := E2PrivateCurvature.curvature_pos_lt_six ⟨hq5.1.le, hq5.2⟩
  have hhigh := S.sector_private_peak_high i p hip hW hd hgap hpeak hprivate
  by_contra hnot
  have hsector : 1 < 3 * μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val} :=
    lt_of_not_ge hnot
  have hk := S.private_hole_measure_pos i p hip hW hd hgap hprivate
  have hk0 : 0 < μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p) :=
    ENNReal.toReal_pos hk.ne' (measure_ne_top μ _)
  have hmissing : LowerE2Scalar.missingMass q = 1 - 2 * d := by linarith [hdq]
  have hinv := S.private_body_missing_inventory i p hip hW hd hgap hprivate
  dsimp only at hinv
  have hJ : 0 ≤ ∫ z : Ω × Ω, (IndependentAtomCopy.missingBody
      (PhysicalRepresentative.adjacency W m)
      ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val}) z.1 z.2) ^ 2 ∂μ.prod μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hbk := mul_nonneg (measureReal_nonneg (μ := μ) (s := {x | S.ρ x = p.val}))
    hk0.le
  have hinv' : (μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = p.val}) ^ 2 ≤
      1 - 2 * d := by
    linarith [hinv, hJ, hbk]
  obtain ⟨P⟩ := S.exists_private_physical_primal i p hip hW hd hgap hprivate
  have hrow := S.sector_stationary_row_le_neighborhood hW hd hgap p
  rw [(S.private_wholeRowDegrees_sector i p hip hW hd hgap hprivate).2] at hrow
  have hl := MiddleE2Parameter.multiplier_mem hq
  have htm := MiddleE2PrivateScalar.trace_margin hq
  have hinm := MiddleE2PrivateScalar.inventory_margin hq
  rw [hmissing] at htm hinm
  exact MiddleE2PrivateScalar.sector_contradiction measureReal_nonneg measureReal_nonneg
    hk0 hsector hm hl rfl (LowerE2Scalar.contact_gapFloor_pos hq'.1) hgamma
    (hW.strict_gap_structure hd hgap).stationary_pos.le
    (by rw [← hmissing]; exact MiddleE2PrivateScalar.missingMass_lt hq)
    hinv'
    (fun hbg => S.private_body_strong_trace i p hip hW hd hgap hprivate hbg)
    htm hinm (MiddleE2PrivateScalar.NN_margin hq) (MiddleE2PrivateScalar.row_margin hq)
    hrow hCq.1 hCq.2
    (fun hmargin hNN => S.private_curvature_covariance i p hip hW hd hgap hprivate hCq.1
      hcurv hk (P.private_hole_exposure_gt_mass_sector hW hd hgap hpeak hhigh hprivate
        hsector hell hmargin hNN))
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleUnsaturatedJoinedScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleUnsaturatedJoinedScalar
open LowerE2Scalar
private theorem gapFloor_gt {q : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5)) :
    361 / 6600 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hR := denominator_pos hq0
  have hq2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
  unfold gapFloor
  rw [lt_div_iff₀ (by positivity)]
  unfold denominator
  norm_num at hq2
  nlinarith [hq.1]
private theorem joined_box {ell A γ T al au τ g : ℝ}
    (hell : 9 / 11 ≤ ell) (hA : A ∈ Icc al au) (hau : au ≤ 1 / 3)
    (hγ : g < γ) (hT : 0 ≤ T)
    (hcap : (ell - 2 / 3) * T ^ 2 ≤ (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 - γ)
    (hτ : 0 ≤ τ) (hτthird : τ < 1 / 3)
    (hradius : 33 / 5 * ((-1 + 8 * au - 131 / 11 * au ^ 2) / 6 - g) ≤ τ ^ 2)
    (hcost : (1 - 2 * al) ^ 2 - 9 / 22 * (1 - 2 * al - τ) ^ 2 < 1 / 8) :
    T < 1 / 3 ∧ T < 1 - 2 * A ∧
      ∀ t, 1 / 3 ≤ t → t ≤ 1 - 2 * A → t ^ 2 - ell / 2 * (t - T) ^ 2 < 1 / 8 := by
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hell9 : (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 ≤
      (-1 + 8 * A - 131 / 11 * A ^ 2) / 6 := by
    nlinarith [mul_nonneg (show 0 ≤ ell - 9 / 11 by linarith) hA2]
  have hbracket : 0 ≤ 8 - 131 / 11 * (au + A) := by linarith [hA.2]
  have hmono : (-1 + 8 * A - 131 / 11 * A ^ 2) / 6 ≤ (-1 + 8 * au - 131 / 11 * au ^ 2) / 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA.2) hbracket]
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hcoef : 5 / 33 * T ^ 2 ≤ (ell - 2 / 3) * T ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hT2
  have hsq : T ^ 2 < τ ^ 2 := by nlinarith
  have hTτ : T < τ := lt_of_pow_lt_pow_left₀ 2 hτ hsq
  refine ⟨by linarith, by linarith [hA.2], ?_⟩
  intro t ht htu
  have hτt : 0 ≤ t - τ := by linarith
  have h1 : (t - τ) ^ 2 ≤ (t - T) ^ 2 := pow_le_pow_left₀ hτt (by linarith) 2
  have h2 : 9 / 22 * (t - τ) ^ 2 ≤ ell / 2 * (t - T) ^ 2 :=
    mul_le_mul (by linarith) h1 (sq_nonneg _) (by linarith)
  have htop : t ≤ 1 - 2 * al := by linarith [hA.1]
  have h3 : t ^ 2 - 9 / 22 * (t - τ) ^ 2 ≤
      (1 - 2 * al) ^ 2 - 9 / 22 * (1 - 2 * al - τ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htop)
      (show 0 ≤ 13 / 22 * (1 - 2 * al + t) + 9 / 11 * τ by linarith)]
  linarith
theorem joined_cost_lt {q A γ T : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hA : A ∈ Icc (3 / 10 : ℝ) (1 / 3)) (hγ : gapFloor q < γ) (hT : 0 ≤ T)
    (hcap : (multiplier q - 2 / 3) * T ^ 2 ≤
      (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 - γ) :
    T < 1 / 3 ∧ T < 1 - 2 * A ∧
      ∀ t, 1 / 3 ≤ t → t ≤ 1 - 2 * A → t ^ 2 - multiplier q / 2 * (t - T) ^ 2 < 1 / 8 := by
  have hden : 0 < 2 + q := by linarith [hq.1]
  have hell : 9 / 11 ≤ multiplier q := by
    unfold multiplier
    rw [le_div_iff₀ hden]
    linarith [hq.2]
  have hg := (gapFloor_gt hq).trans hγ
  by_cases hsplit : A ≤ 31 / 100
  · exact joined_box (τ := 9 / 100) hell ⟨hA.1, hsplit⟩ (by norm_num) hg hT hcap
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact joined_box (τ := 13 / 100) hell ⟨(lt_of_not_ge hsplit).le, hA.2⟩ le_rfl hg hT hcap
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Erdos1017.MiddleUnsaturatedJoinedScalar
end
end
-- MiddleUnsaturatedScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleUnsaturatedScalar
open LowerE2Scalar
theorem pairNumerator_pos {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (187 / 1000)) :
    0 < pairNumerator q := by
  have hq2 : q ^ 2 ≤ (187 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
  have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq.1 3
  have hquot : 0 ≤ 21367432015 / 1000000000 + 28702845 / 1000000 * q -
      55065 / 1000 * q ^ 2 + 5 * q ^ 3 := by
    norm_num at hq2
    linarith [hq.1]
  have hprod := mul_nonneg (sub_nonneg.mpr hq.2) hquot
  have hid : pairNumerator q = 858042639 / 200000000000 + (187 / 1000 - q) *
      (21367432015 / 1000000000 + 28702845 / 1000000 * q -
        55065 / 1000 * q ^ 2 + 5 * q ^ 3) := by
    unfold pairNumerator
    ring
  rw [hid]
  linarith
theorem pairFloor_pos {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (187 / 1000)) : 0 < pairFloor q := by
  have hR := denominator_pos hq.1
  unfold pairFloor
  exact div_pos (pairNumerator_pos hq) (by positivity)
theorem selectorValue_lt_gapFloor {q A : ℝ} (hq : q ∈ Icc (187 / 1000 : ℝ) (1 / 5))
    (hA : A ∈ Icc (1 / 4 : ℝ) (3 / 10)) :
    (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 < gapFloor q := by
  have hq0 : 0 ≤ q := by linarith [hq.1]
  have hden : 0 < 2 + q := by linarith
  have hell : 9 / 11 ≤ multiplier q ∧ multiplier q ≤ 1 := by
    unfold multiplier
    constructor
    · rw [le_div_iff₀ hden]
      linarith [hq.2]
    · rw [div_le_iff₀ hden]
      linarith
  have hbracket : 0 ≤ 8 - (7 + 6 * multiplier q) * (3 / 10 + A) := by
    have hsum : 3 / 10 + A ≤ (3 / 5 : ℝ) := by linarith [hA.2]
    have hcoef : 7 + 6 * multiplier q ≤ 13 := by linarith [hell.2]
    nlinarith [mul_le_mul hcoef hsum (by linarith [hA.1]) (by norm_num : (0 : ℝ) ≤ 13)]
  have hmono := mul_nonneg (sub_nonneg.mpr hA.2) hbracket
  have hvertex : (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 ≤ 361 / 6600 := by
    nlinarith [hmono, hell.1]
  have hfloor : 361 / 6600 < gapFloor q := by
    have hR := denominator_pos hq0
    have hq2 : (187 / 1000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq.1 2
    unfold gapFloor
    rw [lt_div_iff₀ (by positivity)]
    unfold denominator
    norm_num at hq2
    nlinarith [hq.1]
  linarith
theorem selectorValue_of_sharp_budget {A ell σ C γ E : ℝ}
    (hA : 0 < A) (hell : 2 / 3 ≤ ell) (hσ : 0 ≤ σ) (hE : 0 ≤ E)
    (hC : C ≤ A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + σ / 3)
    (hbudget : γ + E = 2 * C - ell * (A ^ 2 + σ)) :
    γ ≤ (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 := by
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hid : 2 * (A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12) -
      ell * A ^ 2 = (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 := by
    field_simp
    ring
  have hσterm : (2 / 3 - ell) * σ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ
  nlinarith [hid, hC, hbudget, hE, hσterm]
end Erdos1017.MiddleUnsaturatedScalar
end
end
-- SelectedMiddleUnsaturatedCount
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {V : Type*} [MeasurableSpace V]
theorem card_pairIndex (n : ℕ) : Fintype.card (PairIndex n) = n * n - n := by
  classical
  rw [Fintype.card_subtype]
  have hoff : (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 ≠ ij.2) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext x
    simp [Finset.mem_offDiag]
  rw [hoff, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
theorem excess_le_of_no_order_two (η : Laws V) [∀ n, IsFiniteMeasure (η n)]
    (Λ : Measure (V × V)) [IsFiniteMeasure Λ]
    (hzero : η 0 = 0) (hone : η 1 = 0) (htwo : η 2 = 0) (hbalance : occupation η = Λ)
    (F : ∀ n, Set (Fin n → V)) :
    Summable (fun n : ℕ => ((n : ℝ) - 3) * (η n).real (F n)) ∧
      0 ≤ ∑' n : ℕ, ((n : ℝ) - 3) * (η n).real (F n) ∧
      3 * ∑' n : ℕ, ((n : ℝ) - 3) * (η n).real (F n) ≤ Λ.real univ / 2 - 3 * cost η := by
  have hi : Integrable (fun _ : V × V => (1 : ℝ))
      (Measure.sum (fun n => orderOccupation n (η n))) := by
    change Integrable _ (occupation η)
    rw [hbalance]
    exact integrable_const 1
  have hs : Summable (fun n => (orderOccupation n (η n)).real univ) := by
    simpa using hi.summable_integral
  have hc := summable_mass_of_balance η Λ hzero hone hbalance
  have hm : Λ.real univ = ∑' n, (orderOccupation n (η n)).real univ := by
    simpa only [integral_const, smul_eq_mul, mul_one, ← hbalance, occupation] using
      integral_sum_measure hi
  have hle (n : ℕ) :
      0 ≤ ((n : ℝ) - 3) * (η n).real (F n) ∧
        3 * (((n : ℝ) - 3) * (η n).real (F n)) ≤
          (orderOccupation n (η n)).real univ / 2 - 3 * (η n).real univ := by
    have hsmall (h : η n = 0) : 0 ≤ ((n : ℝ) - 3) * (η n).real (F n) ∧
        3 * (((n : ℝ) - 3) * (η n).real (F n)) ≤
          (orderOccupation n (η n)).real univ / 2 - 3 * (η n).real univ := by
      rw [orderOccupation_mass, h]
      simp
    by_cases hn0 : n = 0
    · subst n
      exact hsmall hzero
    by_cases hn1 : n = 1
    · subst n
      exact hsmall hone
    by_cases hn2 : n = 2
    · subst n
      exact hsmall htwo
    have hn : 3 ≤ n := by omega
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hcard : (Fintype.card (PairIndex n) : ℝ) = (n : ℝ) * n - n := by
      rw [card_pairIndex, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
    have hquad : 0 ≤ ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      by_cases h3 : n = 3
      · subst n
        norm_num
      · have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        exact mul_nonneg (by linarith) (by linarith)
    have hF : (η n).real (F n) ≤ (η n).real univ := measureReal_mono (subset_univ _)
    have hF0 : 0 ≤ (η n).real (F n) := measureReal_nonneg
    have ha0 : 0 ≤ (η n).real univ := measureReal_nonneg
    rw [orderOccupation_mass, hcard]
    constructor
    · exact mul_nonneg (by linarith) hF0
    · have h1 := mul_le_mul_of_nonneg_left hF (show 0 ≤ (n : ℝ) - 3 by linarith)
      have h2 := mul_nonneg hquad ha0
      nlinarith [h1, h2]
  have hR : Summable (fun n => ((orderOccupation n (η n)).real univ / 2 -
      3 * (η n).real univ) / 3) :=
    ((hs.div_const 2).sub (hc.mul_left 3)).div_const 3
  have hsum : Summable (fun n : ℕ => ((n : ℝ) - 3) * (η n).real (F n)) :=
    hR.of_nonneg_of_le (fun n => (hle n).1) (fun n => by linarith [(hle n).2])
  refine ⟨hsum, tsum_nonneg (fun n => (hle n).1), ?_⟩
  have hbound := (hsum.mul_left 3).tsum_le_tsum (fun n => (hle n).2)
    ((hs.div_const 2).sub (hc.mul_left 3))
  rw [tsum_mul_left, (hs.div_const 2).tsum_sub (hc.mul_left 3), tsum_div_const,
    tsum_mul_left, ← hm] at hbound
  exact hbound
end Erdos1017.PhysicalPrimal
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω]
  [StandardBorelSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
section Count
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem FullStationaryClass.three_objective_le_density_of_saturation_null
    (hW : FullStationaryClass d c W m) (hdhalf : d < 1 / 2) (hgap : benchmark d < c)
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    3 * c ≤ d := by
  have hmass := hW.saturated_charge_mass_lower_bound hdhalf hgap
  change (3 * c - d) / 2 ≤ (μ.prod μ).real {p | chargeKernel W p.1 p.2 = 1} / 2 at hmass
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at hmass
  linarith
theorem FullStationaryClass.middle_unsaturated_q_gt
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hgap : benchmark d < c)
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    187 / 1000 < q := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hcount := hW.three_objective_le_density_of_saturation_null hd.2 hgap hnull
  have hfloor := LowerE2Scalar.pairFloor_eq_twoHeadValue (show 0 ≤ q by linarith [hq.1])
  rw [← hdq, ← hvalue] at hfloor
  by_contra hle
  have hpos := MiddleUnsaturatedScalar.pairFloor_pos
    ⟨by linarith [hq.1], le_of_not_gt hle⟩
  linarith
end Count
namespace SelectedHighLowStructure
theorem saturated_pair_or_saturation_null (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1) :
    (∃ r u : S.I, S.IsSaturatedAtomPair r u) ∨
      (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0 := by
  by_cases hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0
  · exact Or.inr hnull
  · left
    apply S.exists_saturated_atom_pair_of_positive_mass hW hd hgap hell
    exact ENNReal.toReal_pos hnull (measure_ne_top _ _)
theorem not_saturated_atom_pair_of_saturation_null (S : SelectedHighLowStructure W m)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) (r u : S.I) :
    ¬S.IsSaturatedAtomPair r u := by
  intro hpair
  have heq := hpair.saturated_mass_eq hW hd hgap hell
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at heq
  have hr : 0 < μ.real {x | S.ρ x = r.val} :=
    ENNReal.toReal_pos (S.hfibers r.val r.property).2.1.ne' (measure_ne_top μ _)
  have hu : 0 < μ.real {x | S.ρ x = u.val} :=
    ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne' (measure_ne_top μ _)
  nlinarith [mul_pos hr hu]
def PrivatePhysicalPrimal.rootExcess {S : SelectedHighLowStructure W m} {i p : S.I}
    (P : S.PrivatePhysicalPrimal i p c) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - 3) * (P.laws n).real {v | ∃ j, S.ρ (v j) = i.val}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem PrivatePhysicalPrimal.laws_two_eq_zero {S : SelectedHighLowStructure W m}
    {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    P.laws 2 = 0 := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let Y : Ω × Ω → ℝ := Function.uncurry (chargeKernel W)
  let T : Set (Ω × Ω) := {p | chargeKernel W p.1 p.2 = 1}
  let Λ := PhysicalPrimal.graphDemand μ
    {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  have hY1 (z : Ω × Ω) : Y z ≤ 1 :=
    (charge_moment_le_adjacency W z).trans (adjacency_moment_mem W z).2
  have hdom : Λ ≤ μ.prod μ := Measure.restrict_le_self
  let ρ := PhysicalPrimal.orderOccupation 2 (P.laws 2)
  have hρdom : ρ ≤ Λ :=
    calc
      ρ ≤ PhysicalPrimal.occupation P.laws :=
        Measure.le_sum (fun n => PhysicalPrimal.orderOccupation n (P.laws n)) 2
      _ = Λ := P.feasible.2.2.2
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ.prod μ) (hρdom.trans hdom)
  have hρmass : ρ.real univ = 2 * (P.laws 2).real univ := by
    rw [show ρ = PhysicalPrimal.orderOccupation 2 (P.laws 2) from rfl,
      PhysicalPrimal.orderOccupation_mass]
    norm_num [show Fintype.card (PhysicalPrimal.PairIndex 2) = 2 by decide]
  have hYi : Integrable Y (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hYρ : Integrable Y ρ := hYi.mono_measure (hρdom.trans hdom)
  have hcharge := (PhysicalPrimal.integral_charge 2 (P.laws 2) Y hYρ).2
  have ht : (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) = (P.laws 2).real univ := by
    rw [integral_congr_ae (P.tight_original 2)]
    simp only [integral_const, smul_eq_mul, mul_one]
  have hslack : (∫ z, 1 - Y z ∂ρ) = 0 := by
    rw [integral_sub (integrable_const 1) hYρ, integral_const, smul_eq_mul, mul_one, hρmass]
    change (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) = (∫ z, Y z ∂ρ) / 2 at hcharge
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun z => sub_nonneg.mpr (hY1 z)))
    ((integrable_const 1).sub hYρ)).mp hslack
  have hconull : T =ᵐ[ρ] univ := by
    filter_upwards [hzero] with z hz
    change 1 - Y z = 0 at hz
    exact ⟨fun _ => mem_univ z, fun _ => by
      change chargeKernel W z.1 z.2 = 1
      change 1 - chargeKernel W z.1 z.2 = 0 at hz
      linarith⟩
  have hρzero : ρ univ = 0 := by
    rw [← measure_congr hconull]
    exact le_antisymm ((hρdom.trans hdom) T |>.trans_eq hnull) bot_le
  have hreal : (P.laws 2).real univ = 0 := by
    have h := congrArg ENNReal.toReal hρzero
    rw [ENNReal.toReal_zero] at h
    change ρ.real univ = 0 at h
    linarith
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
  rcases hreal with h | h
  · exact Measure.measure_univ_eq_zero.mp h
  · exact absurd h (measure_ne_top _ _)
theorem PrivatePhysicalPrimal.rootExcess_le {S : SelectedHighLowStructure W m}
    {i p : S.I} (P : S.PrivatePhysicalPrimal i p c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hnull : (μ.prod μ) {p | chargeKernel W p.1 p.2 = 1} = 0) :
    0 ≤ P.rootExcess ∧ 3 * P.rootExcess ≤ d - 3 * c := by
  let : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  let E : Set (Ω × Ω) := {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  let Λ := PhysicalPrimal.graphDemand μ E
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  let : IsFiniteMeasure Λ := by
    change IsFiniteMeasure ((μ.prod μ).restrict E)
    infer_instance
  have hzero : P.laws 0 = 0 := P.feasible.1
  have hone : P.laws 1 = 0 := P.feasible.2.1
  have htwo := P.laws_two_eq_zero hnull
  obtain ⟨_, hnonneg, hbound⟩ := PhysicalPrimal.excess_le_of_no_order_two P.laws Λ
    hzero hone htwo P.feasible.2.2.2 (fun _ => {v | ∃ j, S.ρ (v j) = i.val})
  have hΛ : Λ.real univ = 2 * d := by
    have hs := (hW.strict_gap_structure hd hgap).strict_support
    have hind : (fun z : Ω × Ω => W.moment CappedColor.adjacency z) =ᵐ[μ.prod μ]
        E.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [PhysicalRepresentative.adjacency_moment_ae_eq W m hs] with z hz
      rw [hz]
      by_cases hz' : PhysicalRepresentative.adjacency W m z.1 z.2 = true
      · rw [indicator_of_mem (show z ∈ E from hz')]
        simp [hz']
      · rw [indicator_of_notMem (show z ∉ E from hz')]
        simp [hz']
    have hdens := hW.density_eq
    unfold density at hdens
    rw [integral_congr_ae hind, integral_indicator hE, setIntegral_const, smul_eq_mul,
      mul_one] at hdens
    change ((μ.prod μ).restrict E).real univ = 2 * d
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [measureReal_def] at hdens
    linarith
  rw [hΛ, P.cost] at hbound
  exact ⟨hnonneg, by unfold PrivatePhysicalPrimal.rootExcess; linarith⟩
end SelectedHighLowStructure
end Erdos1017.CappedModel
end
end
-- E2TwoCenterScalar
section
noncomputable section
open Set
open scoped BigOperators unitInterval
namespace Erdos1017.LowerE2Scalar
private def headPolynomial (q : ℝ) : ℝ :=
  -80 * q ^ 8 - 456 * q ^ 7 - 793 * q ^ 6 + 630 * q ^ 5 + 2173 * q ^ 4 +
    674 * q ^ 3 - 349 * q ^ 2 + 68 * q - 4
private theorem headPolynomial_pos {q : ℝ} (hq : q ∈ Icc (1 / 10 : ℝ) (2 / 9)) :
    0 < headPolynomial q := by
  let x : I := ⟨(90 * q - 9) / 11, by constructor <;> nlinarith [hq.1, hq.2]⟩
  let c : Fin 9 → ℝ := ![1033803 / 5000000, 12500151 / 20000000,
    87122153 / 84000000, 1017225463 / 680400000, 9451407893 / 4592700000,
    923450911 / 330674400, 1871653957 / 496011600, 243053357 / 47829690,
    292950256 / 43046721]
  have hc : ∀ i, (1 / 100 : ℝ) ≤ c i := by intro i; fin_cases i <;> norm_num [c]
  have hp : 0 < ∑ i, c i * bernstein 8 i x := by
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_right (hc i) (bernstein_nonneg (n := 8) (ν := i) (x := x)))
    rw [← Finset.mul_sum, bernstein.probability, mul_one] at hh
    linarith
  convert hp using 1
  norm_num [headPolynomial, c, Fin.sum_univ_succ, bernstein_apply, Nat.choose, x]
  ring
theorem two_center_gapFloor_gt_quarter {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    (1 - multiplier q) / 4 < gapFloor q := by
  have hR := (denominator_pos hq.1.le).ne'
  have hq2 : 2 + q ≠ 0 := by linarith [hq.1]
  have hq2' : q + 2 ≠ 0 := by linarith [hq.1]
  have hid : gapFloor q - (1 - multiplier q) / 4 =
      q * (q - 1) ^ 2 / (2 * denominator q * (q + 2)) := by
    unfold gapFloor multiplier
    field_simp [hq2]
    unfold denominator
    field_simp [hq2, hq2']
    ring
  rw [← sub_pos, hid]
  apply div_pos
  · exact mul_pos hq.1 (sq_pos_of_ne_zero (by linarith [hq.2]))
  · exact mul_pos (mul_pos (by norm_num) (denominator_pos hq.1.le)) (by linarith [hq.1])
private theorem head_certificate {q : ℝ} (hq : q ∈ Icc (1 / 10 : ℝ) (2 / 9)) :
    let X := gapFloor q / (2 * (1 - multiplier q))
    0 < 4 * (gapFloor q) ^ 2 * X -
      (2 * missingMass q - 3 * X - (gapFloor q) ^ 2) ^ 2 := by
  have hqpos : 0 < q := by linarith [hq.1]
  have hR := (denominator_pos hqpos.le).ne'
  have hq0 := hqpos.ne'
  have hq2 : 2 + q ≠ 0 := by linarith
  have hd : 1 - multiplier q ≠ 0 := ne_of_gt (sub_pos.mpr
    (contact_multiplier_mem ⟨hqpos, hq.2⟩).2)
  dsimp
  have hid : 4 * (gapFloor q) ^ 2 * (gapFloor q / (2 * (1 - multiplier q))) -
      (2 * missingMass q - 3 * (gapFloor q / (2 * (1 - multiplier q))) -
        (gapFloor q) ^ 2) ^ 2 = headPolynomial q / (64 * denominator q ^ 4) := by
    have hX : gapFloor q / (2 * (1 - multiplier q)) =
        (q + 2) * (2 * q + 1) / (8 * denominator q) := by
      unfold gapFloor multiplier
      field_simp [hq0, hR, hq2]
      ring
    rw [hX]
    unfold gapFloor missingMass
    field_simp [hR]
    unfold headPolynomial denominator
    ring
  rw [hid]
  exact div_pos (headPolynomial_pos hq) (by positivity)
theorem not_two_center_head_trace {q A gamma : ℝ}
    (hq : q ∈ Icc (1 / 10 : ℝ) (2 / 9)) (hA : 0 ≤ A)
    (hgamma : gapFloor q ≤ gamma)
    (hbudget : gamma ≤ 2 * (1 - multiplier q) * A ^ 2)
    (htrace : 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 2 * missingMass q) : False := by
  have hqpos : 0 < q := by linarith [hq.1]
  have hg := contact_gapFloor_pos hqpos
  have hd : 0 < 2 * (1 - multiplier q) := by
    have hh := (contact_multiplier_mem ⟨hqpos, hq.2⟩).2
    linarith
  let X := gapFloor q / (2 * (1 - multiplier q))
  let V := 2 * missingMass q - 3 * X - (gapFloor q) ^ 2
  have hX : X ≤ A ^ 2 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hgg : (gapFloor q) ^ 2 ≤ gamma ^ 2 := by nlinarith
  have hAg := mul_nonneg hA (sub_nonneg.mpr hgamma)
  have hV : 2 * A * gapFloor q ≤ V := by dsimp [V]; nlinarith
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hs : 4 * A ^ 2 * (gapFloor q) ^ 2 ≤ V ^ 2 := by
    have hh := mul_self_le_mul_self (show 0 ≤ 2 * A * gapFloor q by positivity) hV
    nlinarith only [hh]
  have hprod := mul_le_mul_of_nonneg_right hX (sq_nonneg (gapFloor q))
  have hc := head_certificate hq
  change 0 < 4 * (gapFloor q) ^ 2 * X - V ^ 2 at hc
  nlinarith
private theorem outside_certificate {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) :
    let X := gapFloor q / (2 * (1 - multiplier q))
    let Y := gapFloor q / (2 - multiplier q)
    0 < 16 * X * Y - (1 - 4 * X - Y) ^ 2 := by
  have hR := (denominator_pos hq.1.le).ne'
  have hq0 := hq.1.ne'
  have hq2 : 2 + q ≠ 0 := by linarith [hq.1]
  have hq2' : q + 2 ≠ 0 := by linarith [hq.1]
  have hq3 : 3 * q + 2 ≠ 0 := by linarith [hq.1]
  have hq3' : 2 + q * 3 ≠ 0 := by linarith [hq.1]
  have hq9 : 4 + q * 12 + q ^ 2 * 9 ≠ 0 := by nlinarith [hq.1, sq_nonneg q]
  have h1 : 11 * q ^ 2 + 2 * q - 4 < 0 := by nlinarith [hq.1, hq.2]
  have hq3bound : q ^ 3 ≤ (2 / 9 : ℝ) ^ 3 := pow_le_pow_left₀ hq.1.le hq.2 3
  have h2 : q ^ 3 + 8 * q ^ 2 + 2 * q - 2 < 0 := by nlinarith [hq.1, hq.2]
  dsimp
  have hid :
      16 * (gapFloor q / (2 * (1 - multiplier q))) * (gapFloor q / (2 - multiplier q)) -
        (1 - 4 * (gapFloor q / (2 * (1 - multiplier q))) -
          (gapFloor q / (2 - multiplier q))) ^ 2 =
      q * (11 * q ^ 2 + 2 * q - 4) * (q ^ 3 + 8 * q ^ 2 + 2 * q - 2) /
        ((3 * q + 2) ^ 2 * denominator q ^ 2) := by
    have hX : gapFloor q / (2 * (1 - multiplier q)) =
        (q + 2) * (2 * q + 1) / (8 * denominator q) := by
      unfold gapFloor multiplier
      field_simp [hq0, hR, hq2]
      ring
    have hY : gapFloor q / (2 - multiplier q) =
        q * (2 * q + 1) * (q + 2) / (2 * denominator q * (3 * q + 2)) := by
      unfold gapFloor multiplier
      field_simp [hR, hq2, hq3]
      ring
    rw [hX, hY]
    field_simp [hR, hq3]
    unfold denominator
    ring_nf
    field_simp [hq3', hq9]
    ring
  rw [hid]
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hq.1 h1) h2) (by positivity)
theorem two_center_outside_lt_peak {q A t gamma : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9)) (hA : 0 ≤ A) (ht : 0 ≤ t)
    (hgamma : gapFloor q ≤ gamma)
    (hreverse : gamma ≤ 2 * (1 - multiplier q) * t ^ 2)
    (hforward : gamma ≤ (2 - multiplier q) * A ^ 2) : 1 - 2 * t < A := by
  have hell := contact_multiplier_mem hq
  have hd : 0 < 2 * (1 - multiplier q) := by linarith [hell.2]
  have he : 0 < 2 - multiplier q := by linarith [hell.2]
  let X := gapFloor q / (2 * (1 - multiplier q))
  let Y := gapFloor q / (2 - multiplier q)
  have hX0 : 0 ≤ X := (div_nonneg (contact_gapFloor_pos hq.1).le hd.le)
  have hX : X ≤ t ^ 2 := (div_le_iff₀ hd).mpr (by nlinarith)
  have hY : Y ≤ A ^ 2 := (div_le_iff₀ he).mpr (by nlinarith)
  by_contra hn
  have hsum : 2 * t + A ≤ 1 := by linarith
  have hsq : (2 * t + A) ^ 2 ≤ 1 := by nlinarith
  let D := 1 - 4 * X - Y
  have hD : 4 * t * A ≤ D := by dsimp [D]; nlinarith
  have hs : 16 * t ^ 2 * A ^ 2 ≤ D ^ 2 := by
    have hh := mul_self_le_mul_self (show 0 ≤ 4 * t * A by positivity) hD
    nlinarith only [hh]
  have hprod := mul_le_mul hX hY (div_nonneg (contact_gapFloor_pos hq.1).le he.le)
    (sq_nonneg t)
  have hc := outside_certificate hq
  change 0 < 16 * X * Y - D ^ 2 at hc
  nlinarith
end Erdos1017.LowerE2Scalar
end
end
-- CoveredE2ExteriorGates
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredOneExterior
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {d c m q : ℝ}
theorem no_e2_one_exterior (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 4) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (y₀ : Coefficients) (hy₀ : y₀ ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge y₀ (label p.1) (label p.2)) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let x := μ.real (label ⁻¹' {2})
  let e := μ.real (label ⁻¹' {3})
  have hpos (i : Fin 4) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hx : 0 < x := hpos 2
  have he : 0 < e := hpos 3
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (y : Coefficients) (hy : y ∈ feasible) : objective b x e y ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) y hy
    rwa [hW.objective_eq] at h
  have hvalue : objective b x e y₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel y₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge y₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    dsimp only at hi
    change objective b x e y₀ = c - a * b
    linarith only [hi]
  apply no_optimal_face_with_own_rows_moments hb hx he ⟨y₀, hy₀, hvalue⟩ hmax
  intro y hy
  obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
    hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
    label hlabel hpositive (blockCharge y₀) (Eventually.of_forall hmom) y hy.1
    (by simpa only [hW.objective_eq] using hy.2)
  have hV' : FullStationaryClass d c V m' := by
    rwa [hW.density_eq, hW.objective_eq] at hV
  have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
      FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
        CappedModel.objective V - benchmark (density V) := by
    intro ν _ T hT
    simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
      hglobal ν T hT
  obtain ⟨_, hell, _⟩ :=
    hV'.e2_general_contact_parameters hq hdq hbenchmark hderiv hgap hglobalV
  obtain ⟨hcoords, ht, hrow, hrepeat⟩ := own_row_parameters hV' hd hgap label hlabel
    hpositive y hy.1 hmomV
  have hmoment := exists_tightMomentData_of_fullStationaryClass label hlabel y hy.1 V hV'
    hd hgap hmomV
  exact ⟨-m', hcoords, ht, hell.1, hrow, hmoment, hrepeat⟩
end Erdos1017.CoveredOneExterior
namespace Erdos1017.CoveredTwoExterior
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem no_e2_five_region (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x₀ : Coefficients) (hx₀ : x₀ ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x₀ (label p.1) (label p.2)) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let c1 := μ.real (label ⁻¹' {2})
  let c2 := μ.real (label ⁻¹' {3})
  let e := μ.real (label ⁻¹' {4})
  have hpos (i : Fin 5) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hc1 : 0 < c1 := hpos 2
  have hc2 : 0 < c2 := hpos 3
  have he : 0 < e := hpos 4
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (x : Coefficients) (hx : x ∈ feasible) :
      TwoHeadVertexComparison.objective b c1 c2 e x ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hW.objective_eq] at h
  have hvalue : TwoHeadVertexComparison.objective b c1 c2 e x₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel x₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge x₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    change TwoHeadVertexComparison.objective b c1 c2 e x₀ = c - a * b
    linarith only [hi]
  apply TwoHeadVertexComparison.no_optimal_face_with_strict_repeat hb hc1 hc2 he
    ⟨x₀, hx₀, hvalue⟩ hmax
  · intro x hx
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
          CappedModel.objective V - benchmark (density V) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
        hglobal ν T hT
    obtain ⟨_, hell, _⟩ :=
      hV'.e2_general_contact_parameters hq hdq hbenchmark hderiv hgap hglobalV
    have hA (z w : Ω) : adjacencyKernel V z w =
        if blockAdjacency (label z) (label w) = true then 1 else 0 := (hmomV (z, w)).1
    have hY (z w : Ω) : chargeKernel V z w = blockCharge x (label z) (label w) :=
      (hmomV (z, w)).2
    obtain ⟨_, _, _, _, hrow, _⟩ :=
      hV'.coveredTwoExterior_own_rows hd hgap x label hlabel hpositive hA hY
    obtain ⟨hgamma, hc1, hc2, hq⟩ :=
      hV'.coveredTwoExterior_copy_margins hd hgap x hx.1 label hlabel hpositive hA hY
    have hstars := stars_gt_own_multiplier hV' hd hgap label hlabel hpositive x hx.1 hmomV
    exact ⟨-m', 2 * (c - m' * d) + m' - m' * a, hell.1, hgamma,
      hstars.1.le, hstars.2.le, hc1, hc2, hq, hrow⟩
  · intro x hx y hy D hD hfull
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    have hnot := no_affordable_repeat hV' hd hgap label hlabel hpositive x hx.1 hmomV
    by_contra hbound
    have hbound : D ≤ x 3 := le_of_not_gt hbound
    rcases hy with hy | hy
    · subst y
      exact hnot (Or.inl ⟨D, hD, hbound, hfull⟩)
    · subst y
      exact hnot (Or.inr ⟨D, hD, by simpa [VertexRepeat.swap] using hbound, hfull⟩)
end Erdos1017.CoveredTwoExterior
end
end
-- CoveredE2NeighborGate
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredTwoExteriorNeighbor
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m q : ℝ}
theorem no_e2_five_region (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Ioc (0 : ℝ) (2 / 9))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hbenchmark : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → CappedModel.objective V - benchmark (density V) ≤
        CappedModel.objective W - benchmark (density W))
    (hphysical : ∀ p, ∀ᵐ z ∂W.kernel p,
      CappedColor.charge z = conditionalCharge W p * CappedColor.adjacency z)
    (label : Ω → Fin 5) (hlabel : Measurable label)
    (hpositive : ∀ i, 0 < μ (label ⁻¹' {i}))
    (x₀ : Coefficients) (hx₀ : x₀ ∈ feasible)
    (hmom : ∀ p : Ω × Ω,
      W.moment CappedColor.adjacency p =
        (if blockAdjacency (label p.1) (label p.2) = true then 1 else 0) ∧
      W.moment CappedColor.charge p = blockCharge x₀ (label p.1) (label p.2)) : False := by
  let a := μ.real (label ⁻¹' {0})
  let b := μ.real (label ⁻¹' {1})
  let c1 := μ.real (label ⁻¹' {2})
  let c2 := μ.real (label ⁻¹' {3})
  let u := μ.real (label ⁻¹' {4})
  have hpos (i : Fin 5) : 0 < μ.real (label ⁻¹' {i}) :=
    ENNReal.toReal_pos (hpositive i).ne' (measure_ne_top _ _)
  have hb : 0 < b := hpos 1
  have hc1 : 0 < c1 := hpos 2
  have hc2 : 0 < c2 := hpos 3
  have hu : 0 < u := hpos 4
  have hopt : CappedModel.objective W = FractionalGraph.densityLimit (density W) := by
    rw [hW.objective_eq, hW.density_eq]
    exact hW.optimal
  have hmax (x : Coefficients) (hx : x ∈ feasible) :
      CoveredTwoExteriorNeighbor.objective a b c1 c2 u x ≤ c - a * b := by
    have h := block_objective_le_full_optimum W hopt label hlabel
      (Eventually.of_forall (fun p => (hmom p).1)) x hx
    rwa [hW.objective_eq] at h
  have hvalue : CoveredTwoExteriorNeighbor.objective a b c1 c2 u x₀ = c - a * b := by
    have hi := block_physicalObjective (μ := μ) label hlabel x₀
    have ho : FiniteCappedSamplingCost.physicalObjective μ
        (fun v w => blockCharge x₀ (label v) (label w)) = CappedModel.objective W := by
      unfold CappedModel.objective FiniteCappedSamplingCost.physicalObjective
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun p => (hmom p).2.symm))
    rw [ho, hW.objective_eq] at hi
    change CoveredTwoExteriorNeighbor.objective a b c1 c2 u x₀ = c - a * b
    linarith only [hi]
  have hab : a < b :=
    a_lt_b_of_fullStationaryClass hW hd hgap label hlabel hpositive x₀ hx₀ hmom
  apply no_optimal_face_with_strict_repeat hab hb hc1 hc2 hu
    ⟨x₀, hx₀, hvalue⟩ hmax
  · intro x hx
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    have hglobalV : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Model Ω ν),
        FullFeasible T → CappedModel.objective T - benchmark (density T) ≤
          CappedModel.objective V - benchmark (density V) := by
      intro ν _ T hT
      simpa only [hW.objective_eq, hW.density_eq, hV'.objective_eq, hV'.density_eq] using
        hglobal ν T hT
    obtain ⟨_, hell, _⟩ :=
      hV'.e2_general_contact_parameters hq hdq hbenchmark hderiv hgap hglobalV
    exact own_coefficients_pos hV' hd hgap label hlabel hpositive x hx.1 hell.1 hmomV
  · intro x hx y hy D _hD hfull
    obtain ⟨V, m', hV, hmomV, _, _⟩ := exists_active_block_fullStationaryClass W hW.full hopt
      hphysical (by rwa [hW.density_eq]) (by rwa [hW.density_eq, hW.objective_eq])
      label hlabel hpositive (blockCharge x₀) (Eventually.of_forall hmom) x hx.1
      (by simpa only [hW.objective_eq] using hx.2)
    have hV' : FullStationaryClass d c V m' := by
      rwa [hW.density_eq, hW.objective_eq] at hV
    exact repeat_penalties_gt_cross hV' hd hgap label hlabel hpositive x hx.1 hmomV
      y hy D hfull
end Erdos1017.CoveredTwoExteriorNeighbor
end
end
