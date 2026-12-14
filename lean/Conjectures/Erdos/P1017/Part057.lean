import Conjectures.Erdos.P1017.Part056

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedUpperE2UniversalGeometry
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
open scoped Classical
private theorem universal_star_capacity_at_delta {A ell u v : ℝ}
    (hA : 1 / 3 ≤ A) (hell : 0 ≤ ell) (hu : u ≤ 1 - ell) (hv : v ≤ 1) :
    A * (u + v - ell) + (1 - 2 * A) *
      (max (1 - ell - v) 0 + (1 - ell - u)) ≤ 2 * A * (1 - ell) := by
  have hcoef : 0 ≤ 3 * A - 1 := by linarith
  have hA0 : 0 ≤ A := by linarith
  by_cases h : 0 ≤ 1 - ell - v
  · rw [max_eq_left h]
    have ht := mul_nonneg hcoef (show 0 ≤ 2 * (1 - ell) - u - v by linarith)
    nlinarith [mul_nonneg hA0 hell]
  · rw [max_eq_right (le_of_not_ge h)]
    have ht := mul_nonneg hcoef (show 0 ≤ 1 - ell - u by linarith)
    have hv' := mul_nonneg hA0 (show 0 ≤ 1 - v by linarith)
    nlinarith
private theorem universal_star_capacity_above_delta {A ell u v : ℝ}
    (hA : 1 / 3 ≤ A) (hAhalf : A ≤ 1 / 2) (hell : 0 ≤ ell)
    (hu : 1 - ell ≤ u) (hv : v ≤ 1) :
    A * (u + v - ell) + (1 - 2 * A) *
      (max (1 - ell - v) 0 + max (1 - ell - u) 0) ≤
        A * (u + 1 - ell) := by
  rw [max_eq_right (by linarith : 1 - ell - u ≤ 0)]
  have hcoef : 0 ≤ 3 * A - 1 := by linarith
  have hcoef' : 0 ≤ 1 - 2 * A := by linarith
  have hA0 : 0 ≤ A := by linarith
  by_cases h : 0 ≤ 1 - ell - v
  · rw [max_eq_left h]
    have ht := mul_nonneg hcoef (show 0 ≤ 1 - ell - v by linarith)
    have ht' := mul_nonneg hcoef' (show 0 ≤ u - (1 - ell) by linarith)
    nlinarith [mul_nonneg hA0 hell]
  · rw [max_eq_right (le_of_not_ge h)]
    have ht := mul_nonneg hcoef' (show 0 ≤ u - (1 - ell) by linarith)
    have hv' := mul_nonneg hA0 (show 0 ≤ 1 - v by linarith)
    nlinarith
private theorem universal_majorant_cover (ell u v : ℝ)
    (b0 b1 b2 : Bool) (i : Prop) [Decidable i]
    (h0 : b0 = false ↔ i) (h1 : i → b1 = true) (h2 : i → b2 = true)
    (hell : 1 / 2 ≤ ell) :
    TriangleInsertion.majorant ell (u + v) (1 - v) (1 - u) b0 b1 b2 ≤
      (if i then u + v - ell else 0) +
        (if b1 = false then max (1 - ell - v) 0 else 0) +
        (if b2 = false then max (1 - ell - u) 0 else 0) := by
  by_cases hi : i
  · have hb0 := h0.mpr hi
    simp [TriangleInsertion.majorant, hi, hb0, h1 hi, h2 hi]
  · have hb0 : b0 = true := by cases b0 <;> simp_all
    cases b1 <;> cases b2 <;>
      simp only [TriangleInsertion.majorant, hb0, hi, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
    all_goals linarith [le_max_left (1 - ell - v) 0,
      le_max_right (1 - ell - v) 0,
      le_max_left (1 - ell - u) 0, le_max_right (1 - ell - u) 0]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m c : ℝ}
def universalUpperE2BadRegion (S : SelectedHighLowStructure W m) (r p : S.I)
    (d c : ℝ) : Set Ω :=
  (({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ) ∩
    {x | S.rootChargeRow r x <
      3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalUpperE2BadRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) (d c : ℝ) : MeasurableSet (S.universalUpperE2BadRegion r p d c) :=
  (((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl).inter
    (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const)
theorem universal_upperE2_initial_guards
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Icc (1 / 5 : ℝ) (213 / 1000))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (huniv : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = r.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = r.val then 0 else 1)
    (hpeak : S.IsCommonForwardPeak d c r)
    (hpositive : 0 < PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) {x | S.ρ x = r.val}) :
    1 / 3 < S.originalAtomMass r ∧ S.originalAtomMass r < 2 / 5 ∧
      2 * S.originalAtomMass r * (1 + m) < 3 * (2 * (c - m * d) + m) := by
  let A := S.originalAtomMass r
  let γ := 2 * (c - m * d) + m
  have hmass := UpperE2Parameter.missingMass_mem hq
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    rw [hdq]
    constructor <;> linarith [hmass.1, hmass.2]
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨hm, hell, hfloor⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  obtain ⟨hΔ, i, hi, _, hpi, _, _, _⟩ :=
    S.exists_original_upper_e2_peak_gt_third hW hq hdq hvalue hderiv hgap hglobal
  have hir : i = r := (hpi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  have hA : 1 / 3 < A := hi
  have hN := S.universal_atom_neutral r hW hd hgap huniv
  have hbody := hW.bodyPositiveEnergy_eq_physicalBody hd hgap
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1
  have hphysical : 0 < ∫ z : Ω × Ω,
      (IndependentAtomCopy.positiveBody (PhysicalRepresentative.charge W m)
        {x | S.ρ x = r.val} z.1 z.2) ^ 2 ∂μ.prod μ := by
    rw [hbody] at hpositive
    exact hpositive
  have htrace := S.universal_positive_body_trace r hW hd hgap hN hphysical
  have hAlt : A < 2 / 5 := by
    have hγpos : 0 < γ := (LowerE2Scalar.contact_gapFloor_pos hq'.1).trans hfloor
    have hmissing : 1 - 2 * d = LowerE2Scalar.missingMass q := by rw [hdq]; ring
    have hγnonneg : 0 ≤ 2 * A * γ := mul_nonneg (by linarith [hA]) (by linarith)
    have hγsq : 0 ≤ γ ^ 2 := sq_nonneg γ
    change 3 * A ^ 2 + 2 * A * γ + γ ^ 2 ≤ 2 * (1 - 2 * d) at htrace
    rw [hmissing] at htrace
    by_contra hn
    have hAge : 2 / 5 ≤ A := le_of_not_gt hn
    have hAsq : (2 / 5 : ℝ) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hAge 2
    nlinarith [hmass.2]
  have hδpos : 0 < 1 + m := by linarith [hell.2]
  have hδbound : 1 + m < 1 / 5 := by
    rw [hm]
    linarith [UpperE2Parameter.multiplier_mem hq |>.1]
  have hprod : A * (1 + m) < (2 / 5 : ℝ) * (1 / 5) := by
    calc
      A * (1 + m) < (2 / 5 : ℝ) * (1 + m) :=
        mul_lt_mul_of_pos_right hAlt hδpos
      _ < (2 / 5 : ℝ) * (1 / 5) :=
        mul_lt_mul_of_pos_left hδbound (by norm_num)
  have hγ : (7 / 122 : ℝ) < γ :=
    (UpperE2Parameter.gapFloor_ge hq).trans_lt hfloor
  exact ⟨hA, hAlt, by dsimp [A, γ] at *; linarith⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem first_star_gt_delta_of_insertion_and_capacity
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (ell ν : ℝ) (hell : ell ∈ Icc (1 / 2 : ℝ) 1)
    (v : Fin 3 → Ω) (I : Set Ω) (hI : MeasurableSet I)
    (hA : 1 / 3 ≤ μ.real I)
    (hmargin : 2 * μ.real I * (1 - ell) < 3 * (ν - ell))
    (hold : Y (v 0, v 1) + Y (v 0, v 2) + Y (v 1, v 2) = 1)
    (hroot : ∀ᵐ z ∂μ, G (z, v 0) = false ↔ z ∈ I)
    (h1 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 1) = true)
    (h2 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 2) = true)
    (hmean : ∀ i : Fin 3, (∫ z, Y (z, v i) +
      ell * (if G (z, v i) then 1 else 0) ∂μ) = ν)
    (hmissing1 : μ.real {z | G (z, v 1) = false} ≤ 1 - 2 * μ.real I)
    (hmissing2 : μ.real {z | G (z, v 2) = false} ≤ 1 - 2 * μ.real I)
    (hinsertion : ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
        TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
          (Y (v 0, v 1) + Y (v 1, v 2)) (Y (v 0, v 2) + Y (v 1, v 2))
          (G (z, v 0)) (G (z, v 1)) (G (z, v 2))) :
    1 - ell < Y (v 0, v 1) := by
  classical
  by_contra hpos
  let u := Y (v 0, v 1)
  let w := Y (v 0, v 2)
  have hu : u ≤ 1 - ell := le_of_not_gt hpos
  have hell0 : 0 ≤ ell := by linarith [hell.1]
  let F1 := {z | G (z, v 1) = false}
  let F2 := {z | G (z, v 2) = false}
  have hF1 : MeasurableSet F1 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  have hF2 : MeasurableSet F2 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  let L := fun z => Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
    ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
      (if G (z, v 2) then 0 else 1))
  let R := fun z => I.indicator (fun _ => u + w - ell) z +
    F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => 1 - ell - u) z
  have hle : L ≤ᵐ[μ] R := by
    filter_upwards [hinsertion, hroot, h1, h2] with z hi hr h1 h2
    have hs1 : Y (v 0, v 1) + Y (v 1, v 2) = 1 - w := by dsimp [w]; linarith
    have hs2 : Y (v 0, v 2) + Y (v 1, v 2) = 1 - u := by dsimp [u]; linarith
    rw [hs1, hs2] at hi
    have hm := universal_majorant_cover ell u w
      (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) (z ∈ I) hr h1 h2 hell.1
    rw [max_eq_left (show 0 ≤ 1 - ell - u by linarith)] at hm
    have hh := hi.trans hm
    simpa only [L, R, u, w, F1, F2, Set.indicator, mem_ofPred_eq] using hh
  let f := fun i : Fin 3 => fun z => Y (z, v i) + ell * (if G (z, v i) then 1 else 0)
  have hf (i : Fin 3) : Integrable (f i) μ := by
    have hy : Integrable (fun z => Y (z, v i)) μ := Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hbound (z, v i)))
    have hg : Integrable (fun z => if G (z, v i) then (1 : ℝ) else 0) μ :=
      Integrable.of_bound
        (Measurable.ite ((hG.comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall (fun z => by cases G (z, v i) <;> norm_num))
    exact hy.add (hg.const_mul ell)
  have hL : L = fun z => f 0 z + f 1 z + f 2 z - 3 * ell := by
    funext z
    cases h0 : G (z, v 0) <;> cases h1 : G (z, v 1) <;> cases h2 : G (z, v 2) <;>
      simp [L, f, h0, h1, h2] <;> ring
  have hiL : Integrable L μ := by
    rw [hL]
    exact (((hf 0).add (hf 1)).add (hf 2)).sub (integrable_const (3 * ell))
  have hmeanL : (∫ z, L z ∂μ) = 3 * (ν - ell) := by
    rw [hL, integral_sub, integral_add, integral_add]
    change (∫ z, f 0 z ∂μ) + (∫ z, f 1 z ∂μ) + (∫ z, f 2 z ∂μ) - _ = _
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
  have hi0 : Integrable (I.indicator (fun _ : Ω => u + w - ell)) μ :=
    (integrable_const _).indicator hI
  have hi1 : Integrable (F1.indicator (fun _ : Ω => max (1 - ell - w) 0)) μ :=
    (integrable_const _).indicator hF1
  have hi2 : Integrable (F2.indicator (fun _ : Ω => 1 - ell - u)) μ :=
    (integrable_const _).indicator hF2
  have hiR : Integrable R μ := (hi0.add hi1).add hi2
  have hmeanR : (∫ z, R z ∂μ) = μ.real I * (u + w - ell) +
      μ.real F1 * max (1 - ell - w) 0 + μ.real F2 * (1 - ell - u) := by
    rw [show R = fun z => I.indicator (fun _ => u + w - ell) z +
      F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => 1 - ell - u) z from rfl,
      integral_add, integral_add,
      integral_indicator hI, integral_indicator hF1, integral_indicator hF2]
    simp only [setIntegral_const, smul_eq_mul]
    all_goals first
      | exact hi0
      | exact hi1
      | exact hi2
      | exact hi0.add hi1
  have hh := integral_mono_ae hiL hiR hle
  rw [hmeanL, hmeanR] at hh
  have hm1 := mul_le_mul_of_nonneg_right hmissing1 (le_max_right (1 - ell - w) 0)
  have hm2 := mul_le_mul_of_nonneg_right hmissing2 (show 0 ≤ 1 - ell - u by linarith [hell.2])
  have hscalar := universal_star_capacity_at_delta hA hell0 hu (hcap (v 0, v 2))
  change 3 * (ν - ell) ≤ μ.real I * (u + w - ell) +
    μ.real {z | G (z, v 1) = false} * max (1 - ell - w) 0 +
    μ.real {z | G (z, v 2) = false} * (1 - ell - u) at hh
  change μ.real I * (u + w - ell) + (1 - 2 * μ.real I) *
    (max (1 - ell - w) 0 + (1 - ell - u)) ≤ 2 * μ.real I * (1 - ell) at hscalar
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem first_star_integral_bound_above_delta
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (ell ν : ℝ) (hell : ell ∈ Icc (1 / 2 : ℝ) 1)
    (v : Fin 3 → Ω) (I : Set Ω) (hI : MeasurableSet I)
    (hA : 1 / 3 ≤ μ.real I) (hAhalf : μ.real I ≤ 1 / 2)
    (hold : Y (v 0, v 1) + Y (v 0, v 2) + Y (v 1, v 2) = 1)
    (hroot : ∀ᵐ z ∂μ, G (z, v 0) = false ↔ z ∈ I)
    (h1 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 1) = true)
    (h2 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 2) = true)
    (hmean : ∀ i : Fin 3, (∫ z, Y (z, v i) +
      ell * (if G (z, v i) then 1 else 0) ∂μ) = ν)
    (hmissing1 : μ.real {z | G (z, v 1) = false} ≤ 1 - 2 * μ.real I)
    (hmissing2 : μ.real {z | G (z, v 2) = false} ≤ 1 - 2 * μ.real I)
    (hinsertion : ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
        TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
          (Y (v 0, v 1) + Y (v 1, v 2)) (Y (v 0, v 2) + Y (v 1, v 2))
          (G (z, v 0)) (G (z, v 1)) (G (z, v 2)))
    (hu : 1 - ell ≤ Y (v 0, v 1)) :
    3 * (ν - ell) ≤ μ.real I * (Y (v 0, v 1) + 1 - ell) := by
  classical
  let u := Y (v 0, v 1)
  let w := Y (v 0, v 2)
  let F1 := {z | G (z, v 1) = false}
  let F2 := {z | G (z, v 2) = false}
  have hF1 : MeasurableSet F1 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  have hF2 : MeasurableSet F2 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  let L := fun z => Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
    ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
      (if G (z, v 2) then 0 else 1))
  let R := fun z => I.indicator (fun _ => u + w - ell) z +
    F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => max (1 - ell - u) 0) z
  have hle : L ≤ᵐ[μ] R := by
    filter_upwards [hinsertion, hroot, h1, h2] with z hi hr h1 h2
    have hs1 : Y (v 0, v 1) + Y (v 1, v 2) = 1 - w := by dsimp [w]; linarith
    have hs2 : Y (v 0, v 2) + Y (v 1, v 2) = 1 - u := by dsimp [u]; linarith
    rw [hs1, hs2] at hi
    have hm := universal_majorant_cover ell u w
      (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) (z ∈ I) hr h1 h2 hell.1
    have hh := hi.trans hm
    simpa only [L, R, u, w, F1, F2, Set.indicator, mem_ofPred_eq] using hh
  let f := fun i : Fin 3 => fun z => Y (z, v i) + ell * (if G (z, v i) then 1 else 0)
  have hf (i : Fin 3) : Integrable (f i) μ := by
    have hy : Integrable (fun z => Y (z, v i)) μ := Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hbound (z, v i)))
    have hg : Integrable (fun z => if G (z, v i) then (1 : ℝ) else 0) μ :=
      Integrable.of_bound
        (Measurable.ite ((hG.comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall (fun z => by cases G (z, v i) <;> norm_num))
    exact hy.add (hg.const_mul ell)
  have hL : L = fun z => f 0 z + f 1 z + f 2 z - 3 * ell := by
    funext z
    cases h0 : G (z, v 0) <;> cases h1 : G (z, v 1) <;> cases h2 : G (z, v 2) <;>
      simp [L, f, h0, h1, h2] <;> ring
  have hiL : Integrable L μ := by
    rw [hL]
    exact (((hf 0).add (hf 1)).add (hf 2)).sub (integrable_const (3 * ell))
  have hmeanL : (∫ z, L z ∂μ) = 3 * (ν - ell) := by
    rw [hL, integral_sub, integral_add, integral_add]
    change (∫ z, f 0 z ∂μ) + (∫ z, f 1 z ∂μ) + (∫ z, f 2 z ∂μ) - _ = _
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
  have hi0 : Integrable (I.indicator (fun _ : Ω => u + w - ell)) μ :=
    (integrable_const _).indicator hI
  have hi1 : Integrable (F1.indicator (fun _ : Ω => max (1 - ell - w) 0)) μ :=
    (integrable_const _).indicator hF1
  have hi2 : Integrable (F2.indicator (fun _ : Ω => max (1 - ell - u) 0)) μ :=
    (integrable_const _).indicator hF2
  have hiR : Integrable R μ := (hi0.add hi1).add hi2
  have hmeanR : (∫ z, R z ∂μ) = μ.real I * (u + w - ell) +
      μ.real F1 * max (1 - ell - w) 0 + μ.real F2 * max (1 - ell - u) 0 := by
    rw [show R = fun z => I.indicator (fun _ => u + w - ell) z +
      F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => max (1 - ell - u) 0) z from rfl,
      integral_add, integral_add,
      integral_indicator hI, integral_indicator hF1, integral_indicator hF2]
    simp only [setIntegral_const, smul_eq_mul]
    all_goals first
      | exact hi0
      | exact hi1
      | exact hi2
      | exact hi0.add hi1
  have hh := integral_mono_ae hiL hiR hle
  rw [hmeanL, hmeanR] at hh
  have hm1 := mul_le_mul_of_nonneg_right hmissing1 (le_max_right (1 - ell - w) 0)
  have hm2 := mul_le_mul_of_nonneg_right hmissing2 (le_max_right (1 - ell - u) 0)
  have hscalar := universal_star_capacity_above_delta hA hAhalf (by linarith [hell.1])
    hu (hcap (v 0, v 2))
  change 3 * (ν - ell) ≤ μ.real I * (u + w - ell) +
    μ.real {z | G (z, v 1) = false} * max (1 - ell - w) 0 +
    μ.real {z | G (z, v 2) = false} * max (1 - ell - u) 0 at hh
  change μ.real I * (u + w - ell) + (1 - 2 * μ.real I) *
    (max (1 - ell - w) 0 + max (1 - ell - u) 0) ≤
      μ.real I * (u + 1 - ell) at hscalar
  nlinarith
private theorem ae_partner_exterior_missing_capacity
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ, S.ρ x ≠ r.val → S.ρ x ≠ p.val →
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
        1 - 2 * μ.real {z | S.ρ z = r.val} := by
  filter_upwards [(ae_restrict_iff' (((S.hfibers r.val r.property).1.union
      (S.hfibers p.val p.property).1).compl)).mp
      (S.ae_universalPartner_exterior_degree_ge_twice_mass r p hpair hW hd hgap hell hN),
    Measure.ae_ae_of_ae_prod (PhysicalRepresentative.adjacency_moment_ae_eq W m
      (hW.strict_gap_structure hd hgap).strict_support)] with x hg hp hx hxp
  let F := {z | PhysicalRepresentative.adjacency W m x z = false}
  have hF : MeasurableSet F :=
    (PhysicalRepresentative.measurable_adjacency W m).comp
      (measurable_const.prodMk measurable_id) (measurableSet_singleton false)
  have heq : F.indicator (fun _ : Ω => (1 : ℝ)) =ᵐ[μ]
      (fun z => 1 - adjacencyKernel W x z) := by
    filter_upwards [hp] with z hz
    change W.moment CappedColor.adjacency (x, z) = _ at hz
    change F.indicator (fun _ => (1 : ℝ)) z = 1 - W.moment CappedColor.adjacency (x, z)
    rw [hz]
    cases he : PhysicalRepresentative.adjacency W m x z <;> simp [F, he]
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have he := integral_congr_ae heq
  rw [integral_indicator hF, setIntegral_const, smul_eq_mul, mul_one,
    integral_sub (integrable_const 1) hi, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at he
  change μ.real F ≤ _
  linarith [hg (fun h => h.elim hx hxp)]
private theorem ae_hole_partner_nonedge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.universalPartnerHoleRegion r p →
      S.ρ q.2 = p.val → PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (S.ae_root_adjacency p hW hd hgap)
  filter_upwards [hswap] with q hq hH hp
  have he := hq hp
  have hnot : q.1 ∉ S.rootNeighborhood p := by
    intro hN
    exact hH (Or.inr hN)
  cases hA : PhysicalRepresentative.adjacency W m q.1 q.2 with
  | false => rfl
  | true =>
      rw [PhysicalRepresentative.adjacency_symm W m q.1 q.2] at hA
      exact False.elim (hnot (he.mp hA))
theorem ae_universalPartnerHole_degree_le_one_sub_partner_mass
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (∫ z, adjacencyKernel W x z ∂μ) ≤ 1 - S.originalAtomMass p := by
  let P := {x | S.ρ x = p.val}
  let H := S.universalPartnerHoleRegion r p
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hAdjPH : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict H),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict P).prod (μ.restrict H) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hle (S.ae_root_adjacency p hW hd hgap),
      ae_mono hle (PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hH)]
      with q hr he hp hH'
    have hnotN : q.2 ∉ S.rootNeighborhood p := fun h => hH' (Or.inr h)
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases hA : PhysicalRepresentative.adjacency W m q.1 q.2 with
      | false => rfl
      | true => exact False.elim (hnotN ((hr hp).mp hA))
    change adjacencyKernel W q.1 q.2 = _ at he
    rw [he, hfalse]
    norm_num
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict H) (ν := μ.restrict P)).quasiMeasurePreserving
  have hAdjHP : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict P),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle : (μ.restrict H).prod (μ.restrict P) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hswap.ae hAdjPH, ae_mono hle (adjacencyKernel_symm W)]
      with q hz hs
    change adjacencyKernel W q.2 q.1 = 0 at hz
    exact hs.trans hz
  have hsec := Measure.ae_ae_of_ae_prod hAdjHP
  filter_upwards [hsec] with x hx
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
  have hle := integral_mono_ae hi ((integrable_const 1).sub hiP) hpoint
  change (∫ y, adjacencyKernel W x y ∂μ) ≤
    ∫ y, (1 : ℝ) - P.indicator (fun _ => (1 : ℝ)) y ∂μ at hle
  rw [integral_sub (integrable_const 1) hiP, integral_const, probReal_univ,
    one_smul] at hle
  have hiPeq : (∫ y, P.indicator (fun _ => (1 : ℝ)) y ∂μ) = μ.real P :=
    integral_indicator_one hP
  rw [hiPeq] at hle
  exact hle
omit [StandardBorelSpace Ω] [MeasurableEq Ω] in
private theorem orderRootLeaves_zero_of_no_incidence
    {n : ℕ} (ρ : Measure (Fin n → Ω)) (I B : Set Ω) (hB : MeasurableSet B)
    (hno : ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → v i ∈ I → v j ∈ B → False) :
    PhysicalPrimal.orderRootLeaves n ρ I B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with v hv hm
  exact hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
private theorem ae_all_pairs_of_pair_AC_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (ρ : Measure (Fin n → Ω))
    (hpairs : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (P : Ω × Ω → Prop) (hP : ∀ᵐ p ∂μ.prod μ, P p) :
    ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → P (v i, v j) := by
  simp only [ae_all_iff]
  intro i j hij
  exact ae_of_ae_map ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j)).aemeasurable ((hpairs i j hij).ae_le hP)
private theorem ae_all_coordinates_of_pair_AC_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (ρ : Measure (Fin n → Ω))
    (hpairs : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (P : Ω → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ v ∂ρ, ∀ i, P (v i) := by
  simp only [ae_all_iff]
  intro i
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
    ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs
      μ hn ρ hpairs i).ae_le hP)
theorem ae_permuted_rooted_triangle_star_gt_delta (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < μ.real {x | S.ρ x = r.val})
    (hAhalf : μ.real {x | S.ρ x = r.val} ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * μ.real {x | S.ρ x = r.val} * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂ρ, ∀ e : Equiv.Perm (Fin 3),
      S.ρ (v (e 0)) = r.val →
        S.ρ (v (e 1)) ≠ p.val → S.ρ (v (e 2)) ≠ p.val →
          1 + m < S.rootChargeRow r (v (e 1)) ∧
            3 * (2 * (c - m * d) + m) / μ.real {x | S.ρ x = r.val} - (1 + m) ≤
              S.rootChargeRow r (v (e 1)) := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let I := {x | S.ρ x = r.val}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hs := hW.strict_gap_structure hd hgap
  have htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro n _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
      hW.deterministic n] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hins := PhysicalTriangleExposure.ae_insertion_le_majorant_permutations G
    (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) Y (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_symm W m) 3 (by norm_num)
    (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2)
    (fun p => PhysicalRepresentative.charge_zero_of_nonedge W m p.1 p.2)
    htest (-m) ρ hpairs hclique htight
  have hroot := S.neutral_atom_physical_adjacency r hW hd hgap hN
  have hvertex : ∀ᵐ x ∂μ,
      ((∫ z, Y (z, x) + (-m) * (if G (z, x) then 1 else 0) ∂μ) = 2 * (c - m * d)) ∧
      (S.ρ x = r.val → ∀ᵐ z ∂μ, G (z, x) = false ↔ z ∈ I) ∧
      (S.ρ x ≠ r.val → ∀ᵐ z ∂μ, z ∈ I → G (z, x) = true) ∧
      (S.ρ x ≠ r.val → S.ρ x ≠ p.val →
        μ.real {z | G (z, x) = false} ≤ 1 - 2 * μ.real I) := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot
    filter_upwards [S.ae_physical_shifted_column_stationary hW hd hgap,
      Measure.ae_ae_of_ae_prod hroot, Measure.ae_ae_of_ae_prod hswap,
      S.ae_partner_exterior_missing_capacity r p hpair hW hd hgap hN hell.2]
      with x hf hr hc hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hf using 1
      congr 1
      funext z
      cases hg : PhysicalRepresentative.adjacency W m z x <;> simp [G, Y, hg]
      ring
    · intro hx
      filter_upwards [hr] with z hz
      have he := hz hx
      change (PhysicalRepresentative.adjacency W m x z = true ↔ S.ρ z ≠ r.val) at he
      change PhysicalRepresentative.adjacency W m z x = false ↔ S.ρ z = r.val
      rw [PhysicalRepresentative.adjacency_symm W m z x]
      constructor
      · intro hg
        by_contra hne
        have ht := he.mpr hne
        rw [hg] at ht
        contradiction
      · intro hzroot
        cases hg : PhysicalRepresentative.adjacency W m x z with
        | false => rfl
        | true => exact False.elim ((he.mp hg) hzroot)
    · intro hx
      filter_upwards [hc] with z hz hzI
      exact (hz hzI).mpr hx
    · intro hx hxp
      have he : {z | G (z, x) = false} =
          {z | PhysicalRepresentative.adjacency W m x z = false} := by
        ext z
        change PhysicalRepresentative.adjacency W m z x = false ↔
          PhysicalRepresentative.adjacency W m x z = false
        rw [PhysicalRepresentative.adjacency_symm W m z x]
      rw [he]
      exact hm hx hxp
  have hcoords := ae_all_coordinates_of_pair_AC_upper (by norm_num : 2 ≤ 3) ρ hpairs _ hvertex
  have hrootPairs := ae_all_pairs_of_pair_AC_upper ρ hpairs _ hroot
  have hchargePairs := ae_all_pairs_of_pair_AC_upper ρ hpairs _ (S.ae_root_charge r hW hd hgap)
  filter_upwards [hins, hcoords, hrootPairs, hchargePairs, hclique, htight]
    with v hi hc hr hY hv ht e hv0 hv1p hv2p
  have he01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have he02 : e 0 ≠ e 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have hv1 : S.ρ (v (e 1)) ≠ r.val := (hr (e 0) (e 1) he01 hv0).mp (hv _ _ he01)
  have hv2 : S.ρ (v (e 2)) ≠ r.val := (hr (e 0) (e 2) he02 hv0).mp (hv _ _ he02)
  have hold : Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) = 1 := by
    have ht' := (PhysicalTriangleExposure.charge_comp_equiv Y v e).trans ht
    have he : (fun i => v (e i)) = ![v (e 0), v (e 1), v (e 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [he, PhysicalTriangleExposure.charge_three Y (PhysicalRepresentative.charge_symm W m)] at ht'
    exact ht'
  have hp := first_star_gt_delta_of_insertion_and_capacity G
    (PhysicalRepresentative.measurable_adjacency W m) Y
    (PhysicalRepresentative.measurable_charge W m)
    3 (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2)
    (-m) (2 * (c - m * d)) ⟨hell.1.le, hell.2.le⟩ (fun i => v (e i)) I hI hA.le
    (by simpa only [sub_neg_eq_add] using hmargin) hold ((hc (e 0)).2.1 hv0)
    ((hc (e 1)).2.2.1 hv1) ((hc (e 2)).2.2.1 hv2) (fun i => (hc (e i)).1)
    ((hc (e 1)).2.2.2 hv1 hv1p) ((hc (e 2)).2.2.2 hv2 hv2p) (hi e)
  have hb := first_star_integral_bound_above_delta G
    (PhysicalRepresentative.measurable_adjacency W m) Y
    (PhysicalRepresentative.measurable_charge W m)
    3 (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    (fun p => (PhysicalRepresentative.charge_mem_Icc W m p.1 p.2).2)
    (-m) (2 * (c - m * d)) ⟨hell.1.le, hell.2.le⟩ (fun i => v (e i)) I hI hA.le
    hAhalf hold ((hc (e 0)).2.1 hv0)
    ((hc (e 1)).2.2.1 hv1) ((hc (e 2)).2.2.1 hv2) (fun i => (hc (e i)).1)
    ((hc (e 1)).2.2.2 hv1 hv1p) ((hc (e 2)).2.2.2 hv2 hv2p) (hi e) hp.le
  have hApos : 0 < μ.real I := by linarith [hA]
  have hθ : 3 * (2 * (c - m * d) + m) / μ.real I - (1 + m) ≤
      Y (v (e 0), v (e 1)) := by
    have hh := (div_le_iff₀ hApos).mpr (show 3 * (2 * (c - m * d) + m) ≤
      (Y (v (e 0), v (e 1)) + (1 + m)) * μ.real I by
        convert hb using 1 <;> ring)
    linarith
  rw [show Y (v (e 0), v (e 1)) = S.rootChargeRow r (v (e 1)) from hY _ _ he01 hv0]
    at hp hθ
  exact ⟨by simpa only [sub_neg_eq_add] using hp, by simpa only [I] using hθ⟩
theorem UniversalPhysicalPrimal.ae_universal_upperE2_hole_star_threshold
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) ≤
        S.rootChargeRow r x := by
  let I := {x | S.ρ x = r.val}
  let H := S.universalPartnerHoleRegion r p
  let θ := 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)
  let B := H ∩ {x | S.rootChargeRow r x < θ}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hB : MeasurableSet B := hH.inter
    (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const)
  have hBV : B ⊆ (I ∪ {x | S.ρ x = p.val})ᶜ :=
    fun _ hx h => hx.1 (Or.inl h)
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hdemand : PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ i j : Fin 3, i ≠ j →
      (P.laws 3).map (fun v => (v i, v j)) ≪ μ.prod μ := by
    intro i j hij
    exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 3 ⟨(i, j), hij⟩).trans hdemand
  have hthreshold := S.ae_permuted_rooted_triangle_star_gt_delta r p hpair hW hd hgap hN
    hA hAhalf hell hmargin (P.laws 3) hpairs (P.feasible.2.2.1 3)
      (P.tight_physical 3)
  have hzero := P.ae_original_pairs _
    (S.ae_hole_partner_nonedge r p hW hd hgap) 3
  have hperm : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  have hno : ∀ᵐ v ∂P.laws 3, ∀ i j, i ≠ j → v i ∈ I → v j ∈ B → False := by
    filter_upwards [hthreshold, hzero, P.feasible.2.2.1 3] with v ht hz hc i j hij hi hj
    obtain ⟨e, he0, he1⟩ := hperm i j hij
    have he12 : e 1 ≠ e 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e.injective h)
    have hj' : v (e 1) ∈ B := by rw [he1]; exact hj
    have hv1p : S.ρ (v (e 1)) ≠ p.val := by
      intro hp
      exact hj'.1 (Or.inl (Or.inr hp))
    have hv2p : S.ρ (v (e 2)) ≠ p.val := by
      intro hp
      have hfalse := hz (e 1) (e 2) he12 hj'.1 hp
      have htrue := hc (e 1) (e 2) he12
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    have hbound := (ht e (he0 ▸ hi) hv1p hv2p).2
    change θ ≤ S.rootChargeRow r (v (e 1)) at hbound
    exact (not_lt_of_ge hbound) hj'.2
  have hsmall : ∀ n, n < 4 → PhysicalPrimal.orderRootLeaves n (P.laws n) I B = 0 := by
    intro n hn
    interval_cases n
    · simp [P.feasible.1, PhysicalPrimal.orderRootLeaves]
    · simp [P.feasible.2.1, PhysicalPrimal.orderRootLeaves]
    · exact P.orderRootLeaves_two_off_partner_eq_zero p hpair hW hd hgap hell.2 B hB hBV
    · apply orderRootLeaves_zero_of_no_incidence (P.laws 3) I B hB
      exact hno
  have hE : MeasurableSet {p : Ω × Ω |
      PhysicalRepresentative.adjacency W m p.1 p.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hzeroB := PhysicalPrimal.null_event_of_small_root_incidence P.laws μ _ hE
    P.feasible.2.2.2 I hI (S.neutral_atom_physical_blocks r hW hd hgap hN).1
    P.unique_root B hB (fun x hx hi => hBV hx (Or.inl hi)) hsmall hA
  have hnot : ∀ᵐ x ∂μ, x ∉ B := measure_eq_zero_iff_ae_notMem.mp hzeroB
  exact (ae_restrict_iff' hH).mpr (hnot.mono (fun _ hx hH' => by
    by_contra hbad
    exact hx ⟨hH', lt_of_not_ge hbad⟩))
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_subset_common
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ, x ∈ S.universalUpperE2BadRegion r p d c →
      x ∈ S.universalPartnerCommonRegion r p := by
  have hH := (ae_restrict_iff' (S.measurableSet_universalPartnerHoleRegion r p)).mp
    (P.ae_universal_upperE2_hole_star_threshold S r p hpair hW hd hgap hN hA
      hAhalf hell hmargin)
  filter_upwards [hH] with x hx hbad
  have hnotH : x ∉ S.universalPartnerHoleRegion r p := by
    intro hH'
    have hb := hx hH'
    exact (not_lt_of_ge hb) hbad.2
  exact fun h => h.elim hbad.1 hnotH
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_partner_stock
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j →
      S.ρ (v i) = r.val → v j ∈ S.universalUpperE2BadRegion r p d c →
        ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ S.ρ (v k) = p.val := by
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hdemand : PhysicalPrimal.graphDemand μ
      {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true} ≪ μ.prod μ :=
    Measure.absolutelyContinuous_restrict
  have hpairs : ∀ i j : Fin 3, i ≠ j →
      (P.laws 3).map (fun v => (v i, v j)) ≪ μ.prod μ := by
    intro i j hij
    exact (PhysicalPrimal.pair_marginal_absolutelyContinuous_of_balance P.laws _
      P.feasible.2.2.2 3 ⟨(i, j), hij⟩).trans hdemand
  have hthreshold := S.ae_permuted_rooted_triangle_star_gt_delta r p hpair hW hd hgap hN
    hA hAhalf hell hmargin (P.laws 3) hpairs (P.feasible.2.2.1 3)
      (P.tight_physical 3)
  have hperm : ∀ i j : Fin 3, i ≠ j →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by decide
  filter_upwards [hthreshold] with v ht i j hij hi hj
  obtain ⟨e, he0, he1⟩ := hperm i j hij
  have he20 : e 2 ≠ i := by
    rw [← he0]
    exact fun h => (by decide : (2 : Fin 3) ≠ 0) (e.injective h)
  have he21 : e 2 ≠ j := by
    rw [← he1]
    exact fun h => (by decide : (2 : Fin 3) ≠ 1) (e.injective h)
  by_cases hp : S.ρ (v (e 2)) = p.val
  · exact ⟨e 2, he20, he21, hp⟩
  · have hj' : v (e 1) ∈ S.universalUpperE2BadRegion r p d c := by
      rw [he1]
      exact hj
    have hv1p : S.ρ (v (e 1)) ≠ p.val := fun h => hj'.1 (Or.inr h)
    have hbound := (ht e (he0 ▸ hi) hv1p hp).2
    exact False.elim ((not_lt_of_ge hbound) hj'.2)
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_physicalDegree_ge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      3 * S.originalAtomMass r - S.originalAtomMass p ≤
        (PhysicalPrimal.graphDegree μ
          {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true} x).toReal := by
  have hB := S.measurableSet_universalUpperE2BadRegion r p d c
  have hBV : S.universalUpperE2BadRegion r p d c ⊆
      ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ := fun _ hx => hx.1
  exact P.ae_degree_lower_of_triangle_partner p hpair hW hd hgap hell.2 _ hB hBV
    (P.ae_universalUpperE2Bad_partner_stock S r p hpair hW hd hgap hN hA hAhalf
      hell hmargin)
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_originalDegree_ge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      3 * S.originalAtomMass r - S.originalAtomMass p ≤
        ∫ z, adjacencyKernel W x z ∂μ := by
  filter_upwards [P.ae_universalUpperE2Bad_physicalDegree_ge S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin,
    ae_restrict_of_ae (PhysicalRepresentative.ae_graphDegree_eq_original hW hd hgap)]
    with x hb he
  rw [he] at hb
  exact hb
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_partner_charge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      S.rootChargeRow p x = -S.rootChargeRow r x := by
  let B := S.universalUpperE2BadRegion r p d c
  let V := ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ
  let F := fun x => x ∈ B → S.rootChargeRow r x + S.rootChargeRow p x = 0
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hV : MeasurableSet V :=
    ((S.hfibers r.val r.property).1.union (S.hfibers p.val p.property).1).compl
  have hF : MeasurableSet {x | F x} := by
    have he : {x | F x} =
        Bᶜ ∪ {x | S.rootChargeRow r x + S.rootChargeRow p x = 0} := by
      ext x
      simp only [F, mem_ofPred_eq, mem_union, mem_compl_iff]
      tauto
    rw [he]
    exact hB.compl.union (measurableSet_eq_fun
      ((S.measurable_rootChargeRow r).add (S.measurable_rootChargeRow p)) measurable_const)
  have hstock := P.ae_universalUpperE2Bad_partner_stock S r p hpair hW hd hgap hN hA
    hAhalf hell hmargin
  have hscore := P.ae_triangle_partner_score_zero p hpair hW hd hgap
  have hperm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j ∧ e 2 = k := by decide
  have htriangle : ∀ᵐ v ∂P.laws 3, ∀ i j : Fin 3, i ≠ j →
      S.ρ (v i) = r.val → v j ∈ V → F (v j) := by
    filter_upwards [hstock, hscore] with v hs hc i j hij hi _ hbad
    obtain ⟨k, hki, hkj, hpk⟩ := hs i j hij hi hbad
    obtain ⟨e, he0, he1, he2⟩ := hperm i k j hki.symm hij hkj
    simpa only [he0, he1, he2] using hc e (by rw [he0]; exact hi)
      (by rw [he1]; exact hpk)
  have htransfer := P.ae_off_partner_of_triangle p hpair hW hd hgap hell.2 hA F hF
    htriangle
  apply (ae_restrict_iff' hB).mpr
  filter_upwards [(ae_restrict_iff' hV).mp htransfer] with x hx hbad
  have hv : x ∈ V := hbad.1
  linarith [hx hv hbad]
theorem UniversalPhysicalPrimal.ae_universalUpperE2_hole_bad_join
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ, q.1 ∈ S.universalPartnerHoleRegion r p →
      q.2 ∈ S.universalUpperE2BadRegion r p d c →
        adjacencyKernel W q.1 q.2 = 1 := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalUpperE2BadRegion r p d c
  let g := adjacencyOperator W (Lp.const 2 μ (1 : ℝ))
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hHdeg := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_degree_le_one_sub_partner_mass r p hW hd hgap)
  have hBdeg := (ae_restrict_iff' hB).mp
    (P.ae_universalUpperE2Bad_originalDegree_ge S r p hpair hW hd hgap hN hA
      hAhalf hell hmargin)
  have hHigh := (ae_restrict_iff' hH).mp
    (S.ae_universalPartnerHole_high r p hpair hW hd hgap hell.2)
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  have hfactor := ae_degree_eq_wholeRowDegree W m S.ρ S.hrow hs
  have hop := KernelOperator.onL2_coe (adjacencyKernel W)
    (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
    (Lp.const 2 μ (1 : ℝ))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hHdeg,
    Measure.quasiMeasurePreserving_snd.ae hBdeg,
    Measure.quasiMeasurePreserving_fst.ae hHigh,
    Measure.quasiMeasurePreserving_fst.ae hfactor,
    Measure.quasiMeasurePreserving_snd.ae hfactor,
    Measure.quasiMeasurePreserving_fst.ae hop,
    Measure.quasiMeasurePreserving_snd.ae hop,
    S.ae_zero_iff_sameAtom_or_relation hW hd hgap,
    S.hrelation, hW.moment_mem, hs]
    with q hh hb hhigh hfx hfy hox hoy hzero hrel hnonneg hsupport hx hy
  have hxg : g q.1 = ∫ z, adjacencyKernel W q.1 z ∂μ := by
    change g q.1 = KernelOperator.applyKernel (adjacencyKernel W)
      (Lp.const 2 μ (1 : ℝ)) q.1 at hox
    rw [hox, KernelOperator.applyKernel]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with z hz
    simp only [hz, Function.const_apply, mul_one]
  have hyg : g q.2 = ∫ z, adjacencyKernel W q.2 z ∂μ := by
    change g q.2 = KernelOperator.applyKernel (adjacencyKernel W)
      (Lp.const 2 μ (1 : ℝ)) q.2 at hoy
    rw [hoy, KernelOperator.applyKernel]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with z hz
    simp only [hz, Function.const_apply, mul_one]
  have hgt : g q.1 < g q.2 := by
    rw [hxg, hyg]
    have hthree : 1 < 3 * S.originalAtomMass r := by linarith [hA]
    linarith [hh hx, hb hy]
  have hnotK : shiftedKernel W m q.1 q.2 ≠ 0 := by
    intro hK
    rcases hzero.mp hK with hsame | hZ
    · have heq : S.ρ q.1 = S.ρ q.2 := hsame.1
      exact (ne_of_lt hgt) (hfx.trans (heq ▸ hfy.symm))
    · rcases hrel hZ with h | h
      · linarith [h.2.2]
      · exact (Set.disjoint_left.mp S.hpartition.2.2.2.2.1 (hhigh hx) h.2.1).elim
  have hKpos : 0 < shiftedKernel W m q.1 q.2 :=
    lt_of_le_of_ne hnonneg.1 (Ne.symm hnotK)
  change 0 < shiftedMoment W m q at hKpos
  have heq : adjacencyKernel W q.1 q.2 =
      if 0 < shiftedMoment W m q then 1 else 0 := hsupport
  simpa only [ite_eq_left hKpos] using heq
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2UniversalPrice
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
def universalNegativeRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) : Set Ω :=
  S.universalPartnerCommonRegion r p ∩ {x | S.rootChargeRow r x < 0}
def universalGoodCommonRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) (d c : ℝ) : Set Ω :=
  S.universalPartnerCommonRegion r p \ S.universalUpperE2BadRegion r p d c
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalGoodCommonRegion
    (S : SelectedHighLowStructure W m) (r p : S.I) (d c : ℝ) :
    MeasurableSet (S.universalGoodCommonRegion r p d c) :=
  (S.measurableSet_universalPartnerCommonRegion r p).diff
    (S.measurableSet_universalUpperE2BadRegion r p d c)
def universalLowGoodRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) (d c : ℝ) : Set Ω :=
  S.universalGoodCommonRegion r p d c ∩ S.L
def universalHighGoodRegion (S : SelectedHighLowStructure W m)
    (r p : S.I) (d c : ℝ) : Set Ω :=
  S.universalGoodCommonRegion r p d c ∩ S.H
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem common_region_mem_rootNeighborhood
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {x : Ω} (hx : x ∈ S.universalPartnerCommonRegion r p) :
    x ∈ S.rootNeighborhood p := by
  by_contra hn
  have hnotr : S.ρ x ≠ r.val := by
    intro h
    exact hx (Or.inl (Or.inl h))
  have hnotp : S.ρ x ≠ p.val := by
    intro h
    exact hx (Or.inl (Or.inr h))
  have hhole : x ∈ S.universalPartnerHoleRegion r p := by
    intro h
    rcases h with (hr | hp) | hN
    · exact hnotr hr
    · exact hnotp hp
    · exact hn hN
  exact hx (Or.inr hhole)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalLowGoodRegion
    (S : SelectedHighLowStructure W m) (r p : S.I) (d c : ℝ) :
    MeasurableSet (S.universalLowGoodRegion r p d c) :=
  (S.measurableSet_universalGoodCommonRegion r p d c).inter S.hpartition.2.1
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalHighGoodRegion
    (S : SelectedHighLowStructure W m) (r p : S.I) (d c : ℝ) :
    MeasurableSet (S.universalHighGoodRegion r p d c) :=
  (S.measurableSet_universalGoodCommonRegion r p d c).inter S.hpartition.1
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_universalNegativeRegion
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    MeasurableSet (S.universalNegativeRegion r p) :=
  (S.measurableSet_universalPartnerCommonRegion r p).inter
    (measurableSet_lt (S.measurable_rootChargeRow r) measurable_const)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalNegativeRegion_subset_upperE2Bad
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (d c : ℝ)
    (hA : 0 < S.originalAtomMass r)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m))
    (hδ : 0 ≤ 1 + m) :
    S.universalNegativeRegion r p ⊆ S.universalUpperE2BadRegion r p d c := by
  intro x hx
  have hθ : 0 < 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) := by
    have hmargin' : (2 * (1 + m)) * S.originalAtomMass r <
        3 * (2 * (c - m * d) + m) := by nlinarith [hmargin]
    have hmul := (lt_div_iff₀ hA).2 hmargin'
    nlinarith
  have houtside : x ∈ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = p.val})ᶜ := by
    intro hhead
    exact hx.1 (Or.inl hhead)
  exact ⟨houtside, hx.2.trans hθ⟩
theorem UniversalPhysicalPrimal.ae_universalNegative_partner_charge
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      S.rootChargeRow p x = -S.rootChargeRow r x := by
  have hApos : 0 < S.originalAtomMass r := by linarith
  have hδ : 0 ≤ 1 + m := by linarith [hell.2]
  have hsubset := S.universalNegativeRegion_subset_upperE2Bad r p d c
    hApos hmargin hδ
  have hBad := (ae_restrict_iff'
    (S.measurableSet_universalUpperE2BadRegion r p d c)).mp
      (P.ae_universalUpperE2Bad_partner_charge S r p hpair hW hd hgap
        hN hA hAhalf hell hmargin)
  apply (ae_restrict_iff' (S.measurableSet_universalNegativeRegion r p)).mpr
  filter_upwards [hBad] with x hx hxNeg
  exact hx (hsubset hxNeg)
theorem UniversalPhysicalPrimal.ae_universalUpperE2Bad_score_eq_zero
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalUpperE2BadRegion r p d c),
      S.rootChargeRow r x + S.rootChargeRow p x = 0 := by
  filter_upwards [P.ae_universalUpperE2Bad_partner_charge S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin] with x hx
  linarith
theorem UniversalPhysicalPrimal.ae_bad_bad_charge_nonpos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂(μ.restrict (S.universalUpperE2BadRegion r p d c)).prod
      (μ.restrict (S.universalUpperE2BadRegion r p d c)),
        chargeKernel W q.1 q.2 ≤ 0 := by
  let B := S.universalUpperE2BadRegion r p d c
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hU := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin
  have hscore := P.ae_universalUpperE2Bad_score_eq_zero S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hproperty : ∀ᵐ x ∂μ.restrict B,
      S.ρ x ≠ r.val ∧ x ∈ S.rootNeighborhood p ∧
        S.rootChargeRow r x + S.rootChargeRow p x = 0 := by
    filter_upwards [ae_restrict_of_ae hU, ae_restrict_mem hB, hscore]
      with x hUx hxB hs
    have hxU := hUx hxB
    have hxr : S.ρ x ≠ r.val := by
      intro h
      exact hxU (Or.inl (Or.inl h))
    exact ⟨hxr, S.common_region_mem_rootNeighborhood r p hxU, hs⟩
  have hprod : (μ.restrict B).prod (μ.restrict B) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hprod
    (S.ae_universal_saturated_common_charge_le r p hpair hW hd hgap hN),
    Measure.quasiMeasurePreserving_fst.ae hproperty,
    Measure.quasiMeasurePreserving_snd.ae hproperty]
    with q hcharge hx hy
  have h := hcharge hx.1 hy.1 hx.2.1 hy.2.1
  rw [hx.2.2, hy.2.2] at h
  linarith
theorem UniversalPhysicalPrimal.ae_bad_good_charge_le_score_deficit
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂(μ.restrict (S.universalUpperE2BadRegion r p d c)).prod
      (μ.restrict (S.universalGoodCommonRegion r p d c)),
        chargeKernel W q.1 q.2 ≤
          -(S.rootChargeRow r q.2 + S.rootChargeRow p q.2) := by
  let B := S.universalUpperE2BadRegion r p d c
  let G := S.universalGoodCommonRegion r p d c
  have hB : MeasurableSet B := S.measurableSet_universalUpperE2BadRegion r p d c
  have hG : MeasurableSet G := S.measurableSet_universalGoodCommonRegion r p d c
  have hU := P.ae_universalUpperE2Bad_subset_common S r p hpair hW hd hgap
    hN hA hAhalf hell hmargin
  have hscore := P.ae_universalUpperE2Bad_score_eq_zero S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin
  have hbad : ∀ᵐ x ∂μ.restrict B,
      S.ρ x ≠ r.val ∧ x ∈ S.rootNeighborhood p ∧
        S.rootChargeRow r x + S.rootChargeRow p x = 0 := by
    filter_upwards [ae_restrict_of_ae hU, ae_restrict_mem hB, hscore]
      with x hUx hxB hs
    have hxU := hUx hxB
    have hxr : S.ρ x ≠ r.val := by
      intro h
      exact hxU (Or.inl (Or.inl h))
    exact ⟨hxr, S.common_region_mem_rootNeighborhood r p hxU, hs⟩
  have hgood : ∀ᵐ x ∂μ.restrict G,
      S.ρ x ≠ r.val ∧ x ∈ S.rootNeighborhood p := by
    filter_upwards [ae_restrict_mem hG] with x hx
    have hxU := hx.1
    have hxr : S.ρ x ≠ r.val := by
      intro h
      exact hxU (Or.inl (Or.inl h))
    exact ⟨hxr, S.common_region_mem_rootNeighborhood r p hxU⟩
  have hprod : (μ.restrict B).prod (μ.restrict G) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hprod
    (S.ae_universal_saturated_common_charge_le r p hpair hW hd hgap hN),
    Measure.quasiMeasurePreserving_fst.ae hbad,
    Measure.quasiMeasurePreserving_snd.ae hgood]
    with q hcharge hx hy
  have h := hcharge hx.1 hy.1 hx.2.1 hy.2
  rw [hx.2.2] at h
  linarith
theorem ae_good_common_score_deficit_le_endpoint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict (S.universalGoodCommonRegion r p d c),
      -(S.rootChargeRow r x + S.rootChargeRow p x) ≤
        max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
          (1 + m))) 0 := by
  let G := S.universalGoodCommonRegion r p d c
  have hG : MeasurableSet G := S.measurableSet_universalGoodCommonRegion r p d c
  have hUpos := (ae_restrict_iff'
    (S.measurableSet_universalPartnerCommonRegion r p)).mp
      (S.ae_partner_row_pos_on_universalCommon r p)
  have hβp := S.ae_universalRootDeficit_eq_shifted_row p hW hd hgap
  filter_upwards [ae_restrict_mem hG, ae_restrict_of_ae hUpos,
    ae_restrict_of_ae hβp] with x hx hpos hrow
  have hxU := hx.1
  have hppos := hpos hxU
  have hθ : 3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m) ≤
      S.rootChargeRow r x := by
    by_contra h
    exact hx.2 ⟨by
      intro hhead
      exact hxU (Or.inl hhead), lt_of_not_ge h⟩
  change 1 - S.rootChargeRow p x =
    1 - p.val x - m * (if 0 < p.val x then 1 else 0) at hrow
  rw [ite_eq_left hppos] at hrow
  have hm : m ≤ S.rootChargeRow p x := by linarith
  exact (by linarith : -(S.rootChargeRow r x + S.rootChargeRow p x) ≤
    -m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m))).trans
      (le_max_left _ _)
theorem UniversalPhysicalPrimal.ae_bad_good_charge_le_endpoint
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ}
    (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂(μ.restrict (S.universalUpperE2BadRegion r p d c)).prod
      (μ.restrict (S.universalGoodCommonRegion r p d c)),
        chargeKernel W q.1 q.2 ≤
          max (-m - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r -
            (1 + m))) 0 := by
  filter_upwards [P.ae_bad_good_charge_le_score_deficit S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin,
    Measure.quasiMeasurePreserving_snd.ae
      (S.ae_good_common_score_deficit_le_endpoint r p hW hd hgap)]
    with q hcharge hscore
  exact hcharge.trans hscore
theorem UniversalPhysicalPrimal.ae_hole_deficit_le_one_sub_threshold
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalRootDeficit r x ≤
        1 - (3 * (2 * (c - m * d) + m) / S.originalAtomMass r - (1 + m)) := by
  filter_upwards [P.ae_universal_upperE2_hole_star_threshold S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin] with x hx
  dsimp [universalRootDeficit]
  linarith
theorem UniversalPhysicalPrimal.ae_hole_negative_join
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p) {c : ℝ} (P : S.UniversalPhysicalPrimal r c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hA : 1 / 3 < S.originalAtomMass r)
    (hAhalf : S.originalAtomMass r ≤ 1 / 2)
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * S.originalAtomMass r * (1 + m) <
      3 * (2 * (c - m * d) + m)) :
    ∀ᵐ q ∂μ.prod μ,
      q.1 ∈ S.universalPartnerHoleRegion r p →
        q.2 ∈ S.universalNegativeRegion r p →
          adjacencyKernel W q.1 q.2 = 1 := by
  have hApos : 0 < S.originalAtomMass r := by linarith
  have hδ : 0 ≤ 1 + m := by linarith [hell.2]
  have hsubset := S.universalNegativeRegion_subset_upperE2Bad r p d c
    hApos hmargin hδ
  filter_upwards [P.ae_universalUpperE2_hole_bad_join S r p hpair
    hW hd hgap hN hA hAhalf hell hmargin] with q hq hH hN'
  exact hq hH (hsubset hN')
def universalOwnMass (S : SelectedHighLowStructure W m) (x : Ω) : ℝ :=
  (S.collapsedPartLabel x).elim 0 S.originalAtomMass
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
theorem measurable_universalOwnMass (S : SelectedHighLowStructure W m) :
    Measurable S.universalOwnMass := by
  let : MeasurableSpace (Option S.I) := ⊤
  let : Countable S.I := S.hI.to_subtype
  exact (measurable_of_countable
    (fun o : Option S.I => o.elim 0 S.originalAtomMass)).comp
    S.measurable_collapsedPartLabel
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalOwnMass_mem_Icc (S : SelectedHighLowStructure W m) (x : Ω) :
    S.universalOwnMass x ∈ Icc (0 : ℝ) 1 := by
  unfold universalOwnMass
  cases h : S.collapsedPartLabel x with
  | none => simp
  | some i =>
      simp only [Option.elim_some]
      exact ⟨measureReal_nonneg, measureReal_le_one⟩
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  in
theorem integrable_universalOwnMass (S : SelectedHighLowStructure W m) :
    Integrable S.universalOwnMass μ := by
  apply Integrable.of_bound (S.measurable_universalOwnMass.aestronglyMeasurable) 1
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (S.universalOwnMass_mem_Icc x).1]
    exact (S.universalOwnMass_mem_Icc x).2)
def universalBadSquareMoment (S : SelectedHighLowStructure W m)
    (r p : S.I) : ℝ :=
  ∫ x in S.universalNegativeRegion r p, S.universalOwnMass x ∂μ
def universalNegativeChargeMass (S : SelectedHighLowStructure W m)
    (r p : S.I) : ℝ :=
  ∫ x in S.universalNegativeRegion r p, -S.rootChargeRow r x ∂μ
def universalHoleChargeRow (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) : ℝ :=
  ∫ h in S.universalPartnerHoleRegion r p, chargeKernel W x h ∂μ
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_universalHoleChargeRow (S : SelectedHighLowStructure W m)
    (r p : S.I) (x : Ω) :
    IntegrableOn (chargeKernel W x) (S.universalPartnerHoleRegion r p) μ := by
  have hmeas : StronglyMeasurable (chargeKernel W x) :=
    (W.stronglyMeasurable_moment
      CappedColor.continuous_charge.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hmeas.aestronglyMeasurable 3
  exact Eventually.of_forall (fun h => by
    change ‖W.moment CappedColor.charge (x, h)‖ ≤ 3
    rw [Real.norm_eq_abs]
    have ha := adjacency_moment_mem W (x, h)
    have hlo := neg_three_adjacency_moment_le_charge W (x, h)
    have hhi := charge_moment_le_adjacency W (x, h)
    exact abs_le.mpr ⟨by linarith [ha.2, hlo], by linarith [ha.2, hhi]⟩)
theorem ae_hole_negative_raw_copy
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ q ∂(μ.restrict (S.universalPartnerHoleRegion r p)).prod
      (μ.restrict (S.universalNegativeRegion r p)),
      0 < PhysicalRepresentative.charge W m q.1 q.2 →
        S.originalAtomMass r * PhysicalRepresentative.charge W m q.1 q.2 +
          (2 * (c - m * d) + m) - m * μ.real
            (IndependentAtomCopy.missingSection
              (PhysicalRepresentative.adjacency W m) q.1 ∩
              IndependentAtomCopy.missingSection
                (PhysicalRepresentative.adjacency W m) q.2) ≤
          (∫ z in IndependentAtomCopy.missingSection
            (PhysicalRepresentative.adjacency W m) q.1,
            PhysicalRepresentative.charge W m q.2 z ∂μ) +
          (∫ z in IndependentAtomCopy.missingSection
            (PhysicalRepresentative.adjacency W m) q.2,
            PhysicalRepresentative.charge W m q.1 z ∂μ) := by
  let H := S.universalPartnerHoleRegion r p
  let B := S.universalNegativeRegion r p
  have hprod : (μ.restrict H).prod (μ.restrict B) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hprod (S.ae_universal_copy_inequality r hW hd hgap hN),
    Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (S.measurableSet_universalPartnerHoleRegion r p)),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (S.measurableSet_universalNegativeRegion r p))]
    with q hcopy hH hB hq
  have hnotr : S.ρ q.1 ≠ r.val := by
    intro h
    exact hH (Or.inl (Or.inl h))
  have hnotr' : S.ρ q.2 ≠ r.val := by
    intro h
    exact hB.1 (Or.inl (Or.inl h))
  exact hcopy hnotr hnotr' hq
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_universalNegativeCharge (S : SelectedHighLowStructure W m)
    (r : S.I) : Integrable (fun x => -S.rootChargeRow r x) μ := by
  apply Integrable.of_bound (S.measurable_rootChargeRow r).neg.aestronglyMeasurable 3
  exact Eventually.of_forall (fun x => by
    have h := S.rootChargeRow_mem_Icc r x
    change ‖-S.rootChargeRow r x‖ ≤ 3
    rw [Real.norm_eq_abs, abs_neg]
    exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩)
theorem ae_universalNegativeCharge_mem_Ioo
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalNegativeRegion r p),
      -S.rootChargeRow r x ∈ Ioo (0 : ℝ) (-m) := by
  let B := S.universalNegativeRegion r p
  have hB : MeasurableSet B := S.measurableSet_universalNegativeRegion r p
  have hrpos := S.ae_universal_row_pos_on_outside r hW hd hgap hN
  have hrow := S.ae_universalRootDeficit_eq_shifted_row r hW hd hgap
  filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae hrpos,
    ae_restrict_of_ae hrow] with x hx hpos hrowx
  have hxr : S.ρ x ≠ r.val := by
    intro h
    exact hx.1 (Or.inl (Or.inl h))
  have hr := hpos hxr
  change 1 - S.rootChargeRow r x =
    1 - r.val x - m * (if 0 < r.val x then 1 else 0) at hrowx
  rw [ite_eq_left hr] at hrowx
  constructor
  · exact neg_pos.mpr hx.2
  · linarith
theorem universalNegativeChargeMass_pos
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hBpos : 0 < μ (S.universalNegativeRegion r p)) :
    0 < S.universalNegativeChargeMass r p := by
  unfold universalNegativeChargeMass
  exact UniversalSignedPrice.setIntegral_pos_of_ae_pos
    (S.universalNegativeRegion r p)
    (S.measurableSet_universalNegativeRegion r p) hBpos
    (fun x => -S.rootChargeRow r x)
    ((S.integrable_universalNegativeCharge r).integrableOn)
    ((S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN).mono
      (fun _ hx => hx.1))
theorem universalNegativeChargeMass_lt_multiplier_mass
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N)
    (hBpos : 0 < μ (S.universalNegativeRegion r p)) :
    S.universalNegativeChargeMass r p <
      (-m) * μ.real (S.universalNegativeRegion r p) := by
  let B := S.universalNegativeRegion r p
  have hB : MeasurableSet B := S.measurableSet_universalNegativeRegion r p
  have hpos : ∀ᵐ x ∂μ.restrict B, 0 < -m - (-S.rootChargeRow r x) :=
    (S.ae_universalNegativeCharge_mem_Ioo r p hW hd hgap hN).mono
      (fun _ hx => by linarith [hx.2])
  have hfi : IntegrableOn (fun x => -m - (-S.rootChargeRow r x)) B μ :=
    ((integrable_const (-m)).sub (S.integrable_universalNegativeCharge r)).integrableOn
  have hstrict := UniversalSignedPrice.setIntegral_pos_of_ae_pos B hB hBpos
    (fun x => -m - (-S.rootChargeRow r x)) hfi hpos
  rw [integral_sub (μ := μ.restrict B) (integrable_const _)
    ((S.integrable_universalNegativeCharge r).integrableOn),
    setIntegral_const, smul_eq_mul] at hstrict
  change 0 < μ.real B * (-m) - S.universalNegativeChargeMass r p at hstrict
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalBadSquareMoment_nonneg
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    0 ≤ S.universalBadSquareMoment r p := by
  unfold universalBadSquareMoment
  exact integral_nonneg (fun x => (S.universalOwnMass_mem_Icc x).1)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem aestronglyMeasurable_universalPartnerHoleMissingMass
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    AEStronglyMeasurable (S.universalPartnerHoleMissingMass r p) μ := by
  let H := S.universalPartnerHoleRegion r p
  have hf : AEStronglyMeasurable (fun z : Ω × Ω =>
      (1 : ℝ) - adjacencyKernel W z.1 z.2) (μ.prod μ) :=
    (aestronglyMeasurable_const.sub (adjacencyKernel_measurable W))
  have hprod : μ.prod (μ.restrict H) ≤ μ.prod μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hm := (hf.mono_measure hprod).integral_prod_right'
  change AEStronglyMeasurable (S.universalPartnerHoleMissingMass r p) μ at hm
  exact hm
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem ae_universalPartnerHoleMissingMass_le_mass
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    ∀ᵐ x ∂μ, S.universalPartnerHoleMissingMass r p x ≤
      μ.real (S.universalPartnerHoleRegion r p) := by
  let H := S.universalPartnerHoleRegion r p
  have hprod : μ.prod (μ.restrict H) ≤ μ.prod μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hmeas := (adjacencyKernel_measurable W).mono_measure hprod
  filter_upwards [hmeas.prodMk_left] with x hx
  have hint : IntegrableOn (fun z => 1 - adjacencyKernel W x z) H μ := by
    apply Integrable.of_bound (aestronglyMeasurable_const.sub hx) 1
    exact Eventually.of_forall (fun z => by
      have hz := adjacency_moment_mem W (x, z)
      change adjacencyKernel W x z ∈ Icc (0 : ℝ) 1 at hz
      change ‖(1 : ℝ) - adjacencyKernel W x z‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hz.2])]
      linarith [hz.1])
  have hle : (fun z : Ω => 1 - adjacencyKernel W x z) ≤ᵐ[μ.restrict H]
      (fun _ => (1 : ℝ)) :=
    Eventually.of_forall (fun z => by
      have hz := adjacency_moment_mem W (x, z)
      change adjacencyKernel W x z ∈ Icc (0 : ℝ) 1 at hz
      linarith [hz.1])
  have h := integral_mono_ae hint (integrable_const 1) hle
  simpa only [universalPartnerHoleMissingMass, H, setIntegral_const, smul_eq_mul,
    mul_one] using h
def universalHoleSquareMoment (S : SelectedHighLowStructure W m)
    (r p : S.I) : ℝ :=
  ∫ x in S.universalPartnerHoleRegion r p,
    S.universalPartnerHoleMissingMass r p x ∂μ
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_universalPartnerHoleMissingMass
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    Integrable (S.universalPartnerHoleMissingMass r p) μ := by
  apply Integrable.of_bound
    (S.aestronglyMeasurable_universalPartnerHoleMissingMass r p) 1
  filter_upwards [S.ae_universalPartnerHoleMissingMass_le_mass r p] with x hx
  have hnonneg := S.universalPartnerHoleMissingMass_nonneg r p x
  have hmass : μ.real (S.universalPartnerHoleRegion r p) ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalHoleSquareMoment_nonneg
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    0 ≤ S.universalHoleSquareMoment r p := by
  unfold universalHoleSquareMoment
  exact integral_nonneg (fun x => S.universalPartnerHoleMissingMass_nonneg r p x)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem universalHoleSquareMoment_le_mass_sq
    (S : SelectedHighLowStructure W m) (r p : S.I) :
    S.universalHoleSquareMoment r p ≤
      μ.real (S.universalPartnerHoleRegion r p) ^ 2 := by
  let H := S.universalPartnerHoleRegion r p
  have hbound := integral_mono_ae
    ((S.integrable_universalPartnerHoleMissingMass r p).integrableOn)
    (integrable_const (μ := μ.restrict H) (μ.real H))
    (ae_restrict_of_ae (S.ae_universalPartnerHoleMissingMass_le_mass r p))
  change S.universalHoleSquareMoment r p ≤ _ at hbound
  rw [setIntegral_const, smul_eq_mul] at hbound
  simpa only [pow_two] using hbound
theorem ae_hole_own_mass_mul_deficit_le_total
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x * S.universalRootDeficit r x ≤
        ∫ h in S.universalPartnerHoleRegion r p, S.universalRootDeficit r h ∂μ := by
  let H := S.universalPartnerHoleRegion r p
  have hgeom := S.ae_universalPartnerHole_missing_deficit_eq_mass_mul
    r p hpair hW hd hgap hell
  have hprod : μ.prod (μ.restrict H) ≤ μ.prod μ :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  have hmeas := ((adjacencyKernel_measurable W).mono_measure hprod).prodMk_left
  filter_upwards [hgeom, ae_restrict_of_ae hmeas] with x hx hmx
  have hD : Integrable (S.universalRootDeficit r) (μ.restrict H) :=
    (S.integrable_universalRootDeficit r).integrableOn
  have hproduct : Integrable (fun z =>
      (1 - adjacencyKernel W x z) * S.universalRootDeficit r z) (μ.restrict H) := by
    apply Integrable.of_bound
      ((aestronglyMeasurable_const.sub hmx).mul
        ((S.measurable_universalRootDeficit r).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)) 4
    exact Eventually.of_forall (fun z => by
      have ha := adjacency_moment_mem W (x, z)
      change adjacencyKernel W x z ∈ Icc (0 : ℝ) 1 at ha
      have hD := S.universalRootDeficit_mem_Icc r z
      have hDhi : S.universalRootDeficit r z ≤ 4 := hD.2
      change ‖(1 - adjacencyKernel W x z) * S.universalRootDeficit r z‖ ≤ 4
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [ha.2]) hD.1)]
      nlinarith [mul_nonneg ha.1 hD.1])
  have hle : (fun z => (1 - adjacencyKernel W x z) *
      S.universalRootDeficit r z) ≤ᵐ[μ.restrict H]
      S.universalRootDeficit r := Eventually.of_forall (fun z => by
        have ha := adjacency_moment_mem W (x, z)
        change adjacencyKernel W x z ∈ Icc (0 : ℝ) 1 at ha
        have hD := S.universalRootDeficit_mem_Icc r z
        nlinarith [mul_nonneg ha.1 hD.1])
  have h := integral_mono_ae hproduct hD hle
  rw [hx] at h
  exact h
theorem ae_hole_missing_mass_eq_originalAtomMass_on_whole_fiber
    (S : SelectedHighLowStructure W m) (r p i : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hwhole : ∀ᵐ z ∂μ.restrict {z | S.ρ z = i.val},
      z ∈ S.universalPartnerHoleRegion r p) :
    ∀ᵐ x ∂μ.restrict {z | S.ρ z = i.val},
      S.universalPartnerHoleMissingMass r p x = S.originalAtomMass i := by
  let H := S.universalPartnerHoleRegion r p
  let I : Set Ω := {z | S.ρ z = i.val}
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hmissing := Measure.ae_ae_of_ae_prod
    (S.ae_universalPartnerHole_missing_iff_sameAtom r p hpair hW hd hgap hell)
  have hs := Measure.ae_ae_of_ae_prod
    (hW.strict_gap_structure hd hgap).strict_support
  apply (ae_restrict_iff' hI).mpr
  filter_upwards [hmissing, hs, (ae_restrict_iff' hI).mp hwhole]
    with x hx hsx hHx hxI
  let A : Set Ω := {z | (x, z) ∈ S.sameAtomRelation}
  have hA : MeasurableSet A :=
    S.measurableSet_sameAtomRelation.preimage (measurable_const.prodMk measurable_id)
  have hrow : ∀ᵐ z ∂μ.restrict H,
      1 - adjacencyKernel W x z = A.indicator (fun _ => (1 : ℝ)) z := by
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_of_ae hsx,
      ae_restrict_mem hH] with z hzero hsupport hz
    have heq := hzero (hHx hxI) hz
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
  have hAeq : A = I := by
    ext z
    change (S.ρ x = S.ρ z ∧ S.ρ x ∈ S.I) ↔ S.ρ z = i.val
    constructor
    · exact fun h => h.1.symm.trans hxI
    · exact fun h => ⟨hxI.trans h.symm, hxI ▸ i.property⟩
  have hmass : S.universalPartnerHoleMissingMass r p x = μ.real (H ∩ I) := by
    change (∫ z in H, 1 - adjacencyKernel W x z ∂μ) = _
    rw [integral_congr_ae hrow, hAeq, setIntegral_indicator hI,
      setIntegral_const, smul_eq_mul, mul_one]
  have hfull : μ.real (H ∩ I) = S.originalAtomMass i := by
    change μ.real (H ∩ I) = μ.real I
    apply measureReal_congr
    filter_upwards [(ae_restrict_iff' hI).mp hwhole] with z hz
    exact ⟨fun h => h.2, fun h => ⟨hz h, h⟩⟩
  exact hmass.trans hfull
theorem ae_hole_missing_mass_sq_le_square_moment
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (S.universalPartnerHoleMissingMass r p x) ^ 2 ≤
        S.universalHoleSquareMoment r p := by
  let H := S.universalPartnerHoleRegion r p
  have hatom := S.ae_universalPartnerHole_atom_of_missing_mass_pos
    r p hpair hW hd hgap hell
  filter_upwards [hatom] with x hx
  by_cases hpos : 0 < S.universalPartnerHoleMissingMass r p x
  · obtain ⟨i, _, hwhole, hmass, _⟩ := hx hpos
    let I : Set Ω := {z | S.ρ z = i.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hIH : I ≤ᵐ[μ] H := (ae_restrict_iff' hI).mp hwhole
    have hconst : ∀ᵐ z ∂μ.restrict I,
        S.universalPartnerHoleMissingMass r p z = μ.real I := by
      simpa only [I, originalAtomMass] using
        S.ae_hole_missing_mass_eq_originalAtomMass_on_whole_fiber
          r p i hpair hW hd hgap hell hwhole
    have hbound := UniversalSignedPrice.atom_square_le_total μ H I
      (S.universalPartnerHoleMissingMass r p)
      ((S.integrable_universalPartnerHoleMissingMass r p).integrableOn)
      (Eventually.of_forall (fun z => S.universalPartnerHoleMissingMass_nonneg r p z))
      hIH hconst
    rw [hmass]
    exact hbound
  · have hzero : S.universalPartnerHoleMissingMass r p x = 0 :=
      le_antisymm (le_of_not_gt hpos)
        (S.universalPartnerHoleMissingMass_nonneg r p x)
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0)]
    exact S.universalHoleSquareMoment_nonneg r p
theorem ae_hole_missing_mass_le_sqrt_square_moment
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤
        Real.sqrt (S.universalHoleSquareMoment r p) := by
  filter_upwards [S.ae_hole_missing_mass_sq_le_square_moment
    r p hpair hW hd hgap hell] with x hx
  exact (Real.le_sqrt (S.universalPartnerHoleMissingMass_nonneg r p x)
    (S.universalHoleSquareMoment_nonneg r p)).mpr hx
theorem ae_hole_degree_add_missing_le_one_sub_partner
    (S : SelectedHighLowStructure W m) (r p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      (∫ z, adjacencyKernel W x z ∂μ) +
        S.universalPartnerHoleMissingMass r p x ≤
          1 - μ.real {z | S.ρ z = p.val} := by
  let H := S.universalPartnerHoleRegion r p
  let P : Set Ω := {z | S.ρ z = p.val}
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hH : MeasurableSet H := S.measurableSet_universalPartnerHoleRegion r p
  have hle : (μ.restrict P).prod (μ.restrict H) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hzero : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict H),
      shiftedKernel W m q.1 q.2 = 0 := by
    filter_upwards [ae_mono hle (S.ae_kernel_eq_fiber_row p.val p.property),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_partner_row_zero_on_universalHole r p hW)] with q hrow hp hz
    exact (hrow hp).trans hz
  have hAdjPH : ∀ᵐ q ∂(μ.restrict P).prod (μ.restrict H),
      adjacencyKernel W q.1 q.2 = 0 := by
    filter_upwards [hzero,
      ae_mono hle (hW.strict_gap_structure hd hgap).strict_support]
      with q hz hs
    change adjacencyKernel W q.1 q.2 =
      (if 0 < shiftedKernel W m q.1 q.2 then 1 else 0) at hs
    rw [hz] at hs
    simpa only [lt_irrefl, ↓reduceIte] using hs
  have hswap := (Measure.measurePreserving_swap
    (μ := μ.restrict H) (ν := μ.restrict P)).quasiMeasurePreserving
  have hAdjHP : ∀ᵐ q ∂(μ.restrict H).prod (μ.restrict P),
      adjacencyKernel W q.1 q.2 = 0 := by
    have hle' : (μ.restrict H).prod (μ.restrict P) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [hswap.ae hAdjPH, ae_mono hle' (adjacencyKernel_symm W)]
      with q hz hs
    change adjacencyKernel W q.2 q.1 = 0 at hz
    exact hs.trans hz
  have hsec := Measure.ae_ae_of_ae_prod hAdjHP
  filter_upwards [hsec] with x hx
  have hzeroP := (ae_restrict_iff' hP).mp hx
  have hi : Integrable (adjacencyKernel W x) μ := Integrable.of_bound
    ((W.stronglyMeasurable_moment
      CappedColor.continuous_adjacency.measurable.stronglyMeasurable).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      change ‖W.moment CappedColor.adjacency (x, z)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (adjacency_moment_mem W (x, z)).1]
      exact (adjacency_moment_mem W (x, z)).2))
  have hm : Integrable (fun z => 1 - adjacencyKernel W x z) μ :=
    (integrable_const 1).sub hi
  have hiP : Integrable (P.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hP
  have hiH : Integrable (H.indicator (fun z => 1 - adjacencyKernel W x z)) μ :=
    hm.indicator hH
  have hpoint : ∀ᵐ z ∂μ,
      P.indicator (fun _ => (1 : ℝ)) z +
        H.indicator (fun z => 1 - adjacencyKernel W x z) z ≤
          1 - adjacencyKernel W x z := by
    filter_upwards [hzeroP] with z hz
    by_cases hp : z ∈ P
    · have hnotH : z ∉ H := by
        intro hzh
        exact hzh (Or.inl (Or.inr hp))
      rw [hz hp, indicator_of_mem hp, indicator_of_notMem hnotH]
      norm_num
    · rw [indicator_of_notMem hp]
      by_cases hh : z ∈ H
      · rw [indicator_of_mem hh]
        simp
      · rw [indicator_of_notMem hh]
        have hA := (adjacency_moment_mem W (x, z)).2
        change adjacencyKernel W x z ≤ 1 at hA
        linarith
  have hbound := integral_mono_ae (hiP.add hiH) hm hpoint
  change (∫ z, P.indicator (fun _ => (1 : ℝ)) z +
      H.indicator (fun z => 1 - adjacencyKernel W x z) z ∂μ) ≤
        ∫ z, 1 - adjacencyKernel W x z ∂μ at hbound
  rw [integral_add hiP hiH, integral_indicator hP, setIntegral_const,
    smul_eq_mul, mul_one, integral_indicator hH,
    integral_sub (integrable_const 1) hi,
    integral_const, probReal_univ, one_smul] at hbound
  change μ.real P + S.universalPartnerHoleMissingMass r p x ≤
    1 - ∫ z, adjacencyKernel W x z ∂μ at hbound
  linarith
theorem ae_hole_missing_mass_le_capacity
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤
        1 - 2 * S.originalAtomMass r - S.originalAtomMass p := by
  filter_upwards [S.ae_hole_degree_add_missing_le_one_sub_partner r p hW hd hgap,
    S.ae_universalPartnerHole_degree_ge_twice_mass r p hpair hW hd hgap hell hN]
    with x hupper hlower
  change (∫ z, adjacencyKernel W x z ∂μ) +
      S.universalPartnerHoleMissingMass r p x ≤
        1 - S.originalAtomMass p at hupper
  change 2 * S.originalAtomMass r ≤ ∫ z, adjacencyKernel W x z ∂μ at hlower
  linarith
theorem ae_hole_missing_mass_le_min_capacity_sqrt
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (hpair : S.IsSaturatedAtomPair r p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.N) :
    ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤
        min (1 - 2 * S.originalAtomMass r - S.originalAtomMass p)
          (Real.sqrt (S.universalHoleSquareMoment r p)) := by
  filter_upwards [S.ae_hole_missing_mass_le_capacity r p hpair hW hd hgap hell hN,
    S.ae_hole_missing_mass_le_sqrt_square_moment r p hpair hW hd hgap hell]
    with x hcap hsqrt
  exact le_min hcap hsqrt
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_hole_reciprocal
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (ax α : ℝ)
    (hα : α < S.originalAtomMass r - ax)
    (ha : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ α) :
    IntegrableOn (fun x => 1 /
      (S.originalAtomMass r - S.universalPartnerHoleMissingMass r p x - ax))
      (S.universalPartnerHoleRegion r p) μ := by
  let H := S.universalPartnerHoleRegion r p
  let a := S.universalPartnerHoleMissingMass r p
  have haesm : AEStronglyMeasurable a (μ.restrict H) :=
    (S.aestronglyMeasurable_universalPartnerHoleMissingMass r p).mono_measure
      Measure.restrict_le_self
  have hsm : AEStronglyMeasurable
      (fun x => 1 / (S.originalAtomMass r - a x - ax)) (μ.restrict H) :=
    (aestronglyMeasurable_const.div₀
      ((aestronglyMeasurable_const.sub haesm).sub aestronglyMeasurable_const))
  apply Integrable.of_bound hsm (1 / (S.originalAtomMass r - ax - α))
  filter_upwards [ha] with x hx
  have hden : 0 < S.originalAtomMass r - a x - ax := by linarith
  have hfloor : 0 < S.originalAtomMass r - ax - α := by linarith
  have hle : S.originalAtomMass r - ax - α ≤
      S.originalAtomMass r - a x - ax := by linarith
  change ‖1 / (S.originalAtomMass r - a x - ax)‖ ≤
    1 / (S.originalAtomMass r - ax - α)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) hden.le)]
  exact one_div_le_one_div_of_le hfloor hle
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem hole_reciprocal_le
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (z α ax : ℝ)
    (hk : 0 < S.originalAtomMass r - z)
    (hα : α < S.originalAtomMass r - z)
    (hax : ax ≤ z)
    (ha : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ α) :
    (∫ x in S.universalPartnerHoleRegion r p,
      1 / (S.originalAtomMass r - S.universalPartnerHoleMissingMass r p x - ax) ∂μ) ≤
      μ.real (S.universalPartnerHoleRegion r p) / (S.originalAtomMass r - z) +
        S.universalHoleSquareMoment r p /
          ((S.originalAtomMass r - z) * (S.originalAtomMass r - z - α)) := by
  apply UniversalSignedPrice.reciprocal_integral_le
    (S.universalPartnerHoleRegion r p) (S.universalPartnerHoleMissingMass r p)
    (S.originalAtomMass r) z α ax (S.universalHoleSquareMoment r p)
    hk hα hax
    ((S.integrable_universalPartnerHoleMissingMass r p).integrableOn)
    (S.integrable_hole_reciprocal r p ax α (by linarith) ha)
  · filter_upwards [ha] with x hx
    exact ⟨S.universalPartnerHoleMissingMass_nonneg r p x, hx⟩
  · rfl
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem integrable_hole_positive_deficit_ratio
    (S : SelectedHighLowStructure W m) (r p : S.I)
    (θ ax α : ℝ) (hθ : 0 ≤ θ)
    (hα : α < S.originalAtomMass r - ax)
    (ha : ∀ᵐ x ∂μ.restrict (S.universalPartnerHoleRegion r p),
      S.universalPartnerHoleMissingMass r p x ≤ α) :
    IntegrableOn (fun x =>
      max (S.universalRootDeficit r x - θ) 0 /
        (S.originalAtomMass r - S.universalPartnerHoleMissingMass r p x - ax))
      (S.universalPartnerHoleRegion r p) μ := by
  let H := S.universalPartnerHoleRegion r p
  let a := S.universalPartnerHoleMissingMass r p
  let D := S.universalRootDeficit r
  have haesm : AEStronglyMeasurable a (μ.restrict H) :=
    (S.aestronglyMeasurable_universalPartnerHoleMissingMass r p).mono_measure
      Measure.restrict_le_self
  have hDesm : AEStronglyMeasurable D (μ.restrict H) :=
    (S.measurable_universalRootDeficit r).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hsm : AEStronglyMeasurable
      (fun x => max (D x - θ) 0 / (S.originalAtomMass r - a x - ax))
      (μ.restrict H) :=
    (continuous_max.comp_aestronglyMeasurable₂
      (hDesm.sub aestronglyMeasurable_const) aestronglyMeasurable_const).div₀
      ((aestronglyMeasurable_const.sub haesm).sub aestronglyMeasurable_const)
  apply Integrable.of_bound hsm (4 / (S.originalAtomMass r - ax - α))
  filter_upwards [ha] with x hx
  have hden : 0 < S.originalAtomMass r - a x - ax := by linarith
  have hfloor : 0 < S.originalAtomMass r - ax - α := by linarith
  have hdenle : S.originalAtomMass r - ax - α ≤
      S.originalAtomMass r - a x - ax := by linarith
  have hD := S.universalRootDeficit_mem_Icc r x
  have hnum : 0 ≤ max (D x - θ) 0 := le_max_right _ _
  have hnum4 : max (D x - θ) 0 ≤ 4 :=
    max_le (by dsimp [D] at *; linarith [hD.2]) (by norm_num)
  change ‖max (D x - θ) 0 / (S.originalAtomMass r - a x - ax)‖ ≤
    4 / (S.originalAtomMass r - ax - α)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hden.le)]
  apply (div_le_div_iff₀ hden hfloor).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hnum4) hfloor.le,
    mul_nonneg hnum (sub_nonneg.mpr hdenle)]
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CoveredHalfSlopeBoundaryGates
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CoveredOneExterior
open CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_optimum_of_own_half_slope (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hslope : ∀ (V : Model Ω μ) (m' : ℝ),
      FullStationaryClass d c V m' → 1 / 2 < -m')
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
  have hell := hslope V m' hV'
  obtain ⟨hcoords, ht, hrow, hrepeat⟩ := own_row_parameters hV' hd hgap label hlabel
    hpositive y hy.1 hmomV
  have hmoment := exists_tightMomentData_of_fullStationaryClass label hlabel y hy.1 V hV'
    hd hgap hmomV
  exact ⟨-m', hcoords, ht, hell, hrow, hmoment, hrepeat⟩
end Erdos1017.CoveredOneExterior
namespace Erdos1017.CoveredTwoExterior
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_optimum_of_own_half_slope (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hslope : ∀ (V : Model Ω μ) (m' : ℝ),
      FullStationaryClass d c V m' → 1 / 2 < -m')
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
    have hell := hslope V m' hV'
    have hA (z w : Ω) : adjacencyKernel V z w =
        if blockAdjacency (label z) (label w) = true then 1 else 0 := (hmomV (z, w)).1
    have hY (z w : Ω) : chargeKernel V z w = blockCharge x (label z) (label w) :=
      (hmomV (z, w)).2
    obtain ⟨_, _, _, _, hrow, _⟩ :=
      hV'.coveredTwoExterior_own_rows hd hgap x label hlabel hpositive hA hY
    obtain ⟨hgamma, hc1, hc2, hq⟩ :=
      hV'.coveredTwoExterior_copy_margins hd hgap x hx.1 label hlabel hpositive hA hY
    have hstars := stars_gt_own_multiplier hV' hd hgap label hlabel hpositive x hx.1 hmomV
    exact ⟨-m', 2 * (c - m' * d) + m' - m' * a, hell, hgamma,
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
namespace Erdos1017.CoveredTwoExteriorNeighbor
open CappedModel VertexClassification
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem no_optimum_of_own_half_slope (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hslope : ∀ (V : Model Ω μ) (m' : ℝ),
      FullStationaryClass d c V m' → 1 / 2 < -m')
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
    have hell := hslope V m' hV'
    exact own_coefficients_pos hV' hd hgap label hlabel hpositive x hx.1 hell hmomV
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
-- BenchmarkWCornerContact
section
noncomputable section
open Set Filter
open scoped Topology
namespace Erdos1017.Benchmark
theorem crossing_contact_location {e : ℝ} (he : e ∈ Icc epsilonC epsilonD)
    (heq : twoHeadCurve e = mixedCurve e) :
    e ∈ Ioo (23243416 / (2 * 10 ^ 8)) (23243417 / (2 * 10 ^ 8)) ∧
      e ∈ Ioo epsilonC epsilonD := by
  obtain ⟨e₀, hbox, _, huniq⟩ := exists_unique_crossing_on_overlap
  have hident := huniq e he heq
  rw [hident]
  refine ⟨hbox, ?_⟩
  constructor
  · linarith [epsilonC_lt_nine_eightieths, hbox.1]
  · linarith [eighth_lt_epsilonD, hbox.2]
private theorem benchmark_eq_max {d : ℝ} (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    benchmark d = max (mixedCurve (1 / 2 - d)) (twoHeadCurve (1 / 2 - d)) := by
  simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true]
private theorem half_sub_hasDerivAt {f : ℝ → ℝ} {a d : ℝ}
    (h : HasDerivAt f a (1 / 2 - d)) : HasDerivAt (fun x => f (1 / 2 - x)) (-a) d := by
  convert h.comp d ((hasDerivAt_const d (1 / 2 : ℝ)).sub (hasDerivAt_id d)) using 1
  · rfl
  · ring
theorem benchmark_corner_one_sided_derivatives {d : ℝ}
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (he : 1 / 2 - d ∈ Icc epsilonC epsilonD)
    (heq : twoHeadCurve (1 / 2 - d) = mixedCurve (1 / 2 - d)) :
    HasDerivWithinAt benchmark
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) (Iic d) d ∧
    HasDerivWithinAt benchmark
      (-((mixedInverse (1 / 2 - d) + 1) / (3 * mixedInverse (1 / 2 - d)))) (Ici d) d := by
  have hloc := (crossing_contact_location he heq).2
  have hstar : epsilonStar < 1 / 2 - d := by
    linarith [hloc.1, epsilonStar_lt_tenth, tenth_lt_epsilonC]
  have hquarter : 1 / 2 - d < (1 / 4 : ℝ) := by linarith [hd.1]
  have hnear : ∀ᶠ x in nhds d, 1 / 2 - x ∈ Ioo epsilonC epsilonD :=
    (show ContinuousAt (fun x : ℝ => 1 / 2 - x) d by fun_prop).eventually
      (isOpen_Ioo.mem_nhds hloc)
  have hdom : ∀ᶠ x in nhds d, x ∈ Ioo (1 / 4 : ℝ) (1 / 2) := Ioo_mem_nhds hd.1 hd.2
  constructor
  · have hder := (half_sub_hasDerivAt (twoHeadCurve_hasDerivAt ⟨hloc.1, hquarter⟩)).hasDerivWithinAt
      (s := Iic d)
    apply hder.congr_of_eventuallyEq _ (by rw [benchmark_eq_max hd, heq, max_self])
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      hdom.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxd hleft
    have hxdle : x ≤ d := hleft
    have hm := family_difference_strictMonoOn.monotoneOn he
      ⟨hx.1.le, hx.2.le⟩ (by linarith)
    have hact : mixedCurve (1 / 2 - x) ≤ twoHeadCurve (1 / 2 - x) := by
      rw [heq] at hm
      linarith
    rw [benchmark_eq_max hxd, max_eq_right hact]
  · have hder := (half_sub_hasDerivAt (mixedCurve_hasDerivAt ⟨hstar, hloc.2⟩)).hasDerivWithinAt
      (s := Ici d)
    apply hder.congr_of_eventuallyEq _ (by rw [benchmark_eq_max hd, heq, max_self])
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      hdom.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxd hright
    have hdle : d ≤ x := hright
    have hm := family_difference_strictMonoOn.monotoneOn
      ⟨hx.1.le, hx.2.le⟩ he (by linarith)
    have hact : twoHeadCurve (1 / 2 - x) ≤ mixedCurve (1 / 2 - x) := by
      rw [heq] at hm
      linarith
    rw [benchmark_eq_max hxd, max_eq_left hact]
end Erdos1017.Benchmark
end
end
-- CornerSharpSelector
section
noncomputable section
namespace Erdos1017.CornerSelector
theorem corner_floor_bounds {ell : ℝ} (hell : ell ∈ Set.Icc (363 / 589 : ℝ) (9 / 11)) :
    ((ell ≤ 2 / 3) →
      (2 - ell) / 16 < 2 * (138261458236451 / 1116960975000000 : ℝ) - ell * (23243417 / 10 ^ 8) ∧
      2 * (1 - ell) / 9 < 2 * (138261458236451 / 1116960975000000 : ℝ) - ell * (23243417 / 10 ^ 8)) ∧
    ((2 / 3 ≤ ell) →
      1 < 8 * (2 * ell + 1) *
        (2 * (138261458236451 / 1116960975000000 : ℝ) - ell * (23243417 / 10 ^ 8)) ∧
      (4 - 3 * ell) / 27 <
        2 * (138261458236451 / 1116960975000000 : ℝ) - ell * (23243417 / 10 ^ 8)) := by
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hell.2)
    constructor <;> nlinarith
theorem third_lt_of_sharp_cells {ell A C h gamma : ℝ}
    (hell : ell ∈ Set.Icc (363 / 589 : ℝ) (9 / 11)) (hA : 0 < A)
    (hsigma : 0 ≤ h - A ^ 2) (hC : C ≤ A ^ 2)
    (hforward : gamma ≤ 2 * C - ell * h)
    (hfloor : 2 * (138261458236451 / 1116960975000000 : ℝ) - ell * (23243417 / 10 ^ 8) < gamma)
    (hmiddle : (1 - A) / A ∈ Set.Icc (2 : ℝ) 3 →
      C ≤ A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) / 12 + (h - A ^ 2) / 3)
    (hlarge : 3 ≤ (1 - A) / A →
      C ≤ A ^ 2 * ((1 - A) / A) / 4 + (h - A ^ 2) / ((1 - A) / A)) :
    1 / 3 < A := by
  by_contra hn
  have hthird : A ≤ (1 / 3 : ℝ) := le_of_not_gt hn
  have hell0 : 0 < ell := by linarith [hell.1]
  have hcap : gamma ≤ (2 - ell) * A ^ 2 - ell * (h - A ^ 2) := by nlinarith
  have hfloorBounds := corner_floor_bounds hell
  by_cases hquarter : A ≤ (1 / 4 : ℝ)
  · by_cases hsmall : ell ≤ (2 / 3 : ℝ)
    · have hprod := mul_nonneg hell0.le hsigma
      have hsquare : A ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 2 - ell by linarith)
      linarith [(hfloorBounds.1 hsmall).1]
    · have hell23 : (2 / 3 : ℝ) ≤ ell := (lt_of_not_ge hsmall).le
      have hT : 3 ≤ (1 - A) / A := (le_div_iff₀ hA).mpr (by linarith)
      have hT0 : 0 < (1 - A) / A := lt_of_lt_of_le (by norm_num) hT
      have hcl := hlarge hT
      have hcredit := mul_nonneg hsigma (show 0 ≤ ell * ((1 - A) / A) - 2 by nlinarith)
      have hdiv : (h - A ^ 2) / ((1 - A) / A) * ((1 - A) / A) = h - A ^ 2 :=
        div_mul_cancel₀ _ hT0.ne'
      have hscaled := mul_le_mul_of_nonneg_right hcl hT0.le
      have hidentity : A ^ 2 * ((1 - A) / A) = A - A ^ 2 := by field_simp
      have hbound : gamma ≤ A / 2 - (ell + 1 / 2) * A ^ 2 := by
        have hflow := mul_le_mul_of_nonneg_right hforward hT0.le
        rw [hidentity] at hscaled
        nlinarith
      have hden : 0 < 8 * (2 * ell + 1) := by positivity
      have hscaledGamma := mul_lt_mul_of_pos_left hfloor hden
      have hscaledBound := mul_le_mul_of_nonneg_left hbound hden.le
      have hsquare := sq_nonneg (4 * (ell + 1 / 2) * A - 1)
      nlinarith [(hfloorBounds.2 hell23).1]
  · have hquarter' : (1 / 4 : ℝ) ≤ A := (lt_of_not_ge hquarter).le
    have hT : (1 - A) / A ∈ Set.Icc (2 : ℝ) 3 := by
      constructor
      · exact (le_div_iff₀ hA).mpr (by linarith)
      · exact (div_le_iff₀ hA).mpr (by linarith)
    have hcm := hmiddle hT
    have hidentity : A ^ 2 * (6 * ((1 - A) / A) - ((1 - A) / A) ^ 2) =
        -1 + 8 * A - 7 * A ^ 2 := by field_simp; ring
    rw [hidentity] at hcm
    have hbound : gamma ≤ (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6 +
        (2 / 3 - ell) * (h - A ^ 2) := by nlinarith
    by_cases hsmall : ell ≤ (2 / 3 : ℝ)
    · have hweight : 0 ≤ 1 - 3 * ell / 2 := by linarith
      have hfirst := mul_le_mul_of_nonneg_left hcap hweight
      have hsecond := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 3 * ell / 2 by positivity)
      have hJ : gamma ≤ (8 * A ^ 2 + 8 * ell * A - 23 * ell * A ^ 2 - ell) / 4 := by
        nlinarith
      have hfactor := mul_nonneg (show 0 ≤ 23 * ell - 8 by linarith [hell.1])
        (sub_nonneg.mpr hthird)
      have hbracket : 0 ≤ (8 - 23 * ell) * (A + 1 / 3) + 8 * ell := by nlinarith
      have hmono := mul_nonneg (sub_nonneg.mpr hthird) hbracket
      nlinarith [(hfloorBounds.1 hsmall).2]
    · have hell23 : (2 / 3 : ℝ) ≤ ell := (lt_of_not_ge hsmall).le
      have hcredit := mul_nonneg (sub_nonneg.mpr hell23) hsigma
      have hproduct := mul_le_mul
        (show 7 + 6 * ell ≤ (131 / 11 : ℝ) by linarith [hell.2])
        (show A + 1 / 3 ≤ (2 / 3 : ℝ) by linarith)
        (show 0 ≤ A + 1 / 3 by linarith) (by norm_num : (0 : ℝ) ≤ 131 / 11)
      have hbracket : 0 ≤ 8 - (7 + 6 * ell) * (A + 1 / 3) := by linarith
      have hmono := mul_nonneg (sub_nonneg.mpr hthird) hbracket
      nlinarith [(hfloorBounds.2 hell23).2]
end Erdos1017.CornerSelector
end
end
-- FullSharpCornerPeak
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem FullStationaryClass.corner_contact_parameters (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    -m ∈ Icc (363 / 589 : ℝ) (9 / 11) ∧
      (138261458236451 : ℝ) / 1116960975000000 < c ∧
      1 - 2 * d < 23243417 / 10 ^ 8 ∧
      2 * (138261458236451 / 1116960975000000 : ℝ) - (-m) * (23243417 / 10 ^ 8) <
        2 * (c - m * d) + m := by
  have hbox := (Benchmark.crossing_contact_location he heq).1
  have hder := Benchmark.benchmark_corner_one_sided_derivatives hd he heq
  have hbracket := hW.multiplier_mem_one_sided_slopes_of_strict_gap hd hgap hglobal hder.1 hder.2
  have hslopes := Benchmark.crossing_box_slope_guards ⟨hbox.1.le, hbox.2.le⟩
  have hell : -m ∈ Icc (363 / 589 : ℝ) (9 / 11) := by
    constructor <;> linarith [hbracket.1, hbracket.2, hslopes.1, hslopes.2.2]
  have hB : benchmark d = Benchmark.mixedCurve (1 / 2 - d) := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true, heq, max_self]
  have hc : (138261458236451 : ℝ) / 1116960975000000 < c := by
    rw [hB] at hgap
    exact (Benchmark.crossing_box_value_lower hbox).trans hgap
  have hh : 1 - 2 * d < (23243417 / 10 ^ 8 : ℝ) := by linarith [hbox.2]
  refine ⟨hell, hc, hh, ?_⟩
  have hp := mul_pos (show 0 < -m by linarith [hell.1]) (sub_pos.mpr hh)
  nlinarith
theorem SelectedHighLowStructure.exists_sharp_corner_peak
    (S : SelectedHighLowStructure W m) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    0 < forwardPeakGap d c m ∧ ∃ i : S.I,
      1 / 3 < S.originalAtomMass i ∧
      (∀ r : Ω × Ω → ℝ, S.IsFullForwardFlow r →
        0 < S.forwardClassMass r i ∧
        ForwardPeak.massPeak (S.forwardClassMass r) = S.forwardClassMass r i ∧
        ForwardPeak.IsSeparatedPeak (S.forwardClassMass r) (forwardPeakGap d c m) i) ∧
      (∀ k : S.I, k ≠ i → S.originalAtomMass k < S.originalAtomMass i) ∧
      2 * (c - m * d) + m + (-m) * (∑' k, (S.originalAtomMass k) ^ 2) ≤
        2 * (S.originalAtomMass i) ^ 2 := by
  obtain ⟨hell, _, _, hfloor⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  obtain ⟨hΔ, i, hA, hside, hpeak, hlargest, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i}, x ∉ S.L := by
    rcases hside with hH | hN
    · exact hH.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
    · exact hN.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.2 hL hx)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hret := hq.classMass_eq_original_of_avoids_nonlow i hnonlow havoid
  change S.forwardClassMass q i = S.originalAtomMass i at hret
  have hmax (k : S.I) : S.forwardClassMass q k ≤ S.forwardClassMass q i := by
    by_cases hki : k = i
    · rw [hki]
    · have hsep := (hpeak q hq).2.2 k hki
      linarith
  have hb := hq.endpoint_sharp_selector_bounds hW hd hgap i (hpeak q hq).1 hmax
  dsimp only at hb
  rw [hret] at hb
  have hbudget := hq.endpoint_budget hW
  have henergy := hq.energy_nonnegative hW hd hgap
  have hforward : 2 * (c - m * d) + m ≤
      2 * objective hq.endpoint - (-m) * (1 - 2 * density hq.endpoint) := by nlinarith
  have hthird := CornerSelector.third_lt_of_sharp_cells hell hA hb.2.1 hb.1 hforward hfloor
    hb.2.2.2.2.1 hb.2.2.2.2.2
  exact ⟨hΔ, i, hthird, hpeak, hlargest, hreserve⟩
end Erdos1017.CappedModel
end
end
-- SelectedCornerAtomGuards
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.CappedModel
private theorem independent_bonus_of_right_phi {h B c L ell b : ℝ}
    (hh : 0 ≤ h) (hsquare : b ^ 2 ≤ h)
    (hB : h / 2 < B) (hc : B < c) (hL : L < 1) (hle : L ≤ ell) (hell : ell < 1)
    (hphi : Real.sqrt h * (1 - L) / (2 * B - L * h) < 2) :
    b * (1 - ell) < 2 * (2 * c - ell * h) := by
  have hdenL : 0 < 2 * B - L * h := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - L by linarith) hh]
  have hden : 0 < 2 * B - ell * h := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - ell by linarith) hh]
  have hmono : (1 - ell) * (2 * B - L * h) ≤ (1 - L) * (2 * B - ell * h) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 2 * B - h by linarith)]
  have hquotient : Real.sqrt h * (1 - ell) / (2 * B - ell * h) ≤
      Real.sqrt h * (1 - L) / (2 * B - L * h) := by
    apply (div_le_div_iff₀ hden hdenL).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg h)]
  have hstrict := (div_lt_iff₀ hden).mp (hquotient.trans_lt hphi)
  have hroot : b ≤ Real.sqrt h := by
    nlinarith [Real.sq_sqrt hh, Real.sqrt_nonneg h]
  have hbound := mul_le_mul_of_nonneg_right hroot (show 0 ≤ 1 - ell by linarith)
  nlinarith only [hstrict, hbound, hc]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {d c m : ℝ}
theorem FullStationaryClass.corner_independent_set_contact_guards
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (I : Set Ω) (hI : MeasurableSet I)
    (hind : ∀ᵐ p ∂(μ.restrict I).prod (μ.restrict I), adjacencyKernel W p.1 p.2 = 0) :
    -m ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < 2 * (c - m * d) + m ∧
      (μ.real I) ^ 2 ≤ 1 - 2 * d ∧
      μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      μ.real I * (1 + m) / (2 * (c - m * d) + m) < 2 := by
  obtain ⟨hinterval, _, _, _⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  have hell : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hinterval.1, hinterval.2]
  have hbox := (Benchmark.crossing_contact_location he heq).1
  have hmid : d ∈ Ioo (3 / 8 : ℝ) (21 / 50) := by
    constructor <;> linarith [hbox.1, hbox.2]
  obtain ⟨L, hright, _, hL, hB, hphi⟩ := Benchmark.benchmark_head_count_guards hmid
  have hleft := (Benchmark.benchmark_corner_one_sided_derivatives hd he heq).1
  have hbracket := hW.multiplier_mem_one_sided_slopes_of_strict_gap hd hgap hglobal hleft hright
  have hle : L ≤ -m := by linarith [hbracket.2]
  have hsquare := independent_set_mass_sq_le_missing_density W I hI hind
  rw [hW.density_eq] at hsquare
  have hphi' : Real.sqrt (1 - 2 * d) * (1 - L) /
      (2 * benchmark d - L * (1 - 2 * d)) < 2 := by
    convert hphi using 1
    ring
  have hbonus : μ.real I * (1 + m) < 2 * (2 * (c - m * d) + m) := by
    have h := independent_bonus_of_right_phi (show 0 ≤ 1 - 2 * d by linarith [hd.2])
      hsquare (by linarith only [hB]) hgap hL hle hell.2 hphi'
    convert h using 1 <;> ring
  have hgamma : 0 < 2 * (c - m * d) + m :=
    (hW.strict_gap_structure hd hgap).gamma_pos
  exact ⟨hell, hgamma, hsquare, hbonus, (div_lt_iff₀ hgamma).mpr (by linarith only [hbonus])⟩
theorem SelectedHighLowStructure.corner_atom_contact_guards
    (S : SelectedHighLowStructure W m) (r : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) :
    -m ∈ Ioo (1 / 2 : ℝ) 1 ∧ 0 < 2 * (c - m * d) + m ∧
      (S.originalAtomMass r) ^ 2 ≤ 1 - 2 * d ∧
      S.originalAtomMass r * (1 + m) < 2 * (2 * (c - m * d) + m) ∧
      S.originalAtomMass r * (1 + m) / (2 * (c - m * d) + m) < 2 :=
  hW.corner_independent_set_contact_guards hd hgap he heq hglobal
    {x | S.ρ x = r.val} (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.2.1
end Erdos1017.CappedModel
end
end
