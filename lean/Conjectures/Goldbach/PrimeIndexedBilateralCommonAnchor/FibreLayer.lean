import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LayerGrid
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.EssentialSum

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

/-- Relative mass on a translate, with a measure on the ambient group
that may be concentrated on a proper subgroup. -/
noncomputable def fibreMean (ν : Measure G) (A : Set G) (x : G) : ℝ :=
  ν.real {u | x + u ∈ A}

def tripleAvoid (μ : Measure G) (s : G) (A B C : Set G) : Prop :=
  ∀ᵐ z ∂μ.prod μ, ¬(z.1 ∈ A ∧ z.2 ∈ B ∧ s - (z.1 + z.2) ∈ C)

variable {ν : Measure G} [IsProbabilityMeasure ν] {A B C : Set G} {s : G}

omit [CompactSpace G] [T2Space G] in
theorem fibreMean_measurable (ν : Measure G) [IsProbabilityMeasure ν] (ha : MeasurableSet A) :
    Measurable (fibreMean ν A) := by
  have h : MeasurableSet {z : G × G | z.1 + z.2 ∈ A} :=
    ha.preimage (measurable_fst.add measurable_snd)
  exact (measurable_measure_prodMk_left (ν := ν) h).ennreal_toReal

omit [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [BorelSpace G] in
theorem fibreMean_range (ν : Measure G) [IsProbabilityMeasure ν] (A : Set G) (x : G) :
    fibreMean ν A x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

omit [T2Space G] in
theorem fibreMean_integral (μ ν : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ha : MeasurableSet A) :
    (∫ x, fibreMean ν A x ∂μ) = μ.real A := by
  let F : G → G → ℝ := fun x u => A.indicator 1 (x+u)
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    have hm : Measurable (Function.uncurry F) :=
      (measurable_const.indicator ha).comp (measurable_fst.add measurable_snd)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simp [Function.uncurry,F,Set.indicator]
    split <;> norm_num
  have hi (x : G) : fibreMean ν A x = ∫ u, F x u ∂ν := by
    let S := {u | x+u ∈ A}
    have hs : MeasurableSet S := ha.preimage (measurable_const.add measurable_id)
    have he : F x = S.indicator 1 := by ext u; simp [F,S,Set.indicator]
    rw [he,integral_indicator_one hs]; rfl
  have hj (u : G) : (∫ x, F x u ∂μ) = μ.real A := by
    let S := {x | x+u ∈ A}
    have hs : MeasurableSet S := ha.preimage (measurable_id.add measurable_const)
    have he : (fun x => F x u) = S.indicator 1 := by ext x; simp [F,S,Set.indicator]
    rw [he,integral_indicator_one hs]
    exact (measurePreserving_add_right μ u).measureReal_preimage ha.nullMeasurableSet
  simp_rw [hi]
  rw [integral_integral_swap hF]
  simp_rw [hj]
  simp

theorem empty_pair_bound {α : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
    {E F : Set α} (hf : MeasurableSet F)
    (h : ∀ᵐ t ∂m, t ∈ E → t ∉ F) : m.real E + m.real F ≤ 1 := by
  have hs : E ≤ᵐ[m] Fᶜ := h
  have hle : m.real E ≤ m.real Fᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  rw [probReal_compl_eq_one_sub hf] at hle
  exact le_sub_iff_add_le.mp hle

omit [CompactSpace G] [T2Space G] in
theorem avoid_measurable (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (s : G) : MeasurableSet {z : G × G | ¬(z.1 ∈ A ∧ z.2 ∈ B ∧ s - (z.1+z.2) ∈ C)} :=
  ((ha.preimage measurable_fst).inter ((hb.preimage measurable_snd).inter
    (hc.preimage (measurable_const.sub (measurable_fst.add measurable_snd))))).compl

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
  {A B C : Set G} {s : G}

omit [T2Space G] [IsProbabilityMeasure μ] in
/-- For a fixed value of the second variable, reflect the first variable
to obtain the third. This rotates the three sets in the avoidance condition. -/
theorem tripleAvoid_rotate (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (h : tripleAvoid μ s A B C) : tripleAvoid μ s B C A := by
  unfold tripleAvoid at h ⊢
  apply (Measure.ae_prod_iff_ae_ae (avoid_measurable hb hc ha s)).mpr
  have hsw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hsw] with y hy
  have hy' : ∀ᵐ x ∂μ, ¬(x ∈ A ∧ y ∈ B ∧ s - (x + y) ∈ C) := hy
  filter_upwards [(μ.measurePreserving_sub_left (s-y)).quasiMeasurePreserving.ae hy']
    with z hz
  rintro ⟨hyB, hzC, hxA⟩
  change s - (y + z) ∈ A at hxA
  exact hz ⟨by rwa [sub_sub], hyB, by rwa [show s - (s - y - z + y) = z by abel]⟩

/-- The third set avoids the reflected essential sum of the first two
sets, so Kneser's bound limits their combined measure. -/
theorem tripleAvoid_bound [ConnectedSpace G] (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (ha' : 0 < μ.real A) (hb' : 0 < μ.real B)
    (hc' : 0 < μ.real C) (h : tripleAvoid μ s A B C) :
    μ.real A + μ.real B + μ.real C ≤ 1 := by
  let E := {t : G | 0 < μ.real {x | x ∈ A ∧ t - x ∈ B}}
  have hE : MeasurableSet E :=
    (isOpen_lt continuous_const (overlap_continuous (μ := μ) ha hb)).measurableSet
  have hr := tripleAvoid_rotate hb hc ha (tripleAvoid_rotate ha hb hc h)
  have hdisj : ∀ᵐ z ∂μ, z ∈ C → z ∉ (fun z => s - z) ⁻¹' E := by
    unfold tripleAvoid at hr
    filter_upwards [Measure.ae_ae_of_ae_prod hr] with z hz
    intro hzC
    have hz0 : μ {x | x ∈ A ∧ s - z - x ∈ B} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hz] with x hx
      rintro ⟨hxA, hyB⟩
      rw [sub_sub] at hyB
      exact hx ⟨hzC, hxA, hyB⟩
    change ¬0 < μ.real {x | x ∈ A ∧ s - z - x ∈ B}
    simp only [measureReal_def, hz0, ENNReal.toReal_zero, lt_self_iff_false, not_false_eq_true]
  have hp := μ.measurePreserving_sub_left s
  have hle := empty_pair_bound (hE.preimage hp.measurable) hdisj
  rw [hp.measureReal_preimage hE.nullMeasurableSet] at hle
  have hk : min 1 (μ.real A + μ.real B) ≤ μ.real E := essential_kneser ha hb ha' hb'
  rcases min_le_iff.mp hk with h1 | h2
  · linarith
  · linarith

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

variable {ν : Measure G} [IsProbabilityMeasure ν] {A B C : Set G} {s : G}

omit [T2Space G] [IsProbabilityMeasure μ] in
private theorem fibre_pair_limit (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (h : tripleAvoid μ s A B C) {w : G}
    (hw : MeasurePreserving (fun u => -w-u) ν ν) :
    ∀ᵐ z ∂μ.prod μ, ¬(1 < fibreMean ν A z.1 + fibreMean ν B z.2 ∧
      s - (z.1 + z.2) + w ∈ C) := by
  let P : G → G × G → Prop := fun u z =>
    ¬(z.1 + u ∈ A ∧ z.2 + (-w-u) ∈ B ∧ s - (z.1 + z.2) + w ∈ C)
  have hm : MeasurableSet {p : G × (G × G) | P p.1 p.2} := by
    let f := fun p : G × (G × G) => (p.2.1 + p.1, p.2.2 + (-w - p.1))
    have hf : Measurable f := by unfold f; fun_prop
    have he (u : G) (z : G × G) :
        s - (z.1 + z.2) + w = s - ((z.1+u)+(z.2+(-w-u))) := by abel
    convert (avoid_measurable ha hb hc s).preimage hf using 1
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, P, f, he p.1 p.2]
  have hh : ∀ᵐ z ∂μ.prod μ, ∀ᵐ u ∂ν, P u z := by
    apply (Measure.ae_ae_comm (p := P) hm).mp
    filter_upwards with u
    have ht := ((measurePreserving_add_right μ u).prod
      (measurePreserving_add_right μ (-w-u))).quasiMeasurePreserving.ae h
    filter_upwards [ht] with z hz
    change ¬(z.1+u ∈ A ∧ z.2+(-w-u) ∈ B ∧ s - ((z.1+u)+(z.2+(-w-u))) ∈ C) at hz
    rw [show s - ((z.1+u)+(z.2+(-w-u))) = s - (z.1+z.2) + w by abel] at hz
    exact hz
  filter_upwards [hh] with z hz
  rintro ⟨hlt,hc'⟩
  let E := {u | z.1 + u ∈ A}
  let F := {u | z.2 + u ∈ B}
  let g := fun u => -w-u
  have hf : MeasurableSet F := hb.preimage (measurable_const.add measurable_id)
  have he : ν.real E + ν.real (g ⁻¹' F) ≤ 1 := by
    apply empty_pair_bound (hf.preimage hw.measurable)
    filter_upwards [hz] with u hu h₁ h₂
    exact hu ⟨h₁,h₂,hc'⟩
  have hf' : ν.real (g ⁻¹' F) = ν.real F := hw.measureReal_preimage hf.nullMeasurableSet
  rw [hf'] at he
  exact hlt.not_ge he

omit [T2Space G] [IsProbabilityMeasure μ] in
theorem fibre_avoid (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (h : tripleAvoid μ s A B C)
    (hν : ∀ᵐ w ∂ν, MeasurePreserving (fun u => -w-u) ν ν) (t : ℝ) {τ : ℝ} (ht : 0 ≤ τ) :
    tripleAvoid μ s {x | t < fibreMean ν A x} {x | 1-t < fibreMean ν B x}
      {x | τ < fibreMean ν C x} := by
  let P := fun (w : G) (z : G × G) =>
    ¬(1 < fibreMean ν A z.1 + fibreMean ν B z.2 ∧ s - (z.1+z.2) + w ∈ C)
  have hm : MeasurableSet {p : G × (G × G) | P p.1 p.2} := by
    have hm₁ : MeasurableSet {p : G × (G × G) |
        1 < fibreMean ν A p.2.1 + fibreMean ν B p.2.2} :=
      measurableSet_lt measurable_const
        (((fibreMean_measurable ν ha).comp (measurable_fst.comp measurable_snd)).add
        ((fibreMean_measurable ν hb).comp (measurable_snd.comp measurable_snd)))
    have hm₂ : MeasurableSet {p : G × (G × G) | s - (p.2.1+p.2.2) + p.1 ∈ C} :=
      hc.preimage (f := fun p : G × (G × G) => s - (p.2.1+p.2.2) + p.1) (by fun_prop)
    exact (hm₁.inter hm₂).compl
  have hh : ∀ᵐ z ∂μ.prod μ, ∀ᵐ w ∂ν, P w z := by
    apply (Measure.ae_ae_comm (p := P) hm).mp
    filter_upwards [hν] with w hw using fibre_pair_limit ha hb hc h hw
  unfold tripleAvoid
  filter_upwards [hh] with z hz
  rintro ⟨h₁,h₂,h₃⟩
  have hv : ∀ᵐ w ∂ν, s - (z.1+z.2) + w ∉ C := by
    filter_upwards [hz] with w hw hc'
    exact hw ⟨by linarith, hc'⟩
  have he : fibreMean ν C (s - (z.1+z.2)) = 0 := by
    unfold fibreMean
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    simpa only [not_not] using ae_iff.mp hv
  exact h₃.not_ge (he.le.trans ht)

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f : α → ℝ} {g : β → ℝ} {τ : ℝ}

private noncomputable def layerMass (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ :=
  μ.real {x | t < f x}

private theorem layerMass_anti (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    Antitone (layerMass μ f) :=
  fun _ _ h => measureReal_mono (fun _ hx => lt_of_le_of_lt h hx)

/-- Trimming the bottom and top strips of the layer cake loses at most
their combined width for functions with values in the unit interval. -/
private theorem layerMass_trim (μ : Measure α) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hfb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < τ) :
    (∫ x, f x ∂μ) ≤ 2*τ + ∫ t in τ..(1-τ), layerMass μ f t := by
  have hi : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hfb x).1]
      exact (hfb x).2
  have he : (∫ x, f x ∂μ) = ∫ t in (0 : ℝ)..1, layerMass μ f t := by
    rw [hi.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun x => (hfb x).1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self ?_
    intro t ht'
    have h1 : 1 < t := lt_of_not_ge fun h => ht'.2 ⟨ht'.1, h⟩
    have hempty : {x | t < f x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => (h1.trans hx).not_ge (hfb x).2
    simp [hempty]
  have hi' (a b : ℝ) : IntervalIntegrable (layerMass μ f) volume a b :=
    (layerMass_anti μ f).intervalIntegrable
  have hle (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, layerMass μ f t) ≤ b - a := by
    calc
      _ ≤ ∫ _t in a..b, (1 : ℝ) := intervalIntegral.integral_mono_on hab
        (hi' a b) intervalIntegrable_const (fun _ _ => measureReal_le_one)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals (hi' 0 τ) (hi' τ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi' τ (1-τ)) (hi' (1-τ) 1)]
  linarith only [hle 0 τ ht.le, hle (1-τ) 1 (by linarith)]

/-- Choose complementary thresholds whose strict superlevel sets both
have positive measure and together have measure greater than one half. -/
theorem layer_threshold (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hgb : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 < τ) (ht' : τ < 1/8)
    (hsum : 1/2 + 4*τ < (∫ x, f x ∂μ) + ∫ x, g x ∂ν)
    (hsf : μ.real {x | τ < f x} ≤ 1/2) (hsg : ν.real {x | τ < g x} ≤ 1/2) :
    ∃ t ∈ Set.Icc τ (1-τ), 0 < μ.real {x | t < f x} ∧ 0 < ν.real {x | 1-t < g x} ∧
      1/2 < μ.real {x | t < f x} + ν.real {x | 1-t < g x} := by
  have fi : IntervalIntegrable (layerMass μ f) volume τ (1-τ) :=
    (layerMass_anti μ f).intervalIntegrable
  have gmono : Monotone (fun t => layerMass ν g (1-t)) :=
    fun _ _ h => layerMass_anti ν g (sub_le_sub_left h 1)
  have gi : IntervalIntegrable (fun t => layerMass ν g (1-t)) volume τ (1-τ) :=
    gmono.intervalIntegrable
  have hex : ∃ t ∈ Set.Icc τ (1-τ), 1/2 < layerMass μ f t + layerMass ν g (1-t) := by
    by_contra! h
    have hle : (∫ t in τ..(1-τ), layerMass μ f t + layerMass ν g (1-t)) ≤
        ∫ _t in τ..(1-τ), (1/2 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (fi.add gi) intervalIntegrable_const h
    rw [intervalIntegral.integral_add fi gi, intervalIntegral.integral_comp_sub_left
      (layerMass ν g) 1, sub_sub_cancel, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith only [hle, ht, hsum, layerMass_trim μ hf hfb ht, layerMass_trim ν hg hgb ht]
  obtain ⟨t, hmem, hgt⟩ := hex
  have h₁ : layerMass μ f t ≤ 1/2 := (layerMass_anti μ f hmem.1).trans hsf
  have h₂ : layerMass ν g (1-t) ≤ 1/2 :=
    (layerMass_anti ν g (by linarith only [hmem.2] : τ ≤ 1-t)).trans hsg
  refine ⟨t, hmem, ?_, ?_, hgt⟩
  · change 0 < layerMass μ f t
    linarith only [hgt, h₂]
  · change 0 < layerMass ν g (1-t)
    linarith only [hgt, h₁]

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor

private theorem layer_tail_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) {s t : ℝ} (hs : 0 < s)
    (h : (∫ x, |g x| ∂μ) < s * t) : μ.real {x | s ≤ |g x|} < t := by
  have hp := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => abs_nonneg (g x)) hg.abs s
  exact (mul_lt_mul_iff_right₀ hs).mp (hp.trans_lt h)

/-- Convergence towards an indicator below and its mean above gives a last
level before the first failure of the half-measure condition. -/
theorem last_level_of_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) {τ : ℝ}
    (ht : 0 < τ) (hta : τ < μ.real A) (ha : μ.real A < 1/2)
    (f : ℤ → α → ℝ) (hf : ∀ j, Measurable (f j))
    (hb : ∀ j x, 0 ≤ f j x ∧ f j x ≤ 1)
    (hneg : Tendsto (fun j => ∫ x, |f j x - A.indicator (fun _ => (1 : ℝ)) x| ∂μ)
      atBot (𝓝 0))
    (hpos : Tendsto (fun j => ∫ x, |f j x - μ.real A| ∂μ) atTop (𝓝 0)) :
    ∃ l : ℤ, isLastLevel (fun j => μ.real {x | τ < f j x} ≤ 1/2) l := by
  have hi (j : ℤ) : Integrable (f j) μ := by
    refine Integrable.of_bound (hf j).aestronglyMeasurable 1 (ae_of_all μ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb j x).1]
    exact (hb j x).2
  apply exists_last_level
  · have he := hneg.eventually (gt_mem_nhds
      (mul_pos ht (sub_pos.mpr ha)))
    filter_upwards [he] with j hj
    let g := fun x => f j x - A.indicator (fun _ => (1 : ℝ)) x
    have hg : Integrable g μ :=
      (hi j).sub ((integrable_const (1 : ℝ)).indicator hA)
    have hsmall := layer_tail_lt hg ht (t := 1/2 - μ.real A) hj
    have hsub : {x | τ < f j x} ⊆ A ∪ {x | τ ≤ |g x|} := by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl h
      · right
        change τ ≤ |g x|
        simp only [g, Set.indicator_of_notMem h, sub_zero]
        exact (le_of_lt hx).trans (le_abs_self _)
    exact ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)).trans
      (by linarith)
  · have hp := sub_pos.mpr hta
    obtain ⟨j, hj⟩ := (hpos.eventually
      (gt_mem_nhds (mul_pos hp (by norm_num : (0 : ℝ) < 1/2)))).exists
    refine ⟨j, ?_⟩
    let g := fun x => f j x - μ.real A
    have hg : Integrable g μ := (hi j).sub (integrable_const (μ.real A))
    have hsmall := layer_tail_lt hg hp (t := 1/2) hj
    have hsub : Set.univ ⊆ {x | τ < f j x} ∪ {x | μ.real A - τ ≤ |g x|} := by
      intro x _
      rcases lt_or_ge τ (f j x) with h | h
      · exact Or.inl h
      · right
        change μ.real A - τ ≤ |f j x - μ.real A|
        rw [abs_sub_comm]
        exact (sub_le_sub_left h _).trans (le_abs_self _)
    have hmass := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    rw [probReal_univ] at hmass
    linarith

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

variable {ν : Measure G} [IsProbabilityMeasure ν] {A B C : Set G} {s : G}

def fibreSmall (μ ν : Measure G) (τ : ℝ) (A : Set G) : Prop :=
  μ.real {x | τ < fibreMean ν A x} ≤ 1/2

variable {τ : ℝ}

theorem fibre_propagate [ConnectedSpace G]
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : tripleAvoid μ s A B C) (hν : ∀ᵐ w ∂ν, MeasurePreserving (fun u => -w-u) ν ν)
    (ht : 0 < τ) (ht' : τ < 1/8)
    (hA : 1/4 + 2*τ < μ.real A) (hB : 1/4 + 2*τ < μ.real B)
    (hfa : fibreSmall μ ν τ A) (hfb : fibreSmall μ ν τ B) : fibreSmall μ ν τ C := by
  have ha' := fibreMean_measurable ν ha
  have hb' := fibreMean_measurable ν hb
  have hc' := fibreMean_measurable ν hc
  have hi : 1/2 + 4*τ < (∫ x, fibreMean ν A x ∂μ) + ∫ x, fibreMean ν B x ∂μ := by
    rw [fibreMean_integral μ ν ha, fibreMean_integral μ ν hb]
    linarith
  obtain ⟨t,_,hU,hV,hs⟩ := layer_threshold ha' hb' (fibreMean_range ν A)
    (fibreMean_range ν B) ht ht' hi hfa hfb
  unfold fibreSmall
  by_contra! hW
  have hbound := tripleAvoid_bound
    (measurableSet_lt measurable_const ha') (measurableSet_lt measurable_const hb')
    (measurableSet_lt measurable_const hc') hU hV ((by norm_num : (0:ℝ) < 1/2).trans hW)
    (fibre_avoid ha hb hc h hν t ht.le)
  linarith only [hs, hW, hbound]

omit [T2Space G] [CompactSpace G] [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] in
theorem fibreSmall_image {ρ : Measure G} [IsProbabilityMeasure ρ]
    {D : G → G} (hD : Function.Injective D) (hadd : ∀ x y, D (x+y) = D x + D y)
    (hμ : MeasurePreserving D μ μ) (hν : MeasurePreserving D ρ ν)
    (hB : MeasurableSet (D '' B)) :
    fibreSmall μ ν τ (D '' B) ↔ fibreSmall μ ρ τ B := by
  have he (x : G) : fibreMean ρ B x = fibreMean ν (D '' B) (D x) := by
    let T := {v | D x + v ∈ D '' B}
    have ht : MeasurableSet T := hB.preimage (measurable_const.add measurable_id)
    have hs : {u | x+u ∈ B} = D ⁻¹' T := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, ← hadd, hD.mem_set_image]
    unfold fibreMean
    rw [hs]
    exact hν.measureReal_preimage ht.nullMeasurableSet
  let E := {x | τ < fibreMean ν (D '' B) x}
  have hm : MeasurableSet E := measurableSet_lt measurable_const (fibreMean_measurable ν hB)
  have hs : {x | τ < fibreMean ρ B x} = D ⁻¹' E := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, he]
  unfold fibreSmall
  rw [hs, hμ.measureReal_preimage hm.nullMeasurableSet]

/-- A common family of averaging measures gives compatible integer levels
for the two endpoints and the unscaled centre. -/
theorem fibre_levels_tied [ConnectedSpace G]
    (m : ℤ → Measure G) [∀ i, IsProbabilityMeasure (m i)]
    (href : ∀ i, ∀ᵐ w ∂m i, MeasurePreserving (fun u => -w-u) (m i) (m i))
    {D : G → G} (hD : Function.Injective D) (hadd : ∀ x y, D (x+y) = D x + D y)
    (hμ : MeasurePreserving D μ μ) (hscale : ∀ i, MeasurePreserving D (m (i+1)) (m i))
    (ha : MeasurableSet A) (hB' : MeasurableSet (D '' B)) (hc : MeasurableSet C)
    (h : tripleAvoid μ s A C (D '' B))
    (ht : 0 < τ) (ht' : τ < 1/8)
    (hA : 1/4 + 2*τ < μ.real A) (hB : 1/4 + 2*τ < μ.real B)
    (hC : 1/4 + 2*τ < μ.real C) {a b c : ℤ}
    (hla : isLastLevel (fun i => fibreSmall μ (m i) τ A) a)
    (hlb : isLastLevel (fun i => fibreSmall μ (m i) τ B) b)
    (hlc : isLastLevel (fun i => fibreSmall μ (m i) τ C) c) :
    tied a (b-1) c := by
  have he : μ.real B = μ.real (D '' B) := by
    simpa only [Set.preimage_image_eq _ hD] using hμ.measureReal_preimage hB'.nullMeasurableSet
  rw [he] at hB
  have h' := tripleAvoid_rotate ha hc hB' h
  have h'' := tripleAvoid_rotate hc hB' ha h'
  have hs (i : ℤ) : fibreSmall μ (m i) τ (D '' B) ↔ fibreSmall μ (m (i+1)) τ B :=
    fibreSmall_image hD hadd hμ (hscale i) hB'
  apply levels_tied hla hlb hlc
  · intro i hb hc'
    exact fibre_propagate hc hB' ha h' (href i) ht ht' hC hB hc' ((hs i).mpr hb)
  · intro i hc' ha'
    exact (hs i).mp (fibre_propagate ha hc hB' h (href i) ht ht' hA hC ha' hc')
  · intro i ha' hb
    exact fibre_propagate hB' ha hc h'' (href i) ht ht' hB hA ((hs i).mpr hb) ha'

end BilateralAnchor
