import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LayerGrid
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Solenoid

open MeasureTheory Filter

namespace BilateralAnchor

variable {α : Type*} [TopologicalSpace α]

/-- Fine enough relations separate points of a compact graph with different labels. -/
private theorem layer_separate (R : ℕ → α → α → Prop)
    (hm : ∀ i j, i ≤ j → ∀ x y, R j x y → R i x y)
    (hc : ∀ k, IsClosed {p : α × α | R k p.1 p.2})
    (a : α → ℤ) (hs : ∀ x y, (∀ k, R k x y) → a x = a y)
    {K : Set (α × ℤ)} (hK : IsCompact K) (hg : K ⊆ {p | a p.1 = p.2}) :
    ∀ᶠ k in atTop, ∀ p ∈ K, ∀ q ∈ K, R k p.1 q.1 → p.2 = q.2 := by
  let D := (K ×ˢ K) ∩ {v : (α × ℤ) × (α × ℤ) | v.1.2 ≠ v.2.2}
  have hD : IsCompact D := by
    refine (hK.prod hK).inter_right ?_
    exact (isClosed_discrete {z : ℤ × ℤ | z.1 ≠ z.2}).preimage
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  let U := fun k => {v : (α × ℤ) × (α × ℤ) | ¬ R k v.1.1 v.2.1}
  have hU (k) : IsOpen (U k) :=
    ((hc k).preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).isOpen_compl
  have hu : D ⊆ ⋃ k, U k := by
    intro v hv
    apply Set.mem_iUnion.mpr
    by_contra! h
    have he : a v.1.1 = a v.2.1 := hs _ _ fun k => not_not.mp (h k)
    exact hv.2 ((hg hv.1.1).symm.trans (he.trans (hg hv.1.2)))
  have hmono : Monotone U := by
    intro i j hij v hv h
    exact hv (hm i j hij _ _ h)
  obtain ⟨r, hr⟩ := hD.elim_directed_cover U hU hu hmono.directed_le
  filter_upwards [eventually_ge_atTop r] with k hk
  intro p hp q hq hpq
  by_contra hne
  exact (hr (show (p, q) ∈ D from ⟨⟨hp, hq⟩, hne⟩)) (hm _ _ hk _ _ hpq)

variable [CompactSpace α] [T2Space α] [MeasurableSpace α] [BorelSpace α]

/-- A compact labelled set with compatible labels extends measurably to all classes. -/
private theorem layer_extend_continuous (R : α → α → Prop) (he : Equivalence R)
    (hc : IsClosed {p : α × α | R p.1 p.2})
    {K : Set (α × ℤ)} (hK : IsCompact K)
    (hs : ∀ p ∈ K, ∀ q ∈ K, R p.1 q.1 → p.2 = q.2) :
    ∃ b : α → ℤ, Measurable b ∧ (∀ x y, R x y → b x = b y) ∧
      ∀ x n, (x, n) ∈ K → b x = n := by
  classical
  let T (x : α) (n : ℤ) := ∃ y, (y, n) ∈ K ∧ R x y
  have hT (n : ℤ) : MeasurableSet {x | T x n} := by
    let V := {p : α × α | (p.2, n) ∈ K} ∩ {p : α × α | R p.1 p.2}
    have hv : IsClosed V :=
      (hK.isClosed.preimage (continuous_snd.prodMk continuous_const)).inter hc
    have heq : {x | T x n} = Prod.fst '' V := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨(x, y), ⟨hy, hxy⟩, rfl⟩
      · rintro ⟨⟨z, y⟩, ⟨hy, hzy⟩, rfl⟩
        exact ⟨y, hy, hzy⟩
    rw [heq]
    exact (hv.isCompact.image continuous_fst).isClosed.measurableSet
  let b (x : α) := if h : ∃ n, T x n then h.choose else 0
  have hb (x : α) (n : ℤ) (h : T x n) : b x = n := by
    unfold b
    split
    next hex =>
      obtain ⟨y, hy, hxy⟩ := hex.choose_spec
      obtain ⟨z, hz, hxz⟩ := h
      exact hs _ hy _ hz (he.trans (he.symm hxy) hxz)
    next hnone => exact (hnone ⟨n, h⟩).elim
  have hz (x : α) (h : ¬∃ n, T x n) : b x = 0 := by simp [b, h]
  refine ⟨b, ?_, ?_, fun x n h => hb x n ⟨x, h, he.refl x⟩⟩
  · refine measurable_to_countable' fun n => ?_
    have hpre : b ⁻¹' {n} = {x | T x n} ∪
        ((⋃ i, {x | T x i})ᶜ ∩ {x : α | (0 : ℤ) = n}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      by_cases h : ∃ i, T x i
      · simp only [h, not_true_eq_false, false_and, or_false]
        obtain ⟨i, hi⟩ := h
        exact ⟨fun e => (hb x i hi).symm.trans e ▸ hi, hb x n⟩
      · have hn : ¬T x n := fun h' => h ⟨n, h'⟩
        simp [hn, h, hz x h]
    have hn : MeasurableSet {x : α | (0 : ℤ) = n} := by
      by_cases h : (0 : ℤ) = n <;> simp [h]
    rw [hpre]
    exact (hT n).union ((MeasurableSet.iUnion hT).compl.inter hn)
  · have ht (x y : α) (hxy : R x y) (n : ℤ) (h : T x n) : T y n := by
      obtain ⟨z, hz, hxz⟩ := h
      exact ⟨z, hz, he.trans (he.symm hxy) hxz⟩
    intro x y hxy
    by_cases h : ∃ n, T x n
    · obtain ⟨n, hn⟩ := h
      exact (hb x n hn).trans (hb y n (ht x y hxy n hn)).symm
    · have h' : ¬∃ n, T y n := by
        rintro ⟨n, hn⟩
        exact h ⟨n, ht y x (he.symm hxy) n hn⟩
      rw [hz x h, hz y h']

/-- Approximate a measurable integer label by a measurable label on the classes
of every sufficiently fine closed equivalence relation. -/
theorem layer_approx_of_invariant [SecondCountableTopology α] (μ : Measure α) [IsProbabilityMeasure μ]
    (R : ℕ → α → α → Prop) (he : ∀ k, Equivalence (R k))
    (hm : ∀ i j, i ≤ j → ∀ x y, R j x y → R i x y)
    (hc : ∀ k, IsClosed {p : α × α | R k p.1 p.2})
    (a : α → ℤ) (hs : ∀ x y, (∀ k, R k x y) → a x = a y) (ha : Measurable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ b : α → ℤ, Measurable b ∧ (∀ x y, R k x y → b x = b y) ∧
      μ.real {x | b x ≠ a x} < ε := by
  let T := fun x => (x, a x)
  let E := {p : α × ℤ | a p.1 = p.2}
  have hT : Measurable T := measurable_id.prodMk ha
  have hE : MeasurableSet E := measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd
  obtain ⟨K, hKE, hK, hsmall⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top (μ.map T) E)
    (ENNReal.ofReal_pos.mpr hε).ne'
  rw [Measure.map_apply hT (hE.diff hK.isClosed.measurableSet)] at hsmall
  filter_upwards [layer_separate R hm hc a hs hK hKE] with k hk
  obtain ⟨b, hb, hclass, hagree⟩ := layer_extend_continuous (R k) (he k) (hc k) hK hk
  refine ⟨b, hb, hclass, ENNReal.toReal_lt_of_lt_ofReal
    ((measure_mono ?_).trans_lt hsmall)⟩
  intro x hx
  exact ⟨rfl, fun h => hx (hagree x (a x) h)⟩

theorem layer_approx [SecondCountableTopology α] (μ : Measure α) [IsProbabilityMeasure μ]
    (R : ℕ → α → α → Prop) (he : ∀ k, Equivalence (R k))
    (hm : ∀ i j, i ≤ j → ∀ x y, R j x y → R i x y)
    (hc : ∀ k, IsClosed {p : α × α | R k p.1 p.2})
    (hs : ∀ x y, (∀ k, R k x y) → x = y) (a : α → ℤ) (ha : Measurable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ b : α → ℤ, Measurable b ∧ (∀ x y, R k x y → b x = b y) ∧
      μ.real {x | b x ≠ a x} < ε := by
  exact layer_approx_of_invariant μ R he hm hc a (fun x y h => congrArg a (hs x y h)) ha hε

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor

variable {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]

theorem layer_mass_measurable (μ : Measure G) [SFinite μ] {A : α → Set G}
    (ha : MeasurableSet {p : α × G | p.2 ∈ A p.1}) :
    Measurable (fun x => μ.real (A x)) :=
  (measurable_measure_prodMk_left (ν := μ) ha).ennreal_toReal

/-- A common positive margin above one quarter works outside a set of small
probability at each of the sixty-one positions. -/
theorem layer_density (μ : Measure G) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ℕ → α → Set G)
    (ha : ∀ i ≤ 60, MeasurableSet {p : α × G | p.2 ∈ A i p.1})
    (hd : ∀ i ≤ 60, ∀ᵐ x ∂ν i, 1/4 < μ.real (A i x))
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/8 ∧
      ∀ i ≤ 60, (ν i).real {x | μ.real (A i x) ≤ 1/4 + 2*τ} < 1/10000/C := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n => (1:ℝ)/4 + 2*t n) atTop (𝓝 (1/4)) := by
    simpa using (ht.const_mul 2).const_add ((1:ℝ)/4)
  let E := fun i n => {x | μ.real (A i x) ≤ 1/4 + 2*t n}
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hsmall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range 61,
      (ν i).real (E i n) < 1/10000/C := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' : i ≤ 60 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hm (n : ℕ) : MeasurableSet (E i n) :=
      measurableSet_le (layer_mass_measurable μ (ha i hi')) measurable_const
    have hanti : Antitone (E i) := by
      intro n m hnm x hx
      refine le_trans (show μ.real (A i x) ≤ 1/4 + 2*t m from hx) ?_
      change (1:ℝ)/4 + 2*t m ≤ 1/4 + 2*t n
      unfold t
      gcongr
    have hz : ν i (⋂ n, E i n) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp (hd i hi'))
      intro x hx
      exact not_lt.mpr (ge_of_tendsto' hlim fun n => Set.mem_iInter.mp hx n)
    have h := tendsto_measure_iInter_atTop (μ := ν i)
      (fun n => (hm n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hz] at h
    have hp : 0 < ENNReal.ofReal (1/10000/C) := ENNReal.ofReal_pos.mpr (by positivity)
    exact (h.eventually (gt_mem_nhds hp)).mono fun _ hn => ENNReal.toReal_lt_of_lt_ofReal hn
  obtain ⟨n, hn, hi⟩ := (hsmall.and (ht.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8)))).exists
  refine ⟨t n, by unfold t; positivity, hi, ?_⟩
  exact fun i h => hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {α β Ω V W : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- A class is discarded if more than one thousandth of its mass is bad.
Classes of mass zero are never discarded by this test. -/
def layerDrop (μ : Measure α) (u : α → V) (bad : Set α) : Set V :=
  {v | (1 / 1000 : ℝ) * μ.real (u ⁻¹' {v}) < μ.real (bad ∩ (u ⁻¹' {v}))}

private theorem layer_sum_fibres (μ : Measure α) [IsFiniteMeasure μ] (u : α → V)
    (hu : ∀ v, MeasurableSet (u ⁻¹' {v})) (B : Set α) (hb : MeasurableSet B)
    (D : Set V) [Fintype D] :
    μ.real (B ∩ (u ⁻¹' D)) = ∑ v : D, μ.real (B ∩ (u ⁻¹' {v.val})) := by
  have he : B ∩ (u ⁻¹' D) = ⋃ v : D, B ∩ (u ⁻¹' {v.val}) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨u x, hx.2⟩, hx.1, rfl⟩
    · intro hx
      obtain ⟨v, hx, hv⟩ := Set.mem_iUnion.mp hx
      change u x = v.val at hv
      exact ⟨hx, show u x ∈ D from hv.symm ▸ v.property⟩
  rw [he]
  refine measureReal_iUnion_fintype ?_ (fun v => hb.inter (hu v.val))
  intro v w hvw
  exact Set.disjoint_left.mpr fun _ hx hy =>
    hvw (Subtype.ext (Eq.trans (Eq.symm hx.2) hy.2))

theorem layer_drop_small [Finite V] (μ : Measure α) [IsProbabilityMeasure μ]
    (u : α → V) (bad : Set α) (hu : ∀ v, MeasurableSet (u ⁻¹' {v}))
    (hb : MeasurableSet bad) {C : ℝ} (hc : 1 ≤ C)
    (hbad : μ.real bad < 2 / 10000 / C) :
    μ.real (u ⁻¹' layerDrop μ u bad) < 1 / 4 / C := by
  let D := layerDrop μ u bad
  let : Fintype D := Fintype.ofFinite D
  have hs : μ.real (u ⁻¹' D) = ∑ v : D, μ.real (u ⁻¹' {v.val}) := by
    simpa only [Set.univ_inter] using
      layer_sum_fibres μ u hu Set.univ MeasurableSet.univ D
  have hmass : 1 / 1000 * μ.real (u ⁻¹' D) ≤ μ.real bad := by
    rw [hs, Finset.mul_sum]
    calc
      _ ≤ ∑ v : D, μ.real (bad ∩ (u ⁻¹' {v.val})) :=
        Finset.sum_le_sum fun v _ => le_of_lt v.property
      _ = μ.real (bad ∩ (u ⁻¹' D)) := (layer_sum_fibres μ u hu bad hb D).symm
      _ ≤ _ := measureReal_mono Set.inter_subset_left
  have hpos : 0 < C := by linarith
  change μ.real (u ⁻¹' D) < _
  rw [lt_div_iff₀ hpos] at hbad ⊢
  linarith [mul_le_mul_of_nonneg_right hmass hpos.le]

/-- For finite labels it is enough to check marginal domination one class at a time. -/
theorem layer_domination [Finite V] (μ : Measure α) (ρ : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (u : α → V) (p : Ω → V)
    (hu : ∀ v, MeasurableSet (u ⁻¹' {v})) (hp : ∀ v, MeasurableSet (p ⁻¹' {v}))
    {C : ℝ} (h : ∀ v, ρ.real (p ⁻¹' {v}) ≤ C * μ.real (u ⁻¹' {v})) :
    ∀ S, ρ.real (p ⁻¹' S) ≤ C * μ.real (u ⁻¹' S) := by
  intro S
  let : Fintype S := Fintype.ofFinite S
  have h₁ := layer_sum_fibres ρ p hp Set.univ MeasurableSet.univ S
  have h₂ := layer_sum_fibres μ u hu Set.univ MeasurableSet.univ S
  simp only [Set.univ_inter] at h₁ h₂
  rw [h₁, h₂, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => h v.val

/-- Uniform domination of the two marginals suffices. No independence or
measurability of the prescribed almost sure condition is required. -/
theorem layer_extend (μ : Measure α) (ν : Measure β) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (u : α → V) (v : β → W) (p : Ω → V) (q : Ω → W)
    (A : Set V) (B : Set W) {C : ℝ} (hc : 1 ≤ C)
    (ha : μ.real (u ⁻¹' A) < 1 / 4 / C) (hb : ν.real (v ⁻¹' B) < 1 / 4 / C)
    (hp : ∀ S, ρ.real (p ⁻¹' S) ≤ C * μ.real (u ⁻¹' S))
    (hq : ∀ S, ρ.real (q ⁻¹' S) ≤ C * ν.real (v ⁻¹' S))
    {good : Ω → Prop} (hgood : ∀ᵐ ω ∂ρ, good ω) :
    ∃ ω, p ω ∉ A ∧ q ω ∉ B ∧ good ω := by
  have hpos : 0 < C := by linarith
  rw [lt_div_iff₀ hpos] at ha hb
  have hsmall : ρ.real ((p ⁻¹' A) ∪ (q ⁻¹' B)) < 1 := by
    refine lt_of_le_of_lt (measureReal_union_le _ _) ?_
    linarith [hp A, hq B]
  by_contra hn
  have hfull : (p ⁻¹' A) ∪ (q ⁻¹' B) =ᵐ[ρ] Set.univ := by
    filter_upwards [hgood] with ω hω
    refine iff_of_true ?_ (Set.mem_univ ω)
    by_cases h : p ω ∈ A
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hq' => hn ⟨ω, h, hq', hω⟩)
  rw [measureReal_congr hfull, probReal_univ] at hsmall
  exact (lt_irrefl _ hsmall)

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {α Ω V : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- The reference law conditioned on one coarse label. -/
noncomputable def layerCond (μ : Measure α) (u : α → V) (v : V) : Measure α :=
  (μ (u ⁻¹' {v}))⁻¹ • μ.restrict (u ⁻¹' {v})

theorem layerCond_probability (μ : Measure α) (u : α → V) (v : V)
    (hv : 0 < μ.real (u ⁻¹' {v})) : IsProbabilityMeasure (layerCond μ u v) := by
  have h := ENNReal.toReal_pos_iff.mp hv
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.1.ne' h.2.ne

theorem layerCond_real (μ : Measure α) (u : α → V) (v : V) (E : Set α)
    (he : MeasurableSet E) :
    (layerCond μ u v).real E = μ.real (E ∩ (u ⁻¹' {v})) / μ.real (u ⁻¹' {v}) := by
  rw [layerCond, measureReal_ennreal_smul_apply, measureReal_restrict_apply he,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

theorem layerCond_bad (μ : Measure α) (u : α → V) (v : V) (bad : Set α)
    (hb : MeasurableSet bad) (keep : v ∉ layerDrop μ u bad) (hv : 0 < μ.real (u ⁻¹' {v})) :
    (layerCond μ u v).real bad ≤ 1 / 1000 := by
  rw [layerCond_real μ u v bad hb, div_le_iff₀ hv]
  exact le_of_not_gt keep

/-- The error allowance for a retained label and the discrepancy of the
actual marginal from its reference law add to three thousandths. -/
theorem layerCond_transfer (μ : Measure α) (u : α → V) (v : V) (bad : Set α)
    (hb : MeasurableSet bad) (keep : v ∉ layerDrop μ u bad) (hv : 0 < μ.real (u ⁻¹' {v}))
    (ν : Measure Ω) (x : Ω → α)
    (hclose : ∀ E : Set α, MeasurableSet E →
      |ν.real (x ⁻¹' E) - (layerCond μ u v).real E| ≤ 2 / 1000) :
    ν.real (x ⁻¹' bad) ≤ 3 / 1000 := by
  linarith [(abs_le.mp (hclose bad hb)).2, layerCond_bad μ u v bad hb keep hv]

theorem layerCond_labels (μ : Measure α) (u : α → V) (v : V) (ν : Measure Ω)
    (x : Ω → α) (hclose : ∀ E : Set α, MeasurableSet E →
      |ν.real (x ⁻¹' E) - (layerCond μ u v).real E| ≤ 2 / 1000)
    {a : α → ℤ} (ha : Measurable a) :
    ∀ E : Set ℤ, |ν.real ((a ∘ x) ⁻¹' E) - (layerCond μ u v).real (a ⁻¹' E)| ≤ 2 / 1000 :=
  fun E => hclose _ (ha (Set.to_countable E).measurableSet)

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]

noncomputable def layerLawOf (μ : Measure Ω) [IsProbabilityMeasure μ] : LayerLaw Ω where
  mass := μ.real
  mono := fun _ _ hs => measureReal_mono hs
  subadd := fun _ _ => measureReal_union_le _ _

/-- The least integer at which the cumulative probability reaches one tenth. -/
noncomputable def layerQuantile (μ : Measure α) [IsProbabilityMeasure μ] (a : α → ℤ) : ℤ :=
  sInf {z : ℤ | 1 / 10 ≤ μ.real (atMostLayer a z)}

variable {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {a : α → ℤ}

theorem layerQuantile_spec (ha : Measurable a) :
    1 / 10 ≤ μ.real (atMostLayer a (layerQuantile μ a)) ∧
    μ.real (belowLayer a (layerQuantile μ a)) ≤ 1 / 10 := by
  have hm : Monotone (atMostLayer a) := fun _ _ h _ hx => le_trans hx h
  have hm' (i : ℤ) : NullMeasurableSet (atMostLayer a i) μ :=
    (ha measurableSet_Iic).nullMeasurableSet
  have hi : (⋂ i : ℤ, atMostLayer a i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h : a x ≤ a x - 1 := Set.mem_iInter.mp hx (a x - 1)
    omega
  have hu : (⋃ i : ℤ, atMostLayer a i) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨a x, le_refl (a x)⟩
  have hlo : Tendsto (fun i => μ.real (atMostLayer a i)) atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot hm' hm ⟨0, measure_ne_top μ _⟩
    rw [hi, measure_empty] at h
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have hhi : Tendsto (fun i => μ.real (atMostLayer a i)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [hu, measure_univ] at h
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  let P := fun i => 1 / 10 ≤ μ.real (atMostLayer a i)
  have hbd : ∃ b : ℤ, ∀ i : ℤ, P i → b ≤ i := by
    obtain ⟨b,hb⟩ := eventually_atBot.mp
      (hlo.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)))
    exact ⟨b,fun i hi => le_of_not_ge fun h => not_lt_of_ge hi (hb i h)⟩
  have hex : ∃ i : ℤ, P i := by
    obtain ⟨i,hi⟩ := (hhi.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/10 < 1))).exists
    exact ⟨i,hi.le⟩
  obtain ⟨q,hq,hmin⟩ := Int.exists_least_of_bdd (P := P) hbd hex
  have he : layerQuantile μ a = q :=
    (show IsLeast {i : ℤ | P i} q from ⟨hq, fun i hi => hmin i hi⟩).csInf_eq
  have he' : belowLayer a q = atMostLayer a (q-1) := by
    ext x
    change a x < q ↔ a x ≤ q - 1
    omega
  rw [he, he']
  refine ⟨hq, le_of_not_gt ?_⟩
  intro ht
  have := hmin (q-1) ht.le
  omega

/-- A common shift of the statistic and its quantile preserves the tail
bounds after a perturbation of the distribution. -/
theorem layerTail_of_close (ha : Measurable a) {b : Ω → ℤ}
    (h : ∀ E : Set ℤ, |ν.real (b ⁻¹' E) - μ.real (a ⁻¹' E)| ≤ 2 / 1000)
    (k : ℤ) : LayerTail (layerLawOf ν) (fun w => b w - k) (layerQuantile μ a - k) := by
  let q := layerQuantile μ a
  have hu : atMostLayer (fun w => b w - k) (q - k) = b ⁻¹' Set.Iic q := by
    ext w
    change b w - k ≤ q - k ↔ b w ≤ q
    omega
  have hl : belowLayer (fun w => b w - k) (q - k) = b ⁻¹' Set.Iio q := by
    ext w
    change b w - k < q - k ↔ b w < q
    omega
  have hs : 1 / 10 ≤ μ.real (a ⁻¹' Set.Iic q) ∧ μ.real (a ⁻¹' Set.Iio q) ≤ 1 / 10 :=
    layerQuantile_spec ha
  unfold LayerTail
  rw [hu, hl]
  change 98/1000 ≤ ν.real (b ⁻¹' Set.Iic q) ∧ ν.real (b ⁻¹' Set.Iio q) ≤ 102/1000
  constructor
  · linarith only [hs.1, (abs_le.mp (h (Set.Iic q))).1]
  · linarith only [hs.2, (abs_le.mp (h (Set.Iio q))).2]

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {V : Type} [Finite V]

/-- The distinct integer levels attained by the surviving labels. -/
noncomputable def finiteLayers (A : Set V) (a : V → ℤ) : Finset ℤ :=
  ((Set.toFinite A).image a).toFinset

@[simp] theorem mem_finiteLayers {A : Set V} {a : V → ℤ} {u : ℤ} :
    u ∈ finiteLayers A a ↔ ∃ x ∈ A, a x = u :=
  Set.Finite.mem_toFinset _

theorem layerExtensions_of_finite (A B C : Set V) (a b c : V → ℤ)
    (P : V → V → V → Prop)
    (ha : ∀ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, P x y z)
    (hb : ∀ y ∈ B, ∃ x ∈ A, ∃ z ∈ C, P x y z)
    (hc : ∀ z ∈ C, ∃ x ∈ A, ∃ y ∈ B, P x y z)
    (hp : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, P x y z → CompatibleLaw (a x) (b y - 1) (c z)) :
    layerExtensions (finiteLayers A a) (finiteLayers B b) (finiteLayers C c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_finiteLayers.mp hu
    obtain ⟨y,hy,z,hz,h⟩ := ha x hx
    exact ⟨b y, mem_finiteLayers.mpr ⟨y,hy,rfl⟩, c z, mem_finiteLayers.mpr ⟨z,hz,rfl⟩,
      hp x hx y hy z hz h⟩
  · intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_finiteLayers.mp hv
    obtain ⟨x,hx,z,hz,h⟩ := hb y hy
    exact ⟨a x, mem_finiteLayers.mpr ⟨x,hx,rfl⟩, c z, mem_finiteLayers.mpr ⟨z,hz,rfl⟩,
      hp x hx y hy z hz h⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_finiteLayers.mp hw
    obtain ⟨x,hx,y,hy,h⟩ := hc z hz
    exact ⟨a x, mem_finiteLayers.mpr ⟨x,hx,rfl⟩, b y, mem_finiteLayers.mpr ⟨y,hy,rfl⟩,
      hp x hx y hy z hz h⟩

theorem nonempty_of_drop {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (u : α → V) (A : Set V) (a : V → ℤ)
    (h : μ.real (u ⁻¹' A) < 1) : (finiteLayers Aᶜ a).Nonempty := by
  have hex : ∃ x, u x ∉ A := by
    by_contra! hx
    have e : u ⁻¹' A = Set.univ := Set.eq_univ_of_forall hx
    simp [e] at h
  obtain ⟨x,hx⟩ := hex
  exact ⟨a (u x), mem_finiteLayers.mpr ⟨u x, hx, rfl⟩⟩

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {α V : Type} [MeasurableSpace α]

/-- A joint law supported on the permitted pairs whose two marginals are
dominated by the reference distributions of the two labels. -/
def layerReach (C : ℝ) (μ ν : Measure α) (u v : α → V) (P : V → V → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
      (p q : Ω → V),
    (∀ S, ρ.real (p ⁻¹' S) ≤ C * μ.real (u ⁻¹' S)) ∧
    (∀ S, ρ.real (q ⁻¹' S) ≤ C * ν.real (v ⁻¹' S)) ∧
    ∀ᵐ ω ∂ρ, P (p ω) (q ω)

theorem layerReach.extend {C : ℝ} {μ ν : Measure α} {u v : α → V} {P : V → V → Prop}
    (hr : layerReach C μ ν u v P) (hc : 1 ≤ C) {A B : Set V}
    (ha : μ.real (u ⁻¹' A) < 1 / 4 / C) (hb : ν.real (v ⁻¹' B) < 1 / 4 / C) :
    ∃ x ∈ Aᶜ, ∃ y ∈ Bᶜ, P x y := by
  obtain ⟨Ω, m, ρ, hρ, p, q, hp, hq, hgood⟩ := hr
  obtain ⟨ω, hx, hy, h⟩ := layer_extend μ ν ρ u v p q A B hc ha hb hp hq hgood
  exact ⟨p ω, hx, q ω, hy, h⟩

/-- Fix each vertex of a relation in turn. The other two labels can be chosen
jointly outside their discarded sets, so the surviving levels extend. -/
theorem layer_extensions_reach [Finite V] {C : ℝ} (hc : 1 ≤ C) (μ ν ξ : Measure α)
    (u v w : α → V) (A B D : Set V) (a b c : V → ℤ) (P : V → V → V → Prop)
    (ha : μ.real (u ⁻¹' A) < 1 / 4 / C) (hb : ν.real (v ⁻¹' B) < 1 / 4 / C)
    (hd : ξ.real (w ⁻¹' D) < 1 / 4 / C)
    (hr : (∀ x, layerReach C ν ξ v w (P x)) ∧
      (∀ y, layerReach C μ ξ u w (fun x z => P x y z)) ∧
      (∀ z, layerReach C μ ν u v (fun x y => P x y z)))
    (hp : ∀ x ∉ A, ∀ y ∉ B, ∀ z ∉ D, P x y z → CompatibleLaw (a x) (b y - 1) (c z)) :
    layerExtensions (finiteLayers Aᶜ a) (finiteLayers Bᶜ b) (finiteLayers Dᶜ c) :=
  layerExtensions_of_finite Aᶜ Bᶜ Dᶜ a b c P
    (fun x _ => (hr.1 x).extend hc hb hd)
    (fun y _ => (hr.2.1 y).extend hc ha hd)
    (fun z _ => (hr.2.2 z).extend hc ha hb) hp

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

variable {α : Type} {G : Type*} [MeasurableSpace G]

def layerBad (μ : Measure G) (τ : ℝ) (L : Set G → ℤ) (A : α → Set G) (a : α → ℤ) :
    Set α := {x | μ.real (A x) ≤ 1/4 + 2*τ ∨ a x ≠ L (A x)}

variable [AddCommGroup G] [TopologicalSpace α] [CompactSpace α] [T2Space α]
  [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]

/-- Choose a common density margin and layer test before approximating
the labels at all sixty-one sites on a common finite stage. -/
theorem layer_prepare (μ : Measure G) [IsProbabilityMeasure μ]
    (htest : ∀ τ : ℝ, 0 < τ → τ < 1/8 → ∃ L, layerTest μ τ L)
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ℕ → α → Set G)
    (ha : ∀ i ≤ 60, MeasurableSet {p : α × G | p.2 ∈ A i p.1})
    (hd : ∀ i ≤ 60, ∀ᵐ x ∂ν i, 1/4 < μ.real (A i x))
    (C : ℝ) (hC : 1 ≤ C)
    (R : ℕ → α → α → Prop) (he : ∀ k, Equivalence (R k))
    (hm : ∀ i j, i ≤ j → ∀ x y, R j x y → R i x y)
    (hc : ∀ k, IsClosed {p : α × α | R k p.1 p.2})
    (hs : ∀ x y, (∀ k, R k x y) → x = y) :
    ∃ τ L, layerTest μ τ L ∧ ∀ᶠ k in atTop, ∃ a : ℕ → α → ℤ, ∀ i ≤ 60,
      Measurable (a i) ∧ (∀ s t, R k s t → a i s = a i t) ∧
      MeasurableSet (layerBad μ τ L (A i) (a i)) ∧
      (ν i).real (layerBad μ τ L (A i) (a i)) < 2/10000/C := by
  obtain ⟨τ, ht, ht', hmass⟩ := layer_density μ ν A ha hd C hC
  obtain ⟨L, hL⟩ := htest τ ht ht'
  refine ⟨τ, L, hL, ?_⟩
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hap : ∀ᶠ k in atTop, ∀ i ∈ Finset.range 61,
      ∃ f : α → ℤ, Measurable f ∧ (∀ x y, R k x y → f x = f y) ∧
        (ν i).real {x | f x ≠ L (A i x)} < 1/10000/C := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' : i ≤ 60 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact layer_approx (ν i) R he hm hc hs (fun x => L (A i x))
      (hL.1 (ha i hi')) (by positivity)
  filter_upwards [hap] with k hk
  let a : ℕ → α → ℤ := fun i => if hi : i ∈ Finset.range 61 then (hk i hi).choose else 0
  refine ⟨a, ?_⟩
  intro i hi
  have hi' : i ∈ Finset.range 61 := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have heq : a i = (hk i hi').choose := dite_eq_left hi'
  rw [heq]
  obtain ⟨hf, hr, hsmall⟩ := (hk i hi').choose_spec
  refine ⟨hf, hr, ?_, ?_⟩
  · exact (measurableSet_le (layer_mass_measurable μ (ha i hi)) measurable_const).union
      (measurableSet_eq_fun hf (hL.1 (ha i hi))).compl
  · exact (measureReal_union_le _ _).trans_lt <|
      (add_lt_add (hmass i hi) hsmall).trans_eq (by ring)

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {R : α → α → Prop} {x y z : Ω → α} {a b c : α → ℤ}

def labelFactors (R : α → α → Prop) (a : α → ℤ) : Prop :=
  Measurable a ∧ ∀ s t, R s t → a s = a t

def labelMix (ρ : Measure Ω) (R : α → α → Prop) (x y : Ω → α) : Prop :=
  ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
    (∀ s t, R s t → (s ∈ A ↔ t ∈ A)) → (∀ s t, R s t → (s ∈ B ↔ t ∈ B)) →
    ρ.real (x ⁻¹' A ∩ y ⁻¹' B) ≤ ρ.real (x ⁻¹' A) * ρ.real (y ⁻¹' B) + 2/1000

omit [IsProbabilityMeasure ρ] in
theorem labelMix.swap (h : labelMix ρ R x y) : labelMix ρ R y x := by
  intro A B ha hb hA hB
  rw [Set.inter_comm, mul_comm]
  exact h B A hb ha hB hA

theorem labelMix.threshold (h : labelMix ρ R x y) (ha : labelFactors R a)
    (hb : labelFactors R b) (k l u v : ℤ) :
    LayerMix (layerLawOf ρ) (fun s => a (x s) - k) (fun s => b (y s) - l) u v := by
  let A : Set α := {s | a s - k ≤ u}
  let B : Set α := {s | b s - l < v}
  have hA : MeasurableSet A := measurableSet_le (ha.1.sub measurable_const) measurable_const
  have hB : MeasurableSet B := measurableSet_lt (hb.1.sub measurable_const) measurable_const
  exact h A B hA hB (by intro s t hst; simp only [A, Set.mem_ofPred_eq, ha.2 s t hst])
    (by intro s t hst; simp only [B, Set.mem_ofPred_eq, hb.2 s t hst])

def labelClose (ρ : Measure Ω) (x : Ω → α) (ν₀ : Measure α) : Prop :=
  ∀ E : Set α, MeasurableSet E → |ρ.real (x ⁻¹' E) - ν₀.real E| ≤ 2/1000

theorem labelClose.tail {ν₀ : Measure α} [IsProbabilityMeasure ν₀]
    (h : labelClose ρ x ν₀) (ha : Measurable a) (k : ℤ) :
    LayerTail (layerLawOf ρ) (fun w => a (x w) - k) (layerQuantile ν₀ a - k) :=
  layerTail_of_close ha (b := a ∘ x)
    (fun E => h (a ⁻¹' E) (ha (Set.to_countable E).measurableSet)) k

omit [IsProbabilityMeasure ρ] in
theorem labelClose.small {ν₀ : Measure α} (h : labelClose ρ x ν₀)
    {A : Set α} (ha : MeasurableSet A) (hm : ν₀.real A ≤ 1/1000) :
    ρ.real (x ⁻¹' A) ≤ 3/1000 := by
  linarith [(abs_le.mp (h A ha)).2]

theorem label_law {ν₁ ν₂ ν₃ : Measure α} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃]
    (ha : labelFactors R a) (hb : labelFactors R b) (hc : labelFactors R c)
    (hx : labelClose ρ x ν₁) (hy : labelClose ρ y ν₂) (hz : labelClose ρ z ν₃)
    (hxy : labelMix ρ R x y) (hyz : labelMix ρ R y z) (hxz : labelMix ρ R x z)
    (hbad : ρ.real {w | ¬ tied (a (x w)) (b (y w)-1) (c (z w))} ≤ 9/1000) :
    CompatibleLaw (layerQuantile ν₁ a) (layerQuantile ν₂ b - 1) (layerQuantile ν₃ c) := by
  have ha' := hx.tail ha.1 0
  have hb' := hy.tail hb.1 1
  have hc' := hz.tail hc.1 0
  simp only [sub_zero] at ha' hc'
  refine ⟨Ω,layerLawOf ρ,fun w => a (x w),fun w => b (y w)-1,fun w => c (z w),_,ha',hb',hc',
    ?_,?_,?_,?_,?_,?_,hbad,?_⟩
  · simpa only [sub_zero] using hxy.threshold ha hb 0 1
      (layerQuantile ν₁ a) (layerQuantile ν₂ b - 1)
  · simpa only [sub_zero] using hxz.threshold ha hc 0 0
      (layerQuantile ν₁ a) (layerQuantile ν₃ c)
  · simpa only [sub_zero] using hxy.swap.threshold hb ha 1 0
      (layerQuantile ν₂ b - 1) (layerQuantile ν₁ a)
  · simpa only [sub_zero] using hyz.threshold hb hc 1 0
      (layerQuantile ν₂ b - 1) (layerQuantile ν₃ c)
  · simpa only [sub_zero] using hxz.swap.threshold hc ha 0 0
      (layerQuantile ν₃ c) (layerQuantile ν₁ a)
  · simpa only [sub_zero] using hyz.swap.threshold hc hb 0 1
      (layerQuantile ν₃ c) (layerQuantile ν₂ b - 1)
  · intro w hw
    exact not_not.mp hw

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor

variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {R : α → α → Prop} {x y z : Ω → α} {a b c : α → ℤ}

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {μ : Measure G}
    {τ : ℝ} {L : Set G → ℤ} {A B C : α → Set G}

/-- The three sets are allowed to have translations depending on
the parameters of each triple. -/
def relationAvoid (μ : Measure G) (A B C : Set G) : Prop :=
  ∃ a b c : G, ∀ᵐ z ∂μ.prod μ,
    ¬(z.1 - 6 • z.2 + a ∈ A ∧ z.1 + 6 • z.2 + c ∈ C ∧ z.1 + b ∈ B)

def residueLaw (μ : Measure G) (R : α → α → Prop) (A B C : α → Set G)
    (ν₁ ν₂ ν₃ : Measure α) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (x y z : Ω → α),
    labelClose ρ x ν₁ ∧ labelClose ρ y ν₂ ∧ labelClose ρ z ν₃ ∧
    labelMix ρ R x y ∧ labelMix ρ R y z ∧ labelMix ρ R x z ∧
    ∀ᵐ w ∂ρ, relationAvoid μ (A (x w)) (B (y w)) (C (z w))

omit [MeasurableSpace α] in
theorem residue_label_bad
    (ht : layerTest μ τ L) (ha : ∀ t, MeasurableSet (A t))
    (hb : ∀ t, MeasurableSet (B t)) (hc : ∀ t, MeasurableSet (C t))
    (hx : ρ.real (x ⁻¹' layerBad μ τ L A a) ≤ 3/1000)
    (hy : ρ.real (y ⁻¹' layerBad μ τ L B b) ≤ 3/1000)
    (hz : ρ.real (z ⁻¹' layerBad μ τ L C c) ≤ 3/1000)
    (h : ∀ᵐ w ∂ρ, relationAvoid μ (A (x w)) (B (y w)) (C (z w))) :
    ρ.real {w | ¬ tied (a (x w)) (b (y w)-1) (c (z w))} ≤ 9/1000 := by
  let X := x ⁻¹' layerBad μ τ L A a
  let Y := y ⁻¹' layerBad μ τ L B b
  let Z := z ⁻¹' layerBad μ τ L C c
  have hs : {w | ¬ tied (a (x w)) (b (y w)-1) (c (z w))} ≤ᵐ[ρ] (X ∪ Y) ∪ Z := by
    filter_upwards [h] with w hw hbad
    obtain ⟨r,s,t,hr⟩ := hw
    by_contra h'
    simp only [X,Y,Z,Set.mem_union,Set.mem_preimage,layerBad,Set.mem_ofPred_eq,
      not_or,not_le,ne_eq,not_not] at h'
    obtain ⟨⟨⟨hx',ha'⟩,⟨hy',hb'⟩⟩,⟨hz',hc'⟩⟩ := h'
    change ¬ tied (a (x w)) (b (y w)-1) (c (z w)) at hbad
    rw [ha',hb',hc'] at hbad
    exact hbad (ht.2 r s t (ha _) (hb _) (hc _) hx' hy' hz' hr)
  have hu : ρ.real ((X ∪ Y) ∪ Z) ≤ ρ.real X + ρ.real Y + ρ.real Z :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans (hu.trans ?_)
  exact (add_le_add (add_le_add hx hy) hz).trans (by norm_num)

variable {V : Type}

noncomputable def residueQuantile (ν : Measure α) (u : α → V)
    (hp : ∀ v, 0 < ν.real (u ⁻¹' {v})) (a : α → ℤ) (v : V) : ℤ :=
  let _ := layerCond_probability ν u v (hp v)
  layerQuantile (layerCond ν u v) a

theorem residue_law_compatible
    (ht : layerTest μ τ L) (ha : ∀ t, MeasurableSet (A t))
    (hb : ∀ t, MeasurableSet (B t)) (hc : ∀ t, MeasurableSet (C t))
    (hfa : labelFactors R a) (hfb : labelFactors R b) (hfc : labelFactors R c)
    (hma : MeasurableSet (layerBad μ τ L A a))
    (hmb : MeasurableSet (layerBad μ τ L B b))
    (hmc : MeasurableSet (layerBad μ τ L C c))
    {ν₁ ν₂ ν₃ : Measure α} {u v w : α → V}
    (hu : ∀ i, 0 < ν₁.real (u ⁻¹' {i})) (hv : ∀ i, 0 < ν₂.real (v ⁻¹' {i}))
    (hw : ∀ i, 0 < ν₃.real (w ⁻¹' {i})) {i j k : V}
    (hi : i ∉ layerDrop ν₁ u (layerBad μ τ L A a))
    (hj : j ∉ layerDrop ν₂ v (layerBad μ τ L B b))
    (hk : k ∉ layerDrop ν₃ w (layerBad μ τ L C c))
    (h : residueLaw μ R A B C (layerCond ν₁ u i) (layerCond ν₂ v j) (layerCond ν₃ w k)) :
    CompatibleLaw (residueQuantile ν₁ u hu a i) (residueQuantile ν₂ v hv b j - 1)
      (residueQuantile ν₃ w hw c k) := by
  obtain ⟨Ω,m,ρ,hρ,x,y,z,hx,hy,hz,hxy,hyz,hxz,h⟩ := h
  let _ := layerCond_probability ν₁ u i (hu i)
  let _ := layerCond_probability ν₂ v j (hv j)
  let _ := layerCond_probability ν₃ w k (hw k)
  apply label_law hfa hfb hfc hx hy hz hxy hyz hxz
  exact residue_label_bad ht ha hb hc
    (hx.small hma (layerCond_bad ν₁ u i _ hma hi (hu i)))
    (hy.small hmb (layerCond_bad ν₂ v j _ hmb hj (hv j)))
    (hz.small hmc (layerCond_bad ν₃ w k _ hmc hk (hw k))) h

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {μ : Measure G}
  {α V : Type} [MeasurableSpace α] {R : α → α → Prop} {K : ℝ}

/-- At a fixed finite stage, every coarse class at every vertex
admits a distribution on the classes at the other two vertices. -/
def residueReach (K : ℝ) (μ : Measure G) (R : α → α → Prop) (A B C : α → Set G)
    (ν₁ ν₂ ν₃ : Measure α) (u v w : α → V) : Prop :=
  let P := fun i j k => residueLaw μ R A B C (layerCond ν₁ u i)
    (layerCond ν₂ v j) (layerCond ν₃ w k)
  (∀ i, layerReach K ν₂ ν₃ v w (P i)) ∧
  (∀ j, layerReach K ν₁ ν₃ u w (fun i k => P i j k)) ∧
  (∀ k, layerReach K ν₁ ν₂ u v (fun i j => P i j k))

def residueStage (K : ℝ) (μ : Measure G) (R : α → α → Prop)
    (A : ℕ → α → Set G) (ν : ℕ → Measure α) : Prop :=
  ∃ (V : Type) (_ : Finite V) (u : ℕ → α → V),
    (∀ i v, MeasurableSet (u i ⁻¹' {v})) ∧ (∀ i v, 0 < (ν i).real (u i ⁻¹' {v})) ∧
    ∀ d ∈ Finset.Icc (3 : ℕ) 5, d % 2 = 1 → ∀ i, i+d+d ≤ 60 →
      residueReach K μ R (A i) (A (i+d)) (A (i+d+d))
        (ν i) (ν (i+d)) (ν (i+d+d)) (u i) (u (i+d)) (u (i+d+d))

theorem residue_stage_false (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ℕ → α → Set G)
    (ha : ∀ i ≤ 60, MeasurableSet {p : α × G | p.2 ∈ A i p.1}) (hk : 1 ≤ K)
    {τ : ℝ} {L : Set G → ℤ} (ht : layerTest μ τ L)
    (a : ℕ → α → ℤ) (h : ∀ i ≤ 60,
      Measurable (a i) ∧ (∀ s t, R s t → a i s = a i t) ∧
      MeasurableSet (layerBad μ τ L (A i) (a i)) ∧
      (ν i).real (layerBad μ τ L (A i) (a i)) < 2/10000/K)
    (hr : residueStage K μ R A ν) : False := by
  obtain ⟨V,hV,u,hu,hp,hr⟩ := hr
  let D := fun i => layerDrop (ν i) (u i) (layerBad μ τ L (A i) (a i))
  let q := fun i => residueQuantile (ν i) (u i) (hp i) (a i)
  have hd (i : ℕ) (hi : i ≤ 60) : (ν i).real (u i ⁻¹' D i) < 1/4/K :=
    layer_drop_small (ν i) (u i) _ (hu i) (h i hi).2.2.1 hk (h i hi).2.2.2
  have hm (i : ℕ) (hi : i ≤ 60) (t : α) : MeasurableSet (A i t) :=
    (ha i hi).preimage (measurable_const.prodMk measurable_id)
  have hf (i : ℕ) (hi : i ≤ 60) : labelFactors R (a i) :=
    ⟨(h i hi).1,(h i hi).2.1⟩
  apply no_layer_grid (fun i => finiteLayers (D i)ᶜ (q i))
  · intro i hi
    have hk' : 0 < K := by linarith
    exact nonempty_of_drop (ν i) (u i) (D i) (q i)
      ((hd i hi).trans ((div_lt_iff₀ hk').mpr (by linarith)))
  · intro d hd' ho i hi
    have hi₀ : i ≤ 60 := by omega
    have hi₁ : i + d ≤ 60 := by omega
    let P := fun x y z => residueLaw μ R (A i) (A (i+d)) (A (i+d+d))
      (layerCond (ν i) (u i) x) (layerCond (ν (i+d)) (u (i+d)) y)
      (layerCond (ν (i+d+d)) (u (i+d+d)) z)
    refine layer_extensions_reach hk _ _ _ _ _ _ _ _ _ _ _ _ P
      (hd i hi₀) (hd (i+d) hi₁) (hd (i+d+d) hi) (hr d hd' ho i hi) ?_
    intro x hx y hy z hz hxyz
    exact residue_law_compatible ht (hm _ hi₀) (hm _ hi₁) (hm _ hi)
      (hf _ hi₀) (hf _ hi₁) (hf _ hi) (h _ hi₀).2.2.1 (h _ hi₁).2.2.1 (h _ hi).2.2.1
      (hp i) (hp (i+d)) (hp (i+d+d)) hx hy hz hxyz

variable [TopologicalSpace α] [CompactSpace α] [T2Space α]
  [BorelSpace α] [SecondCountableTopology α]

theorem no_residue_grid [IsProbabilityMeasure μ]
    (htest : ∀ τ : ℝ, 0 < τ → τ < 1/8 → ∃ L, layerTest μ τ L)
    (ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (A : ℕ → α → Set G)
    (ha : ∀ i ≤ 60, MeasurableSet {p : α × G | p.2 ∈ A i p.1})
    (hd : ∀ i ≤ 60, ∀ᵐ x ∂ν i, 1/4 < μ.real (A i x)) (hk : 1 ≤ K)
    (S : ℕ → α → α → Prop) (he : ∀ k, Equivalence (S k))
    (hm : ∀ i j, i ≤ j → ∀ x y, S j x y → S i x y)
    (hc : ∀ k, IsClosed {p : α × α | S k p.1 p.2})
    (hs : ∀ x y, (∀ k, S k x y) → x = y)
    (hr : ∃ᶠ k in atTop, residueStage K μ (S k) A ν) : False := by
  obtain ⟨τ,L,ht,hh⟩ := layer_prepare μ htest ν A ha hd K hk S he hm hc hs
  obtain ⟨_,hr',a,ha'⟩ := (hr.and_eventually hh).exists
  exact residue_stage_false ν A ha hk ht a ha' hr'

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

private theorem grid_pick {S : ℝ → Prop} (h : ∀ᵐ x ∂volume, S x) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, S x := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae ?_ (ae_restrict_of_ae h)
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

/-- Select one affine grid simultaneously avoiding every one- and two-variable
exceptional set at all relevant positions and at both step sizes. -/
theorem arch_grid (P : ℝ → Prop) (Q : ℝ → ℝ → Prop)
    (hp : ∀ᵐ t ∂volume, t ∈ Set.Ioo (0 : ℝ) 140 → P t)
    (hq : ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),
      z.1 ∈ Set.Ioo 0 140 → z.2 ∈ Set.Ioo (1.05 : ℝ) 1.95 →
      z.1 - 6*z.2 ∈ Set.Ioo 0 140 → z.1 + 6*z.2 ∈ Set.Ioo 0 140 → Q z.1 z.2) :
    ∃ a b : ℝ, (∀ i : ℕ, i ≤ 60 → P (a + i*b)) ∧
      ∀ d ∈ Finset.Icc (3 : ℕ) 5, d % 2 = 1 → ∀ i : ℕ, i+d+d ≤ 60 →
        Q (a + (i+d : ℕ)*b) (d*b/6) := by
  let R (v t : ℝ) := t ∈ Set.Ioo 0 140 → v ∈ Set.Ioo (1.05 : ℝ) 1.95 →
    t - 6*v ∈ Set.Ioo 0 140 → t + 6*v ∈ Set.Ioo 0 140 → Q t v
  have hr : ∀ᵐ v ∂volume, ∀ᵐ t ∂volume, R v t :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hq)
  have hv : ∀ᵐ b : ℝ ∂volume, ∀ d : ℕ, 0 < d → ∀ᵐ t ∂volume, R (d*b/6) t := by
    refine ae_all_iff.mpr fun d => ae_all_iff.mpr fun hd => ?_
    have hd' : (d : ℝ)/6 ≠ 0 := by positivity
    have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hd').ae hr
    filter_upwards [h] with b hb
    rw [show (d : ℝ)*b/6 = ((d : ℝ)/6) • b by rw [smul_eq_mul]; ring]
    exact hb
  obtain ⟨b, hb, hb'⟩ := grid_pick hv (by norm_num : (2.15 : ℝ) < 2.22)
  have hap : ∀ᵐ a : ℝ ∂volume, ∀ i : ℕ, a + i*b ∈ Set.Ioo 0 140 → P (a + i*b) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_add_right volume ((i : ℝ)*b)).quasiMeasurePreserving.ae hp
  have haq : ∀ᵐ a : ℝ ∂volume, ∀ d : ℕ, 0 < d → ∀ i : ℕ,
      R (d*b/6) (a + (i+d : ℕ)*b) :=
    ae_all_iff.mpr fun d => ae_all_iff.mpr fun hd => ae_all_iff.mpr fun i =>
      (measurePreserving_add_right volume (((i+d : ℕ) : ℝ)*b)).quasiMeasurePreserving.ae
        (hb' d hd)
  obtain ⟨a, ha, haP, haQ⟩ := grid_pick (hap.and haq) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hpos : 0 < b := by linarith
  have hgrid (i : ℕ) (hi : i ≤ 60) : a + (i : ℝ) * b ∈ Set.Ioo 0 140 := by
    have hi' : (i : ℝ) ≤ 60 := by exact_mod_cast hi
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hpos.le],
      by linarith [mul_le_mul_of_nonneg_right hi' hpos.le]⟩
  refine ⟨a, b, fun i hi => haP i (hgrid i hi), ?_⟩
  intro d hd _ i hi
  obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
  have hd1' : (3 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd2' : (d : ℝ) ≤ 5 := by exact_mod_cast hd2
  refine haQ d (by omega) i (hgrid (i+d) (by omega)) ?_ ?_ ?_
  · exact ⟨by linarith [mul_le_mul_of_nonneg_right hd1' hpos.le],
      by linarith [mul_le_mul_of_nonneg_right hd2' hpos.le]⟩
  · rw [show a + ((i+d : ℕ) : ℝ)*b - 6*((d : ℝ)*b/6) = a + (i : ℝ)*b by
      push_cast; ring]
    exact hgrid i (by omega)
  · rw [show a + ((i+d : ℕ) : ℝ)*b + 6*((d : ℝ)*b/6) = a + ((i+d+d : ℕ) : ℝ)*b by
      push_cast; ring]
    exact hgrid (i+d+d) hi

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor

/-- The two orientations are parametrized on a common residue space.
The finite stage may have different coarse projections at the two colours. -/
structure ResidueData (α : Type) [TopologicalSpace α] [MeasurableSpace α] where
  law : Bool → Measure α
  prob : ∀ b, IsProbabilityMeasure (law b)
  K : ℝ
  hk : 1 ≤ K
  same : ℕ → α → α → Prop
  equiv : ∀ k, Equivalence (same k)
  refine : ∀ i j, i ≤ j → ∀ x y, same j x y → same i x y
  closed : ∀ k, IsClosed {p : α × α | same k p.1 p.2}
  separate : ∀ x y, (∀ k, same k x y) → x = y
  V : ℕ → Type
  finite : ∀ k, Finite (V k)
  coarse : ∀ k, Bool → α → V k
  meas : ∀ k b v, MeasurableSet (coarse k b ⁻¹' {v})
  pos : ∀ k b v, 0 < (law b).real (coarse k b ⁻¹' {v})

variable {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    {G : Type*} [AddCommGroup G] [MeasurableSpace G]

def pointMass (μ : Measure G) (D : ResidueData α) (A : Bool → ℝ → α → Set G) (t : ℝ) :
    Prop :=
  ∀ b, MeasurableSet {p : α × G | p.2 ∈ A b t p.1} ∧
    ∀ᵐ x ∂D.law b, 1/4 < μ.real (A b t x)

def pairAvoid (μ : Measure G) (D : ResidueData α) (A : Bool → ℝ → α → Set G) (t v : ℝ) :
    Prop :=
  ∀ k b, residueReach D.K μ (D.same k)
    (A b (t-6*v)) (A (!b) t) (A b (t+6*v))
    (D.law b) (D.law (!b)) (D.law b)
    (D.coarse k b) (D.coarse k (!b)) (D.coarse k b)

def windowModel (μ : Measure G) (D : ResidueData α) (A : Bool → ℝ → α → Set G) : Prop :=
  (∀ᵐ t ∂volume, t ∈ Set.Ioo (0:ℝ) 140 → pointMass μ D A t) ∧
  (∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)),
    z.1 ∈ Set.Ioo 0 140 → z.2 ∈ Set.Ioo 1.05 1.95 →
    z.1 - 6*z.2 ∈ Set.Ioo 0 140 → z.1 + 6*z.2 ∈ Set.Ioo 0 140 → pairAvoid μ D A z.1 z.2)

private def gridColour (i : ℕ) : Bool := decide (i % 2 = 1)

private theorem gridFlip (i d : ℕ) (hd : d % 2 = 1) : gridColour (i+d) = !gridColour i := by
  by_cases hi : i % 2 = 1
  · have hj : (i+d) % 2 ≠ 1 := by omega
    simp [gridColour,hi,hj]
  · have hj : (i+d) % 2 = 1 := by omega
    simp [gridColour,hi,hj]

variable [CompactSpace α] [T2Space α] [BorelSpace α] [SecondCountableTopology α]

theorem no_window_model {μ : Measure G} [IsProbabilityMeasure μ]
    (htest : ∀ τ : ℝ, 0 < τ → τ < 1/8 → ∃ L, layerTest μ τ L)
    (D : ResidueData α) (A : Bool → ℝ → α → Set G) : ¬ windowModel μ D A := by
  intro h
  obtain ⟨a,b,ha,hb⟩ := arch_grid (pointMass μ D A) (pairAvoid μ D A) h.1 h.2
  let F := fun i : ℕ => A (gridColour i) (a + i*b)
  let ν := fun i : ℕ => D.law (gridColour i)
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun _ => D.prob _
  apply no_residue_grid htest ν F (fun i hi => (ha i hi _).1) (fun i hi => (ha i hi _).2)
    D.hk D.same D.equiv D.refine D.closed D.separate
  apply Eventually.frequently
  filter_upwards with k
  refine ⟨D.V k, D.finite k, fun i => D.coarse k (gridColour i),
    fun _ => D.meas _ _, fun _ => D.pos _ _, ?_⟩
  intro d hd ho i hi
  have hh := hb d hd ho i hi k (gridColour i)
  rw [show a + ((i+d : ℕ) : ℝ)*b - 6*((d : ℝ)*b/6) = a + (i : ℝ)*b by push_cast; ring,
    show a + ((i+d : ℕ) : ℝ)*b + 6*((d : ℝ)*b/6) = a + ((i+d+d : ℕ) : ℝ)*b by
      push_cast; ring] at hh
  simp only [F,ν,gridFlip (i+d) d ho,gridFlip i d ho,Bool.not_not]
  exact hh

theorem no_solenoid_model (ι : Type*) [Countable ι]
    [MeasurableSpace (ι → Solo)] [BorelSpace (ι → Solo)]
    (μ : Measure (ι → Solo)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (D : ResidueData α) (A : Bool → ℝ → α → Set (ι → Solo)) : ¬ windowModel μ D A :=
  no_window_model (fun _ => soloPower_test ι μ) D A

end BilateralAnchor
