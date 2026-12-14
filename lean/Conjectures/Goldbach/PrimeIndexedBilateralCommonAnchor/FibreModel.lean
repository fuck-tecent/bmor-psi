import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.FibreLayer

open MeasureTheory

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- A measure on the subgroup viewed as a measure on the ambient group. -/
noncomputable def fibreHaar (H : AddSubgroup G) (μH : Measure H) : Measure G :=
  Measure.map H.subtype μH

instance fibreHaar_probability (H : AddSubgroup G) (μH : Measure H)
    [IsProbabilityMeasure μH] : IsProbabilityMeasure (fibreHaar H μH) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable H.subtype from measurable_subtype_coe).aemeasurable).mpr inferInstance

private theorem fibreHaar_transport (H : AddSubgroup G) (μH : Measure H)
    {f : H → H} {g : G → G} (hf : MeasurePreserving f μH μH) (hg : Measurable g)
    (hcomm : g ∘ H.subtype = H.subtype ∘ f) :
    MeasurePreserving g (fibreHaar H μH) (fibreHaar H μH) := by
  have hm : Measurable H.subtype := measurable_subtype_coe
  refine ⟨hg, ?_⟩
  unfold fibreHaar
  rw [Measure.map_map hg hm, hcomm, ← Measure.map_map hm hf.measurable, hf.map_eq]

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G]
  [BorelSpace G]

theorem fibreHaar_add (H : AddSubgroup G) (μH : Measure H) [μH.IsAddHaarMeasure] :
    ∀ h ∈ H, MeasurePreserving (fun u => u+h) (fibreHaar H μH) (fibreHaar H μH) := by
  intro h hh
  exact fibreHaar_transport H μH (measurePreserving_add_right μH (⟨h, hh⟩ : H))
    (measurable_id.add measurable_const) rfl

variable [T2Space G]

omit [IsTopologicalAddGroup G] [SecondCountableTopology G] in
theorem fibreHaar_mem (H : AddSubgroup G) [CompactSpace H] (μH : Measure H) :
    ∀ᵐ w ∂fibreHaar H μH, w ∈ H := by
  have hc : IsCompact (H : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have he : MeasurableEmbedding H.subtype :=
    MeasurableEmbedding.subtype_coe hc.isClosed.measurableSet
  exact he.ae_map_iff.mpr (Filter.Eventually.of_forall fun w => w.property)

/-- Negation followed by translation by a subgroup element preserves the
measure, hence this holds for almost every shift under the same measure. -/
theorem fibreHaar_reflect (H : AddSubgroup G) [CompactSpace H] (μH : Measure H)
    [μH.IsAddHaarMeasure] :
    ∀ᵐ w ∂fibreHaar H μH, MeasurePreserving (fun u => -w-u)
      (fibreHaar H μH) (fibreHaar H μH) := by
  filter_upwards [fibreHaar_mem H μH] with w hw
  exact fibreHaar_transport H μH (Measure.measurePreserving_sub_left μH (-(⟨w, hw⟩ : H)))
    (measurable_const.sub measurable_id) rfl

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor

private theorem weak_dist_integrals {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {f g : X → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    {δ : ℝ} (h : ∀ᵐ x ∂ρ, dist (f x) (g x) ≤ δ) :
    dist (∫ x, f x ∂ρ) (∫ x, g x ∂ρ) ≤ δ := by
  simp only [dist_eq_norm] at h
  rw [dist_eq_norm, ← integral_sub hf hg]
  simpa using norm_integral_le_of_norm_le_const h

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- If every neighbourhood of zero eventually has full mass, the measures
converge weakly to the point mass at zero. -/
theorem fibreWeak_bot (ν : ℤ → Measure G) [∀ j, IsProbabilityMeasure (ν j)]
    (hs : ∀ U ∈ 𝓝 (0 : G), ∀ᶠ j : ℤ in atBot, ∀ᵐ u ∂ν j, u ∈ U)
    {f : G → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ u, f u ∂ν j) atBot (𝓝 (∫ u, f u ∂Measure.dirac (0 : G))) := by
  rw [integral_dirac]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/2 := half_pos hε
  have hU : f ⁻¹' Metric.ball (f 0) (ε/2) ∈ 𝓝 (0 : G) :=
    hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ he)
  filter_upwards [hs _ hU] with j hj
  have hi : Integrable f (ν j) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have h := weak_dist_integrals hi (integrable_const (f 0))
    (δ := ε/2) (hj.mono fun _ hu => (Metric.mem_ball.mp hu).le)
  simpa using h.trans_lt (half_lt_self hε)

variable [IsTopologicalAddGroup G] [SecondCountableTopology G]

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
/-- Compactness gives a finite collection of translates by elements of D
that uniformly approximate every translate of the same continuous function. -/
private theorem weak_translate_net {D : Set G} (hD : Dense D)
    {f : G → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset D, ∀ v : G, ∃ d ∈ S, ∀ u : G, dist (f (u+v)) (f (u+d.val)) ≤ δ := by
  let F : C(G × G, ℝ) := ⟨fun p => f (p.2 + p.1), hf.comp (continuous_snd.add continuous_fst)⟩
  let U : D → Set G := fun d => {v | dist (F.curry v) (F.curry d.val) < δ}
  have ho (d : D) : IsOpen (U d) :=
    isOpen_lt (F.curry.continuous.dist continuous_const) continuous_const
  have hu : Set.univ ⊆ ⋃ d, U d := by
    intro v _
    have hv : IsOpen {w | dist (F.curry v) (F.curry w) < δ} :=
      isOpen_lt (continuous_const.dist F.curry.continuous) continuous_const
    obtain ⟨d, hd, hd'⟩ := hD.exists_mem_open hv ⟨v, by simpa using hδ⟩
    exact Set.mem_iUnion.mpr ⟨⟨d, hd⟩, hd'⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨S, fun v => ?_⟩
  obtain ⟨d, hd, hv⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ v))
  refine ⟨d, hd, fun u => ?_⟩
  have hdist : dist (F.curry v) (F.curry d.val) < δ := hv
  exact (ContinuousMap.dist_apply_le_dist (f := F.curry v) (g := F.curry d.val) u).trans hdist.le

/-- Eventual invariance by each element of a dense set suffices for weak
convergence to Haar probability. The finite net is chosen before the index. -/
theorem fibreWeak_top (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ν : ℤ → Measure G) [∀ j, IsProbabilityMeasure (ν j)] {D : Set G} (hD : Dense D)
    (hs : ∀ d ∈ D, ∀ᶠ j : ℤ in atTop, MeasurePreserving (fun u => u+d) (ν j) (ν j))
    {f : G → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ u, f u ∂ν j) atTop (𝓝 (∫ u, f u ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨S, hS⟩ := weak_translate_net hD hf (half_pos hε)
  have hinv : ∀ᶠ j : ℤ in atTop, ∀ d ∈ S,
      MeasurePreserving (fun u => u+d.val) (ν j) (ν j) :=
    (eventually_all_finset S).mpr fun d _ => hs d.val d.property
  filter_upwards [hinv] with j hj
  have hi (v : G) : Integrable (fun u => f (u+v)) (ν j) :=
    (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T := fun v => ∫ u, f (u+v) ∂ν j
  have happ (v : G) : dist (T v) (∫ u, f u ∂ν j) ≤ ε/2 := by
    obtain ⟨d, hd, hclose⟩ := hS v
    have he : (∫ u, f (u+d.val) ∂ν j) = ∫ u, f u ∂ν j :=
      (hj d hd).integral_comp (MeasurableEquiv.addRight d.val).measurableEmbedding f
    rw [← he]
    exact weak_dist_integrals (hi v) (hi d.val) (Filter.Eventually.of_forall hclose)
  have hp : Integrable (Function.uncurry fun v u : G => f (u+v)) (μ.prod (ν j)) :=
    (hf.comp (continuous_snd.add continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT : Integrable T μ := hp.integral_prod_left
  have hmean : (∫ v, T v ∂μ) = ∫ u, f u ∂μ := by
    unfold T
    rw [integral_integral_swap hp]
    exact integral_eq_const (Filter.Eventually.of_forall fun u => integral_add_left_eq_self f u)
  have h := weak_dist_integrals hT (integrable_const (∫ u, f u ∂ν j))
    (Filter.Eventually.of_forall happ)
  rw [hmean, dist_comm] at h
  simpa using h.trans_lt (half_lt_self hε)

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- Symmetries and limiting support conditions for averages on a chain of subgroups. -/
structure FibreAverages (D : G ≃ₜ+ G) (m : ℤ → Measure G) : Prop where
  reflect : ∀ i, ∀ᵐ w ∂m i, MeasurePreserving (fun u => -w-u) (m i) (m i)
  scale : ∀ i, MeasurePreserving D (m (i+1)) (m i)
  small : ∀ U ∈ 𝓝 (0 : G), ∀ᶠ j : ℤ in atBot, ∀ᵐ u ∂m j, u ∈ U
  large : ∃ E : Set G, Dense E ∧ ∀ d ∈ E, ∀ᶠ j : ℤ in atTop,
    MeasurePreserving (fun u => u+d) (m j) (m j)

variable [IsTopologicalAddGroup G] [BorelSpace G]

private theorem fibreHaar_scale (D : G ≃ₜ+ G) (H K : AddSubgroup G) [CompactSpace K]
    (hd : ∀ x, x ∈ H ↔ D x ∈ K) (μ : Measure H) (ν : Measure K)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    MeasurePreserving D (fibreHaar H μ) (fibreHaar K ν) := by
  let F : H →+ K :=
    { toFun := fun x => ⟨D x.val, (hd _).mp x.property⟩
      map_zero' := Subtype.ext (map_zero D)
      map_add' := fun x y => Subtype.ext (map_add D x.val y.val) }
  have hF : Continuous F := (D.continuous.comp continuous_subtype_val).subtype_mk _
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := D.surjective y.val
    exact ⟨⟨x, (hd _).mpr (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
  have hp : MeasurePreserving F μ ν := AddMonoidHom.measurePreserving hF hsur (by simp)
  have hm : Measurable H.subtype := measurable_subtype_coe
  have hn : Measurable K.subtype := measurable_subtype_coe
  have he : D ∘ H.subtype = K.subtype ∘ F := rfl
  have hD : Measurable D := D.continuous.measurable
  refine ⟨hD, ?_⟩
  unfold fibreHaar
  rw [Measure.map_map hD hm, he, ← Measure.map_map hn hp.measurable, hp.map_eq]

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- Restrict a contracting automorphism to adjacent levels of a chain and
push the normalized Haar probabilities into the ambient group. -/
theorem fibreChain (D : G ≃ₜ+ G) (H : ℤ → AddSubgroup G) (hmono : Monotone H)
    (hclosed : ∀ i, IsClosed (H i : Set G)) (hzero : (⋂ i, (H i : Set G)) = {0})
    (hdense : Dense (⋃ i, (H i : Set G))) (hscale : ∀ i x, x ∈ H (i+1) ↔ D x ∈ H i) :
    ∃ m : ℤ → Measure G, (∀ i, IsProbabilityMeasure (m i)) ∧ FibreAverages D m := by
  let : ∀ i, CompactSpace (H i) := fun i =>
    isCompact_iff_compactSpace.mp (hclosed i).isCompact
  let μ : (i : ℤ) → Measure (H i) := fun _ => Measure.addHaarMeasure ⊤
  let : ∀ i, (μ i).IsAddHaarMeasure := fun i => by unfold μ; infer_instance
  let : ∀ i, IsProbabilityMeasure (μ i) := fun _ =>
    IsProbabilityMeasure.mk Measure.addHaarMeasure_self
  refine ⟨fun i => fibreHaar (H i) (μ i), fun i => inferInstance, ?_⟩
  refine ⟨fun i => fibreHaar_reflect (H i) (μ i),
    fun i => fibreHaar_scale D _ _ (hscale i) (μ (i+1)) (μ i), ?_, ?_⟩
  · intro U hU
    have hd : Directed (· ⊇ ·) (fun i => (H i : Set G)) := fun i j =>
      ⟨min i j, hmono (min_le_left i j), hmono (min_le_right i j)⟩
    have hu : U ∈ 𝓝ˢ (⋂ i, (H i : Set G)) := by
      rwa [hzero, nhdsSet_singleton]
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' hd
      (fun i => (hclosed i).isCompact) hclosed hu
    filter_upwards [eventually_le_atBot k] with j hj
    exact (fibreHaar_mem (H j) (μ j)).mono fun _ hx => hk (hmono hj hx)
  · refine ⟨_, hdense, ?_⟩
    intro d hd
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hd
    filter_upwards [eventually_ge_atTop k] with j hj
    exact fibreHaar_add (H j) (μ j) d (hmono hj hk)

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [SecondCountableTopology G] [T2Space G] in
private theorem fibre_shift_integrable (m : Measure G) [IsProbabilityMeasure m]
    (f : C(G, ℝ)) (x : G) : Integrable (fun u => f (x + u)) m :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)

omit [SecondCountableTopology G] [T2Space G] in
private theorem fibre_shift_uniform (ν : ℤ → Measure G) [∀ j, IsProbabilityMeasure (ν j)]
    (l : Filter ℤ) (ρ : Measure G) [IsProbabilityMeasure ρ]
    (hw : ∀ f : G → ℝ, Continuous f →
      Tendsto (fun j => ∫ u, f u ∂ν j) l (𝓝 (∫ u, f u ∂ρ)))
    (f : C(G, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ y : G, |(∫ u, f (y + u) ∂ν j) - ∫ u, f (y + u) ∂ρ| < ε := by
  let W (x : G) := {y : G | ∀ u : G, |f (y + u) - f (x + u)| < ε / 4}
  have hW (x : G) : W x ∈ 𝓝 x := by
    have he' : ∀ᶠ y in 𝓝 x, ∀ u ∈ (Set.univ : Set G),
        |f (y + u) - f (x + u)| < ε / 4 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually ?_
      intro u _
      have hc : Continuous (fun z : G × G => |f (z.1 + z.2) - f (x + z.2)|) := by fun_prop
      exact (hc.tendsto (x, u)).eventually (gt_mem_nhds (by simp; positivity))
    exact he'.mono fun _ hy u => hy u (Set.mem_univ _)
  obtain ⟨T, _, hT⟩ := isCompact_univ.elim_nhds_subcover W fun x _ => hW x
  have hw' : ∀ᶠ j in l, ∀ x ∈ T, |(∫ u, f (x + u) ∂ν j) - ∫ u, f (x + u) ∂ρ| < ε / 4 := by
    refine (eventually_all_finset T).mpr fun x _ => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (hw (fun u => f (x + u)) (by fun_prop)) (ε/4) (by positivity)
  filter_upwards [hw'] with j hj
  intro y
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
  have hnear (m : Measure G) [IsProbabilityMeasure m] :
      |(∫ u, f (y + u) ∂m) - ∫ u, f (x + u) ∂m| ≤ ε / 4 := by
    rw [← integral_sub (fibre_shift_integrable m f y) (fibre_shift_integrable m f x),
      ← Real.norm_eq_abs]
    have hd : ∀ᵐ u ∂m, ‖f (y + u) - f (x + u)‖ ≤ ε / 4 :=
      ae_of_all m fun u => by rw [Real.norm_eq_abs]; exact (hy u).le
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hd
  exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp (hnear (ν j))).1,
    (abs_le.mp (hnear (ν j))).2, (abs_le.mp (hnear ρ)).1, (abs_le.mp (hnear ρ)).2,
    (abs_lt.mp (hj x hx)).1, (abs_lt.mp (hj x hx)).2])

omit [SecondCountableTopology G] [T2Space G] in
private theorem fibre_shift_indicator (m : Measure G) [IsProbabilityMeasure m]
    {A K U : Set G} (ha : MeasurableSet A) (hK : MeasurableSet K) (hU : MeasurableSet U)
    (hKA : K ⊆ A) (hAU : A ⊆ U) {f : C(G, ℝ)}
    (hf0 : Set.EqOn (⇑f) 0 Uᶜ) (hf1 : Set.EqOn (⇑f) 1 K)
    (hfr : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (x : G) :
    |fibreMean m A x - ∫ u, f (x + u) ∂m| ≤ fibreMean m (U \ K) x := by
  let S (E : Set G) := {u | x + u ∈ E}
  have hs {E : Set G} (h : MeasurableSet E) : MeasurableSet (S E) :=
    h.preimage (show Measurable (fun u : G => x + u) from
      (continuous_const.add continuous_id).measurable)
  have hi {E : Set G} (h : MeasurableSet E) :
      Integrable ((S E).indicator (1 : G → ℝ)) m :=
    (integrable_const (1 : ℝ)).indicator (hs h)
  have he {E : Set G} (h : MeasurableSet E) :
      fibreMean m E x = ∫ u, (S E).indicator (1 : G → ℝ) u ∂m :=
    (integral_indicator_one (hs h)).symm
  have hdiff := hU.diff hK
  rw [he ha, he hdiff, ← integral_sub (hi ha) (fibre_shift_integrable m f x)]
  refine abs_integral_le_integral_abs.trans
    (integral_mono ((hi ha).sub (fibre_shift_integrable m f x)).abs (hi hdiff) ?_)
  intro u
  change |(S A).indicator (1 : G → ℝ) u - f (x + u)| ≤
    (S (U \ K)).indicator (1 : G → ℝ) u
  have h0 := (hfr (x + u)).1
  have h1 := (hfr (x + u)).2
  by_cases hk : x + u ∈ K
  · have hfk : f (x + u) = 1 := hf1 hk
    simp [S, Set.indicator, hk, hKA hk, hfk]
  by_cases hu : x + u ∈ U
  · by_cases h : x + u ∈ A
    · simp [S, Set.indicator, hk, hu, h, abs_of_nonneg (sub_nonneg.mpr h1), h0]
    · simp [S, Set.indicator, hk, hu, h, abs_of_nonneg h0, h1]
  · have hfu : f (x + u) = 0 := hf0 hu
    have hna : x + u ∉ A := fun h => hu (hAU h)
    simp [S, Set.indicator, hna, hu, hfu]

/-- Weak convergence of probability measures gives L¹ convergence of their
translated masses on any measurable set. -/
theorem fibreMean_tendsto_L1 (μ : Measure G) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ν : ℤ → Measure G) [∀ j, IsProbabilityMeasure (ν j)]
    (l : Filter ℤ) (ρ : Measure G) [IsProbabilityMeasure ρ]
    (hw : ∀ f : G → ℝ, Continuous f →
      Tendsto (fun j => ∫ u, f u ∂ν j) l (𝓝 (∫ u, f u ∂ρ)))
    {A : Set G} (ha : MeasurableSet A) :
    Tendsto (fun j => ∫ x, |fibreMean (ν j) A x - fibreMean ρ A x| ∂μ)
      l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he8 : 0 < ENNReal.ofReal (ε / 8) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hKA, hK, hmK⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top μ A) he8.ne'
  obtain ⟨U, hAU, hU, _, hmU⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top μ A) he8.ne'
  have hd := hU.measurableSet.diff hK.measurableSet
  have hdμ : μ.real (U \ K) < ε / 4 := by
    have h1 : μ.real (U \ A) < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hmU
    have h2 : μ.real (A \ K) < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hmK
    rw [measureReal_sdiff hAU ha] at h1
    rw [measureReal_sdiff hKA hK.measurableSet] at h2
    rw [measureReal_sdiff (hKA.trans hAU) hK.measurableSet]
    linarith
  obtain ⟨f, hf0, hf1, hfr⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hK (Set.disjoint_compl_left_iff_subset.mpr (hKA.trans hAU))
  have hi (m : Measure G) [IsProbabilityMeasure m] {E : Set G} (h : MeasurableSet E) :
      Integrable (fibreMean m E) μ :=
    Integrable.of_mem_Icc 0 1 (fibreMean_measurable m h).aemeasurable
      (ae_of_all μ (fibreMean_range m E))
  have hb (m : Measure G) [IsProbabilityMeasure m] (x : G) :=
    fibre_shift_indicator m ha hK.measurableSet hU.measurableSet hKA hAU hf0 hf1 hfr x
  filter_upwards [fibre_shift_uniform ν l ρ hw f (by positivity : 0 < ε/4)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc
    _ ≤ ∫ x, fibreMean (ν j) (U \ K) x + fibreMean ρ (U \ K) x + ε/4 ∂μ := by
      refine integral_mono ((hi (ν j) ha).sub (hi ρ ha)).abs
        (((hi (ν j) hd).add (hi ρ hd)).add (integrable_const _)) ?_
      intro x
      have h1 := abs_le.mp (hb (ν j) x)
      have h2 := abs_le.mp (hb ρ x)
      have h3 := abs_lt.mp (hj x)
      change |fibreMean (ν j) A x - fibreMean ρ A x| ≤
        fibreMean (ν j) (U \ K) x + fibreMean ρ (U \ K) x + ε / 4
      rw [abs_le]
      constructor <;> linarith
    _ < ε := by
      have hadd : Integrable (fun x => fibreMean (ν j) (U \ K) x + fibreMean ρ (U \ K) x) μ :=
        (hi (ν j) hd).add (hi ρ hd)
      rw [integral_add hadd (integrable_const _),
        integral_add (hi (ν j) hd) (hi ρ hd),
        fibreMean_integral μ (ν j) hd, fibreMean_integral μ ρ hd,
        integral_const, probReal_univ, one_smul]
      linarith

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

variable {ν : Measure G} [IsProbabilityMeasure ν] {A B C : Set G} {s : G}

theorem fibre_last_level (m : ℤ → Measure G) [∀ j, IsProbabilityMeasure (m j)]
    (hsmall : ∀ U ∈ 𝓝 (0 : G), ∀ᶠ j : ℤ in atBot, ∀ᵐ u ∂m j, u ∈ U)
    (hlarge : ∃ E : Set G, Dense E ∧ ∀ d ∈ E, ∀ᶠ j : ℤ in atTop,
      MeasurePreserving (fun u => u+d) (m j) (m j))
    (ha : MeasurableSet A) {τ : ℝ} (ht : 0 < τ) (hta : τ < μ.real A) (ha' : μ.real A < 1/2) :
    ∃ l, isLastLevel (fun j => fibreSmall μ (m j) τ A) l := by
  apply last_level_of_L1 ha ht hta ha' (fun j => fibreMean (m j) A)
    (fun j => fibreMean_measurable (m j) ha) (fun j => fibreMean_range (m j) A)
  · have hi (x : G) : fibreMean (Measure.dirac (0:G)) A x =
        A.indicator (fun _ => (1:ℝ)) x := by
      classical
      unfold fibreMean
      have hs : MeasurableSet {u | x+u ∈ A} := ha.preimage (measurable_const.add measurable_id)
      rw [measureReal_def, Measure.dirac_apply' _ hs]
      by_cases h : x ∈ A <;> simp [Set.indicator,h]
    have h := fibreMean_tendsto_L1 μ m atBot (Measure.dirac (0:G))
      (fun _ hf => fibreWeak_bot m hsmall hf) ha
    simp_rw [hi] at h
    exact h
  · have hi (x : G) : fibreMean μ A x = μ.real A :=
      (measurePreserving_add_left μ x).measureReal_preimage ha.nullMeasurableSet
    obtain ⟨E, hE, he⟩ := hlarge
    have h := fibreMean_tendsto_L1 μ m atTop μ (fun _ hf => fibreWeak_top μ m hE he hf) ha
    simp_rw [hi] at h
    exact h

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The last layer before the first failure, with value zero if there is no such layer. -/
noncomputable def fibreLevel (μ : Measure G) (m : ℤ → Measure G) (τ : ℝ) (A : Set G) : ℤ := by
  classical
  exact if h : ∃ l, isLastLevel (fun i => fibreSmall μ (m i) τ A) l then h.choose else 0

theorem fibreLevel_spec {μ : Measure G} {m : ℤ → Measure G} {τ : ℝ} {A : Set G}
    (h : ∃ l, isLastLevel (fun i => fibreSmall μ (m i) τ A) l) :
    isLastLevel (fun i => fibreSmall μ (m i) τ A) (fibreLevel μ m τ A) := by
  unfold fibreLevel
  split
  next he => exact he.choose_spec
  next he => exact (he h).elim

variable [MeasurableAdd₂ G] {α : Type*} [MeasurableSpace α] {A : α → Set G}

theorem fibreSmall_measurableSet (μ ν : Measure G) [SFinite μ] [SFinite ν] (τ : ℝ)
    (ha : MeasurableSet {p : α × G | p.2 ∈ A p.1}) :
    MeasurableSet {a | fibreSmall μ ν τ (A a)} := by
  have h : MeasurableSet {p : (α × G) × G | p.1.2 + p.2 ∈ A p.1.1} :=
    ha.preimage ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hf : Measurable (fun p : α × G => fibreMean ν (A p.1) p.2) :=
    (measurable_measure_prodMk_left (ν := ν) h).ennreal_toReal
  have hm : Measurable (fun a => μ.real {x | τ < fibreMean ν (A a) x}) :=
    (measurable_measure_prodMk_left (ν := μ)
      (measurableSet_lt (measurable_const (a := τ)) hf)).ennreal_toReal
  exact measurableSet_le hm measurable_const

theorem fibreLevel_measurable (μ : Measure G) [SFinite μ] (m : ℤ → Measure G)
    [∀ i, SFinite (m i)] (τ : ℝ) (ha : MeasurableSet {p : α × G | p.2 ∈ A p.1}) :
    Measurable (fun a => fibreLevel μ m τ (A a)) := by
  let E := fun l : ℤ => {a | isLastLevel (fun i => fibreSmall μ (m i) τ (A a)) l}
  have hm (l : ℤ) : MeasurableSet (E l) := by
    have he : E l = (⋂ i : ℤ, ⋂ _ : i ≤ l, {a | fibreSmall μ (m i) τ (A a)}) ∩
        {a | fibreSmall μ (m (l+1)) τ (A a)}ᶜ := by
      ext a
      simp [E, isLastLevel]
    rw [he]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      fibreSmall_measurableSet μ (m i) τ ha).inter
      (fibreSmall_measurableSet μ (m (l+1)) τ ha).compl
  refine measurable_to_countable' fun n => ?_
  have hpre : (fun a => fibreLevel μ m τ (A a)) ⁻¹' {n} =
      E n ∪ ((⋃ l, E l)ᶜ ∩ {a : α | (0 : ℤ) = n}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, E, Set.mem_ofPred_eq]
    by_cases h : ∃ l, isLastLevel (fun i => fibreSmall μ (m i) τ (A a)) l
    · have hs := fibreLevel_spec h
      simp only [h, not_true_eq_false, false_and, or_false]
      exact ⟨fun e => e ▸ hs, fun hn => hs.unique hn⟩
    · have hn : ¬ isLastLevel (fun i => fibreSmall μ (m i) τ (A a)) n :=
        fun h' => h ⟨n, h'⟩
      have hz : fibreLevel μ m τ (A a) = 0 := by
        unfold fibreLevel
        split
        next he => exact (h he).elim
        next => rfl
      simp [h, hn, hz]
  rw [hpre]
  have hc : MeasurableSet {a : α | (0 : ℤ) = n} := by
    by_cases hn : (0 : ℤ) = n <;> simp [hn]
  exact (hm n).union ((MeasurableSet.iUnion hm).compl.inter hc)

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {A B C : Set G}

omit [SecondCountableTopology G] in
theorem fibre_equiv_preserving (D : G ≃ₜ+ G) : MeasurePreserving D μ μ :=
  AddMonoidHom.measurePreserving (f := D.toAddEquiv.toAddMonoidHom)
    D.continuous D.surjective rfl

omit [IsTopologicalAddGroup G] [CompactSpace G] [SecondCountableTopology G] in
theorem fibre_equiv_measurable (D : G ≃ₜ+ G) (hb : MeasurableSet B) :
    MeasurableSet (D '' B) :=
  D.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hb

/-- Surjectivity of multiplication by twelve suffices to make the two
endpoints jointly Haar distributed. -/
theorem fibre_linear (D : G ≃ₜ+ G) (hD : ∀ x : G, D x = -((2 : ℕ) • x))
    (h12 : ∀ y : G, ∃ x : G, (12 : ℕ) • x = y)
    (a b c : G) (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : ∀ᵐ z ∂μ.prod μ, ¬(z.1 - 6 • z.2 + a ∈ A ∧ z.1 + 6 • z.2 + c ∈ C ∧
      z.1 + b ∈ B)) : ∃ s : G, tripleAvoid μ s A C (D '' B) := by
  let L : G × G →+ G × G :=
    { toFun := fun z => (z.1 - 6 • z.2, z.1 + 6 • z.2)
      map_zero' := by simp
      map_add' := by
        intro x y
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel }
  have hl : Continuous L := by
    change Continuous (fun z : G × G => (z.1 - 6 • z.2, z.1 + 6 • z.2))
    fun_prop
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨u,hu⟩ := h12 (y-x)
    refine ⟨(x + 6 • u, u), Prod.ext ?_ ?_⟩
    · exact add_sub_cancel_right _ _
    · change x + 6 • u + 6 • u = y
      rw [add_assoc, ← add_smul, show (6:ℕ) + 6 = 12 by decide, hu]
      abel
  have hp : MeasurePreserving L (μ.prod μ) (μ.prod μ) :=
    AddMonoidHom.measurePreserving hl hs rfl
  let M := (fun z => z + (a,c)) ∘ L
  have hm : MeasurePreserving M (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_add_right (μ.prod μ) (a,c)).comp hp
  let s := a + c - 2 • b
  refine ⟨s, ?_⟩
  unfold tripleAvoid
  rw [← hm.map_eq]
  apply (ae_map_iff hm.measurable.aemeasurable
    (avoid_measurable ha hc (fibre_equiv_measurable D hb) s)).mpr
  filter_upwards [h] with z hz
  rintro ⟨hx,hy,hz'⟩
  have he : s - ((M z).1 + (M z).2) = D (z.1 + b) := by
    change a + c - 2 • b - (z.1 - 6 • z.2 + a + (z.1 + 6 • z.2 + c)) = D (z.1 + b)
    rw [hD, two_smul, two_smul]
    abel
  rw [he] at hz'
  exact hz ⟨hx,hy,D.injective.mem_set_image.mp hz'⟩

end BilateralAnchor

open MeasureTheory Filter
open scoped Topology
namespace BilateralAnchor
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

variable {ν : Measure G} [IsProbabilityMeasure ν] {A B C : Set G} {s : G}

variable [ConnectedSpace G]

/-- A single measurable level function works for all translates of all
triples that avoid the same six-step relation. -/
theorem fibre_triple (D : G ≃ₜ+ G) (hD : ∀ x : G, D x = -((2 : ℕ) • x))
    (h12 : ∀ y : G, ∃ x : G, (12 : ℕ) • x = y)
    (m : ℤ → Measure G) [∀ i, IsProbabilityMeasure (m i)] (hm : FibreAverages D m)
    {τ : ℝ} (ht : 0 < τ) (ht' : τ < 1/8)
    (a b c : G) (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hA : 1/4 + 2*τ < μ.real A) (hB : 1/4 + 2*τ < μ.real B) (hC : 1/4 + 2*τ < μ.real C)
    (h : ∀ᵐ z ∂μ.prod μ, ¬(z.1 - 6 • z.2 + a ∈ A ∧ z.1 + 6 • z.2 + c ∈ C ∧
      z.1 + b ∈ B)) :
    tied (fibreLevel μ m τ A) (fibreLevel μ m τ B - 1) (fibreLevel μ m τ C) := by
  obtain ⟨s,hs⟩ := fibre_linear D hD h12 a b c ha hb hc h
  have hp := fibre_equiv_preserving (μ := μ) D
  have hi := fibre_equiv_measurable D hb
  have he : μ.real B = μ.real (D '' B) := by
    simpa only [Set.preimage_image_eq _ D.injective] using hp.measureReal_preimage hi.nullMeasurableSet
  have hbnd := tripleAvoid_bound ha hc hi (by linarith) (by linarith) (by linarith) hs
  exact fibre_levels_tied m hm.reflect D.injective (map_add D) hp hm.scale ha hi hc hs ht ht'
    hA hB hC
    (fibreLevel_spec (fibre_last_level m hm.small hm.large ha ht (by linarith) (by linarith)))
    (fibreLevel_spec (fibre_last_level m hm.small hm.large hb ht (by linarith) (by linarith)))
    (fibreLevel_spec (fibre_last_level m hm.small hm.large hc ht (by linarith) (by linarith)))

end BilateralAnchor
