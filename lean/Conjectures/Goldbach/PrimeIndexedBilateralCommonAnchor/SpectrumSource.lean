import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSampling
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumPeriod
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumRational
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WeightedWindow

open Finset Filter Topology MeasureTheory
namespace BilateralAnchor

noncomputable def specInterior (g : specSpace → ℝ) (t : specSpace) : ℂ := ↑(specHalf t * g t)

variable {d : ℕ → specFrame} {hd : specSeq d}

theorem spec_physical_pair {A : specData d} (ha : specRepresents d A) (hs : specStable d)
    (e : specEmbedding d hd)
    (ρ : Bool → Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [∀ j, IsFiniteMeasure (ρ j)] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (μ : Bool → Measure specSpace) [∀ j, IsFiniteMeasure (μ j)]
    (hw : ∀ j, specWeak d j (μ j)) (m l : ℝ) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hin : ∀ j, ∃ u v, specSieveInput d hd j (e.reference (specArchLaw.prod (ρ j)) α) m l u v)
    (τ : Bool → ℕ → Measure specPair)
    (ht : ∀ j P, specCluster (ρ j) (ρ (!j)) P (τ j P)) :
    ∃ (g : Bool → specSpace → ℝ) (u : Bool → ℕ → specSpace → ℂ),
      (∀ j, Measurable (g j) ∧ ∀ t, 0 ≤ g j t ∧ g j t ≤ m) ∧
      (∀ j, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0 : ℝ) 140 →
        ∀ᵐ r ∂ρ j, 1-l ≤ ∫ y, g j (e.point (1/4 + t/1000) r y) ∂α) ∧
      (∀ j n, Continuous (u j n)) ∧
      (∀ j n, ∀ᵐ t ∂e.full (specArchLaw.prod (ρ j)) α, ‖u j n t‖ ≤ 2 * (m + 1)) ∧
      (∀ j, Tendsto (fun n => ∫ t, ‖u j n t - specInterior (g j) t‖
          ∂e.full (specArchLaw.prod (ρ j)) α) atTop (𝓝 0)) ∧
      ∀ j, ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 0) ∧
        ∀ P, Tendsto (fun n => ∫ p, e.nodeIntegral α p.1 p.2
          (u j n) (u j n) (u (!j) n) ∂τ j P) atTop (𝓝 (z P)) := by
  obtain ⟨g,S,b,hg,hf,hu,he,hv⟩ :=
    spec_full_pair ha hs e (fun j => specArchLaw.prod (ρ j)) α μ hw m l hm hl hin
  refine ⟨g,fun j n => specPolynomial (S j n) (b j n),hg,
    fun j => spec_arch_mass e _ α _ l (hf j),fun j n => specPolynomial_continuous _ _,
    hu,he,?_⟩
  choose a c hac using hin
  have hc (j) := e.tone_cubic (ρ j) α hs j (μ j) (hw j) (hac j).primes
  intro j
  obtain ⟨z,hz,htz⟩ := hv j
  refine ⟨z,hz,fun P => (htz P).congr' (Eventually.of_forall fun n => ?_)⟩
  exact (e.polynomial_integral hs ha P _ _ α _ (ht j P) (hc j) (hc (!j))
    _ _ _ _ _ _).symm

end BilateralAnchor

open MeasureTheory Filter

namespace BilateralAnchor

noncomputable def specWholeLine : Measure ℝ :=
  volume.restrict (Set.Ioc (1/4 : ℝ) (5/4 : ℝ))

instance specWholeLine_probability : IsProbabilityMeasure specWholeLine := by
  constructor
  rw [specWholeLine, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

noncomputable def specWeightLine : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity (fun z => ENNReal.ofReal (specTri z))

instance specWeightLine_finite : IsFiniteMeasure specWeightLine :=
  isFiniteMeasure_withDensity_ofReal
    (specTri_continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).hasFiniteIntegral

theorem specWholeLine_integral (f : ℝ → ℂ) :
    (∫ t, f t ∂specWholeLine) = ∫ t in (1/4 : ℝ)..5/4, f t :=
  (intervalIntegral.integral_of_le (by norm_num : (1/4 : ℝ) ≤ 5/4)).symm

theorem specWeightLine_integral (f : ℝ → ℂ) :
    (∫ t, f t ∂specWeightLine) = ∫ t in (0 : ℝ)..1, (specTri t : ℂ) * f t := by
  rw [specWeightLine, integral_withDensity_eq_integral_toReal_smul
    specTri_continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one]
  simp only [ENNReal.toReal_ofReal (specTri_nonneg _), Complex.real_smul]

private theorem spec_period_restrict {f : ℝ → ℝ} {A B : Set ℝ}
    (hm : Measurable f) (hf : QuasiMeasurePreserving f volume volume) (hb : MeasurableSet B)
    (ha : Set.MapsTo f A B) :
    (volume.restrict A).map f ≪ volume.restrict B := by
  have ht := hf.absolutelyContinuous.restrict B
  rw [Measure.restrict_map hm hb] at ht
  exact ((Measure.restrict_mono_set volume ha.subset_preimage).absolutelyContinuous.map hm).trans ht

theorem specWholeLine_absolute :
    (volume.restrict (Set.Ioo (0 : ℝ) 140)).map (fun t => 1/4 + t/1000) ≪ specWholeLine := by
  refine spec_period_restrict (by fun_prop) ?_ measurableSet_Ioc ?_
  · have hs := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (by norm_num : (1000 : ℝ)⁻¹ ≠ 0)
    have ha := (measurePreserving_add_left volume (1/4 : ℝ)).quasiMeasurePreserving
    simpa only [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using ha.comp hs
  · intro t ht
    constructor <;> linarith [ht.1, ht.2]

theorem specTri_interior (t : ℝ) (ht : t ∈ Set.Ioo (1.05 : ℝ) 1.95) :
    0 < specTri (t/1000) := by
  apply lt_max_of_lt_right
  apply sub_pos.mpr
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2]

theorem specWeightLine_absolute :
    (volume.restrict (Set.Ioo (1.05 : ℝ) 1.95)).map (fun t => t/1000) ≪ specWeightLine := by
  let g (z : ℝ) := ENNReal.ofReal (specTri z)
  have hg : Measurable g := specTri_continuous.measurable.ennreal_ofReal
  let B := {z | g z ≠ 0}
  have hb : MeasurableSet B := (measurableSet_eq_fun hg measurable_const).compl
  have ha : volume.restrict (B ∩ Set.Ioc (0 : ℝ) 1) ≪ specWeightLine := by
    rw [← Measure.restrict_restrict hb]
    intro s hs
    rw [specWeightLine, withDensity_apply_eq_zero hg] at hs
    rw [Measure.restrict_apply' hb, Set.inter_comm]
    exact hs
  refine Measure.AbsolutelyContinuous.trans
    (spec_period_restrict (by fun_prop) ?_ (hb.inter measurableSet_Ioc) ?_) ha
  · simpa only [smul_eq_mul, div_eq_inv_mul] using
      Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (by norm_num : (1000 : ℝ)⁻¹ ≠ 0)
  · intro t ht
    refine ⟨(ENNReal.ofReal_pos.mpr (specTri_interior t ht)).ne', ?_⟩
    constructor <;> linarith [ht.1, ht.2]

end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (ρ : Measure specResidueGroup) (α : Measure (ℕ → Solo)) (u : ℝ) (z : ℕ → Solo)

theorem shift_point_continuous :
    Continuous (fun p : specResidueGroup × ℝ × (ℕ → Solo) =>
      e.point (p.2.1 + u) p.1 (p.2.2 + z)) :=
  e.point_continuous.comp (f := fun p : specResidueGroup × ℝ × (ℕ → Solo) =>
    (p.2.1 + u, p.1, p.2.2 + z)) (by fun_prop)

private theorem spec_shift_char :
    specCharMeasure ((ρ.prod (specWholeLine.prod α)).map
      (fun p => e.point (p.2.1 + u) p.1 (p.2.2 + z))) := by
  refine (ae_map_iff (e.shift_point_continuous u z).measurable.aemeasurable ?_).mpr
    (ae_of_all _ (fun _ => ⟨e.coord_add _ _ _, e.coord_zero _ _ _⟩))
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun c' => ?_
    exact (isClosed_eq (specCoord_continuous _) ((specCoord_continuous c).mul
      (specCoord_continuous c'))).measurableSet
  · exact (isClosed_eq (specCoord_continuous _) continuous_const).measurableSet

variable [IsFiniteMeasure ρ] [IsProbabilityMeasure α]

private theorem shift_moment (c : specCode) :
    specMoment ((ρ.prod (specWholeLine.prod α)).map
      (fun p => e.point (p.2.1 + u) p.1 (p.2.2 + z))) c =
      (∫ r, e.centerInt α r c ∂ρ) * specCoord c (e.point u 0 z) := by
  let F (p : specResidueGroup × ℝ × (ℕ → Solo)) := e.point (p.2.1 + u) p.1 (p.2.2 + z)
  have hf : Measurable F := (e.shift_point_continuous u z).measurable
  have hi : Integrable (fun p => specCoord c (F p)) (ρ.prod (specWholeLine.prod α)) :=
    Integrable.of_bound ((specCoord_continuous c).measurable.comp hf).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (norm_specCoord _ _).le)
  change (∫ t, specCoord c t ∂(ρ.prod (specWholeLine.prod α)).map F) = _
  rw [integral_map hf.aemeasurable (specCoord_continuous c).aestronglyMeasurable,
    integral_prod _ hi, ← integral_mul_const]
  refine integral_congr_ae (hi.prod_right_ae.mono fun r hr => ?_)
  dsimp only
  rw [integral_prod _ hr]
  have he (t : ℝ) (y : ℕ → Solo) : specCoord c (F (r, t, y)) =
      specCoord c (e.point t r y) * specCoord c (e.point u 0 z) := by
    simpa only [F, add_zero] using e.coord_point_add t u r 0 y z c
  simp_rw [he, integral_mul_const]
  rw [specWholeLine_integral]
  rfl

/-- The full reference law is unchanged by real and solenoid translations.
Only rational frequencies survive the integral over the other coordinates. -/
theorem shift_law [α.IsAddHaarMeasure] :
    (ρ.prod (specWholeLine.prod α)).map (fun p => e.point (p.2.1 + u) p.1 (p.2.2 + z)) =
      e.full (specArchLaw.prod ρ) α := by
  refine spec_unique (e.spec_shift_char ρ α u z) (e.full_char _ _) fun c => ?_
  change specMoment _ c = specMoment _ c
  rw [e.shift_moment ρ α u z c]
  by_cases hc : specRational d (specClass d c)
  · obtain ⟨a, q, hq, he⟩ := hc
    have he' : specClass d c = specClass d ((0 : ℤ) • specOne + specRat a q) := by
      simpa only [zero_smul, zero_add] using he
    have ht : specCoord c (e.point u 0 z) = 1 := by
      rw [e.coord_eq _ _ _ he', e.coord_base _ _ _ 0 a q hq]
      simp [specResidueHom_apply]
    rw [e.whole_moment ρ α c 0 a q hq he', ht, mul_one]
    simp only [e.centerInt_rat α _ c a q hq he, ite_true]
  · have hz : specMoment (e.full (specArchLaw.prod ρ) α) c = 0 := by
      by_contra hn
      exact hc (e.whole_moment_ne_zero ρ α c hn)
    simp only [e.centerInt_off α _ c hc, integral_zero, zero_mul, hz]

end BilateralAnchor.specEmbedding

open MeasureTheory
namespace BilateralAnchor

/-- Residue pair, step coordinates, and centre coordinates. -/
abbrev specSource := specPair × (ℝ × (ℕ → Solo)) × ℝ × (ℕ → Solo)

noncomputable def specSourceLaw (τ : Measure specPair) (α : Measure (ℕ → Solo)) :
    Measure specSource :=
  τ.prod ((specWeightLine.prod α).prod (specWholeLine.prod α))

instance specSourceLaw_finite (τ : Measure specPair) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure τ] [IsFiniteMeasure α] : IsFiniteMeasure (specSourceLaw τ α) := by
  unfold specSourceLaw
  infer_instance

noncomputable def specRoute (i : Fin 3) (p : specPair) : specResidueGroup :=
  ![p.1 - (6 : ℕ) • p.2, p.1 + (6 : ℕ) • p.2, p.1] i

theorem specRoute_continuous (i : Fin 3) : Continuous (specRoute i) := by
  unfold specRoute
  fin_cases i <;> simp <;> fun_prop

namespace specEmbedding
variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

noncomputable def node (i : Fin 3) (q : specSource) : specSpace :=
  e.point (![q.2.2.1 - 6*q.2.1.1, q.2.2.1 + 6*q.2.1.1, q.2.2.1] i) (specRoute i q.1)
    (![q.2.2.2 - (6 : ℕ) • q.2.1.2, q.2.2.2 + (6 : ℕ) • q.2.1.2, q.2.2.2] i)

theorem node_continuous (i : Fin 3) : Continuous (e.node i) := by
  let T (q : specSource) := ![q.2.2.1 - 6*q.2.1.1, q.2.2.1 + 6*q.2.1.1, q.2.2.1] i
  let X (q : specSource) :=
    ![q.2.2.2 - (6 : ℕ) • q.2.1.2, q.2.2.2 + (6 : ℕ) • q.2.1.2, q.2.2.2] i
  have ht : Continuous T := by unfold T; fin_cases i <;> simp <;> fun_prop
  have hx : Continuous X := by unfold X; fin_cases i <;> simp <;> fun_prop
  exact e.point_continuous.comp (ht.prodMk (((specRoute_continuous i).comp continuous_fst).prodMk hx))

end specEmbedding
end BilateralAnchor

open MeasureTheory
namespace BilateralAnchor

/-- Reorder two product variables so their real coordinates come first,
starting with the centre, followed by the pair of fibre variables. -/
private theorem spec_source_fubini {A B C D : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    (F : (A × B) × C × D → ℂ) (hf : Measurable F) (L : ℝ) (hb : ∀ p, ‖F p‖ ≤ L) :
    (∫ p, F p ∂(a.prod b).prod (c.prod d)) =
      ∫ t, ∫ v, ∫ p, F ((v,p.2),t,p.1) ∂d.prod b ∂a ∂c := by
  have hi {Y : Type} [MeasurableSpace Y] (m : Measure Y) [IsFiniteMeasure m]
      (p : Y → (A × B) × C × D) (hp : Measurable p) :
      Integrable (fun y => F (p y)) m :=
    Integrable.of_bound (hf.comp hp).aestronglyMeasurable L (ae_of_all _ fun y => hb _)
  have hi' : Integrable F ((a.prod b).prod (c.prod d)) := hi _ id measurable_id
  rw [integral_prod_symm F hi', integral_prod _ hi'.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have he (x : D) : (∫ q, F (q,t,x) ∂a.prod b) = ∫ v, ∫ y, F ((v,y),t,x) ∂b ∂a :=
    integral_prod _ (hi _ (fun q => (q,t,x)) (by fun_prop))
  simp_rw [he]
  have hx := hi ((d.prod a).prod b) (fun p => ((p.1.2,p.2),t,p.1.1)) (by fun_prop)
  rw [integral_integral_swap (f := fun x v => ∫ y, F ((v,y),t,x) ∂b) hx.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact (integral_prod _ (hi (d.prod b) (fun p => ((v,p.2),t,p.1)) (by fun_prop))).symm

private theorem spec_source_borel : BorelSpace specSource := by
  have : BorelSpace (ℕ → Solo) := by infer_instance
  have : SecondCountableTopology (ℕ → Solo) := by infer_instance
  have : BorelSpace specResidueGroup := by infer_instance
  have : BorelSpace specPair := by infer_instance
  have : SecondCountableTopology specPair := by infer_instance
  have : BorelSpace (ℝ × (ℕ → Solo)) := by infer_instance
  have : SecondCountableTopology (ℝ × (ℕ → Solo)) := by infer_instance
  have : BorelSpace ((ℝ × (ℕ → Solo)) × ℝ × (ℕ → Solo)) := by infer_instance
  infer_instance

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (τ : Measure specPair) (α : Measure (ℕ → Solo)) [IsFiniteMeasure τ] [IsFiniteMeasure α]
  {u v w : specSpace → ℂ}

/-- The inner physical integral is the expectation obtained by sampling the
real and solenoid variables in the source law. -/
theorem source_integral (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    (∫ q, u (e.node 0 q) * v (e.node 1 q) * w (e.node 2 q) ∂specSourceLaw τ α) =
      ∫ p, e.nodeIntegral α p.1 p.2 u v w ∂τ := by
  have := spec_source_borel
  let F (z : specSpace × specSpace × specSpace) := u z.1 * v z.2.1 * w z.2.2
  have hf : Continuous F := (hu.comp continuous_fst).mul
    (hv.comp continuous_snd.fst) |>.mul (hw.comp continuous_snd.snd)
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let G (q : specSource) := F (e.node 0 q, e.node 1 q, e.node 2 q)
  have hg : Measurable G := (hf.comp ((e.node_continuous 0).prodMk
    ((e.node_continuous 1).prodMk (e.node_continuous 2)))).measurable
  have hb (q) : ‖G q‖ ≤ L := hL _ (Set.mem_univ _)
  have hi : Integrable G (specSourceLaw τ α) :=
    Integrable.of_bound hg.aestronglyMeasurable L (ae_of_all _ hb)
  change (∫ q, G q ∂τ.prod ((specWeightLine.prod α).prod (specWholeLine.prod α))) = _
  rw [integral_prod G hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  refine (spec_source_fubini specWeightLine α specWholeLine α (fun q => G (p,q))
    (hg.comp (measurable_const.prodMk measurable_id)) L (fun q => hb (p,q))).trans ?_
  simp only [specWholeLine_integral, specWeightLine_integral]
  rfl

end specEmbedding
end BilateralAnchor

open MeasureTheory

namespace BilateralAnchor.specEmbedding

/-- If every section at a fixed middle coordinate has the same image law,
then averaging the section laws multiplies it by the middle mass. -/
private theorem map_middle_constant {X Y Z W : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure Y) (κ : Measure Z) (ξ : Measure W)
    [SFinite μ] [SFinite ν] [SFinite κ] (F : X × Y × Z → W) (hf : Measurable F)
    (h : ∀ y : Y, (μ.prod κ).map (fun p => F (p.1, y, p.2)) = ξ) :
    (μ.prod (ν.prod κ)).map F = ν Set.univ • ξ := by
  ext s hs
  have h₀ : Measurable (F ∘ (MeasurableEquiv.prodAssoc : (X × Y) × Z ≃ᵐ X × Y × Z)) :=
    hf.comp MeasurableEquiv.prodAssoc.measurable
  have hm := measurable_measure_prodMk_left (ν := κ) (h₀ hs)
  rw [← Measure.prodAssoc_prod, Measure.map_map hf MeasurableEquiv.prodAssoc.measurable,
    Measure.map_apply h₀ hs, Measure.prod_apply (h₀ hs), lintegral_prod_symm _ hm.aemeasurable,
    smul_apply, smul_eq_mul, mul_comm, ← lintegral_const]
  refine lintegral_congr fun y => ?_
  have hy : Measurable (fun p : X × Z => F (p.1, y, p.2)) :=
    hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have he := congrArg (fun m : Measure W => m s) (h y)
  rw [Measure.map_apply hy hs, Measure.prod_apply (hy hs)] at he
  exact he

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)
  (τ : Measure specPair) (α : Measure (ℕ → Solo)) [IsFiniteMeasure τ]
  [IsProbabilityMeasure α] [α.IsAddHaarMeasure]

private theorem route_shift_law (i : Fin 3) (u : ℝ) (z : ℕ → Solo) :
    (τ.prod (specWholeLine.prod α)).map
      (fun p => e.point (p.2.1 + u) (specRoute i p.1) (p.2.2 + z)) =
    e.full (specArchLaw.prod (τ.map (specRoute i))) α := by
  have hr := (specRoute_continuous i).measurable
  have hf : Measurable (Prod.map (specRoute i) (id : ℝ × (ℕ → Solo) → ℝ × (ℕ → Solo))) :=
    hr.prodMap measurable_id
  have hmap := Measure.map_prod_map τ (specWholeLine.prod α) hr measurable_id
  rw [Measure.map_id] at hmap
  have h := e.shift_law (τ.map (specRoute i)) α u z
  rw [hmap, Measure.map_map (e.shift_point_continuous u z).measurable hf] at h
  exact h

theorem node_measurable (i : Fin 3) : Measurable (e.node i) := by
  have : BorelSpace (ℕ → Solo) := by infer_instance
  have : SecondCountableTopology (ℕ → Solo) := by infer_instance
  have : BorelSpace specPair := by infer_instance
  have : SecondCountableTopology specPair := by infer_instance
  have : BorelSpace (ℝ × (ℕ → Solo)) := by infer_instance
  have : SecondCountableTopology (ℝ × (ℕ → Solo)) := by infer_instance
  have : BorelSpace ((ℝ × (ℕ → Solo)) × ℝ × (ℕ → Solo)) := by infer_instance
  have : BorelSpace specSource := by infer_instance
  exact (e.node_continuous i).measurable

/-- Projecting the source onto any of its three nodes preserves the full
law of the corresponding residue route, up to the total step weight. -/
theorem node_law (i : Fin 3) :
    (specSourceLaw τ α).map (e.node i) =
      specWeightLine Set.univ • e.full (specArchLaw.prod (τ.map (specRoute i))) α := by
  have hm : (specWeightLine.prod α) Set.univ = specWeightLine Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := α), mul_one]
  rw [← hm]
  refine map_middle_constant τ (specWeightLine.prod α) (specWholeLine.prod α) _
    (e.node i) (e.node_measurable i) ?_
  rintro ⟨v, y⟩
  fin_cases i
  · simpa [node, sub_eq_add_neg] using e.route_shift_law τ α 0 (-(6 * v)) (-((6 : ℕ) • y))
  · simpa [node] using e.route_shift_law τ α 1 (6 * v) ((6 : ℕ) • y)
  · simpa [node] using e.route_shift_law τ α 2 0 0

end BilateralAnchor.specEmbedding

open MeasureTheory

namespace BilateralAnchor.specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

/-- The full reference law with the total mass of the step variable. -/
noncomputable def nodeBound (κ : Measure specResidueGroup) (α : Measure (ℕ → Solo)) :
    Measure specSpace :=
  specWeightLine Set.univ • e.full (specArchLaw.prod κ) α

instance nodeBound_finite (κ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure κ] [IsFiniteMeasure α] : IsFiniteMeasure (e.nodeBound κ α) :=
  (e.full (specArchLaw.prod κ) α).smul_finite (measure_ne_top specWeightLine Set.univ)

theorem node_le (τ : Measure specPair) (κ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure τ] [IsFiniteMeasure κ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (i : Fin 3) (h : τ.map (specRoute i) ≤ κ) :
    (specSourceLaw τ α).map (e.node i) ≤ e.nodeBound κ α := by
  rw [e.node_law, nodeBound, ← e.shift_law (τ.map (specRoute i)) α 0 0, ← e.shift_law κ α 0 0]
  have hm := Measure.map_mono (Measure.prod_mono h (le_refl (specWholeLine.prod α)))
    (e.shift_point_continuous 0 0).measurable
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hm s) bot_le

theorem node_ac (κ ρ : Measure specResidueGroup) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure κ] [IsFiniteMeasure ρ] [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (h : κ ≪ ρ) : e.nodeBound κ α ≪ e.full (specArchLaw.prod ρ) α := by
  rw [nodeBound, ← e.shift_law κ α 0 0, ← e.shift_law ρ α 0 0]
  have hr : specWholeLine.prod α ≪ specWholeLine.prod α := .rfl
  exact ((h.prod hr).map (e.shift_point_continuous 0 0).measurable).smul_left _

end BilateralAnchor.specEmbedding

open MeasureTheory Filter
namespace BilateralAnchor

private theorem spec_swap_first {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ξ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (fun p : A × B × C => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod ξ)) (ν.prod (μ.prod ξ)) := by
  have h₁ := (measurePreserving_prodAssoc μ ν ξ).symm MeasurableEquiv.prodAssoc
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ξ)
  exact (measurePreserving_prodAssoc ν μ ξ).comp (h₂.comp h₁)

private theorem spec_swap_middle {A B C D : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C) (η : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), p.1.2, p.2.2))
      ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ξ.prod η)
  have h₂ := (MeasurePreserving.id μ).prod (spec_swap_first ν ξ η)
  exact ((measurePreserving_prodAssoc μ ξ (ν.prod η)).symm MeasurableEquiv.prodAssoc).comp
    (h₂.comp h₁)

private noncomputable abbrev specLineT := (volume.restrict (Set.Ioo (0 : ℝ) 140))
private noncomputable abbrev specLineV := (volume.restrict (Set.Ioo (1.05 : ℝ) 1.95))

variable (τ : Measure specPair) (α : Measure (ℕ → Solo)) [IsFiniteMeasure α]

private theorem spec_source_pull {P : specSource → Prop}
    (h : ∀ᵐ q ∂specSourceLaw τ α, P q) :
    ∀ᵐ z ∂τ.prod ((specLineT.prod specLineV).prod (α.prod α)),
      P (z.1, (z.2.1.2/1000, z.2.2.2), 1/4 + z.2.1.1/1000, z.2.2.1) := by
  have ht : QuasiMeasurePreserving (fun t : ℝ => 1/4 + t/1000) specLineT specWholeLine :=
    ⟨by fun_prop, specWholeLine_absolute⟩
  have hv : QuasiMeasurePreserving (fun v : ℝ => v/1000) specLineV specWeightLine :=
    ⟨by fun_prop, specWeightLine_absolute⟩
  have h₁ := (ht.prodMap hv).prodMap (QuasiMeasurePreserving.id (α.prod α))
  have h₂ := spec_swap_middle specWholeLine specWeightLine α α
  have h₃ := Measure.measurePreserving_swap (μ := specWholeLine.prod α)
    (ν := specWeightLine.prod α)
  exact ((QuasiMeasurePreserving.id τ).prodMap
    ((h₃.comp h₂).quasiMeasurePreserving.comp h₁)).ae h

private theorem spec_integral_real_zero {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hi : Integrable (fun x => (f x : ℂ)) μ)
    (hz : (∫ x, (f x : ℂ) ∂μ) = 0) : ∀ᵐ x ∂μ, f x = 0 := by
  have hr : Integrable f μ := hi.re
  have he : (∫ x, f x ∂μ) = 0 := (integral_re hi).trans (by rw [hz]; rfl)
  exact (integral_eq_zero_iff_of_nonneg hf hr).mp he

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

private theorem node_half_positive (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo)
    (ht : t ∈ Set.Ioo (1/4 : ℝ) (3/4)) : 0 < specHalf (e.point t r x) :=
  e.specHalf_pos (⟨t, Set.Ioo_subset_Icc_self ht⟩, r) x ht

variable (g h : specSpace → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z)
    (hi : Integrable (fun q =>
      ((specHalf (e.node 0 q) * g (e.node 0 q) : ℝ) : ℂ) *
      ((specHalf (e.node 1 q) * g (e.node 1 q) : ℝ) : ℂ) *
      ((specHalf (e.node 2 q) * h (e.node 2 q) : ℝ) : ℂ)) (specSourceLaw τ α))
    (hz : (∫ q, ((specHalf (e.node 0 q) * g (e.node 0 q) : ℝ) : ℂ) *
      ((specHalf (e.node 1 q) * g (e.node 1 q) : ℝ) : ℂ) *
      ((specHalf (e.node 2 q) * h (e.node 2 q) : ℝ) : ℂ) ∂specSourceLaw τ α) = 0)

include hg hh hi hz

private theorem source_zero_joint :
    ∀ᵐ z ∂τ.prod ((specLineT.prod specLineV).prod (α.prod α)),
      z.2.1.1 ∈ Set.Ioo 0 140 →
      z.2.1.1 - 6*z.2.1.2 ∈ Set.Ioo 0 140 →
      z.2.1.1 + 6*z.2.1.2 ∈ Set.Ioo 0 140 →
      let q : specSource := (z.1, (z.2.1.2/1000, z.2.2.2), 1/4 + z.2.1.1/1000, z.2.2.1)
      g (e.node 0 q) * g (e.node 1 q) * h (e.node 2 q) = 0 := by
  let F (q : specSource) : ℝ :=
    (specHalf (e.node 0 q) * g (e.node 0 q)) *
    (specHalf (e.node 1 q) * g (e.node 1 q)) *
    (specHalf (e.node 2 q) * h (e.node 2 q))
  have hn (q : specSource) : 0 ≤ F q :=
    mul_nonneg (mul_nonneg (mul_nonneg (specHalf_bounds _).1 (hg _))
      (mul_nonneg (specHalf_bounds _).1 (hg _))) (mul_nonneg (specHalf_bounds _).1 (hh _))
  have he : ∀ᵐ q ∂specSourceLaw τ α, F q = 0 := spec_integral_real_zero F hn
    (by simpa only [F, Complex.ofReal_mul] using hi)
    (by simpa only [F, Complex.ofReal_mul] using hz)
  filter_upwards [spec_source_pull τ α he] with z hu ht hl hr
  let q : specSource := (z.1, (z.2.1.2/1000, z.2.2.2), 1/4 + z.2.1.1/1000, z.2.2.1)
  have h₀ : 0 < specHalf (e.node 0 q) := by
    apply e.node_half_positive
    change 1/4 + z.2.1.1/1000 - 6*(z.2.1.2/1000) ∈ Set.Ioo (1/4 : ℝ) (3/4)
    constructor <;> linarith [hl.1, hl.2]
  have h₁ : 0 < specHalf (e.node 1 q) := by
    apply e.node_half_positive
    change 1/4 + z.2.1.1/1000 + 6*(z.2.1.2/1000) ∈ Set.Ioo (1/4 : ℝ) (3/4)
    constructor <;> linarith [hr.1, hr.2]
  have h₂ : 0 < specHalf (e.node 2 q) := e.node_half_positive _ _ _ (spec_arch_interior _ ht)
  change F q = 0 at hu
  simpa only [F, mul_eq_zero, h₀.ne', h₁.ne', h₂.ne', false_or] using hu

theorem source_zero_nested :
    ∀ᵐ p ∂τ, ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 140),
      ∀ᵐ v ∂volume.restrict (Set.Ioo (1.05 : ℝ) 1.95),
      t - 6*v ∈ Set.Ioo 0 140 → t + 6*v ∈ Set.Ioo 0 140 → ∀ᵐ z ∂α.prod α,
      let q : specSource := (p, (v/1000, z.2), 1/4 + t/1000, z.1)
      g (e.node 0 q) * g (e.node 1 q) * h (e.node 2 q) = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod (e.source_zero_joint τ α g h hg hh hi hz)] with p hp
  have hw := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hp)
  filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with t hu ht
  filter_upwards [hu] with v hv hl hr
  filter_upwards [hv] with z he using he ht hl hr

/-- The order of the quantifiers and the three interior conditions are those of the
weighted window. The pointwise cutoff can be cancelled precisely on this region. -/
theorem source_zero [IsFiniteMeasure τ] :
    ∀ᵐ w ∂(volume.prod volume : Measure (ℝ × ℝ)),
      w.1 ∈ Set.Ioo 0 140 → w.2 ∈ Set.Ioo 1.05 1.95 →
      w.1 - 6*w.2 ∈ Set.Ioo 0 140 → w.1 + 6*w.2 ∈ Set.Ioo 0 140 →
      ∀ᵐ p ∂τ, ∀ᵐ z ∂α.prod α,
      let q : specSource := (p, (w.2/1000, z.2), 1/4 + w.1/1000, z.1)
      g (e.node 0 q) * g (e.node 1 q) * h (e.node 2 q) = 0 := by
  have hs := spec_swap_first (specLineT.prod specLineV) τ (α.prod α)
  have he := hs.quasiMeasurePreserving.ae (e.source_zero_joint τ α g h hg hh hi hz)
  have hw := Measure.ae_ae_of_ae_prod he
  unfold specLineT specLineV at hw
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)] at hw
  filter_upwards [hw] with w hu ht hv hl hr
  filter_upwards [Measure.ae_ae_of_ae_prod (hu ⟨ht, hv⟩)] with p hp
  filter_upwards [hp] with z hz using hz ht hl hr

end specEmbedding
end BilateralAnchor

open MeasureTheory Filter
open scoped ENNReal

namespace BilateralAnchor

noncomputable def specRoutes (p : specPair) :
    specResidueGroup × specResidueGroup × specResidueGroup :=
  (specRoute 0 p, specRoute 2 p, specRoute 1 p)

theorem specRoutes_continuous : Continuous specRoutes :=
  (specRoute_continuous 0).prodMk ((specRoute_continuous 2).prodMk (specRoute_continuous 1))

private theorem spec_routes_zero
    (α : Measure (ℕ → Solo)) [IsFiniteMeasure α] (τ : Measure specPair)
    (F G H : specResidueGroup → (ℕ → Solo) → ℝ)
    (hF : Measurable (fun p : specResidueGroup × (ℕ → Solo) => F p.1 p.2))
    (hG : Measurable (fun p : specResidueGroup × (ℕ → Solo) => G p.1 p.2))
    (hH : Measurable (fun p : specResidueGroup × (ℕ → Solo) => H p.1 p.2))
    (he : ∀ᵐ p ∂τ, ∀ᵐ z ∂α.prod α,
      F (specRoute 0 p) (z.1 - 6 • z.2) * H (specRoute 1 p) (z.1 + 6 • z.2) *
        G (specRoute 2 p) z.1 = 0) :
    ∀ᵐ r ∂τ.map specRoutes, ∃ a d c : ℕ → Solo, (∫⁻ z,
      ENNReal.ofReal (F r.1 (z.1 - 6 • z.2 + a)) *
      ENNReal.ofReal (G r.2.1 (z.1 + d)) *
      ENNReal.ofReal (H r.2.2 (z.1 + 6 • z.2 + c)) ∂α.prod α) = 0 := by
  let L (r : specResidueGroup × specResidueGroup × specResidueGroup)
      (z : (ℕ → Solo) × (ℕ → Solo)) : ℝ≥0∞ :=
    ENNReal.ofReal (F r.1 (z.1 - 6 • z.2)) *
    ENNReal.ofReal (G r.2.1 z.1) *
    ENNReal.ofReal (H r.2.2 (z.1 + 6 • z.2))
  have : BorelSpace specPair := by infer_instance
  have : SecondCountableTopology specPair := by infer_instance
  have : BorelSpace (specResidueGroup × specResidueGroup × specResidueGroup) := by infer_instance
  have hm : Measurable L.uncurry := by
    let Y := (specResidueGroup × specResidueGroup × specResidueGroup) ×
      ((ℕ → Solo) × (ℕ → Solo))
    have h₁ := (hF.comp (f := fun p : Y => (p.1.1, p.2.1 - 6 • p.2.2)) (by fun_prop)).ennreal_ofReal
    have h₂ := (hG.comp (f := fun p : Y => (p.1.2.1, p.2.1)) (by fun_prop)).ennreal_ofReal
    have h₃ := (hH.comp (f := fun p : Y => (p.1.2.2, p.2.1 + 6 • p.2.2)) (by fun_prop)).ennreal_ofReal
    exact (h₁.mul h₂).mul h₃
  have hL : Measurable (fun r => ∫⁻ z, L r z ∂α.prod α) := hm.lintegral_prod_right
  have hz : ∀ᵐ r ∂τ.map specRoutes, (∫⁻ z, L r z ∂α.prod α) = 0 := by
    refine (ae_map_iff specRoutes_continuous.measurable.aemeasurable
      (measurableSet_eq_fun hL measurable_const)).mpr ?_
    filter_upwards [he] with p hp
    apply (lintegral_eq_zero_iff (hm.comp (measurable_const.prodMk measurable_id))).mpr
    filter_upwards [hp] with z h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h <;> simp [Function.uncurry, L, h]
    · simp [Function.uncurry, L, h]
  filter_upwards [hz] with r hr
  exact ⟨0, 0, 0, by simpa only [L, add_zero] using hr⟩

namespace specEmbedding

variable {d : ℕ → specFrame} {hd : specSeq d} (e : specEmbedding d hd)

private theorem interior_integrable (τ : Measure specPair) (α : Measure (ℕ → Solo))
    [IsFiniteMeasure τ] [IsFiniteMeasure α] {m : ℝ} (g : Bool → specSpace → ℝ)
    (hg : ∀ b, Measurable (g b) ∧ ∀ z, 0 ≤ g b z ∧ g b z ≤ m) (b : Bool) :
    Integrable (fun q => specInterior (g b) (e.node 0 q) * specInterior (g b) (e.node 1 q) *
      specInterior (g (!b)) (e.node 2 q)) (specSourceLaw τ α) := by
  have : BorelSpace (ℕ → Solo) := by infer_instance
  have : SecondCountableTopology (ℕ → Solo) := by infer_instance
  have : BorelSpace specPair := by infer_instance
  have : SecondCountableTopology specPair := by infer_instance
  have : BorelSpace (ℝ × (ℕ → Solo)) := by infer_instance
  have : SecondCountableTopology (ℝ × (ℕ → Solo)) := by infer_instance
  have : BorelSpace ((ℝ × (ℕ → Solo)) × ℝ × (ℕ → Solo)) := by infer_instance
  have : BorelSpace specSource := by infer_instance
  have hu (j : Bool) (i : Fin 3) :
      Measurable (fun q => specInterior (g j) (e.node i q)) :=
    (Complex.continuous_ofReal.measurable.comp
      (specHalf_continuous.measurable.mul (hg j).1)).comp (e.node_continuous i).measurable
  have hb (j : Bool) (x : specSpace) : ‖specInterior (g j) x‖ ≤ m := by
    obtain ⟨hx, hx'⟩ := (hg j).2 x
    rw [specInterior, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (specHalf_bounds x).1 hx)]
    exact (mul_le_of_le_one_left hx (specHalf_bounds x).2).trans hx'
  refine Integrable.of_bound (((hu b 0).mul (hu b 1)).mul (hu (!b) 2)).aestronglyMeasurable
    (m * m * m) (ae_of_all _ fun q => ?_)
  have hm := (norm_nonneg _).trans (hb b (e.node 0 q))
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) hm) (hb _ _) (norm_nonneg _)
    (mul_nonneg hm hm)

theorem source_window (D : ResidueData specResidueGroup)
    (α : Measure (ℕ → Solo)) [IsProbabilityMeasure α] [α.IsAddHaarMeasure]
    (τ : Bool → Measure specPair) [∀ b, IsFiniteMeasure (τ b)]
    (hs : residueSampling D (fun b => (τ b).map specRoutes))
    (l : ℕ → ℕ → ℕ → ℝ)
    (hl : ∀ a b c, a+b+c ∈ Finset.Icc 1 10 → 0 ≤ l a b c ∧ l a b c ≤ Cost.boxBound a b c)
    (g : Bool → specSpace → ℝ)
    (hg : ∀ b, Measurable (g b) ∧ ∀ z, 0 ≤ g b z ∧ g b z ≤ Cost.signedMass l)
    (hf : ∀ b, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo (0 : ℝ) 140 →
      ∀ᵐ r ∂D.law b, 1 - Cost.loss l ≤ ∫ y, g b (e.point (1/4 + t/1000) r y) ∂α)
    (hz : ∀ b, (∫ q, specInterior (g b) (e.node 0 q) * specInterior (g b) (e.node 1 q) *
      specInterior (g (!b)) (e.node 2 q) ∂specSourceLaw (τ b) α) = 0) : False := by
  let f (b : Bool) (t : ℝ) (r : specResidueGroup) (x : ℕ → Solo) :=
    g b (e.point (1/4 + t/1000) r x)
  have hm (b : Bool) (t : ℝ) :
      Measurable (fun p : specResidueGroup × (ℕ → Solo) => f b t p.1 p.2) :=
    (hg b).1.comp (e.point_continuous.comp (f := fun p : specResidueGroup × (ℕ → Solo) =>
      (1/4 + t/1000, p.1, p.2)) (by fun_prop)).measurable
  refine no_weighted_window ℕ α hs l f ⟨hl, hm, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hf] with t ht h b
    filter_upwards [ht b h] with r hr
    exact ⟨spec_arch_integrable e α (g b) (hg b).1 _ (hg b).2 _ _,
      ae_of_all _ fun _ => (hg b).2 _, hr⟩
  · have he (b : Bool) := e.source_zero (τ b) α (g b) (g (!b))
      (fun z => ((hg b).2 z).1) (fun z => ((hg (!b)).2 z).1)
      (e.interior_integrable (τ b) α g hg b) (hz b)
    filter_upwards [ae_all_iff.mpr he] with w hw ht hv hl' hr b
    refine spec_routes_zero α (τ b) (f b (w.1 - 6*w.2)) (f (!b) w.1) (f b (w.1 + 6*w.2))
      (hm _ _) (hm _ _) (hm _ _) ?_
    filter_upwards [hw b ht hv hl' hr] with p hp
    filter_upwards [hp] with z hz'
    unfold f
    rw [show 1/4 + (w.1 - 6*w.2)/1000 = 1/4 + w.1/1000 - 6*(w.2/1000) by ring,
      show 1/4 + (w.1 + 6*w.2)/1000 = 1/4 + w.1/1000 + 6*(w.2/1000) by ring]
    exact hz'

end specEmbedding
end BilateralAnchor
