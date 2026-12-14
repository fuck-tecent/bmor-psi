import Conjectures.Erdos.P1017.Part024
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Kernel.Disintegration.Density

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- HalfGraphMultipartiteSupport
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.HalfGraphMultipartite
variable {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
  [MeasurableSingletonClass L] {μ : Measure Ω}
def sameAtom (R : Ω → L) (I : Set L) (x y : Ω) : Prop :=
  ∃ r ∈ I, R x = r ∧ R y = r
def atomicDustLabel (R : Ω → L) (I : Set L) (x : Ω) : I ⊕ Ω :=
  if h : R x ∈ I then Sum.inl ⟨R x, h⟩ else Sum.inr x
def collapsedLabel (R : Ω → L) (I : Set L) (x : Ω) : Option I :=
  if h : R x ∈ I then some ⟨R x, h⟩ else none
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem atomicDustLabel_eq_inl_iff (R : Ω → L) (I : Set L) (x : Ω) (r : I) :
    atomicDustLabel R I x = Sum.inl r ↔ R x = (r : L) := by
  classical
  by_cases hx : R x ∈ I
  · simp only [atomicDustLabel, hx, ↓reduceDIte, Sum.inl.injEq, Subtype.ext_iff]
  · simp only [atomicDustLabel, hx, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun he => hx (he.symm ▸ r.property)
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem atomicDustLabel_eq_inr_iff (R : Ω → L) (I : Set L) (x y : Ω) :
    atomicDustLabel R I x = Sum.inr y ↔ R x ∉ I ∧ x = y := by
  classical
  by_cases hx : R x ∈ I <;> simp [atomicDustLabel, hx]
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem collapsedLabel_eq_none_iff (R : Ω → L) (I : Set L) (x : Ω) :
    collapsedLabel R I x = none ↔ R x ∉ I := by
  classical
  by_cases hx : R x ∈ I <;> simp [collapsedLabel, hx]
theorem measurableSet_dust (R : Ω → L) (hR : Measurable R)
    (I : Set L) (hI : I.Countable) : MeasurableSet {x | R x ∉ I} :=
  (hR hI.measurableSet).compl
theorem measurable_atomicDustLabel (R : Ω → L) (hR : Measurable R)
    (I : Set L) (hI : I.Countable) : Measurable (atomicDustLabel R I) := by
  classical
  let s := {x | R x ∈ I}
  have hs : MeasurableSet s := hR hI.measurableSet
  have hr : Measurable (fun x : s => (⟨R x, x.property⟩ : I)) :=
    (hR.comp measurable_subtype_coe).subtype_mk
  have ha : Measurable (fun x : s => (Sum.inl (⟨R x, x.property⟩ : I) : I ⊕ Ω)) :=
    measurable_inl.comp hr
  have hd : Measurable (fun x : (sᶜ : Set Ω) => (Sum.inr (x : Ω) : I ⊕ Ω)) :=
    measurable_inr.comp measurable_subtype_coe
  convert ha.dite hd hs using 1
  funext x
  by_cases hx : R x ∈ I <;> simp only [atomicDustLabel, s, mem_ofPred_eq, hx, ↓reduceDIte]
theorem measurable_collapsedLabel (R : Ω → L) (hR : Measurable R)
    (I : Set L) (hI : I.Countable) :
    @Measurable Ω (Option I) _ ⊤ (collapsedLabel R I) := by
  classical
  let : MeasurableSpace (Option I) := ⊤
  have : Countable I := hI.to_subtype
  let s := {x | R x ∈ I}
  have hs : MeasurableSet s := hR hI.measurableSet
  have hr : Measurable (fun x : s => (⟨R x, x.property⟩ : I)) :=
    (hR.comp measurable_subtype_coe).subtype_mk
  have ha : Measurable (fun x : s => some (⟨R x, x.property⟩ : I)) :=
    (measurable_of_countable (some : I → Option I)).comp hr
  have hd : Measurable (fun _ : (sᶜ : Set Ω) => (none : Option I)) := measurable_const
  convert ha.dite hd hs using 1
  funext x
  by_cases hx : R x ∈ I <;> simp only [collapsedLabel, s, mem_ofPred_eq, hx, ↓reduceDIte]
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem sameAtom_iff_collapsedLabel (R : Ω → L) (I : Set L) (x y : Ω) :
    sameAtom R I x y ↔ collapsedLabel R I x = collapsedLabel R I y ∧
      collapsedLabel R I x ≠ none := by
  classical
  constructor
  · rintro ⟨r, hr, hx, hy⟩
    have hxI : R x ∈ I := hx.symm ▸ hr
    have hyI : R y ∈ I := hy.symm ▸ hr
    have he : (⟨R x, hxI⟩ : I) = ⟨R y, hyI⟩ := Subtype.ext (hx.trans hy.symm)
    simp only [collapsedLabel, hxI, hyI, ↓reduceDIte, he, ne_eq,
      reduceCtorEq, not_false_eq_true, and_self]
  · rintro ⟨heq, hne⟩
    by_cases hxI : R x ∈ I
    · by_cases hyI : R y ∈ I
      · have he : (⟨R x, hxI⟩ : I) = ⟨R y, hyI⟩ := by
          simpa only [collapsedLabel, hxI, hyI, ↓reduceDIte, Option.some.injEq] using heq
        exact ⟨R x, hxI, rfl, (congrArg Subtype.val he).symm⟩
      · simp only [collapsedLabel, hxI, hyI, ↓reduceDIte, reduceCtorEq] at heq
    · exact False.elim (hne (by simp only [collapsedLabel, hxI, ↓reduceDIte]))
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem collapsed_clique_condition_iff (R : Ω → L) (I : Set L) (x y : Ω) :
    (collapsedLabel R I x ≠ collapsedLabel R I y ∨ collapsedLabel R I x = none) ↔
      ¬sameAtom R I x y := by
  classical
  rw [sameAtom_iff_collapsedLabel]
  simp only [not_and_or, not_not]
omit [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem atomicDustLabel_eq_iff_of_ne (R : Ω → L) (I : Set L) {x y : Ω} (hxy : x ≠ y) :
    atomicDustLabel R I x = atomicDustLabel R I y ↔ sameAtom R I x y := by
  classical
  constructor
  · intro heq
    by_cases hxI : R x ∈ I
    · by_cases hyI : R y ∈ I
      · have he : (⟨R x, hxI⟩ : I) = ⟨R y, hyI⟩ := by
          simpa only [atomicDustLabel, hxI, hyI, ↓reduceDIte, Sum.inl.injEq] using heq
        exact ⟨R x, hxI, rfl, (congrArg Subtype.val he).symm⟩
      · simp only [atomicDustLabel, hxI, hyI, ↓reduceDIte, reduceCtorEq] at heq
    · by_cases hyI : R y ∈ I
      · simp only [atomicDustLabel, hxI, hyI, ↓reduceDIte, reduceCtorEq] at heq
      · exact False.elim (hxy (by
          simpa only [atomicDustLabel, hxI, hyI, ↓reduceDIte, Sum.inr.injEq] using heq))
  · rintro ⟨r, hr, hx, hy⟩
    have hxI : R x ∈ I := hx.symm ▸ hr
    have hyI : R y ∈ I := hy.symm ▸ hr
    have he : (⟨R x, hxI⟩ : I) = ⟨R y, hyI⟩ := Subtype.ext (hx.trans hy.symm)
    simp only [atomicDustLabel, hxI, hyI, ↓reduceDIte, he]
variable [IsFiniteMeasure μ]
theorem ae_sameAtom_adjacency_zero
    (G : Ω → Ω → ℝ) (R : Ω → L) (hR : Measurable R) (I : Set L) (hI : I.Countable)
    (hindependent : ∀ r ∈ I, ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod
      (μ.restrict {x | R x = r}), G p.1 p.2 = 0) :
    ∀ᵐ p ∂μ.prod μ, sameAtom R I p.1 p.2 → G p.1 p.2 = 0 := by
  have hcommon : ∀ᵐ p ∂μ.prod μ, ∀ r ∈ I,
      R p.1 = r → R p.2 = r → G p.1 p.2 = 0 := by
    apply (ae_ball_iff hI).mpr
    intro r hr
    have hmeas := hR (measurableSet_singleton r)
    have hi := hindependent r hr
    rw [Measure.prod_restrict] at hi
    filter_upwards [(ae_restrict_iff' (hmeas.prod hmeas)).mp hi] with p hp hx hy
    exact hp ⟨hx, hy⟩
  filter_upwards [hcommon] with p hp hsame
  obtain ⟨r, hr, hx, hy⟩ := hsame
  exact hp r hr hx hy
theorem ae_collapsed_support_on_set
    (K G : Ω → Ω → ℝ) (R : Ω → L) (hR : Measurable R) (I : Set L) (hI : I.Countable)
    (hindependent : ∀ r ∈ I, ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod
      (μ.restrict {x | R x = r}), G p.1 p.2 = 0)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (hsupport : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (Z : Set (Ω × Ω))
    (hzeroCover : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → sameAtom R I p.1 p.2 ∨ p ∈ Z)
    (T : Set Ω) (hnoZ : ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T), p ∉ Z) :
    ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T), G p.1 p.2 =
      if collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨ collapsedLabel R I p.1 = none
      then 1 else 0 := by
  have hle : (μ.restrict T).prod (μ.restrict T) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [ae_mono hle (ae_sameAtom_adjacency_zero G R hR I hI hindependent),
    ae_mono hle hK0, ae_mono hle hsupport, ae_mono hle hzeroCover, hnoZ]
    with p hi hk hs hz hn
  by_cases ha : sameAtom R I p.1 p.2
  · have hcond : ¬(collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨
        collapsedLabel R I p.1 = none) := fun h => (collapsed_clique_condition_iff R I _ _).mp h ha
    rw [ite_eq_right hcond]
    exact hi ha
  · have hne : K p.1 p.2 ≠ 0 := fun h => (hz h).elim ha hn
    have hpos : 0 < K p.1 p.2 := lt_of_le_of_ne hk hne.symm
    have hcond := (collapsed_clique_condition_iff R I p.1 p.2).mpr ha
    rw [ite_eq_left hcond, hs, ite_eq_left hpos]
theorem ae_coordinates_ne [MeasurableEq Ω] [NullSingletonClass μ] :
    ∀ᵐ p : Ω × Ω ∂μ.prod μ, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall (fun x => (μ.ae_ne x).mono (fun _ hy => hy.symm))
omit [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem ae_atomicDust_support_on_set [MeasurableEq Ω] [NullSingletonClass μ]
    (G : Ω → Ω → ℝ) (R : Ω → L) (I : Set L) (T : Set Ω)
    (hcollapsed : ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T), G p.1 p.2 =
      if collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨ collapsedLabel R I p.1 = none
      then 1 else 0) :
    ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T), G p.1 p.2 =
      if atomicDustLabel R I p.1 ≠ atomicDustLabel R I p.2 then 1 else 0 := by
  have hle : (μ.restrict T).prod (μ.restrict T) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  filter_upwards [hcollapsed, ae_mono hle (ae_coordinates_ne (μ := μ))] with p hp hne
  have hc : (collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨ collapsedLabel R I p.1 = none) ↔
      atomicDustLabel R I p.1 ≠ atomicDustLabel R I p.2 :=
    (collapsed_clique_condition_iff R I _ _).trans
      (not_congr (atomicDustLabel_eq_iff_of_ne R I hne)).symm
  simpa only [hc] using hp
theorem ae_no_outside_pairs_on_halves
    (Z : Set (Ω × Ω)) (H Lo N : Set Ω)
    (hH : MeasurableSet H) (hLo : MeasurableSet Lo) (hN : MeasurableSet N)
    (hHL : Disjoint H Lo) (hHN : Disjoint H N) (hLN : Disjoint Lo N)
    (hcross : ∀ᵐ p ∂μ.prod μ, p ∈ Z →
      (p.1 ∈ H ∧ p.2 ∈ Lo) ∨ (p.2 ∈ H ∧ p.1 ∈ Lo)) :
    (∀ᵐ p ∂(μ.restrict (H ∪ N)).prod (μ.restrict (H ∪ N)), p ∉ Z) ∧
      (∀ᵐ p ∂(μ.restrict (Lo ∪ N)).prod (μ.restrict (Lo ∪ N)), p ∉ Z) := by
  have hnotLo (x : Ω) (hx : x ∈ H ∪ N) : x ∉ Lo := by
    intro hy
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hHL hx hy
    · exact Set.disjoint_left.mp hLN hy hx
  have hnotH (x : Ω) (hx : x ∈ Lo ∪ N) : x ∉ H := by
    intro hy
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hHL hy hx
    · exact Set.disjoint_left.mp hHN hy hx
  constructor
  · have hle : (μ.restrict (H ∪ N)).prod (μ.restrict (H ∪ N)) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hle hcross,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hH.union hN)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (hH.union hN))] with p hp hx hy hz
    exact (hp hz).elim (fun h => hnotLo _ hy h.2) (fun h => hnotLo _ hx h.2)
  · have hle : (μ.restrict (Lo ∪ N)).prod (μ.restrict (Lo ∪ N)) ≤ μ.prod μ :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    filter_upwards [ae_mono hle hcross,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (hLo.union hN)),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (hLo.union hN))] with p hp hx hy hz
    exact (hp hz).elim (fun h => hnotH _ hx h.1) (fun h => hnotH _ hy h.1)
theorem ae_collapsed_support_on_halves
    (K G : Ω → Ω → ℝ) (R : Ω → L) (hR : Measurable R) (I : Set L) (hI : I.Countable)
    (hindependent : ∀ r ∈ I, ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod
      (μ.restrict {x | R x = r}), G p.1 p.2 = 0)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (hsupport : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (Z : Set (Ω × Ω))
    (hzeroCover : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → sameAtom R I p.1 p.2 ∨ p ∈ Z)
    (H Lo N : Set Ω) (hH : MeasurableSet H) (hLo : MeasurableSet Lo) (hN : MeasurableSet N)
    (hHL : Disjoint H Lo) (hHN : Disjoint H N) (hLN : Disjoint Lo N)
    (hcross : ∀ᵐ p ∂μ.prod μ, p ∈ Z →
      (p.1 ∈ H ∧ p.2 ∈ Lo) ∨ (p.2 ∈ H ∧ p.1 ∈ Lo)) :
    (∀ᵐ p ∂(μ.restrict (H ∪ N)).prod (μ.restrict (H ∪ N)), G p.1 p.2 =
      if collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨ collapsedLabel R I p.1 = none
      then 1 else 0) ∧
    (∀ᵐ p ∂(μ.restrict (Lo ∪ N)).prod (μ.restrict (Lo ∪ N)), G p.1 p.2 =
      if collapsedLabel R I p.1 ≠ collapsedLabel R I p.2 ∨ collapsedLabel R I p.1 = none
      then 1 else 0) := by
  obtain ⟨hh, hl⟩ := ae_no_outside_pairs_on_halves Z H Lo N hH hLo hN hHL hHN hLN hcross
  exact ⟨ae_collapsed_support_on_set K G R hR I hI hindependent hK0 hsupport Z hzeroCover _ hh,
    ae_collapsed_support_on_set K G R hR I hI hindependent hK0 hsupport Z hzeroCover _ hl⟩
theorem ae_atomicDust_support_on_halves [MeasurableEq Ω] [NullSingletonClass μ]
    (K G : Ω → Ω → ℝ) (R : Ω → L) (hR : Measurable R) (I : Set L) (hI : I.Countable)
    (hindependent : ∀ r ∈ I, ∀ᵐ p ∂(μ.restrict {x | R x = r}).prod
      (μ.restrict {x | R x = r}), G p.1 p.2 = 0)
    (hK0 : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (hsupport : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 = if 0 < K p.1 p.2 then 1 else 0)
    (Z : Set (Ω × Ω))
    (hzeroCover : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = 0 → sameAtom R I p.1 p.2 ∨ p ∈ Z)
    (H Lo N : Set Ω) (hH : MeasurableSet H) (hLo : MeasurableSet Lo) (hN : MeasurableSet N)
    (hHL : Disjoint H Lo) (hHN : Disjoint H N) (hLN : Disjoint Lo N)
    (hcross : ∀ᵐ p ∂μ.prod μ, p ∈ Z →
      (p.1 ∈ H ∧ p.2 ∈ Lo) ∨ (p.2 ∈ H ∧ p.1 ∈ Lo)) :
    (∀ᵐ p ∂(μ.restrict (H ∪ N)).prod (μ.restrict (H ∪ N)), G p.1 p.2 =
      if atomicDustLabel R I p.1 ≠ atomicDustLabel R I p.2 then 1 else 0) ∧
    (∀ᵐ p ∂(μ.restrict (Lo ∪ N)).prod (μ.restrict (Lo ∪ N)), G p.1 p.2 =
      if atomicDustLabel R I p.1 ≠ atomicDustLabel R I p.2 then 1 else 0) := by
  obtain ⟨hh, hl⟩ := ae_collapsed_support_on_halves K G R hR I hI hindependent hK0 hsupport
    Z hzeroCover H Lo N hH hLo hN hHL hHN hLN hcross
  exact ⟨ae_atomicDust_support_on_set G R I _ hh, ae_atomicDust_support_on_set G R I _ hl⟩
end Erdos1017.HalfGraphMultipartite
end
end
-- MultipartiteLawRestriction
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem weightedMeasure_ac_restrict_of_ae_zero (w : Ω → ℝ)
    (T : Set Ω) (hT : MeasurableSet T)
    (hzero : ∀ᵐ x ∂μ, x ∉ T → w x = 0) :
    weightedMeasure (μ := μ) w ≪ μ.restrict T := by
  classical
  have heq : (fun x => ENNReal.ofReal (w x)) =ᵐ[μ]
      T.indicator (fun x => ENNReal.ofReal (w x)) := by
    filter_upwards [hzero] with x hx
    by_cases hxT : x ∈ T
    · simp only [indicator_of_mem hxT]
    · simp only [indicator_of_notMem hxT, hx hxT, ENNReal.ofReal_zero]
  rw [weightedMeasure, withDensity_congr_ae heq, withDensity_indicator hT]
  exact withDensity_absolutelyContinuous _ _
variable [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
theorem ae_color_adjacency_of_restricted_moment
    (W : Model Ω μ) (T : Set Ω) (hν : ν ≪ μ.restrict T)
    (P : Ω × Ω → Prop) [DecidablePred P]
    (hmoment : ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T),
      W.moment CappedColor.adjacency p = if P p then 1 else 0) :
    ∀ᵐ p ∂ν.prod ν, ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔ P p := by
  filter_upwards [(hν.prod hν).ae_le hmoment] with p hp
  by_cases hP : P p
  · rw [ite_eq_left hP] at hp
    filter_upwards [ae_adjacency_one_of_moment_one W p hp] with z hz
    simp only [hz, hP]
  · rw [ite_eq_right hP] at hp
    filter_upwards [ae_adjacency_zero_of_moment_zero W p hp] with z hz
    simp only [hz, zero_ne_one, hP]
theorem fullFeasible_changeMeasure_of_restrict_ac
    (W : Model Ω μ) (hW : FullFeasible W) (T : Set Ω) (hν : ν ≪ μ.restrict T) :
    FullFeasible (W.changeMeasure (hν.trans Measure.absolutelyContinuous_restrict)) := by
  intro n
  exact feasible_changeMeasure W (hν.trans Measure.absolutelyContinuous_restrict) (hW n)
theorem objective_changeMeasure_le_benchmark_of_restricted_partition
    (W : Model Ω μ) (hW : FullFeasible W) (T : Set Ω) (hν : ν ≪ μ.restrict T)
    {ι : Type*} (π : Ω → ι)
    (hmoment : ∀ᵐ p ∂(μ.restrict T).prod (μ.restrict T),
      W.moment CappedColor.adjacency p = if π p.1 ≠ π p.2 then 1 else 0) :
    objective (W.changeMeasure (hν.trans Measure.absolutelyContinuous_restrict)) ≤
      benchmark (density (W.changeMeasure (hν.trans Measure.absolutelyContinuous_restrict))) := by
  classical
  exact objective_le_benchmark_of_partition_support _
    (fullFeasible_changeMeasure_of_restrict_ac W hW T hν) π
    (ae_color_adjacency_of_restricted_moment W T hν (fun p => π p.1 ≠ π p.2) hmoment)
end Erdos1017.CappedModel
end
end
-- SelectedMultipartiteHalves
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
local instance : MeasurableSpace (Lp ℝ 2 μ) := borel _
local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
namespace SelectedHighLowStructure
variable {W : Model Ω μ} {m : ℝ}
def half (S : SelectedHighLowStructure W m) (b : Bool) : Set Ω :=
  if b then S.H ∪ S.N else S.L ∪ S.N
def collapsedPartLabel (S : SelectedHighLowStructure W m) : Ω → Option S.I :=
  HalfGraphMultipartite.collapsedLabel S.ρ S.I
def atomicDustPartLabel (S : SelectedHighLowStructure W m) : Ω → S.I ⊕ Ω :=
  HalfGraphMultipartite.atomicDustLabel S.ρ S.I
omit [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
theorem measurableSet_half (S : SelectedHighLowStructure W m) (b : Bool) :
    MeasurableSet (S.half b) := by
  cases b
  · exact S.hpartition.2.1.union S.hpartition.2.2.1
  · exact S.hpartition.1.union S.hpartition.2.2.1
theorem measurable_collapsedPartLabel (S : SelectedHighLowStructure W m) :
    @Measurable Ω (Option S.I) _ ⊤ S.collapsedPartLabel :=
  HalfGraphMultipartite.measurable_collapsedLabel S.ρ S.hρ.measurable S.I S.hI
theorem measurable_atomicDustPartLabel (S : SelectedHighLowStructure W m) :
    Measurable S.atomicDustPartLabel :=
  HalfGraphMultipartite.measurable_atomicDustLabel S.ρ S.hρ.measurable S.I S.hI
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem ae_collapsed_half_support (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool) :
    ∀ᵐ p ∂(μ.restrict (S.half b)).prod (μ.restrict (S.half b)),
      W.moment CappedColor.adjacency p =
        if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
        then 1 else 0 := by
  have hcross : ∀ᵐ p ∂μ.prod μ, p ∈ actualZeroRelation W m S.ρ →
      (p.1 ∈ S.H ∧ p.2 ∈ S.L) ∨ (p.2 ∈ S.H ∧ p.1 ∈ S.L) :=
    S.hrelation.mono (fun _ hp hz => (hp hz).elim
      (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩))
  have hs := HalfGraphMultipartite.ae_collapsed_support_on_halves
    (shiftedKernel W m) (adjacencyKernel W) S.ρ S.hρ.measurable S.I S.hI
    (fun r hr => (S.hfibers r hr).2.2.1)
    (hW.moment_mem.mono (fun _ hp => hp.1)) (hW.strict_gap_structure hd hgap).strict_support
    (actualZeroRelation W m S.ρ) S.hcoverage S.H S.L S.N
    S.hpartition.1 S.hpartition.2.1 S.hpartition.2.2.1
    S.hpartition.2.2.2.2.1 S.hpartition.2.2.2.2.2.1 S.hpartition.2.2.2.2.2.2 hcross
  cases b
  · filter_upwards [hs.2] with p hp
    split_ifs at hp ⊢ <;> first | exact hp | contradiction
  · filter_upwards [hs.1] with p hp
    split_ifs at hp ⊢ <;> first | exact hp | contradiction
theorem ae_atomicDust_half_support (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool) :
    ∀ᵐ p ∂(μ.restrict (S.half b)).prod (μ.restrict (S.half b)),
      W.moment CappedColor.adjacency p =
        if S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2 then 1 else 0 := by
  have hcollapsed := S.ae_collapsed_half_support hW hd hgap b
  have hs := HalfGraphMultipartite.ae_atomicDust_support_on_set (μ := μ)
    (adjacencyKernel W) S.ρ S.I (S.half b)
    (by
      filter_upwards [hcollapsed] with p hp
      split_ifs at hp ⊢ <;> first | exact hp | contradiction)
  filter_upwards [hs] with p hp
  split_ifs at hp ⊢ <;> first | exact hp | contradiction
theorem ae_collapsed_color_support_of_half_ac (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hν : ν ≪ μ.restrict (S.half b)) :
    ∀ᵐ p ∂ν.prod ν, ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔
      S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none :=
  ae_color_adjacency_of_restricted_moment W (S.half b) hν _
    (S.ae_collapsed_half_support hW hd hgap b)
theorem ae_atomicDust_color_support_of_half_ac (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hν : ν ≪ μ.restrict (S.half b)) :
    ∀ᵐ p ∂ν.prod ν, ∀ᵐ z ∂W.kernel p, CappedColor.adjacency z = 1 ↔
      S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2 :=
  ae_color_adjacency_of_restricted_moment W (S.half b) hν _
    (S.ae_atomicDust_half_support hW hd hgap b)
theorem objective_changeMeasure_le_benchmark_of_half_ac (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hν : ν ≪ μ.restrict (S.half b)) :
    objective (W.changeMeasure (hν.trans Measure.absolutelyContinuous_restrict)) ≤
      benchmark (density (W.changeMeasure (hν.trans Measure.absolutelyContinuous_restrict))) :=
  objective_changeMeasure_le_benchmark_of_restricted_partition W hW.full (S.half b) hν
    S.atomicDustPartLabel (by
      filter_upwards [S.ae_atomicDust_half_support hW hd hgap b] with p hp
      split_ifs at hp ⊢ <;> exact hp)
theorem ae_collapsed_color_support_integrableReweight (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    (w : Ω → ℝ) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hw1 : (∫ x, w x ∂μ) = 1) (hzero : ∀ᵐ x ∂μ, x ∉ S.half b → w x = 0) :
    ∀ᵐ p ∂(weightedMeasure (μ := μ) w).prod (weightedMeasure (μ := μ) w),
      ∀ᵐ z ∂(integrableReweight W w hw hw0 hw1).kernel p, CappedColor.adjacency z = 1 ↔
        S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none := by
  let := weightedMeasure_probability hw hw0 hw1
  exact S.ae_collapsed_color_support_of_half_ac hW hd hgap b
    (weightedMeasure_ac_restrict_of_ae_zero w (S.half b) (S.measurableSet_half b) hzero)
theorem ae_atomicDust_color_support_integrableReweight (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    (w : Ω → ℝ) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hw1 : (∫ x, w x ∂μ) = 1) (hzero : ∀ᵐ x ∂μ, x ∉ S.half b → w x = 0) :
    ∀ᵐ p ∂(weightedMeasure (μ := μ) w).prod (weightedMeasure (μ := μ) w),
      ∀ᵐ z ∂(integrableReweight W w hw hw0 hw1).kernel p, CappedColor.adjacency z = 1 ↔
        S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2 := by
  let := weightedMeasure_probability hw hw0 hw1
  exact S.ae_atomicDust_color_support_of_half_ac hW hd hgap b
    (weightedMeasure_ac_restrict_of_ae_zero w (S.half b) (S.measurableSet_half b) hzero)
theorem objective_integrableReweight_le_benchmark_of_half (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (b : Bool)
    (w : Ω → ℝ) (hw : Integrable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hw1 : (∫ x, w x ∂μ) = 1) (hzero : ∀ᵐ x ∂μ, x ∉ S.half b → w x = 0) :
    objective (integrableReweight W w hw hw0 hw1) ≤
      benchmark (density (integrableReweight W w hw hw0 hw1)) := by
  let := weightedMeasure_probability hw hw0 hw1
  exact S.objective_changeMeasure_le_benchmark_of_half_ac hW hd hgap b
    (weightedMeasure_ac_restrict_of_ae_zero w (S.half b) (S.measurableSet_half b) hzero)
theorem high_low_mass_pos (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < μ S.H ∧ 0 < μ S.L := by
  have hcover (x : Ω) : x ∈ S.H ∨ x ∈ S.L ∨ x ∈ S.N := by
    have hx : x ∈ S.H ∪ S.L ∪ S.N := by rw [S.hpartition.2.2.2.1]; exact mem_univ x
    rcases hx with (hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hpos (b : Bool) : 0 < μ (if b then S.H else S.L) := by
    by_contra hnot
    have hnull : μ (if b then S.H else S.L) = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hconcentrated : ∀ᵐ x ∂μ, x ∈ S.half (!b) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
      have hc := hcover x
      cases b
      · change x ∉ S.L at hx
        exact hc.elim (fun h => Or.inl h) (fun h => h.elim (fun h => (hx h).elim) Or.inr)
      · change x ∉ S.H at hx
        exact hc.elim (fun h => (hx h).elim) (fun h => h)
    have hac : μ ≪ μ.restrict (S.half (!b)) := by
      rw [Measure.restrict_eq_self_of_ae_mem hconcentrated]
    have hbound := S.objective_changeMeasure_le_benchmark_of_half_ac hW hd hgap (!b) hac
    change objective W ≤ benchmark (density W) at hbound
    rw [hW.objective_eq, hW.density_eq] at hbound
    exact (not_le_of_gt hgap) hbound
  exact ⟨hpos true, hpos false⟩
end SelectedHighLowStructure
end Erdos1017.CappedModel
end
end
-- SelectedMissingFlowEndpoints
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
namespace SelectedHighLowStructure
variable {W : Model Ω μ} {m : ℝ}
def forwardEndpoint (S : SelectedHighLowStructure W m) :
    Model Ω (missingFlowEndpointLaw μ S.forwardFlow) :=
  missingFlowEndpoint W S.forwardFlow S.integrable_flows.1
    (Eventually.of_forall (fun p => (S.flows_nonnegative p).1))
    (Eventually.of_forall (fun x => (S.supply_le_one x).1))
def reverseEndpoint (S : SelectedHighLowStructure W m) :
    Model Ω (missingFlowEndpointLaw μ S.reverseFlow) :=
  missingFlowEndpoint W S.reverseFlow S.integrable_flows.2
    (Eventually.of_forall (fun p => (S.flows_nonnegative p).2))
    (Eventually.of_forall (fun x => (S.supply_le_one x).2))
theorem endpoint_probabilities (S : SelectedHighLowStructure W m) :
    IsProbabilityMeasure (missingFlowEndpointLaw μ S.forwardFlow) ∧
      IsProbabilityMeasure (missingFlowEndpointLaw μ S.reverseFlow) :=
  ⟨missingFlowEndpoint_probability S.forwardFlow S.integrable_flows.1
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).1))
      (Eventually.of_forall (fun x => (S.supply_le_one x).1)),
    missingFlowEndpoint_probability S.reverseFlow S.integrable_flows.2
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).2))
      (Eventually.of_forall (fun x => (S.supply_le_one x).2))⟩
theorem endpoints_fullFeasible (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m) :
    FullFeasible S.forwardEndpoint ∧ FullFeasible S.reverseEndpoint :=
  ⟨fullFeasible_missingFlowEndpoint W hW.full S.forwardFlow S.integrable_flows.1
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).1))
      (Eventually.of_forall (fun x => (S.supply_le_one x).1)),
    fullFeasible_missingFlowEndpoint W hW.full S.reverseFlow S.integrable_flows.2
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).2))
      (Eventually.of_forall (fun x => (S.supply_le_one x).2))⟩
theorem endpoint_laws_ac_halves (S : SelectedHighLowStructure W m) :
    missingFlowEndpointLaw μ S.forwardFlow ≪ μ.restrict (S.half true) ∧
      missingFlowEndpointLaw μ S.reverseFlow ≪ μ.restrict (S.half false) := by
  constructor
  · apply weightedMeasure_ac_restrict_of_ae_zero _ _ (S.measurableSet_half true)
    filter_upwards [S.endpoints_remove_sources.1] with x hx hnot
    have hcover : x ∈ S.H ∪ S.L ∪ S.N := by
      rw [S.hpartition.2.2.2.1]
      exact mem_univ x
    have hlow : x ∈ S.L := by
      rcases hcover with (hh | hl) | hn
      · exact False.elim (hnot (Or.inl hh))
      · exact hl
      · exact False.elim (hnot (Or.inr hn))
    simpa only [integrableTiltWeight, one_mul] using hx hlow
  · apply weightedMeasure_ac_restrict_of_ae_zero _ _ (S.measurableSet_half false)
    filter_upwards [S.endpoints_remove_sources.2] with x hx hnot
    have hcover : x ∈ S.H ∪ S.L ∪ S.N := by
      rw [S.hpartition.2.2.2.1]
      exact mem_univ x
    have hhigh : x ∈ S.H := by
      rcases hcover with (hh | hl) | hn
      · exact hh
      · exact False.elim (hnot (Or.inl hl))
      · exact False.elim (hnot (Or.inr hn))
    simpa only [integrableTiltWeight, one_mul] using hx hhigh
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
theorem endpoint_partition_support (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∀ᵐ p ∂(missingFlowEndpointLaw μ S.forwardFlow).prod
      (missingFlowEndpointLaw μ S.forwardFlow), ∀ᵐ z ∂W.kernel p,
      CappedColor.adjacency z = 1 ↔ S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2) ∧
    (∀ᵐ p ∂(missingFlowEndpointLaw μ S.reverseFlow).prod
      (missingFlowEndpointLaw μ S.reverseFlow), ∀ᵐ z ∂W.kernel p,
      CappedColor.adjacency z = 1 ↔ S.atomicDustPartLabel p.1 ≠ S.atomicDustPartLabel p.2) := by
  let := S.endpoint_probabilities.1
  let := S.endpoint_probabilities.2
  exact ⟨S.ae_atomicDust_color_support_of_half_ac hW hd hgap true S.endpoint_laws_ac_halves.1,
    S.ae_atomicDust_color_support_of_half_ac hW hd hgap false S.endpoint_laws_ac_halves.2⟩
theorem endpoint_collapsed_support (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    (∀ᵐ p ∂(missingFlowEndpointLaw μ S.forwardFlow).prod
      (missingFlowEndpointLaw μ S.forwardFlow), S.forwardEndpoint.moment CappedColor.adjacency p =
      if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
      then 1 else 0) ∧
    (∀ᵐ p ∂(missingFlowEndpointLaw μ S.reverseFlow).prod
      (missingFlowEndpointLaw μ S.reverseFlow), S.reverseEndpoint.moment CappedColor.adjacency p =
      if S.collapsedPartLabel p.1 ≠ S.collapsedPartLabel p.2 ∨ S.collapsedPartLabel p.1 = none
      then 1 else 0) := by
  let := S.endpoint_probabilities.1
  let := S.endpoint_probabilities.2
  exact ⟨(S.endpoint_laws_ac_halves.1.prod S.endpoint_laws_ac_halves.1).ae_le
      (S.ae_collapsed_half_support hW hd hgap true),
    (S.endpoint_laws_ac_halves.2.prod S.endpoint_laws_ac_halves.2).ae_le
      (S.ae_collapsed_half_support hW hd hgap false)⟩
theorem endpoint_benchmark_bounds (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    objective S.forwardEndpoint ≤ benchmark (density S.forwardEndpoint) ∧
      objective S.reverseEndpoint ≤ benchmark (density S.reverseEndpoint) := by
  let := S.endpoint_probabilities.1
  let := S.endpoint_probabilities.2
  exact ⟨objective_le_benchmark_of_partition_support _ (S.endpoints_fullFeasible hW).1
      S.atomicDustPartLabel (S.endpoint_partition_support hW hd hgap).1,
    objective_le_benchmark_of_partition_support _ (S.endpoints_fullFeasible hW).2
      S.atomicDustPartLabel (S.endpoint_partition_support hW hd hgap).2⟩
theorem endpoint_densities_strict (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    d < density S.forwardEndpoint ∧ density S.reverseEndpoint < d := by
  have hpos := S.high_low_mass_pos hW hd hgap
  have hmassF : 0 < ∫ p, S.forwardFlow p ∂μ.prod μ := by
    rw [S.integral_flows.1]
    exact ENNReal.toReal_pos hpos.2.ne' (measure_ne_top μ _)
  have hmassR : 0 < ∫ p, S.reverseFlow p ∂μ.prod μ := by
    rw [S.integral_flows.2]
    exact ENNReal.toReal_pos hpos.1.ne' (measure_ne_top μ _)
  exact ⟨hW.forward_missing_flow_endpoint_density_gt_of_partition_support hd hgap
      S.forwardFlow S.integrable_flows.1
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).1)) hmassF
      (Eventually.of_forall (fun x => (S.supply_le_one x).1)) S.forward_support
      S.atomicDustPartLabel (S.endpoint_partition_support hW hd hgap).1,
    hW.reverse_missing_flow_endpoint_density_lt_of_partition_support hd hgap
      S.reverseFlow S.integrable_flows.2
      (Eventually.of_forall (fun p => (S.flows_nonnegative p).2)) hmassR
      (Eventually.of_forall (fun x => (S.supply_le_one x).2)) S.reverse_support
      S.atomicDustPartLabel (S.endpoint_partition_support hW hd hgap).2⟩
end SelectedHighLowStructure
theorem FullStationaryClass.exists_selected_full_flow_endpoints
    [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
    {d c m : ℝ} {W : Model Ω μ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hmin : ∀ (V : Model Ω μ) (n : ℝ), FullStationaryClass d c V n → m ≤ n)
    (hmax : ∀ U : Model Ω μ, FullStationaryClass d c U m →
      stationaryEnergy U m ≤ stationaryEnergy W m) :
    ∃ S : SelectedHighLowStructure W m,
      FullFeasible S.forwardEndpoint ∧ FullFeasible S.reverseEndpoint ∧
      d < density S.forwardEndpoint ∧ density S.reverseEndpoint < d ∧
      0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ S.forwardFlow) ∧
      0 ≤ KernelOperator.kernelEnergy (μ := μ) (shiftedKernel W m)
        (MissingFlow.direction μ S.reverseFlow) := by
  obtain ⟨S⟩ := hW.exists_selected_high_low_structure hd hgap hmin hmax
  exact ⟨S, (S.endpoints_fullFeasible hW).1, (S.endpoints_fullFeasible hW).2,
    (S.endpoint_densities_strict hW hd hgap).1, (S.endpoint_densities_strict hW hd hgap).2,
    (S.energies_nonnegative hW hd hgap).1, (S.energies_nonnegative hW hd hgap).2⟩
end Erdos1017.CappedModel
end
end
-- MultipartiteComponentRealization
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Function
namespace Erdos1017.MultipartiteComponentRealization
abbrev Label := MultipartiteCountableMeasure.Label
local instance componentRealizationLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def mass (q : Ω → Label) (i : Label) : ℝ := μ.real (q ⁻¹' {i})
def anchor (q : Ω → Label) : ℝ := mass (μ := μ) q (.inl none)
def heads (q : Ω → Label) (i : ℕ) : ℝ := mass (μ := μ) q (.inl (some i)) / anchor (μ := μ) q
def dust (q : Ω → Label) : ℝ := mass (μ := μ) q (.inr ()) / anchor (μ := μ) q
omit [IsProbabilityMeasure μ] in
theorem mass_nonneg (q : Ω → Label) (i : Label) : 0 ≤ mass (μ := μ) q i :=
  ENNReal.toReal_nonneg
omit [IsProbabilityMeasure μ] in
theorem heads_cube (q : Ω → Label) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q) :
    ∀ i, 0 ≤ heads (μ := μ) q i ∧ heads (μ := μ) q i ≤ 1 := by
  intro i
  change 0 ≤ mass (μ := μ) q (.inl (some i)) / anchor (μ := μ) q ∧
    mass (μ := μ) q (.inl (some i)) / anchor (μ := μ) q ≤ 1
  exact ⟨div_nonneg (mass_nonneg q _) ha.le, (div_le_one ha).mpr (hmax i)⟩
theorem heads_summable (q : Ω → Label) (hq : Measurable q) : Summable (heads (μ := μ) q) := by
  unfold heads mass
  apply Summable.div_const
  exact summable_measure_toReal
    (fun i : ℕ => hq (measurableSet_singleton (Sum.inl (some i) : Label)))
    (fun i j hij => Set.disjoint_left.mpr (fun x hx hy => by
      have he : (Sum.inl (some i) : Label) = .inl (some j) := hx.symm.trans hy
      exact hij (by simpa using he)))
omit [IsProbabilityMeasure μ] in
theorem dust_nonneg (q : Ω → Label) (ha : 0 ≤ anchor (μ := μ) q) : 0 ≤ dust (μ := μ) q := by
  unfold dust
  exact div_nonneg (mass_nonneg q _) ha
def componentLaw (q : Ω → Label) (i : Label) : Measure Ω :=
  if μ (q ⁻¹' {i}) = 0 then μ else ProbabilityTheory.cond μ (q ⁻¹' {i})
instance componentLaw_probability (q : Ω → Label) (i : Label) :
    IsProbabilityMeasure (componentLaw (μ := μ) q i) := by
  classical
  unfold componentLaw
  split_ifs with hi
  · infer_instance
  · exact cond_isProbabilityMeasure hi
omit [IsProbabilityMeasure μ] in
theorem componentLaw_absolutelyContinuous (q : Ω → Label) (i : Label) :
    componentLaw (μ := μ) q i ≪ μ := by
  classical
  unfold componentLaw
  split_ifs
  · exact Measure.absolutelyContinuous_rfl
  · exact cond_absolutelyContinuous
theorem mass_smul_componentLaw (q : Ω → Label) (i : Label) :
    μ (q ⁻¹' {i}) • componentLaw (μ := μ) q i = μ.restrict (q ⁻¹' {i}) := by
  classical
  by_cases hi : μ (q ⁻¹' {i}) = 0
  · simp only [componentLaw, hi, ↓reduceIte, zero_smul]
    exact (Measure.restrict_eq_zero.mpr hi).symm
  · rw [componentLaw, ite_eq_right hi, ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel hi (measure_ne_top _ _), one_smul]
def taggedMeasure (q : Ω → Label) : Measure (Label × unitInterval) :=
  Measure.sum (fun i => μ (q ⁻¹' {i}) •
    MultipartiteCountableMeasure.component (volume : Measure unitInterval) i)
omit [IsProbabilityMeasure μ] in
theorem sum_restrict_fibers (q : Ω → Label) (hq : Measurable q) :
    Measure.sum (fun i : Label => μ.restrict (q ⁻¹' {i})) = μ := by
  have hdisj : Pairwise (Disjoint on fun i : Label => q ⁻¹' {i}) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun x hx hy => hij (hx.symm.trans hy))
  have hcover : (⋃ i : Label, q ⁻¹' {i}) = univ := by ext x; simp
  rw [← Measure.restrict_iUnion hdisj (fun i => hq (measurableSet_singleton i)),
    hcover, Measure.restrict_univ]
private theorem tsum_labels (f : Label → ℝ≥0∞) :
    ∑' i, f i = f (.inl none) + f (.inr ()) + ∑' i, f (.inl (some i)) := by
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  have ho : (∑' i : Option ℕ, f (.inl i)) =
      (∑' i, f (.inl (some i))) + f (.inl none) := by
    rw [← (Equiv.optionEquivSumPUnit.{0, 0} ℕ).symm.tsum_eq]
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    simp
  rw [ho]
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  ac_rfl
theorem taggedMeasure_eq_smul_vertexMeasure (q : Ω → Label)
    (ha : 0 < anchor (μ := μ) q) :
    taggedMeasure (μ := μ) q = ENNReal.ofReal (anchor (μ := μ) q) •
      MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q) := by
  have hm (i : Label) : ENNReal.ofReal (anchor (μ := μ) q) *
      ENNReal.ofReal (mass (μ := μ) q i / anchor (μ := μ) q) = μ (q ⁻¹' {i}) := by
    rw [← ENNReal.ofReal_mul ha.le, mul_div_cancel₀ _ (ne_of_gt ha)]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  ext E hE
  simp only [taggedMeasure, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  rw [tsum_labels]
  simp only [MultipartiteCountableMeasure.vertexMeasure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE,
    MultipartiteCountableMeasure.headMeasure]
  rw [mul_add, mul_add, ← ENNReal.tsum_mul_left]
  have hanchor : μ (q ⁻¹' {Sum.inl none}) = ENNReal.ofReal (anchor (μ := μ) q) := by
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hanchor]
  congr 1
  · simp only [dust]
    rw [← mul_assoc, hm]
  · apply tsum_congr
    intro i
    simp only [heads]
    rw [← mul_assoc, hm]
variable [StandardBorelSpace Ω]
theorem exists_sampler (q : Ω → Label) (hq : Measurable q) :
    ∃ h : Label × unitInterval → Ω, MeasurePreserving h (taggedMeasure (μ := μ) q) μ ∧
      ∀ᵐ z ∂taggedMeasure (μ := μ) q, q (h z) = z.1 := by
  classical
  let : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hmaps (i : Label) : ∃ f : unitInterval → Ω, Measurable f ∧
      (volume : Measure unitInterval).map f = componentLaw (μ := μ) q i :=
    Measure.exists_measurable_map_eq _
  choose f hf hmap using hmaps
  let h : Label × unitInterval → Ω := fun z => f z.1 z.2
  have hh : Measurable h := measurable_from_prod_countable_right hf
  have hcomponent (i : Label) :
      (MultipartiteCountableMeasure.component (volume : Measure unitInterval) i).map h =
        componentLaw (μ := μ) q i := by
    have ht : Measurable (fun u : unitInterval => (i, u)) :=
      measurable_const.prodMk measurable_id
    rw [MultipartiteCountableMeasure.component, Measure.map_map hh ht]
    exact hmap i
  have hpush : (taggedMeasure (μ := μ) q).map h = μ := by
    rw [taggedMeasure, Measure.map_sum hh.aemeasurable]
    simp_rw [Measure.map_smul _ hh.aemeasurable, hcomponent, mass_smul_componentLaw]
    exact sum_restrict_fibers q hq
  refine ⟨h, ⟨hh, hpush⟩, ?_⟩
  rw [taggedMeasure, Measure.ae_sum_iff]
  intro i
  by_cases hi : μ (q ⁻¹' {i}) = 0
  · simp [hi]
  have hmem : ∀ᵐ x ∂componentLaw (μ := μ) q i, q x = i := by
    rw [componentLaw, ite_eq_right hi]
    have hac : ProbabilityTheory.cond μ (q ⁻¹' {i}) ≪ μ.restrict (q ⁻¹' {i}) :=
      Measure.smul_absolutelyContinuous
    exact hac.ae_le (ae_restrict_mem (hq (measurableSet_singleton i)))
  have hfmem : ∀ᵐ u ∂(volume : Measure unitInterval), q (f i u) = i := by
    have h : MeasurePreserving (f i) (volume : Measure unitInterval) (componentLaw (μ := μ) q i) :=
      ⟨hf i, hmap i⟩
    exact h.quasiMeasurePreserving.ae hmem
  have htag : ∀ᵐ z ∂MultipartiteCountableMeasure.component (volume : Measure unitInterval) i,
      q (h z) = z.1 := by
    apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hq.comp hh) measurable_fst)).mpr
    exact hfmem
  exact (Measure.smul_absolutelyContinuous (c := μ (q ⁻¹' {i}))).ae_le htag
theorem exists_normalized_sampler (q : Ω → Label) (hq : Measurable q)
    (ha : 0 < anchor (μ := μ) q) :
    ∃ h : Label × unitInterval → Ω, Measurable h ∧
      (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q)).map h =
          (ENNReal.ofReal (anchor (μ := μ) q))⁻¹ • μ ∧
      ∀ᵐ z ∂MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q), q (h z) = z.1 := by
  obtain ⟨h, hh, hlabels⟩ := exists_sampler (μ := μ) q hq
  have hc : ENNReal.ofReal (anchor (μ := μ) q) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hpush : ENNReal.ofReal (anchor (μ := μ) q) •
      (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q)).map h = μ := by
    rw [← Measure.map_smul _ hh.measurable.aemeasurable,
      ← taggedMeasure_eq_smul_vertexMeasure q ha]
    exact hh.map_eq
  have hraw := congrArg (fun ν : Measure Ω =>
    (ENNReal.ofReal (anchor (μ := μ) q))⁻¹ • ν) hpush
  rw [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul] at hraw
  refine ⟨h, hh.measurable, hraw, ?_⟩
  rw [taggedMeasure_eq_smul_vertexMeasure q ha] at hlabels
  exact (Measure.absolutelyContinuous_smul hc).ae_le hlabels
theorem normalized_mass (q : Ω → Label) (hq : Measurable q)
    (ha : 0 < anchor (μ := μ) q) :
    1 + dust (μ := μ) q + ∑' i, heads (μ := μ) q i = 1 / anchor (μ := μ) q := by
  obtain ⟨h, hh, hpush, _⟩ := exists_normalized_sampler q hq ha
  calc
    1 + dust (μ := μ) q + ∑' i, heads (μ := μ) q i =
        (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
          (heads (μ := μ) q) (dust (μ := μ) q)).real univ :=
      (MultipartiteCountableMeasure.vertexMeasure_mass _ _
        (fun i => div_nonneg (mass_nonneg q _) ha.le) (heads_summable q hq) _
        (dust_nonneg q ha.le)).symm
    _ = ((MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
          (heads (μ := μ) q) (dust (μ := μ) q)).map h).real univ := by
      simp [measureReal_def, Measure.map_apply hh]
    _ = 1 / anchor (μ := μ) q := by
      rw [hpush]
      simp [measureReal_def, Measure.smul_apply, ENNReal.toReal_inv, ha.le, one_div]
end Erdos1017.MultipartiteComponentRealization
end
end
-- MultipartiteComponentDemand
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.MultipartiteComponentRealization
local instance componentDemandLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
def partitionEdges (q : Ω → Label) : Set (Ω × Ω) :=
  {p | q p.1 ≠ q p.2 ∨ q p.1 = .inr ()}
omit [IsProbabilityMeasure μ] in
theorem partitionEdges_measurable (q : Ω → Label) (hq : Measurable q) :
    MeasurableSet (partitionEdges q) :=
  (measurableSet_eq_fun (hq.comp measurable_fst) (hq.comp measurable_snd)).compl.union
    ((hq.comp measurable_fst) (measurableSet_singleton (Sum.inr () : Label)))
variable [MeasurableEq Ω] [NullSingletonClass μ]
theorem map_graphDemand (q : Ω → Label) (hq : Measurable q)
    (h : Label × unitInterval → Ω) (hh : Measurable h)
    (hpush : (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
      (heads (μ := μ) q) (dust (μ := μ) q)).map h =
        (ENNReal.ofReal (anchor (μ := μ) q))⁻¹ • μ)
    (hlabels : ∀ᵐ z ∂MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
      (heads (μ := μ) q) (dust (μ := μ) q), q (h z) = z.1) :
    (PhysicalPrimal.graphDemand
      (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q)) MultipartiteCountableMeasure.edgeSet).map
          (Prod.map h h) =
      ((ENNReal.ofReal (anchor (μ := μ) q))⁻¹ *
        (ENNReal.ofReal (anchor (μ := μ) q))⁻¹) •
          PhysicalPrimal.graphDemand μ (partitionEdges q) := by
  let ρ := MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
    (heads (μ := μ) q) (dust (μ := μ) q)
  have : IsFiniteMeasure ρ :=
    MultipartiteCountableMeasure.vertexMeasure_finite _ _ (heads_summable q hq) _
  have hpair : (ρ.prod ρ).map (Prod.map h h) =
      ((ENNReal.ofReal (anchor (μ := μ) q))⁻¹ *
        (ENNReal.ofReal (anchor (μ := μ) q))⁻¹) • μ.prod μ := by
    rw [← Measure.map_prod_map ρ ρ hh hh]
    change ((MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
      (heads (μ := μ) q) (dust (μ := μ) q)).map h).prod
      ((MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
        (heads (μ := μ) q) (dust (μ := μ) q)).map h) = _
    rw [hpush, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hqm : QuasiMeasurePreserving (Prod.map h h) (ρ.prod ρ) (μ.prod μ) := by
    refine ⟨(hh.prodMap hh).aemeasurable, ?_⟩
    rw [hpair]
    exact Measure.smul_absolutelyContinuous
  have hneq : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    have hnull := PhysicalCellLift.product_diagonal_null μ
    simpa only [ae_iff, Set.diagonal, not_not] using hnull
  have he : MultipartiteCountableMeasure.edgeSet =ᵐ[ρ.prod ρ]
      (Prod.map h h) ⁻¹' partitionEdges q := by
    filter_upwards [hqm.ae hneq, Measure.quasiMeasurePreserving_fst.ae hlabels,
      Measure.quasiMeasurePreserving_snd.ae hlabels] with p hn hl hr
    have hp : p.1 ≠ p.2 := fun heq => hn (congrArg h heq)

    simp only [MultipartiteCountableMeasure.edgeSet, PhysicalCellLift.edgeSet,
      PhysicalCellLift.Adj, partitionEdges, mem_preimage, mem_ofPred_eq, Finset.mem_singleton]
    change (p.1 ≠ p.2 ∧ (p.1.1 ≠ p.2.1 ∨ p.1.1 = .inr ())) ↔
      (q (h p.1) ≠ q (h p.2) ∨ q (h p.1) = .inr ())
    rw [hl, hr]
    exact and_iff_right hp
  change ((ρ.prod ρ).restrict MultipartiteCountableMeasure.edgeSet).map (Prod.map h h) = _
  rw [Measure.restrict_congr_set he, ← Measure.restrict_map (hh.prodMap hh)
    (partitionEdges_measurable q hq), hpair, Measure.restrict_smul]
  rfl
variable [StandardBorelSpace Ω]
theorem partition_mass_eq_own_profile (q : Ω → Label) (hq : Measurable q)
    (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q) :
    (PhysicalPrimal.graphDemand μ (partitionEdges q)).real univ / 2 =
      (anchor (μ := μ) q) ^ 2 *
        ((dust (μ := μ) q + ∑' i, heads (μ := μ) q i) +
          ((dust (μ := μ) q + ∑' i, heads (μ := μ) q i) ^ 2 -
            ∑' i, (heads (μ := μ) q i) ^ 2) / 2) := by
  obtain ⟨h, hh, hpush, hlabels⟩ := exists_normalized_sampler q hq ha
  have hp := heads_cube q ha hmax
  have hsum := heads_summable (μ := μ) q hq
  have hsquares : Summable (fun i => (heads (μ := μ) q i) ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => by
      nlinarith [mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)]) hsum
  have hmap := map_graphDemand q hq h hh hpush hlabels
  have hmass :
      (PhysicalPrimal.graphDemand
        (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
          (heads (μ := μ) q) (dust (μ := μ) q))
        MultipartiteCountableMeasure.edgeSet).real univ =
      (1 / (anchor (μ := μ) q) ^ 2) *
        (PhysicalPrimal.graphDemand μ (partitionEdges q)).real univ := by
    calc
      _ = ((PhysicalPrimal.graphDemand
          (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
            (heads (μ := μ) q) (dust (μ := μ) q))
          MultipartiteCountableMeasure.edgeSet).map (Prod.map h h)).real univ := by
        simp [measureReal_def, Measure.map_apply (hh.prodMap hh)]
      _ = _ := by
        rw [hmap]
        simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]
        ring
  calc
    _ = (anchor (μ := μ) q) ^ 2 *
        ((PhysicalPrimal.graphDemand
          (MultipartiteCountableMeasure.vertexMeasure (volume : Measure unitInterval)
            (heads (μ := μ) q) (dust (μ := μ) q))
          MultipartiteCountableMeasure.edgeSet).real univ / 2) := by
      rw [hmass]
      field_simp
    _ = _ := congrArg (fun x : ℝ => (anchor (μ := μ) q) ^ 2 * x)
      (MultipartiteCountableMeasure.graphDemand_mass (volume : Measure unitInterval)
        (heads (μ := μ) q) (fun i => (hp i).1) hsum hsquares
        (dust (μ := μ) q) (dust_nonneg q ha.le))
end Erdos1017.MultipartiteComponentRealization
end
end
-- MultipartiteRawPhysicalUpper
section
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Erdos1017.MultipartiteCountableDual
theorem prefix_dust_value_le_value (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : Summable p) (s : ℝ) (n : ℕ) :
    MultipartiteDust.value (fun i : Fin n => p i.val) s ≤ value p s := by
  obtain ⟨D, hD, hvalue⟩ := MultipartiteDust.exists_value_eq (fun i : Fin n => p i.val) s
  rw [hvalue, ← objective_extendZero D p s]
  apply le_csSup
  · exact (feasible_isCompact.image_of_continuousOn
      ((objective_continuousOn p hp hsum s).mono Set.inter_subset_left)).bddAbove
  · exact ⟨extendZero D, extendZero_feasible hD, rfl⟩
end Erdos1017.MultipartiteCountableDual
namespace Erdos1017.MultipartiteCountableMeasure
local instance rawPhysicalLabelMeasurable : MeasurableSpace Label := ⊤
local instance rawPhysicalFiniteHeadMeasurable (n : ℕ) : MeasurableSpace (Option (Fin n)) := ⊤
local instance rawPhysicalFiniteDustMeasurable (n : ℕ) : MeasurableSpace (DustCommonRealization.Label n) := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
theorem exists_raw_prefix_partition (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : PhysicalPrimal.Laws (Label × Ω), (∀ k, IsFiniteMeasure (ρ k)) ∧
      PhysicalPrimal.Feasible (fun a b => (a, b) ∈ edgeSet)
        (PhysicalPrimal.graphDemand (prefixMeasure ν p s n) edgeSet) ρ ∧
      PhysicalPrimal.cost ρ < MultipartiteDust.value (fun i : Fin n => p i.val) s + ε := by
  obtain ⟨ρ, hfinite, hρ, hcost⟩ := DustCommonRealization.exists_unrestricted_near_value
    (fun i : Fin n => p i.val) (fun i => hp i.val) s hs ν ε hε
  let (k : ℕ) : IsFiniteMeasure (ρ k) := hfinite k
  refine ⟨PhysicalPrimal.mapLaws (embedVertex n) ρ,
    fun k => PhysicalPrimal.mapLaws_finite _ _ k, ?_, ?_⟩
  · have h := PhysicalPrimal.mapLaws_feasible (embedVertex_measurable n) ρ _
      (fun a b => (a, b) ∈ edgeSet) _ hρ edgeSet_measurable
      (fun a b hab => (embedVertex_adj n a b).mpr hab)
    have hmap := map_finite_graphDemand ν p s n
    dsimp only [PhysicalPrimal.graphDemand] at hmap
    rw [hmap] at h
    exact h
  · rw [PhysicalPrimal.cost_mapLaws (embedVertex_measurable n)]
    exact hcost
theorem exists_partition_near_countable_value (ν : Measure Ω) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : PhysicalPrimal.Laws (Label × Ω), (∀ k, IsFiniteMeasure (ρ k)) ∧
      PhysicalPrimal.Feasible (fun a b => (a, b) ∈ edgeSet)
        (PhysicalPrimal.graphDemand (vertexMeasure ν p s) edgeSet) ρ ∧
      PhysicalPrimal.cost ρ < MultipartiteCountableDual.value p s + ε := by
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).1
  let η := vertexMeasure ν p s
  have hlimit : Tendsto (fun n => η.real Set.univ * (tailMeasure ν p n).real Set.univ)
      atTop (𝓝 0) := by
    simpa using (tailMeasure_mass_tendsto_zero ν p hp0 hsum).const_mul (η.real Set.univ)
  obtain ⟨n, hn⟩ := (hlimit.eventually_lt_const (show (0 : ℝ) < ε / 2 by linarith)).exists
  obtain ⟨ρ, hfinite, hρ, hcost⟩ := exists_raw_prefix_partition ν p hp s hs n (ε / 2) (by linarith)
  let (k : ℕ) : IsFiniteMeasure (ρ k) := hfinite k
  have := prefixMeasure_finite ν p hsum s n
  have := tailMeasure_finite ν p hsum n
  have : IsFiniteMeasure (PhysicalPrimal.tailDemand
      (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet) := by
    unfold PhysicalPrimal.tailDemand
    infer_instance
  have hrepair := PhysicalPrimal.pairRepair_graph (prefixMeasure ν p s n) (tailMeasure ν p n)
    edgeSet edgeSet_measurable edgeSet_swap ρ hρ
  have hmass : (prefixMeasure ν p s n).real Set.univ + (tailMeasure ν p n).real Set.univ =
      η.real Set.univ := by
    rw [prefixMeasure_mass ν p hp0 s hs, tailMeasure_mass ν p hp0 hsum n,
      vertexMeasure_mass ν p hp0 hsum s hs]
    ring
  rw [hmass] at hrepair
  refine ⟨PhysicalPrimal.pairRepair ρ (PhysicalPrimal.tailDemand
    (prefixMeasure ν p s n) (tailMeasure ν p n) edgeSet),
    fun k => PhysicalPrimal.pairRepair_finite ρ _ k, ?_, ?_⟩
  · rw [vertexMeasure_eq_prefix_add_tail ν p s n]
    exact hrepair.1
  · have hv := MultipartiteCountableDual.prefix_dust_value_le_value p hp0 hsum s n
    linarith [hrepair.2]
end Erdos1017.MultipartiteCountableMeasure
end
end
-- PhysicalPartitionAverages
section
noncomputable section
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ENNReal
namespace Erdos1017.PhysicalPartitionAverages
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
omit mΩ in
theorem eq_of_label_eq {ι : Type*} [MeasurableSpace ι] {f : Ω → ℝ} {q : Ω → ι}
    (hf : Measurable[(inferInstance : MeasurableSpace ι).comap q] f)
    {x y : Ω} (hxy : q x = q y) : f x = f y := by
  obtain ⟨s, hs, heq⟩ := hf (measurableSet_singleton (f x))
  have hx : x ∈ q ⁻¹' s := by
    rw [heq]
    simp
  have hy : y ∈ q ⁻¹' s := by simpa only [mem_preimage, ← hxy] using hx
  rw [heq] at hy
  exact (Set.mem_singleton_iff.mp hy).symm
theorem fiberAverage_eq_condExp {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (q : Ω → ι) (hq : Measurable q) {f : Ω → ℝ} (hf : Integrable f μ)
    (x : Ω) (hx : μ (q ⁻¹' {q x}) ≠ 0) :
    (⨍ y in q ⁻¹' {q x}, f y ∂μ) =
      (μ[f | (inferInstance : MeasurableSpace ι).comap q]) x := by
  let m := (inferInstance : MeasurableSpace ι).comap q
  have hm : m ≤ mΩ := hq.comap_le
  have hs : MeasurableSet[m] (q ⁻¹' {q x}) := comap_measurable q (measurableSet_singleton _)
  have hconst : ∀ y ∈ q ⁻¹' {q x}, (μ[f | m]) y = (μ[f | m]) x := by
    intro y hy
    exact eq_of_label_eq stronglyMeasurable_condExp.measurable hy
  have heq := setIntegral_condExp hm hf hs
  have hi : (∫ y in q ⁻¹' {q x}, (μ[f | m]) y ∂μ) =
      μ.real (q ⁻¹' {q x}) * (μ[f | m]) x := by
    rw [setIntegral_congr_fun (hm _ hs) hconst, setIntegral_const, smul_eq_mul]
  rw [setAverage_eq, ← heq, hi]
  have hreal : μ.real (q ⁻¹' {q x}) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top _ _⟩
  simp only [smul_eq_mul]
  exact inv_mul_cancel_left₀ hreal _
theorem ae_positive_fiber {ι : Type*} [Finite ι] (μ : Measure Ω) (q : Ω → ι) :
    ∀ᵐ x ∂μ, μ (q ⁻¹' {q x}) ≠ 0 := by
  have h : ∀ i : ι, ∀ᵐ x ∂μ, μ (q ⁻¹' {i}) = 0 → q x ≠ i := by
    intro i
    by_cases hi : μ (q ⁻¹' {i}) = 0
    · have hnot : ∀ᵐ x ∂μ, x ∉ q ⁻¹' {i} := by
        rw [ae_iff]
        simpa only [Set.preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_not] using hi
      filter_upwards [hnot] with x hx _
      simpa using hx
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact fun hzero => hx (q x) hzero rfl
section Partitions
variable [CountablyGenerated Ω]
abbrev Cell (Ω : Type*) [MeasurableSpace Ω] [CountablyGenerated Ω] (n : ℕ) :=
  countablePartition Ω n
instance cellMeasurableSpace (n : ℕ) : MeasurableSpace (Cell Ω n) := ⊤
instance cellMeasurableSingletonClass (n : ℕ) : MeasurableSingletonClass (Cell Ω n) :=
  ⟨fun _ => trivial⟩
def cellIndex (n : ℕ) (x : Ω) : Cell Ω n :=
  ⟨countablePartitionSet n x, countablePartitionSet_mem n x⟩
theorem measurable_cellIndex (n : ℕ) : Measurable (cellIndex (Ω := Ω) n) :=
  (measurable_countablePartitionSet_subtype n ⊤).mono (countableFiltration Ω |>.le n) le_rfl
theorem cellIndex_comap (n : ℕ) :
    (⊤ : MeasurableSpace (Cell Ω n)).comap (cellIndex n) = countableFiltration Ω n := by
  apply le_antisymm
  · exact (measurable_countablePartitionSet_subtype n ⊤).comap_le
  · apply generateFrom_le
    intro s hs
    have heq : cellIndex n ⁻¹' {⟨s, hs⟩} = s := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, cellIndex, Subtype.mk.injEq]
      exact countablePartitionSet_eq_iff x hs
    rw [← heq]
    exact comap_measurable (cellIndex n) (measurableSet_singleton _)
theorem ae_positive_cells (μ : Measure Ω) :
    ∀ᵐ x ∂μ, ∀ n, μ (countablePartitionSet n x) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [ae_positive_fiber μ (cellIndex (Ω := Ω) n)] with x hx
  have heq : cellIndex n ⁻¹' {cellIndex n x} = countablePartitionSet n x := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, cellIndex, Subtype.mk.injEq]
    exact countablePartitionSet_eq_iff y (countablePartitionSet_mem n x)
  rwa [heq] at hx
def pairFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Ω × Ω)) where
  seq n := (countableFiltration Ω n).prod (countableFiltration Ω n)
  mono' i j hij := by
    dsimp only [MeasurableSpace.prod]
    exact sup_le_sup (comap_mono (countableFiltration Ω |>.mono hij))
      (comap_mono (countableFiltration Ω |>.mono hij))
  le' n := by
    dsimp only [MeasurableSpace.prod]
    exact sup_le_sup (comap_mono (countableFiltration Ω |>.le n))
      (comap_mono (countableFiltration Ω |>.le n))
theorem iSup_pairFiltration :
    ⨆ n, pairFiltration (Ω := Ω) n = (inferInstance : MeasurableSpace (Ω × Ω)) := by
  change (⨆ n, ((countableFiltration Ω n).comap Prod.fst) ⊔
    ((countableFiltration Ω n).comap Prod.snd)) = _
  rw [iSup_sup_eq, ← MeasurableSpace.comap_iSup, ← MeasurableSpace.comap_iSup, iSup_countableFiltration]
  rfl
def cellAverage (μ : Measure Ω) (n : ℕ) (f : Ω × Ω → ℝ) (z : Ω × Ω) : ℝ :=
  ⨍ w in countablePartitionSet n z.1 ×ˢ countablePartitionSet n z.2, f w ∂μ.prod μ
theorem cellAverage_ae_eq_condExp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) {f : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ)) :
    cellAverage μ n f =ᵐ[μ.prod μ] (μ.prod μ)[f | pairFiltration n] := by
  let q : Ω × Ω → Cell Ω n × Cell Ω n := fun z => (cellIndex n z.1, cellIndex n z.2)
  have hq : Measurable q := ((measurable_cellIndex n).comp measurable_fst).prodMk
    ((measurable_cellIndex n).comp measurable_snd)
  have hcomap : (inferInstance : MeasurableSpace (Cell Ω n × Cell Ω n)).comap q =
      pairFiltration (Ω := Ω) n := by
    change ((⊤ : MeasurableSpace (Cell Ω n)).prod ⊤).comap
      (Prod.map (cellIndex n) (cellIndex n)) = _
    rw [MeasurableSpace.comap_prodMap, cellIndex_comap]
    rfl
  have hfiber (z : Ω × Ω) : q ⁻¹' {q z} =
      countablePartitionSet n z.1 ×ˢ countablePartitionSet n z.2 := by
    ext w
    simp only [q, mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_prod,
      cellIndex, Subtype.mk.injEq]
    rw [countablePartitionSet_eq_iff _ (countablePartitionSet_mem n z.1),
      countablePartitionSet_eq_iff _ (countablePartitionSet_mem n z.2)]
  filter_upwards [ae_positive_fiber (μ.prod μ) q] with z hz
  have heq := fiberAverage_eq_condExp (μ.prod μ) q hq hf z hz
  rw [hcomap, hfiber] at heq
  exact heq
theorem ae_tendsto_cellAverage (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ)) (hfm : StronglyMeasurable f) :
    ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => cellAverage μ n f z) atTop (nhds (f z)) := by
  have hmeas : StronglyMeasurable[⨆ n, pairFiltration (Ω := Ω) n] f := by
    rw [iSup_pairFiltration]
    exact hfm
  have ht := hf.tendsto_ae_condExp (ℱ := pairFiltration (Ω := Ω)) hmeas
  have heq : ∀ᵐ z ∂μ.prod μ, ∀ n, cellAverage μ n f z =
      ((μ.prod μ)[f | pairFiltration n]) z :=
    ae_all_iff.mpr (fun n => cellAverage_ae_eq_condExp μ n hf)
  filter_upwards [ht, heq] with z hz heq
  simpa only [heq] using hz
end Partitions
end Erdos1017.PhysicalPartitionAverages
end
end
-- PhysicalCliqueRepresentative
section
noncomputable section
open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalCliqueRepresentative
variable {Ω : Type*} [MeasurableSpace Ω]
def cellLaw (μ : Measure Ω) (s : Set Ω) : Measure Ω := (μ s)⁻¹ • μ.restrict s
theorem cellLaw_probability (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    (hs : μ s ≠ 0) : IsProbabilityMeasure (cellLaw μ s) := by
  constructor
  simp only [cellLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hs (measure_ne_top _ _)
theorem cellLaw_absolutelyContinuous (μ : Measure Ω) (s : Set Ω) : cellLaw μ s ≪ μ :=
  Measure.absolutelyContinuous_restrict.smul_left _
theorem pi_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∀ {n : ℕ} (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, ν i ≪ μ) → Measure.pi ν ≪ Measure.pi (fun _ : Fin n => μ) := by
  intro n
  induction n with
  | zero =>
    intro ν _ hν
    rw [Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i),
      Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i)]
  | succ n ih =>
    intro ν _ hν
    have htail := ih (fun i => ν i.succ) (fun i => hν i.succ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm
    have h := e.measurableEmbedding.absolutelyContinuous_map ((hν 0).prod htail)
    have hbase := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hsample := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← hbase.map_eq, ← hsample.map_eq]
    exact h
theorem integral_cellLaw_prod (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s t : Set Ω) (hs0 : μ s ≠ 0) (ht0 : μ t ≠ 0) (f : Ω × Ω → ℝ) :
    (∫ z, f z ∂(cellLaw μ s).prod (cellLaw μ t)) = ⨍ z in s ×ˢ t, f z ∂μ.prod μ := by
  unfold cellLaw average
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
  simp only [Measure.restrict_apply_univ, Measure.prod_prod]
  rw [ENNReal.mul_inv (Or.inl hs0) (Or.inr ht0)]
def edgeIndicator (G : Ω × Ω → Bool) (z : Ω × Ω) : ℝ := if G z then 1 else 0
theorem measurable_edgeIndicator {G : Ω × Ω → Bool} (hG : Measurable G) :
    Measurable (edgeIndicator G) :=
  (measurable_of_countable (fun b : Bool => if b then (1 : ℝ) else 0)).comp hG
omit [MeasurableSpace Ω] in
theorem edgeIndicator_bounds (G : Ω × Ω → Bool) (z : Ω × Ω) :
    edgeIndicator G z ∈ Icc (0 : ℝ) 1 := by
  unfold edgeIndicator
  split <;> norm_num
def Clique (G : Ω × Ω → Bool) {n : ℕ} (v : Fin n → Ω) : Prop :=
  ∀ i j, i ≠ j → G (v i, v j) = true
def missingPairs (G : Ω × Ω → Bool) {n : ℕ} (v : Fin n → Ω) : ℝ :=
  ∑ ij : PhysicalPrimal.PairIndex n, (1 - edgeIndicator G (v ij.val.1, v ij.val.2))
omit [MeasurableSpace Ω] in
theorem missingPairs_nonneg (G : Ω × Ω → Bool) {n : ℕ} (v : Fin n → Ω) :
    0 ≤ missingPairs G v := by
  unfold missingPairs
  exact Finset.sum_nonneg (fun ij _ => sub_nonneg.mpr (edgeIndicator_bounds G _).2)
omit [MeasurableSpace Ω] in
theorem one_le_missingPairs_of_not_clique (G : Ω × Ω → Bool) {n : ℕ}
    (v : Fin n → Ω) (hv : ¬Clique G v) : 1 ≤ missingPairs G v := by
  classical
  simp only [Clique, not_forall] at hv
  obtain ⟨i, j, hij, hG⟩ := hv
  have hfalse : G (v i, v j) = false := Bool.eq_false_iff.mpr hG
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset (PhysicalPrimal.PairIndex n)))
    (f := fun ij => 1 - edgeIndicator G (v ij.val.1, v ij.val.2))
    (fun ij _ => sub_nonneg.mpr (edgeIndicator_bounds G _).2)
    (Finset.mem_univ (⟨(i, j), hij⟩ : PhysicalPrimal.PairIndex n))
  simpa only [missingPairs, edgeIndicator, hfalse, Bool.false_eq_true, ↓reduceIte, sub_zero] using hle
omit [MeasurableSpace Ω] in
theorem charge_le_missing_penalty (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hY : ∀ z, |Y z| ≤ b) {n : ℕ}
    (v : Fin n → Ω) (hclique : Clique G v → PhysicalPrimal.charge Y v ≤ 1) :
    PhysicalPrimal.charge Y v ≤ 1 +
      ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1) * missingPairs G v := by
  have hcharge : PhysicalPrimal.charge Y v ≤
      (Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b := by
    have hsum : (∑ ij : PhysicalPrimal.PairIndex n, Y (v ij.val.1, v ij.val.2)) ≤
        (Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (PhysicalPrimal.PairIndex n)))
        (f := fun ij => Y (v ij.val.1, v ij.val.2)) (g := fun _ => b)
        (fun ij _ => (le_abs_self _).trans (hY _))
    unfold PhysicalPrimal.charge
    have hnonneg : 0 ≤ (Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b := by positivity
    linarith
  by_cases hv : Clique G v
  · have hprod := mul_nonneg
      (show 0 ≤ (Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1 by positivity)
      (missingPairs_nonneg G v)
    linarith [hclique hv]
  · have hmissing := one_le_missingPairs_of_not_clique G v hv
    have hprod := mul_nonneg
      (show 0 ≤ (Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1 by positivity)
      (show 0 ≤ missingPairs G v - 1 by linarith)
    linarith
theorem integrable_of_bounded (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (b : ℝ) (hbound : ∀ x, |f x| ≤ b) :
    Integrable f ν := by
  apply Integrable.of_bound hf.aestronglyMeasurable b
  exact Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hbound x)
theorem integral_pair_coordinates {n : ℕ} (ν : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] {f : Ω × Ω → ℝ} (hf : Measurable f)
    (ij : PhysicalPrimal.PairIndex n) :
    (∫ v, f (v ij.val.1, v ij.val.2) ∂Measure.pi ν) =
      ∫ z, f z ∂(ν ij.val.1).prod (ν ij.val.2) := by
  have hmap := PhysicalCellLift.pair_map ν ij.val.1 ij.val.2 ij.prop
  rw [← hmap]
  exact (integral_map ((measurable_pi_apply _).prodMk
    (measurable_pi_apply _)).aemeasurable hf.aestronglyMeasurable).symm
theorem integral_charge_pi {n : ℕ} (ν : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] {Y : Ω × Ω → ℝ} (hY : Measurable Y)
    (b : ℝ) (hbound : ∀ z, |Y z| ≤ b) :
    (∫ v, PhysicalPrimal.charge Y v ∂Measure.pi ν) =
      (∑ ij : PhysicalPrimal.PairIndex n, ∫ z, Y z ∂(ν ij.val.1).prod (ν ij.val.2)) / 2 := by
  have hint (ij : PhysicalPrimal.PairIndex n) :
      Integrable (fun v : Fin n → Ω => Y (v ij.val.1, v ij.val.2)) (Measure.pi ν) :=
    integrable_of_bounded _ (hY.comp ((measurable_pi_apply _).prodMk
      (measurable_pi_apply _))) b (fun v => hbound _)
  unfold PhysicalPrimal.charge
  rw [integral_div, integral_finsetSum _ (fun ij _ => hint ij)]
  congr 1
  exact Finset.sum_congr rfl (fun ij _ => integral_pair_coordinates ν hY ij)
theorem integral_missingPairs_pi {n : ℕ} (ν : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (ν i)] {G : Ω × Ω → Bool} (hG : Measurable G) :
    (∫ v, missingPairs G v ∂Measure.pi ν) =
      ∑ ij : PhysicalPrimal.PairIndex n,
        (1 - ∫ z, edgeIndicator G z ∂(ν ij.val.1).prod (ν ij.val.2)) := by
  have hbound (z : Ω × Ω) : |edgeIndicator G z| ≤ 1 := by
    rw [abs_of_nonneg (edgeIndicator_bounds G z).1]
    exact (edgeIndicator_bounds G z).2
  have hint (ij : PhysicalPrimal.PairIndex n) :
      Integrable (fun v : Fin n → Ω => edgeIndicator G (v ij.val.1, v ij.val.2)) (Measure.pi ν) :=
    integrable_of_bounded _ ((measurable_edgeIndicator hG).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) 1 (fun v => hbound _)
  unfold missingPairs
  have hshift (ij : PhysicalPrimal.PairIndex n) :
      Integrable (fun v : Fin n → Ω => 1 - edgeIndicator G (v ij.val.1, v ij.val.2))
        (Measure.pi ν) := (integrable_const 1).sub (hint ij)
  rw [integral_finsetSum _ (fun ij _ => hshift ij)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_sub (integrable_const 1) (hint ij), integral_pair_coordinates ν (measurable_edgeIndicator hG)]
  simp
section PartitionSampling
variable [CountablyGenerated Ω]
theorem cell_average_charge_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    {n : ℕ} (htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (v : Fin n → Ω) (m : ℕ)
    (hcell : ∀ i, μ (countablePartitionSet m (v i)) ≠ 0) :
    (∑ ij : PhysicalPrimal.PairIndex n,
      PhysicalPartitionAverages.cellAverage μ m Y (v ij.val.1, v ij.val.2)) / 2 ≤
      1 + ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1) *
        ∑ ij : PhysicalPrimal.PairIndex n,
          (1 - PhysicalPartitionAverages.cellAverage μ m (edgeIndicator G)
            (v ij.val.1, v ij.val.2)) := by
  let ν : Fin n → Measure Ω := fun i => cellLaw μ (countablePartitionSet m (v i))
  have hν (i : Fin n) : IsProbabilityMeasure (ν i) := cellLaw_probability μ _ (hcell i)
  have hac : Measure.pi ν ≪ Measure.pi (fun _ : Fin n => μ) :=
    pi_absolutelyContinuous μ ν (fun i => cellLaw_absolutelyContinuous μ _)
  have hpoint : ∀ᵐ w ∂Measure.pi ν, PhysicalPrimal.charge Y w ≤ 1 +
      ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1) * missingPairs G w := by
    filter_upwards [hac.ae_le htest] with w hw
    exact charge_le_missing_penalty G Y b hb hbound w hw
  have hYint : Integrable (PhysicalPrimal.charge Y) (Measure.pi ν) := by
    unfold PhysicalPrimal.charge
    apply Integrable.div_const
    apply integrable_finsetSum
    intro ij _
    exact integrable_of_bounded _ (hY.comp ((measurable_pi_apply _).prodMk
      (measurable_pi_apply _))) b (fun _ => hbound _)
  have hmissing : Integrable (missingPairs G) (Measure.pi ν) := by
    unfold missingPairs
    apply integrable_finsetSum
    intro ij _
    apply (integrable_const 1).sub
    apply integrable_of_bounded _ ((measurable_edgeIndicator hG).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) 1
    intro w
    change |edgeIndicator G (w ij.val.1, w ij.val.2)| ≤ 1
    rw [abs_of_nonneg (edgeIndicator_bounds G _).1]
    exact (edgeIndicator_bounds G _).2
  have hle := integral_mono_ae hYint ((integrable_const 1).add
    (hmissing.const_mul _)) hpoint
  dsimp only [Pi.add_apply] at hle
  rw [integral_add (integrable_const 1) (hmissing.const_mul _),
    integral_const_mul, integral_charge_pi ν hY b hbound, integral_missingPairs_pi ν hG] at hle
  have havg (f : Ω × Ω → ℝ) (ij : PhysicalPrimal.PairIndex n) :
      (∫ z, f z ∂(ν ij.val.1).prod (ν ij.val.2)) =
        PhysicalPartitionAverages.cellAverage μ m f (v ij.val.1, v ij.val.2) :=
    integral_cellLaw_prod μ _ _ (hcell _) (hcell _) f
  simp_rw [havg] at hle
  simpa using hle
def PairRegular (μ : Measure Ω) (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ)
    (z : Ω × Ω) : Prop :=
  (∀ m, μ (countablePartitionSet m z.1) ≠ 0) ∧
    (∀ m, μ (countablePartitionSet m z.2) ≠ 0) ∧
    Tendsto (fun m => PhysicalPartitionAverages.cellAverage μ m (edgeIndicator G) z)
      atTop (nhds (edgeIndicator G z)) ∧
    Tendsto (fun m => PhysicalPartitionAverages.cellAverage μ m Y z) atTop (nhds (Y z))
theorem ae_pairRegular (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hbound : ∀ z, |Y z| ≤ b) : ∀ᵐ z ∂μ.prod μ, PairRegular μ G Y z := by
  have hpos := PhysicalPartitionAverages.ae_positive_cells μ
  have hfst : ∀ᵐ z ∂μ.prod μ, ∀ m, μ (countablePartitionSet m z.1) ≠ 0 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hpos
  have hsnd : ∀ᵐ z ∂μ.prod μ, ∀ m, μ (countablePartitionSet m z.2) ≠ 0 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hpos
  have hGbound (z : Ω × Ω) : |edgeIndicator G z| ≤ 1 := by
    rw [abs_of_nonneg (edgeIndicator_bounds G z).1]
    exact (edgeIndicator_bounds G z).2
  have hg := PhysicalPartitionAverages.ae_tendsto_cellAverage μ
    (integrable_of_bounded _ (measurable_edgeIndicator hG) 1 hGbound)
    (measurable_edgeIndicator hG).stronglyMeasurable
  have hy := PhysicalPartitionAverages.ae_tendsto_cellAverage μ
    (integrable_of_bounded _ hY b hbound) hY.stronglyMeasurable
  filter_upwards [hfst, hsnd, hg, hy] with z hz1 hz2 hzg hzy
  exact ⟨hz1, hz2, hzg, hzy⟩
theorem charge_le_of_pairRegular (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (n : ℕ) (v : Fin n → Ω) (hv : Clique G v)
    (hregular : ∀ i j, i ≠ j → PairRegular μ G Y (v i, v j)) :
    PhysicalPrimal.charge Y v ≤ 1 := by
  classical
  by_cases hn : 2 ≤ n
  · have hcell (m : ℕ) (i : Fin n) : μ (countablePartitionSet m (v i)) ≠ 0 := by
      by_cases hi : i = ⟨0, by omega⟩
      · exact (hregular i ⟨1, by omega⟩ (by
          intro heq
          have hval := congrArg Fin.val heq
          rw [hi] at hval
          norm_num at hval)).1 m
      · exact (hregular i ⟨0, by omega⟩ hi).1 m
    have hleft : Tendsto (fun m =>
        (∑ ij : PhysicalPrimal.PairIndex n,
          PhysicalPartitionAverages.cellAverage μ m Y (v ij.val.1, v ij.val.2)) / 2)
        atTop (nhds (PhysicalPrimal.charge Y v)) := by
      exact (tendsto_finsetSum Finset.univ (fun ij _ =>
        (hregular ij.val.1 ij.val.2 ij.prop).2.2.2)).div_const 2
    have hdeficit (ij : PhysicalPrimal.PairIndex n) :
        Tendsto (fun m => 1 - PhysicalPartitionAverages.cellAverage μ m (edgeIndicator G)
          (v ij.val.1, v ij.val.2)) atTop (nhds (0 : ℝ)) := by
      have ht := (hregular ij.val.1 ij.val.2 ij.prop).2.2.1
      have heq : edgeIndicator G (v ij.val.1, v ij.val.2) = 1 := by
        simp only [edgeIndicator, hv _ _ ij.prop, ↓reduceIte]
      rw [heq] at ht
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub ht
    have hsum := tendsto_finsetSum Finset.univ (fun ij _ => hdeficit ij)
    have hright : Tendsto (fun m => 1 +
        ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * b + 1) *
          ∑ ij : PhysicalPrimal.PairIndex n,
            (1 - PhysicalPartitionAverages.cellAverage μ m (edgeIndicator G)
              (v ij.val.1, v ij.val.2))) atTop (nhds (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)
    exact le_of_tendsto_of_tendsto hleft hright (Filter.Eventually.of_forall
      (fun m => cell_average_charge_bound μ hG hY b hb hbound (htest n hn) v m (hcell m)))
  · have hpair : IsEmpty (PhysicalPrimal.PairIndex n) := ⟨fun ij => by
      apply ij.prop
      apply Fin.ext
      have hi := ij.val.1.isLt
      have hj := ij.val.2.isLt
      omega⟩
    simp [PhysicalPrimal.charge]
theorem exists_common_pair_null [MeasurableEq Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1) :
    ∃ Z : Set (Ω × Ω), MeasurableSet Z ∧ (μ.prod μ) Z = 0 ∧
      (∀ z, z ∈ Z ↔ z.swap ∈ Z) ∧ diagonal Ω ⊆ Z ∧
      ∀ n (v : Fin n → Ω), Clique G v →
        (∀ i j, i ≠ j → (v i, v j) ∉ Z) → PhysicalPrimal.charge Y v ≤ 1 := by
  let B := toMeasurable (μ.prod μ) {z | ¬PairRegular μ G Y z}
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : (μ.prod μ) B = 0 := by
    rw [measure_toMeasurable]
    exact (ae_iff.mp (ae_pairRegular μ hG hY b hbound))
  let Z := (B ∪ Prod.swap ⁻¹' B) ∪ diagonal Ω
  have hZ : MeasurableSet Z := (hB.union (hB.preimage measurable_swap)).union measurableSet_diagonal
  have hswap0 : (μ.prod μ) (Prod.swap ⁻¹' B) = 0 := by
    rw [← Measure.map_apply measurable_swap hB, Measure.prod_swap]
    exact hB0
  have hZ0 : (μ.prod μ) Z = 0 :=
    measure_union_null (measure_union_null hB0 hswap0) (PhysicalCellLift.product_diagonal_null μ)
  refine ⟨Z, hZ, hZ0, ?_, ?_, ?_⟩
  · intro z
    simp only [Z, mem_union, mem_preimage, Prod.swap_swap, mem_diagonal_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
  · exact subset_union_right
  · intro n v hv havoid
    apply charge_le_of_pairRegular μ hG hY b hb hbound htest n v hv
    intro i j hij
    by_contra hbad
    apply havoid i j hij
    apply Or.inl
    apply Or.inl
    exact subset_toMeasurable (μ.prod μ) _ hbad
def removeExceptionEdges (G : Ω × Ω → Bool) (Z : Set (Ω × Ω)) (z : Ω × Ω) : Bool := by
  classical
  exact if z ∈ Z then false else G z
def removeExceptionColor (Y : Ω × Ω → ℝ) (Z : Set (Ω × Ω)) (z : Ω × Ω) : ℝ := by
  classical
  exact if z ∈ Z then 0 else Y z
theorem exists_everywhere_representative [MeasurableEq Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (hGsym : ∀ z, G z.swap = G z) (hYsym : ∀ z, Y z.swap = Y z)
    (hsupport : ∀ z, G z = false → Y z = 0)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1) :
    ∃ (G' : Ω × Ω → Bool) (Y' : Ω × Ω → ℝ),
      Measurable G' ∧ Measurable Y' ∧ G' =ᵐ[μ.prod μ] G ∧ Y' =ᵐ[μ.prod μ] Y ∧
      (∀ z, G' z.swap = G' z) ∧ (∀ z, Y' z.swap = Y' z) ∧
      (∀ x, G' (x, x) = false) ∧ (∀ z, G' z = false → Y' z = 0) ∧
      (∀ z, |Y' z| ≤ b) ∧ ∀ n (v : Fin n → Ω), Clique G' v → PhysicalPrimal.charge Y' v ≤ 1 := by
  classical
  obtain ⟨Z, hZ, hZ0, hZsym, hdiag, hlicense⟩ :=
    exists_common_pair_null μ hG hY b hb hbound htest
  let G' := removeExceptionEdges G Z
  let Y' := removeExceptionColor Y Z
  have havoid : ∀ᵐ z ∂μ.prod μ, z ∉ Z := compl_mem_ae_iff.mpr hZ0
  refine ⟨G', Y', measurable_const.ite hZ hG, measurable_const.ite hZ hY, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [havoid] with z hz
    exact ite_eq_right hz
  · filter_upwards [havoid] with z hz
    exact ite_eq_right hz
  · intro z
    by_cases hz : z ∈ Z
    · have hzs := (hZsym z).mp hz
      simp only [G', removeExceptionEdges, hz, hzs, ite_true]
    · have hzs : z.swap ∉ Z := fun h => hz ((hZsym z).mpr h)
      simp only [G', removeExceptionEdges, hz, hzs, ite_false, hGsym]
  · intro z
    by_cases hz : z ∈ Z
    · have hzs := (hZsym z).mp hz
      simp only [Y', removeExceptionColor, hz, hzs, ite_true]
    · have hzs : z.swap ∉ Z := fun h => hz ((hZsym z).mpr h)
      simp only [Y', removeExceptionColor, hz, hzs, ite_false, hYsym]
  · intro x
    exact ite_eq_left (hdiag (by simp [diagonal]))
  · intro z hz
    by_cases hmem : z ∈ Z
    · exact ite_eq_left hmem
    · have hGfalse : G z = false := by simpa only [G', removeExceptionEdges, ite_eq_right hmem] using hz
      simpa only [Y', removeExceptionColor, ite_eq_right hmem] using hsupport z hGfalse
  · intro z
    by_cases hz : z ∈ Z
    · simpa only [Y', removeExceptionColor, ite_eq_left hz, abs_zero] using hb
    · simpa only [Y', removeExceptionColor, ite_eq_right hz] using hbound z
  · intro n v hv
    have hpair : ∀ i j, i ≠ j → (v i, v j) ∉ Z := by
      intro i j hij hmem
      have h := hv i j hij
      simp only [G', removeExceptionEdges, ite_eq_left hmem, Bool.false_eq_true] at h
    have hclique : Clique G v := by
      intro i j hij
      simpa only [G', removeExceptionEdges, ite_eq_right (hpair i j hij)] using hv i j hij
    have hcharge : PhysicalPrimal.charge Y' v = PhysicalPrimal.charge Y v := by
      unfold PhysicalPrimal.charge
      congr 1
      apply Finset.sum_congr rfl
      intro ij _
      exact ite_eq_right (hpair ij.val.1 ij.val.2 ij.prop)
    rw [hcharge]
    exact hlicense n v hclique hpair
omit [CountablyGenerated Ω] in
theorem ae_pairs_avoid_null (μ : Measure Ω) {n : ℕ} (ρ : Measure (Fin n → Ω))
    (hpair : ∀ i j, i ≠ j →
      ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (Z : Set (Ω × Ω)) (hZ0 : (μ.prod μ) Z = 0) :
    ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → (v i, v j) ∉ Z := by
  simp only [ae_all_iff]
  intro i j hij
  have hmap : ∀ᵐ z ∂ρ.map (fun v => (v i, v j)), z ∉ Z :=
    (hpair i j hij).ae_le (compl_mem_ae_iff.mpr hZ0)
  exact ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable hmap
theorem ae_charge_le_of_pair_marginals [MeasurableEq Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    {n : ℕ} (ρ : Measure (Fin n → Ω))
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ) :
    ∀ᵐ v ∂ρ, Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
  obtain ⟨Z, _, hZ0, _, _, hlicense⟩ := exists_common_pair_null μ hG hY b hb hbound htest
  filter_upwards [ae_pairs_avoid_null μ ρ hpair Z hZ0] with v hv hclique
  exact hlicense n v hclique hv
end PartitionSampling
theorem coordinate_absolutelyContinuous_of_pairs (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (ρ : Measure (Fin n → Ω))
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ) (i : Fin n) :
    ρ.map (fun v => v i) ≪ μ := by
  have hj : ∃ j : Fin n, i ≠ j := by
    by_cases hi : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have hval := congrArg Fin.val h
      rw [hi] at hval
      norm_num at hval
    · exact ⟨⟨0, by omega⟩, hi⟩
  obtain ⟨j, hij⟩ := hj
  have h := (hpair i j hij).map measurable_fst
  rw [Measure.map_map (μ := ρ) measurable_fst ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j)), measurePreserving_fst.map_eq] at h
  exact h
def freshLaw {n : ℕ} (ν : Measure Ω) (ρ : Measure (Fin n → Ω)) :
    Measure (Fin (n + 1) → Ω) :=
  (ν.prod ρ).map (fun p => Fin.cons p.1 p.2)
theorem measurable_cons {n : ℕ} :
    Measurable (fun p : Ω × (Fin n → Ω) => (Fin.cons p.1 p.2 : Fin (n + 1) → Ω)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : Ω × (Fin n → Ω) → Ω))
  | succ i => simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply i).comp measurable_snd
instance freshLaw_finite {n : ℕ} (ν : Measure Ω) [IsFiniteMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] : IsFiniteMeasure (freshLaw ν ρ) := by
  unfold freshLaw
  infer_instance
theorem freshLaw_pair_zero_succ {n : ℕ} (ν : Measure Ω) (ρ : Measure (Fin n → Ω))
    [IsFiniteMeasure ρ] (j : Fin n) :
    (freshLaw ν ρ).map (fun v => (v 0, v j.succ)) = ν.prod (ρ.map (fun v => v j)) := by
  rw [freshLaw, Measure.map_map ((measurable_pi_apply (0 : Fin (n + 1))).prodMk
    (measurable_pi_apply j.succ)) measurable_cons]
  have h := Measure.map_prod_map ν ρ measurable_id (measurable_pi_apply j)
  have heq : Prod.map (id : Ω → Ω) (fun v : Fin n → Ω => v j) =
      (fun p : Ω × (Fin n → Ω) => (p.1, p.2 j)) := by
    funext p
    rfl
  rw [heq] at h
  simpa only [Measure.map_id, Function.comp_def, Fin.cons_zero, Fin.cons_succ] using h.symm
theorem freshLaw_pair_succ_succ {n : ℕ} (ν : Measure Ω) [IsProbabilityMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (i j : Fin n) :
    (freshLaw ν ρ).map (fun v => (v i.succ, v j.succ)) = ρ.map (fun v => (v i, v j)) := by
  rw [freshLaw, Measure.map_map ((measurable_pi_apply i.succ).prodMk
    (measurable_pi_apply j.succ)) measurable_cons]
  change (ν.prod ρ).map ((fun v : Fin n → Ω => (v i, v j)) ∘ Prod.snd) = _
  rw [← Measure.map_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) measurable_snd,
    measurePreserving_snd.map_eq]
theorem freshLaw_pairs_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : ν ≪ μ) :
    ∀ i j, i ≠ j → (freshLaw ν ρ).map (fun v => (v i, v j)) ≪ μ.prod μ := by
  have hzero (j : Fin n) :
      (freshLaw ν ρ).map (fun v => (v 0, v j.succ)) ≪ μ.prod μ := by
    rw [freshLaw_pair_zero_succ]
    exact hν.prod (coordinate_absolutelyContinuous_of_pairs μ hn ρ hpair j)
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact hzero j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      have h := (hzero i).map measurable_swap
      rw [Measure.map_map (μ := freshLaw ν ρ) measurable_swap ((measurable_pi_apply (0 : Fin (n + 1))).prodMk
        (measurable_pi_apply i.succ)),
        Measure.prod_swap] at h
      exact h
    | succ j =>
      rw [freshLaw_pair_succ_succ]
      exact hpair i j (fun h => hij (congrArg Fin.succ h))
def freshSamples {n : ℕ} (ν : Measure Ω) (ρ : Measure (Fin n → Ω)) :
    (m : ℕ) → Measure (Fin (n + m) → Ω)
  | 0 => ρ
  | m + 1 => freshLaw ν (freshSamples ν ρ m)
instance freshSamples_finite {n : ℕ} (ν : Measure Ω) [IsFiniteMeasure ν]
    (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ] (m : ℕ) :
    IsFiniteMeasure (freshSamples ν ρ m) := by
  induction m with
  | zero => exact inferInstanceAs (IsFiniteMeasure ρ)
  | succ m ih => exact inferInstanceAs (IsFiniteMeasure (freshLaw ν (freshSamples ν ρ m)))
theorem freshSamples_pairs_absolutelyContinuous (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : ν ≪ μ) (m : ℕ) :
    ∀ i j, i ≠ j → (freshSamples ν ρ m).map (fun v => (v i, v j)) ≪ μ.prod μ := by
  induction m with
  | zero => exact hpair
  | succ m ih =>
    exact freshLaw_pairs_absolutelyContinuous μ (by omega : 2 ≤ n + m)
      (freshSamples ν ρ m) ih ν hν
theorem ae_charge_le_freshSamples [CountablyGenerated Ω] [MeasurableEq Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {G : Ω × Ω → Bool} {Y : Ω × Ω → ℝ} (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ z, |Y z| ≤ b)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (ρ : Measure (Fin n → Ω)) [IsFiniteMeasure ρ]
    (hpair : ∀ i j, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : ν ≪ μ) (m : ℕ) :
    ∀ᵐ v ∂freshSamples ν ρ m, Clique G v → PhysicalPrimal.charge Y v ≤ 1 :=
  ae_charge_le_of_pair_marginals μ hG hY b hb hbound htest _
    (freshSamples_pairs_absolutelyContinuous μ hn ρ hpair ν hν m)
end Erdos1017.PhysicalCliqueRepresentative
end
end
-- MultipartiteModelValue
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.MultipartiteModelValue
open MultipartiteComponentRealization
local instance modelValueLabelMeasurable : MeasurableSpace Label := ⊤
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
theorem scalar_objective_le_value (q : Ω → Label) (hq : Measurable q)
    (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ) (hG : Measurable G) (hY : Measurable Y)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ p, |Y p| ≤ b)
    (hzero : ∀ p, G p = false → Y p = 0)
    (hsupport : ∀ᵐ p ∂μ.prod μ, G p = true ↔ p ∈ partitionEdges q)
    (htests : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1) :
    (∫ p, Y p ∂μ.prod μ) / 2 ≤ (anchor (μ := μ) q) ^ 2 *
      MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) := by
  let a := anchor (μ := μ) q
  let c := (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a)⁻¹
  have hc : c ≠ ⊤ := by
    dsimp [c]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr ha)))
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr ha)))
  have hcval : c.toReal = 1 / a ^ 2 := by
    have ha' : 0 ≤ a := ha.le
    simp only [c, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha']
    ring
  have hE := partitionEdges_measurable q hq
  have hYint : Integrable Y (μ.prod μ) :=
    Integrable.of_bound hY.aestronglyMeasurable b
      (Filter.Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hbound p))
  have hYe : (∫ p, Y p ∂PhysicalPrimal.graphDemand μ (partitionEdges q)) =
      ∫ p, Y p ∂μ.prod μ := by
    rw [PhysicalPrimal.graphDemand, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hsupport] with p hp
    by_cases he : p ∈ partitionEdges q
    · exact Set.indicator_of_mem he _
    · have hg : G p = false := Bool.eq_false_iff.mpr (fun hg => he (hp.mp hg))
      simp only [Set.indicator_of_notMem he, hzero p hg]
  have hGe : ∀ᵐ p ∂c • PhysicalPrimal.graphDemand μ (partitionEdges q), G p = true := by
    apply Measure.smul_absolutelyContinuous.ae_le
    apply (ae_restrict_iff' hE).mpr
    filter_upwards [hsupport] with p hp he
    exact hp.mpr he
  have hboundvalue : ((∫ p, Y p ∂μ.prod μ) / 2) / a ^ 2 ≤
      MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨h, hh, hpush, hlabels⟩ := exists_normalized_sampler q hq ha
    obtain ⟨ρ, hρfinite, hρ, hcost⟩ :=
      MultipartiteCountableMeasure.exists_partition_near_countable_value
        (volume : Measure unitInterval) (heads (μ := μ) q) (heads_cube q ha hmax)
        (heads_summable q hq) (dust (μ := μ) q) (dust_nonneg q ha.le) ε hε
    let (n : ℕ) : IsFiniteMeasure (ρ n) := hρfinite n
    let τ := PhysicalPrimal.mapLaws h ρ
    let (n : ℕ) : IsFiniteMeasure (τ n) := PhysicalPrimal.mapLaws_finite h ρ n
    have hbalance : PhysicalPrimal.occupation τ = c •
        PhysicalPrimal.graphDemand μ (partitionEdges q) := by
      rw [PhysicalPrimal.occupation_mapLaws hh, hρ.2.2.2]
      exact map_graphDemand q hq h hh hpush hlabels
    have hdemandAC : c • PhysicalPrimal.graphDemand μ (partitionEdges q) ≪ μ.prod μ :=
      Measure.absolutelyContinuous_restrict.smul_left c
    have hclique (n : ℕ) : ∀ᵐ v ∂τ n, PhysicalCliqueRepresentative.Clique G v :=
      PhysicalPrimal.ae_all_pairs_of_balance τ _ hbalance _ hGe n
    have hlicensed (n : ℕ) : ∀ᵐ v ∂τ n, PhysicalPrimal.charge Y v ≤ 1 := by
      have hpairs (i j : Fin n) (hij : i ≠ j) :
          (τ n).map (fun v => (v i, v j)) ≪ μ.prod μ := by
        apply Measure.AbsolutelyContinuous.trans _ hdemandAC
        apply Measure.absolutelyContinuous_of_le
        rw [← hbalance]
        exact (PhysicalPrimal.pair_le_orderOccupation n (τ n) ⟨(i, j), hij⟩).trans
          (Measure.le_sum (fun n => PhysicalPrimal.orderOccupation n (τ n)) n)
      filter_upwards [hclique n,
        PhysicalCliqueRepresentative.ae_charge_le_of_pair_marginals μ hG hY b hb hbound
          htests (τ n) hpairs] with v hv ht
      exact ht hv
    have h0 : τ 0 = 0 := by simp [τ, PhysicalPrimal.mapLaws, hρ.1]
    have h1 : τ 1 = 0 := by simp [τ, PhysicalPrimal.mapLaws, hρ.2.1]
    have : IsFiniteMeasure (PhysicalPrimal.graphDemand μ (partitionEdges q)) := by
      unfold PhysicalPrimal.graphDemand
      infer_instance
    have : IsFiniteMeasure (c • PhysicalPrimal.graphDemand μ (partitionEdges q)) :=
      Measure.smul_finite _ hc
    have hweak := PhysicalPrimal.weak_duality τ Y _ hbalance
      (hYint.restrict.smul_measure hc)
      (PhysicalPrimal.summable_mass_of_balance τ _ h0 h1 hbalance) hlicensed
    rw [integral_smul_measure, hYe, hcval, smul_eq_mul,
      PhysicalPrimal.cost_mapLaws hh] at hweak
    have heq : (1 / a ^ 2 * ∫ p, Y p ∂μ.prod μ) / 2 =
        ((∫ p, Y p ∂μ.prod μ) / 2) / a ^ 2 := by ring
    rw [heq] at hweak
    exact hweak.trans hcost.le
  simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos ha)).mp hboundvalue
omit [MeasurableSpace Ω] [StandardBorelSpace Ω] [IsProbabilityMeasure μ] [NullSingletonClass μ] in
private theorem charge_eq_tupleCharge {n : ℕ} (Y : Ω → Ω → ℝ) (v : Fin n → Ω) :
    PhysicalPrimal.charge (Function.uncurry Y) v = FiniteArity.tupleCharge Y v := by
  classical
  have hsum : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then Y (v i) (v j) else 0) =
      ∑ ij : PhysicalPrimal.PairIndex n, Y (v ij.val.1) (v ij.val.2) := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then Y (v ij.1) (v ij.2) else 0), ← Finset.sum_filter]
    exact Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
      (fun ij => Y (v ij.1) (v ij.2))
  simp only [ne_eq, ite_not] at hsum
  unfold PhysicalPrimal.charge FiniteArity.tupleCharge FiniteArity.pairCharge FiniteArity.crossSum
  exact congrArg (fun x : ℝ => x / 2) hsum.symm
open CappedModel
theorem objective_le_own_value (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    objective W ≤ (anchor (μ := μ) q) ^ 2 *
      MultipartiteCountableDual.value (heads (μ := μ) q) (dust (μ := μ) q) := by
  classical
  let V := averaged W
  have hV : FullFeasible V := fun r => feasible_averaged W (hW r)
  have hbinary : ∀ᵐ p ∂μ.prod μ,
      V.moment CappedColor.adjacency p = (if 0 < shiftedMoment V (-4) p then 1 else 0) ∧
      (1 - V.moment CappedColor.adjacency p) * shiftedMoment V (-4) p = 0 := by
    filter_upwards [hsupport] with p hp
    have haV : V.moment CappedColor.adjacency p =
        if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0 := (adjacency_moment_averaged W p).trans hp
    have hlo := neg_three_adjacency_moment_le_charge V p
    have hhi := charge_moment_le_adjacency V p
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = .inr ()
    · rw [ite_eq_left he] at haV
      have hpos : 0 < shiftedMoment V (-4) p := by
        rw [shiftedMoment_eq, haV]
        rw [haV] at hlo
        linarith
      simp only [haV, hpos, ↓reduceIte, sub_self, zero_mul, and_self]
    · rw [ite_eq_right he] at haV
      have hy : V.moment CappedColor.charge p = 0 := by
        rw [haV] at hlo hhi
        linarith
      have hz : shiftedMoment V (-4) p = 0 := by rw [shiftedMoment_eq, haV, hy]; ring
      simp only [haV, hz, lt_self_iff_false, ↓reduceIte, mul_zero, and_self]
  have hstrict := hbinary.mono (fun _ hp => hp.1)
  have hdet : ∀ᵐ p ∂μ.prod μ, ∀ᵐ c ∂V.kernel p,
      shiftedColor (-4) c = shiftedMoment V (-4) p := by
    apply shiftedColor_deterministic_of_complementary V (-4)
      (hbinary.mono (fun _ hp => hp.2))
    intro p
    rw [show conditionalCharge V p = conditionalCharge W p from conditionalCharge_averaged W p]
    exact averaged_deterministic W p
  let G := Function.uncurry (PhysicalRepresentative.adjacency V (-4))
  let Y := Function.uncurry (PhysicalRepresentative.charge V (-4))
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency V (-4)
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge V (-4)
  have hGpart : ∀ᵐ p ∂μ.prod μ, G p = true ↔ p ∈ partitionEdges q := by
    filter_upwards [hsupport, PhysicalRepresentative.adjacency_moment_ae_eq V (-4) hstrict]
      with p hp hrep
    rw [adjacency_moment_averaged W p, hp] at hrep
    change (if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then (1 : ℝ) else 0) =
      (if G p = true then 1 else 0) at hrep
    change G p = true ↔ q p.1 ≠ q p.2 ∨ q p.1 = .inr ()
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = .inr () <;> by_cases hg : G p = true
    · exact ⟨fun _ => he, fun _ => hg⟩
    · simp only [he, hg, ↓reduceIte] at hrep
      norm_num at hrep
    · simp only [he, hg, ↓reduceIte] at hrep
      norm_num at hrep
    · exact ⟨fun h => False.elim (hg h), fun h => False.elim (he h)⟩
  have htests : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro n _
    filter_upwards [PhysicalRepresentative.full_feasible V hV (-4) hstrict hdet n] with v hv hc
    rw [charge_eq_tupleCharge]
    exact hv hc
  have hbound := scalar_objective_le_value q hq ha hmax G Y hG hY 3 (by norm_num)
    (fun p => PhysicalRepresentative.charge_bound V (-4) p.1 p.2)
    (fun p => PhysicalRepresentative.charge_zero_of_nonedge V (-4) p.1 p.2) hGpart htests
  have heq : (∫ p, Y p ∂μ.prod μ) / 2 = objective W := by
    calc
      _ = objective V := PhysicalRepresentative.objective_eq V (-4) hstrict
      _ = objective W := objective_averaged W
  rwa [heq] at hbound
theorem density_eq_own_profile (W : Model Ω μ) (q : Ω → Label) (hq : Measurable q)
    (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    density W = (anchor (μ := μ) q) ^ 2 *
      ((dust (μ := μ) q + ∑' i, heads (μ := μ) q i) +
        ((dust (μ := μ) q + ∑' i, heads (μ := μ) q i) ^ 2 -
          ∑' i, (heads (μ := μ) q i) ^ 2) / 2) := by
  have heq : (fun p : Ω × Ω => if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then (1 : ℝ) else 0) =
      (partitionEdges q).indicator (fun _ => 1) := by
    ext p
    simp only [Set.indicator, partitionEdges, mem_ofPred_eq]
    by_cases hp : q p.1 ≠ q p.2 ∨ q p.1 = .inr () <;> simp only [hp, ↓reduceIte]
  rw [density, integral_congr_ae hsupport, heq,
    integral_indicator (partitionEdges_measurable q hq)]
  change (∫ _ : Ω × Ω, (1 : ℝ) ∂PhysicalPrimal.graphDemand μ (partitionEdges q)) / 2 = _
  rw [integral_const, smul_eq_mul, mul_one]
  exact partition_mass_eq_own_profile q hq ha hmax
theorem objective_le_anchor_sq (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Label) (hq : Measurable q) (ha : 0 < anchor (μ := μ) q)
    (hmax : ∀ i, mass (μ := μ) q (.inl (some i)) ≤ anchor (μ := μ) q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = .inr () then 1 else 0) :
    objective W ≤ (anchor (μ := μ) q) ^ 2 := by
  have hp := heads_cube q ha hmax
  exact (objective_le_own_value W hW q hq ha hmax hsupport).trans
    ((mul_le_mul_of_nonneg_left (MultipartiteCountableDual.value_le_one _
      (fun i => (hp i).1) (fun i => (hp i).2) (heads_summable q hq) _
      (dust_nonneg q ha.le)) (sq_nonneg _)).trans_eq (mul_one _))
omit [StandardBorelSpace Ω] [NullSingletonClass μ] in
theorem objective_le_zero_of_pure_dust (W : Model Ω μ) (hW : FullFeasible W)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p = 1) :
    objective W ≤ 0 := by
  have hd : density W = 1 / 2 := by
    unfold density
    rw [integral_congr_ae hsupport]
    simp
  have h := fullFeasible_objective_le_densityLimit W hW
  rwa [hd, FractionalGraph.densityLimit_half] at h
end Erdos1017.MultipartiteModelValue
end
end
-- MultipartiteClassCoding
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1017.MultipartiteClassCoding
open MultipartiteComponentRealization
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
local instance classCodingOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance classCodingLabelMeasurable : MeasurableSpace Label := ⊤
local instance classCodingDecidableEq : DecidableEq ι := Classical.decEq ι
def code (e : ι ↪ ℕ) (i₀ : ι) : Option ι → Label := by
  classical
  exact fun
    | none => .inr ()
    | some i => if i = i₀ then .inl none else .inl (some (e i))
omit [Countable ι] [MeasurableSpace Ω] in
theorem code_injective (e : ι ↪ ℕ) (i₀ : ι) : Function.Injective (code e i₀) := by
  classical
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j => simp only [code] at h; split_ifs at h
  | some i =>
    cases y with
    | none => simp only [code] at h; split_ifs at h
    | some j =>
      simp only [code] at h
      split_ifs at h with hi hj hj
      · exact congrArg some (hi.trans hj.symm)
      · cases h
      · cases h
      · exact congrArg some (e.injective (by simpa using h))
omit [Countable ι] [MeasurableSpace Ω] in
theorem code_eq_dust_iff (e : ι ↪ ℕ) (i₀ : ι) (j : Option ι) :
    code e i₀ j = .inr () ↔ j = none := by
  cases j with
  | none => simp [code]
  | some i => simp only [code]; split_ifs <;> simp
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem class_masses_summable (q : Ω → Option ι) (hq : Measurable q) :
    Summable (fun i => μ.real (q ⁻¹' {some i})) := by
  apply ENNReal.summable_toReal
  rw [← measure_iUnion (f := fun i : ι => q ⁻¹' {some i}) (fun i j hij => Set.disjoint_left.mpr (fun x hx hy =>
    hij (Option.some_injective _ (hx.symm.trans hy))))
    (fun i => hq (measurableSet_singleton (some i)))]
  exact measure_ne_top _ _
theorem exists_largest_class (q : Ω → Option ι) (hq : Measurable q)
    (hpos : ∃ i, 0 < μ.real (q ⁻¹' {some i})) :
    ∃ i₀, 0 < μ.real (q ⁻¹' {some i₀}) ∧
      ∀ i, μ.real (q ⁻¹' {some i}) ≤ μ.real (q ⁻¹' {some i₀}) := by
  classical
  obtain ⟨i, hi⟩ := hpos
  let w := fun j => μ.real (q ⁻¹' {some j})
  have hfinite : {j | w i ≤ w j}.Finite := by
    simpa only [not_lt] using Filter.eventually_cofinite.mp
      ((class_masses_summable q hq).tendsto_cofinite_zero.eventually_lt_const hi)
  obtain ⟨j, hj, hmax⟩ := hfinite.toFinset.exists_max_image w
    ⟨i, hfinite.mem_toFinset.mpr (by change w i ≤ w i; exact le_rfl)⟩
  have hij : w i ≤ w j := hfinite.mem_toFinset.mp hj
  refine ⟨j, hi.trans_le hij, fun k => ?_⟩
  by_cases hk : w i ≤ w k
  · exact hmax k (hfinite.mem_toFinset.mpr hk)
  · exact (le_of_not_ge hk).trans hij
omit [IsProbabilityMeasure μ] in
theorem exists_anchored_coding (q : Ω → Option ι) (hq : Measurable q) (i₀ : ι)
    (hpos : 0 < μ.real (q ⁻¹' {some i₀}))
    (hmax : ∀ i, μ.real (q ⁻¹' {some i}) ≤ μ.real (q ⁻¹' {some i₀})) :
    ∃ q' : Ω → Label, Measurable q' ∧
      q' ⁻¹' {.inl none} = q ⁻¹' {some i₀} ∧ q' ⁻¹' {.inr ()} = q ⁻¹' {none} ∧
      0 < anchor (μ := μ) q' ∧
      (∀ n, mass (μ := μ) q' (.inl (some n)) ≤ anchor (μ := μ) q') ∧
      (∀ x y, (q' x ≠ q' y ∨ q' x = .inr ()) ↔ (q x ≠ q y ∨ q x = none)) ∧
      ∃ e : ι ↪ ℕ, ∀ i, i ≠ i₀ → q' ⁻¹' {.inl (some (e i))} = q ⁻¹' {some i} := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let e : ι ↪ ℕ := ⟨e, he⟩
  let q' := code e i₀ ∘ q
  have hinj := code_injective e i₀
  have hanchor : q' ⁻¹' {.inl none} = q ⁻¹' {some i₀} := by
    ext x
    change code e i₀ (q x) = .inl none ↔ q x = some i₀
    rw [show (.inl none : Label) = code e i₀ (some i₀) by simp [code]]
    exact hinj.eq_iff
  have hdust : q' ⁻¹' {.inr ()} = q ⁻¹' {none} := by
    ext x
    exact code_eq_dust_iff e i₀ (q x)
  have hclass (i : ι) (hi : i ≠ i₀) :
      q' ⁻¹' {.inl (some (e i))} = q ⁻¹' {some i} := by
    ext x
    change code e i₀ (q x) = .inl (some (e i)) ↔ q x = some i
    rw [show (.inl (some (e i)) : Label) = code e i₀ (some i) by simp [code, hi]]
    exact hinj.eq_iff
  refine ⟨q', (measurable_of_countable (code e i₀)).comp hq, hanchor, hdust,
    ?_, ?_, ?_, e, hclass⟩
  · simpa only [anchor, mass, hanchor] using hpos
  · intro n
    by_cases hn : ∃ i, code e i₀ (some i) = .inl (some n)
    · obtain ⟨i, hi⟩ := hn
      have hfiber : q' ⁻¹' {.inl (some n)} = q ⁻¹' {some i} := by
        ext x
        change code e i₀ (q x) = .inl (some n) ↔ q x = some i
        rw [← hi]
        exact hinj.eq_iff
      simpa only [mass, anchor, hfiber, hanchor] using hmax i
    · have hfiber : q' ⁻¹' {.inl (some n)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        change code e i₀ (q x) = .inl (some n) at hx
        cases hqx : q x with
        | none => simp [hqx, code] at hx
        | some i => exact hn ⟨i, by simpa only [hqx] using hx⟩
      simp only [mass, hfiber, measureReal_empty]
      exact le_of_lt (by simpa only [anchor, mass, hanchor] using hpos)
  · intro x y
    exact or_congr (not_congr hinj.eq_iff) (code_eq_dust_iff e i₀ (q x))
open CappedModel
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem exists_own_value_bound (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (hpos : ∃ i, 0 < μ.real (q ⁻¹' {some i})) :
    ∃ (i₀ : ι) (q' : Ω → Label), Measurable q' ∧
      0 < μ.real (q ⁻¹' {some i₀}) ∧
      (∀ i, μ.real (q ⁻¹' {some i}) ≤ μ.real (q ⁻¹' {some i₀})) ∧
      anchor (μ := μ) q' = μ.real (q ⁻¹' {some i₀}) ∧
      q' ⁻¹' {.inr ()} = q ⁻¹' {none} ∧
      (∀ n, mass (μ := μ) q' (.inl (some n)) ≤ anchor (μ := μ) q') ∧
      (∀ x y, (q' x ≠ q' y ∨ q' x = .inr ()) ↔ (q x ≠ q y ∨ q x = none)) ∧
      (∃ e : ι ↪ ℕ, ∀ i, i ≠ i₀ → q' ⁻¹' {.inl (some (e i))} = q ⁻¹' {some i}) ∧
      objective W ≤ (anchor (μ := μ) q') ^ 2 *
        MultipartiteCountableDual.value (heads (μ := μ) q') (dust (μ := μ) q') ∧
      objective W ≤ (μ.real (q ⁻¹' {some i₀})) ^ 2 := by
  classical
  obtain ⟨i₀, hi, hmax⟩ := exists_largest_class q hq hpos
  obtain ⟨q', hq', haFiber, hdust, ha, hmax', hrel, hfibers⟩ :=
    exists_anchored_coding q hq i₀ hi hmax
  have hsupport' : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr () then 1 else 0 := by
    filter_upwards [hsupport] with p hp
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have he' := (hrel p.1 p.2).mpr he
      simpa only [he, he', ↓reduceIte] using hp
    · have he' : ¬ (q' p.1 ≠ q' p.2 ∨ q' p.1 = .inr ()) :=
        fun h => he ((hrel p.1 p.2).mp h)
      simpa only [he, he', ↓reduceIte] using hp
  have haMass : anchor (μ := μ) q' = μ.real (q ⁻¹' {some i₀}) := by
    simp only [anchor, mass, haFiber]
  refine ⟨i₀, q', hq', hi, hmax, haMass, hdust, hmax', hrel, hfibers,
    MultipartiteModelValue.objective_le_own_value W hW q' hq' ha hmax' hsupport', ?_⟩
  rw [← haMass]
  exact MultipartiteModelValue.objective_le_anchor_sq W hW q' hq' ha hmax' hsupport'
omit [StandardBorelSpace Ω] [NullSingletonClass μ] in
theorem objective_le_zero_of_null_classes (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (hnull : ∀ i, μ (q ⁻¹' {some i}) = 0) : objective W ≤ 0 := by
  classical
  have hnone : ∀ᵐ x ∂μ, q x = none := by
    have hall : ∀ᵐ x ∂μ, ∀ i, q x ≠ some i := by
      rw [ae_all_iff]
      intro i
      apply ae_iff.mpr
      change μ {x | ¬ q x ≠ some i} = 0
      simp only [not_not]
      have hset : {x | q x = some i} = q ⁻¹' {some i} := by ext x; rfl
      rw [hset]
      exact hnull i
    filter_upwards [hall] with x hx
    cases he : q x with
    | none => rfl
    | some i => exact False.elim (hx i he)
  apply MultipartiteModelValue.objective_le_zero_of_pure_dust W hW
  filter_upwards [hsupport, Measure.quasiMeasurePreserving_fst.ae hnone] with p hp hx
  simp only [hp, hx, or_true, ↓reduceIte]
end Erdos1017.MultipartiteClassCoding
end
end
-- MultipartiteClassMasses
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Function
namespace Erdos1017.MultipartiteClassMasses
variable {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
local instance classMassOptionMeasurable : MeasurableSpace (Option ι) := ⊤
local instance classMassDecidableEq : DecidableEq ι := Classical.decEq ι
def classMass (μ : Measure Ω) (q : Ω → Option ι) (i : ι) : ℝ :=
  μ.real (q ⁻¹' {some i})
omit [Countable ι] in
theorem classMass_nonneg (μ : Measure Ω) (q : Ω → Option ι) (i : ι) :
    0 ≤ classMass μ q i := ENNReal.toReal_nonneg
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
omit [Countable ι] in
theorem classMass_le_one (q : Ω → Option ι) (i : ι) : classMass μ q i ≤ 1 :=
  measureReal_le_one
theorem classMass_summable (q : Ω → Option ι) (hq : Measurable q) :
    Summable (classMass μ q) := MultipartiteClassCoding.class_masses_summable q hq
theorem tsum_classMass (q : Ω → Option ι) (hq : Measurable q) :
    ∑' i, classMass μ q i = μ.real (⋃ i, q ⁻¹' {some i}) := by
  rw [measureReal_def, measure_iUnion (f := fun i : ι => q ⁻¹' {some i}) (fun i j hij =>
    Set.disjoint_left.mpr (fun x hx hy => hij (Option.some_injective _ (hx.symm.trans hy))))
    (fun i => hq (measurableSet_singleton (some i))),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  rfl
theorem tsum_classMass_le_one (q : Ω → Option ι) (hq : Measurable q) :
    ∑' i, classMass μ q i ≤ 1 := by
  rw [tsum_classMass q hq]
  exact measureReal_le_one
theorem classMass_sq_summable (q : Ω → Option ι) (hq : Measurable q) :
    Summable (fun i => (classMass μ q i) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
    nlinarith [mul_nonneg (classMass_nonneg μ q i) (sub_nonneg.mpr (classMass_le_one (μ := μ) q i))])
    (classMass_summable q hq)
def independentPairs (q : Ω → Option ι) : Set (Ω × Ω) :=
  ⋃ i, (q ⁻¹' {some i}) ×ˢ (q ⁻¹' {some i})
omit [IsProbabilityMeasure μ] in
theorem independentPairs_measurable (q : Ω → Option ι) (hq : Measurable q) :
    MeasurableSet (independentPairs q) :=
  MeasurableSet.iUnion (fun i => (hq (measurableSet_singleton (some i))).prod
    (hq (measurableSet_singleton (some i))))
omit [Countable ι] [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem mem_independentPairs_iff (q : Ω → Option ι) (p : Ω × Ω) :
    p ∈ independentPairs q ↔ ¬ (q p.1 ≠ q p.2 ∨ q p.1 = none) := by
  classical
  simp only [independentPairs, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨i, hx, hy⟩
    rw [hx, hy]
    simp
  · intro hp
    have heq : q p.1 = q p.2 := by tauto
    cases hx : q p.1 with
    | none => exact False.elim (hp (Or.inr hx))
    | some i => exact ⟨i, rfl, heq.symm.trans hx⟩
theorem independentPairs_mass (q : Ω → Option ι) (hq : Measurable q) :
    (μ.prod μ).real (independentPairs q) = ∑' i, (classMass μ q i) ^ 2 := by
  have hdisjoint : Pairwise (Disjoint on fun i : ι =>
      (q ⁻¹' {some i}) ×ˢ (q ⁻¹' {some i})) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun p hp hq =>
      hij (Option.some_injective _ (hp.1.symm.trans hq.1)))
  rw [measureReal_def, independentPairs, measure_iUnion hdisjoint (fun i =>
    (hq (measurableSet_singleton (some i))).prod (hq (measurableSet_singleton (some i)))),
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  apply tsum_congr
  intro i
  rw [← measureReal_def, measureReal_prod_prod]
  simp only [classMass, pow_two]
open CappedModel
theorem one_sub_two_density_eq_tsum_classMass_sq (W : Model Ω μ)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0) :
    1 - 2 * density W = ∑' i, (classMass μ q i) ^ 2 := by
  classical
  have hmissing := independentPairs_measurable q hq
  have hA : W.moment CappedColor.adjacency =ᵐ[μ.prod μ]
      (fun p => 1 - (independentPairs q).indicator (fun _ => (1 : ℝ)) p) := by
    filter_upwards [hsupport] with p hp
    rw [hp]
    by_cases he : q p.1 ≠ q p.2 ∨ q p.1 = none
    · have hm : p ∉ independentPairs q := fun h => (mem_independentPairs_iff q p).mp h he
      simp only [he, ↓reduceIte, indicator_of_notMem hm, sub_zero]
    · have hm : p ∈ independentPairs q := (mem_independentPairs_iff q p).mpr he
      simp only [he, ↓reduceIte, indicator_of_mem hm, sub_self]
  rw [density, integral_congr_ae hA,
    integral_sub (integrable_const 1) ((integrable_const (1 : ℝ)).indicator hmissing),
    integral_indicator hmissing, setIntegral_const, smul_eq_mul, mul_one,
    independentPairs_mass q hq]
  simp
  ring
omit [IsProbabilityMeasure μ] in
theorem hasSum_integral_classes (q : Ω → Option ι) (hq : Measurable q)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    HasSum (fun i => ∫ x in q ⁻¹' {some i}, f x ∂μ)
      (∫ x in ⋃ i, q ⁻¹' {some i}, f x ∂μ) :=
  hasSum_integral_iUnion (fun i => hq (measurableSet_singleton (some i)))
    (fun _ _ hij => Set.disjoint_left.mpr (fun _ hx hy =>
      hij (Option.some_injective _ (hx.symm.trans hy)))) hf.restrict
theorem exists_largest_class (q : Ω → Option ι) (hq : Measurable q)
    (hpos : ∃ i, 0 < classMass μ q i) :
    ∃ i₀, 0 < classMass μ q i₀ ∧ ∀ i, classMass μ q i ≤ classMass μ q i₀ :=
  MultipartiteClassCoding.exists_largest_class q hq hpos
theorem objective_le_zero_of_null_classMass (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (hnull : ∀ i, classMass μ q i = 0) : objective W ≤ 0 := by
  apply MultipartiteClassCoding.objective_le_zero_of_null_classes W hW q hsupport
  intro i
  exact (measureReal_eq_zero_iff (measure_ne_top μ (q ⁻¹' {some i}))).mp (hnull i)
variable [StandardBorelSpace Ω] [NullSingletonClass μ]
theorem objective_le_class_bound_sq (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (M : ℝ) (hM : ∀ i, classMass μ q i ≤ M) : objective W ≤ M ^ 2 := by
  classical
  by_cases hpos : ∃ i, 0 < classMass μ q i
  · obtain ⟨i₀, q', _, _, _, _, _, _, _, _, _, hbound⟩ :=
      MultipartiteClassCoding.exists_own_value_bound W hW q hq hsupport hpos
    exact hbound.trans (pow_le_pow_left₀ (classMass_nonneg μ q i₀) (hM i₀) 2)
  · have hnull : ∀ i, classMass μ q i = 0 := fun i =>
      le_antisymm (le_of_not_gt (fun hi => hpos ⟨i, hi⟩)) (classMass_nonneg μ q i)
    exact (objective_le_zero_of_null_classMass W hW q hsupport hnull).trans (sq_nonneg M)
theorem objective_le_largest_class_sq (W : Model Ω μ) (hW : FullFeasible W)
    (q : Ω → Option ι) (hq : Measurable q)
    (hsupport : ∀ᵐ p ∂μ.prod μ, W.moment CappedColor.adjacency p =
      if q p.1 ≠ q p.2 ∨ q p.1 = none then 1 else 0)
    (i₀ : ι) (hmax : ∀ i, classMass μ q i ≤ classMass μ q i₀) :
    objective W ≤ (classMass μ q i₀) ^ 2 :=
  objective_le_class_bound_sq W hW q hq hsupport _ hmax
end Erdos1017.MultipartiteClassMasses
end
end
