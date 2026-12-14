import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyRuzsaDist

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/HundredPercent.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {G : Type*} [MeasureSpace Ω] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] {X : Ω → G}

def symmGroup (X : Ω → G) (hX : Measurable X) : AddSubgroup G := by
  refine AddSubgroup.mk (AddSubmonoid.mk (AddSubsemigroup.mk
    {x | IdentDistrib X (fun ω ↦ X ω + x)} ?_) ?_) ?_
  · intro x y hx hy
    let f : G → G := fun g ↦ g + x
    have : IdentDistrib (f ∘ X) (fun ω ↦ f (X ω + y)) := hy.comp <| measurable_add_const _
    have Z := hx.trans this
    dsimp
    convert Z using 1
    ext ω
    simp only [f]
    abel
  · simpa using IdentDistrib.refl hX.aemeasurable
  · intro x hx
    dsimp at hx ⊢
    let f : G → G := fun g ↦ g - x
    have : IdentDistrib (f ∘ X) (fun ω ↦ f (X ω + x)) := hx.comp <| measurable_sub_const' _
    convert this.symm using 1
    · ext ω
      simp only [f]
      abel
    · ext ω
      simp only [Function.comp_apply, f]
      abel_nf

@[simp] lemma mem_symmGroup (hX : Measurable X) {x : G} :
    x ∈ symmGroup X hX ↔ IdentDistrib X (fun ω ↦ X ω + x) := Iff.rfl

lemma ProbabilityTheory.IdentDistrib.symmGroup_eq {Ω' : Type*} [MeasureSpace Ω'] {X' : Ω' → G}
    (hX : Measurable X) (hX' : Measurable X') (h : IdentDistrib X X') :
    symmGroup X hX = symmGroup X' hX' := by
  ext x
  have A : Measurable (fun a ↦ a + x) := measurable_add_const _
  exact ⟨fun H ↦ h.symm.trans (H.trans (h.comp A)), fun H ↦ h.trans (H.trans (h.symm.comp A))⟩

variable [Finite G] [MeasurableSingletonClass G] [IsProbabilityMeasure (ℙ : Measure Ω)]

lemma sub_mem_symmGroup (hX : Measurable X) (hdist : (rdist X X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0)
    {x y : G} (hx : ℙ (X ⁻¹' {x}) ≠ 0) (hy : ℙ (X ⁻¹' {y}) ≠ 0) : x - y ∈ symmGroup X hX := by

  rcases ProbabilityTheory.independent_copies_two hX hX with
    ⟨Ω', mΩ', X', Y', hP, hX', hY', h_indep, hidX, hidY⟩
  rw [hidX.symm.symmGroup_eq hX hX']
  have A : (ProbabilityTheory.condEntropy (X' - Y') Y' MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy (X' - Y') MeasureTheory.MeasureSpace.volume) := calc
    (ProbabilityTheory.condEntropy (X' - Y') Y' MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.condEntropy X' Y' MeasureTheory.MeasureSpace.volume) := condEntropy_sub_right hX' hY'
    _ = (ProbabilityTheory.entropy X' MeasureTheory.MeasureSpace.volume) := h_indep.condEntropy_eq_entropy hX' hY'
    _ = (ProbabilityTheory.entropy (X' - Y') MeasureTheory.MeasureSpace.volume) := by
      have : (rdist X' Y' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by rwa [hidX.rdist_congr hidY]
      rw [h_indep.rdist_eq hX' hY', ← (hidX.trans hidY.symm).entropy_congr] at this
      linarith
  have I : IndepFun (X' - Y') Y' := by
    refine (mutualInfo_eq_zero (by fun_prop) hY').1 ?_
    rw [mutualInfo_eq_entropy_sub_condEntropy (by fun_prop) hY', A, sub_self]
  have M : ∀ c, ℙ (Y' ⁻¹' {c}) ≠ 0 → IdentDistrib (fun ω ↦ X' ω - c) (X' - Y') := by
    intro c hc
    let F := fun ω ↦ X' ω - c
    refine ⟨by fun_prop, by fun_prop, ?_⟩
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
    have : ℙ (F ⁻¹' s) * ℙ (Y' ⁻¹' {c}) = ℙ ((X' - Y') ⁻¹' s) * ℙ (Y' ⁻¹' {c}) := by calc
      ℙ (F ⁻¹' s) * ℙ (Y' ⁻¹' {c}) = ℙ (F ⁻¹' s ∩ Y' ⁻¹' {c}) := by
        have hFY' : IndepFun F Y' := by
          have : Measurable (fun z ↦ z - c) := measurable_sub_const' c
          apply h_indep.comp this measurable_id
        rw [indepFun_iff_measure_inter_preimage_eq_mul.1 hFY' _ _ hs .of_discrete]
      _ = ℙ ((X' - Y') ⁻¹' s ∩ Y' ⁻¹' {c}) := by
        congr 1; ext z; simp +contextual [F]
      _ = ℙ ((X' - Y') ⁻¹' s) * ℙ (Y' ⁻¹' {c}) := by
        rw [indepFun_iff_measure_inter_preimage_eq_mul.1 I _ _ hs .of_discrete]
    rwa [ENNReal.mul_left_inj hc (measure_ne_top ℙ _)] at this
  have J : IdentDistrib (fun ω ↦ X' ω - x) (fun ω ↦ X' ω - y) := by
    have Px : ℙ (Y' ⁻¹' {x}) ≠ 0 := by
      convert hx; exact hidY.measure_mem_eq .of_discrete
    have Py : ℙ (Y' ⁻¹' {y}) ≠ 0 := by
      convert hy; exact hidY.measure_mem_eq .of_discrete
    exact (M x Px).trans (M y Py).symm
  have : IdentDistrib X' (fun ω ↦ X' ω + (x - y)) := by
    have : Measurable (fun c ↦ c + x) := measurable_add_const x
    convert J.comp this using 1
    · ext ω; simp
    · ext ω; simp; abel
  exact this

lemma isUniform_sub_const_of_rdist_eq_zero (hX : Measurable X) (hdist : (rdist X X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0) {x₀ : G}
    (hx₀ : ℙ (X ⁻¹' {x₀}) ≠ 0) : IsUniform (symmGroup X hX) (fun ω ↦ X ω - x₀) where
  eq_of_mem := by
    have B c z : (fun ω ↦ X ω - c) ⁻¹' {z} = X ⁻¹' {c + z} := by
      ext w; simp [sub_eq_iff_eq_add']
    have A : ∀ (z : G), z ∈ symmGroup X hX →
        ℙ ((fun ω ↦ X ω - x₀) ⁻¹' {z}) = ℙ ((fun ω ↦ X ω - x₀) ⁻¹' {0}) := by
      intro z hz
      have : X ⁻¹' {x₀ + z} = (fun ω ↦ X ω - z) ⁻¹' {x₀} := by simp [B, add_comm]
      simp_rw [B, add_zero, this]
      have Z := (mem_symmGroup hX).1 (AddSubgroup.neg_mem (symmGroup X hX) hz)
      simp [← sub_eq_add_neg] at Z
      exact Z.symm.measure_mem_eq .of_discrete
    intro x hx y hy
    rw [A x hx, A y hy]
  measure_preimage_compl := by
    apply (measure_preimage_eq_zero_iff_of_countable (Set.to_countable _)).2
    intro x hx
    contrapose! hx
    have B : (fun ω ↦ X ω - x₀) ⁻¹' {x} = X ⁻¹' {x₀ + x} := by
      ext w; simp [sub_eq_iff_eq_add']
    rw [B] at hx
    simpa using sub_mem_symmGroup hX hdist hx hx₀

theorem exists_isUniform_of_rdist_self_eq_zero (hX : Measurable X) (hdist : (rdist X X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0) :
    ∃ H : AddSubgroup G, ∃ U : Ω → G, Measurable U ∧ IsUniform H U ∧ (rdist X U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by

  obtain ⟨x₀, h₀⟩ : ∃ x₀, ℙ (X ⁻¹' {x₀}) ≠ 0 := by
    by_contra! h
    have A a : (ℙ : Measure Ω).map X {a} = 0 := by
      rw [Measure.map_apply hX .of_discrete]
      exact h _
    have B : (ℙ : Measure Ω).map X = 0 := by
      rw [← Measure.sum_smul_dirac (μ := (ℙ : Measure Ω).map X)]
      simp [A]
    exact IsProbabilityMeasure.ne_zero _ B
  refine ⟨symmGroup X hX, fun ω ↦ X ω - x₀, hX.sub_const _,
    isUniform_sub_const_of_rdist_eq_zero hX hdist h₀, ?_⟩
  simp_rw [sub_eq_add_neg, ← Pi.add_def, rdist_add_const hX hX, hdist]

theorem exists_isUniform_of_rdist_eq_zero
    {Ω' : Type*} [MeasureSpace Ω'] [IsProbabilityMeasure (ℙ : Measure Ω')] {X' : Ω' → G}
    (hX : Measurable X) (hX' : Measurable X') (hdist : (rdist X X' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0) :
    ∃ H : AddSubgroup G, ∃ U : Ω → G,
      Measurable U ∧ IsUniform H U ∧ (rdist X U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 ∧ (rdist X' U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by
  have h' : (rdist X X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by
    apply le_antisymm _ (rdist_nonneg hX hX)
    calc
      (rdist X X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist X X' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist X' X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle hX hX' hX
      _ = 0 := by rw [hdist, rdist_symm, hdist, zero_add]
  rcases exists_isUniform_of_rdist_self_eq_zero hX h' with ⟨H, U, hmeas, hunif, hd⟩
  refine ⟨H, U, hmeas, hunif, hd, ?_⟩
  apply le_antisymm _ (rdist_nonneg hX' hmeas)
  calc
    (rdist X' U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist X' X MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist X U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle hX' hX hmeas
    _ = 0 := by rw [hd, rdist_symm, hdist, zero_add]
