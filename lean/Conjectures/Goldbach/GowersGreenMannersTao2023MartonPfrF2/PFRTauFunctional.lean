import Mathlib.MeasureTheory.Measure.Prokhorov
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRForMathlibEntropyRuzsaDist

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/TauFunctional.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory
universe uG

variable (Ω₀₁ Ω₀₂ : Type*) [MeasureSpace Ω₀₁] [MeasureSpace Ω₀₂]
  [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]
variable (G : Type uG) [AddCommGroup G] [Finite G] [MeasurableSpace G]

structure refPackage where

  X₀₁ : Ω₀₁ → G

  X₀₂ : Ω₀₂ → G
  hmeas1 : Measurable X₀₁
  hmeas2 : Measurable X₀₂

  η : ℝ
  hη : 0 < η
  hη' : 8 * η ≤ 1

variable (p : refPackage Ω₀₁ Ω₀₂ G)
variable {Ω₀₁ Ω₀₂ G}

variable {Ω Ω' Ω₁ Ω₂ Ω'₁ Ω'₂ S T : Type*}

noncomputable def tau {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (X₁ : Ω₁ → G) (X₂ : Ω₂ → G) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) : ℝ :=
  (rdist X₁ X₂ μ₁ μ₂) + p.η * (rdist p.X₀₁ X₁ ℙ μ₁) + p.η * (rdist p.X₀₂ X₂ ℙ μ₂)

lemma continuous_tau_restrict_probabilityMeasure
    [TopologicalSpace G] [DiscreteTopology G] [BorelSpace G] :
    Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (tau p id id μ.1 μ.2)) := by
  have obs₁ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (rdist p.X₀₂ id ℙ μ.2)) :=
    Continuous.comp (f := (Prod.snd : ProbabilityMeasure G × ProbabilityMeasure G → ProbabilityMeasure G)) (g := fun ν : ProbabilityMeasure G ↦ rdist p.X₀₂ id ℙ ν.toMeasure) (continuous_rdist_restrict_probabilityMeasure₁' p.X₀₂ ℙ p.hmeas2) continuous_snd
  have obs₂ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (rdist id id μ.1.toMeasure μ.2)) :=
    continuous_rdist_restrict_probabilityMeasure
  have obs₃ : Continuous
      (fun (μ : ProbabilityMeasure G × ProbabilityMeasure G) ↦ (rdist p.X₀₁ id ℙ μ.1)) :=
    Continuous.comp (f := (Prod.fst : ProbabilityMeasure G × ProbabilityMeasure G → ProbabilityMeasure G)) (g := fun ν : ProbabilityMeasure G ↦ rdist p.X₀₁ id ℙ ν.toMeasure) (continuous_rdist_restrict_probabilityMeasure₁' p.X₀₁ ℙ p.hmeas1) continuous_fst
  exact (obs₂.add (continuous_const.mul obs₃)).add (continuous_const.mul obs₁)

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]
  [Finite G] in

lemma ProbabilityTheory.IdentDistrib.tau_eq [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω'₁] [MeasurableSpace Ω'₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ'₁ : Measure Ω'₁} {μ'₂ : Measure Ω'₂}
    {X₁ : Ω₁ → G} {X₂ : Ω₂ → G} {X₁' : Ω'₁ → G} {X₂' : Ω'₂ → G}
    (h₁ : IdentDistrib X₁ X₁' μ₁ μ'₁) (h₂ : IdentDistrib X₂ X₂' μ₂ μ'₂) :
    (tau p X₁ X₂ μ₁ μ₂) = (tau p X₁' X₂' μ'₁ μ'₂) := by
  simp only [tau]
  rw [h₁.rdist_congr_right p.hmeas1.aemeasurable,
      h₂.rdist_congr_right p.hmeas2.aemeasurable,
      h₁.rdist_congr h₂]

def TauMinimizes {Ω : Type*} [MeasureSpace Ω] (X₁ : Ω → G) (X₂ : Ω → G) : Prop :=
  ∀ (ν₁ : Measure G) [IsProbabilityMeasure ν₁] (ν₂ : Measure G) [IsProbabilityMeasure ν₂],
    (tau p X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (tau p id id ν₁ ν₂)

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]
  [Finite G] in

lemma ProbabilityTheory.IdentDistrib.tauMinimizes [MeasureSpace Ω]
    [MeasureSpace Ω']
    {X₁ X₂ : Ω → G} {X₁' X₂' : Ω' → G}
    (h₁ : IdentDistrib X₁ X₁') (h₂ : IdentDistrib X₂ X₂') :
    TauMinimizes p X₁ X₂ ↔ TauMinimizes p X₁' X₂' := by
  simp_rw [TauMinimizes, h₁.tau_eq p h₂]

lemma tau_min_exists_measure [MeasurableSingletonClass G] :
    ∃ (μ : Measure G × Measure G),
    IsProbabilityMeasure μ.1 ∧ IsProbabilityMeasure μ.2 ∧
    ∀ (ν₁ : Measure G) [IsProbabilityMeasure ν₁] (ν₂ : Measure G) [IsProbabilityMeasure ν₂],
      (tau p id id μ.1 μ.2) ≤ (tau p id id ν₁ ν₂) := by
  let : TopologicalSpace G := (⊥ : TopologicalSpace G)
  have : DiscreteTopology G := ⟨rfl⟩
  let T : ProbabilityMeasure G × ProbabilityMeasure G → ℝ :=
    fun ⟨μ₁, μ₂⟩ ↦ (tau p id id μ₁ μ₂)
  have T_cont : Continuous T := by apply continuous_tau_restrict_probabilityMeasure
  have : Inhabited G := ⟨0⟩
  obtain ⟨μ, _, hμ⟩ := @IsCompact.exists_isMinOn ℝ (ProbabilityMeasure G × ProbabilityMeasure G)
                          _ _ _ _ Set.univ isCompact_univ ⟨default, trivial⟩ T T_cont.continuousOn
  use ⟨μ.1.toMeasure, μ.2.toMeasure⟩
  refine ⟨μ.1.prop, μ.2.prop, ?_⟩
  intro ν₁ Pν₁ ν₂ Pν₂
  rw [isMinOn_univ_iff] at hμ
  let ν : ProbabilityMeasure G × ProbabilityMeasure G := ⟨⟨ν₁, Pν₁⟩, ν₂, Pν₂⟩
  exact hμ ν

lemma tau_minimizer_exists [MeasurableSingletonClass G] :
    ∃ (Ω : Type uG) (_ : MeasureSpace Ω) (X₁ : Ω → G) (X₂ : Ω → G),
    Measurable X₁ ∧ Measurable X₂ ∧ IsProbabilityMeasure (ℙ : Measure Ω) ∧
    TauMinimizes p X₁ X₂ := by
  let μ := (tau_min_exists_measure p).choose
  have : IsProbabilityMeasure μ.1 := (tau_min_exists_measure p).choose_spec.1
  have : IsProbabilityMeasure μ.2 := (tau_min_exists_measure p).choose_spec.2.1
  have P : IsProbabilityMeasure (μ.1.prod μ.2) := by infer_instance
  let M : MeasureSpace (G × G) := ⟨μ.1.prod μ.2⟩
  refine ⟨G × G, M, Prod.fst, Prod.snd, measurable_fst, measurable_snd, P, ?_⟩
  intro ν₁ h₁ ν₂ h₂
  have A : (tau p (@Prod.fst G G) (@Prod.snd G G) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = (tau p id id μ.1 μ.2) :=
    ProbabilityTheory.IdentDistrib.tau_eq p IdentDistrib.fst_id IdentDistrib.snd_id
  convert (tau_min_exists_measure p).choose_spec.2.2 ν₁ ν₂

variable [MeasureSpace Ω] [hΩ₁ : MeasureSpace Ω'₁] [hΩ₂ : MeasureSpace Ω'₂]
  [IsProbabilityMeasure (ℙ : Measure Ω)]
  [IsProbabilityMeasure (ℙ : Measure Ω'₁)] [IsProbabilityMeasure (ℙ : Measure Ω'₂)]
  {X₁ : Ω → G} {X₂ : Ω → G} {X₁' : Ω'₁ → G} {X₂' : Ω'₂ → G}

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] [Finite G]
  [IsProbabilityMeasure (ℙ : Measure Ω)] in
lemma is_tau_min (h : TauMinimizes p X₁ X₂) (h1 : Measurable X₁') (h2 : Measurable X₂') :
    (tau p X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (tau p X₁' X₂' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
  let ν₁ := (ℙ : Measure Ω'₁).map X₁'
  let ν₂ := (ℙ : Measure Ω'₂).map X₂'
  have B : (tau p X₁' X₂' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = (tau p id id ν₁ ν₂) :=
    (identDistrib_id_right h1.aemeasurable).tau_eq p (identDistrib_id_right h2.aemeasurable)
  convert h ν₁ ν₂

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] [Finite G]
  [IsProbabilityMeasure (ℙ : Measure Ω)] in

lemma distance_ge_of_min (h : TauMinimizes p X₁ X₂) (h1 : Measurable X₁') (h2 : Measurable X₂') :
    (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - p.η * ((rdist p.X₀₁ X₁' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - p.η * ((rdist p.X₀₂ X₂' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))
      ≤ (rdist X₁' X₂' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
  have Z := is_tau_min p h h1 h2
  simp [tau] at Z
  linarith

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] [Finite G]
  [IsProbabilityMeasure (ℙ : Measure Ω)] in

lemma distance_ge_of_min' {Ω'₁ Ω'₂ : Type*} (h : TauMinimizes p X₁ X₂)
    [MeasurableSpace Ω'₁] [MeasurableSpace Ω'₂] {μ : Measure Ω'₁} {μ' : Measure Ω'₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {X₁' : Ω'₁ → G} {X₂' : Ω'₂ → G}
    (h1 : Measurable X₁') (h2 : Measurable X₂') :
    (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - p.η * ((rdist p.X₀₁ X₁' ℙ μ) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))
      - p.η * ((rdist p.X₀₂ X₂' ℙ μ') - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ (rdist X₁' X₂' μ μ') := by
  set M1 : MeasureSpace Ω'₁ := { volume := μ }
  set M2 : MeasureSpace Ω'₂ := { volume := μ' }
  exact distance_ge_of_min p h h1 h2

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]
  [IsProbabilityMeasure (ℙ : Measure Ω)] in

lemma condRuzsaDistance_ge_of_min [MeasurableSingletonClass G]
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (h : TauMinimizes p X₁ X₂) (h1 : Measurable X₁') (h2 : Measurable X₂')
    (Z : Ω'₁ → S) (W : Ω'₂ → T) (hZ : Measurable Z) (hW : Measurable W) :
    (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - p.η * ((condRuzsaDist' p.X₀₁ X₁' Z MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))
      - p.η * ((condRuzsaDist' p.X₀₂ X₂' W MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ (condRuzsaDist X₁' Z X₂' W MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
  have hz (a : ℝ) : a = ∑ z ∈ FiniteRange.toFinset Z, Measure.real ℙ (Z ⁻¹' {z}) * a := by
    simp_rw [← Finset.sum_mul, ← map_measureReal_apply hZ (MeasurableSet.singleton _),
      sum_measureReal_singleton]
    rw [FiniteRange.real_full hZ]
    simp
  have hw (a : ℝ) : a = ∑ w ∈ FiniteRange.toFinset W, Measure.real ℙ (W ⁻¹' {w}) * a := by
    simp_rw [← Finset.sum_mul, ← map_measureReal_apply hW (MeasurableSet.singleton _),
      sum_measureReal_singleton]
    rw [FiniteRange.real_full hW]
    simp
  rw [condRuzsaDist_eq_sum h1 hZ h2 hW, condRuzsaDist'_eq_sum h1 hZ, hz (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume),
    hz (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume), hz (p.η * ((condRuzsaDist' p.X₀₂ X₂' W MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))),
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [condRuzsaDist'_eq_sum h2 hW, hw (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume),
    hw (Measure.real ℙ (Z ⁻¹' {z}) * (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - p.η * (Measure.real ℙ (Z ⁻¹' {z}) *
      (rdist p.X₀₁ X₁' ℙ (ℙ[|Z ← z])) - Measure.real ℙ (Z ⁻¹' {z}) * (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))),
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  rcases eq_or_ne (Measure.real ℙ (Z ⁻¹' {z})) 0 with hpz | hpz
  · simp [hpz]
  rcases eq_or_ne (Measure.real ℙ (W ⁻¹' {w})) 0 with hpw | hpw
  · simp [hpw]
  set μ := (hΩ₁.volume)[|Z ← z]
  have hμ : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_real hpz
  set μ' := ℙ[|W ← w]
  have hμ' : IsProbabilityMeasure μ' := cond_isProbabilityMeasure_of_real hpw
  suffices (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - p.η * ((rdist p.X₀₁ X₁' volume μ) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) -
    p.η * ((rdist p.X₀₂ X₂' volume μ') - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ (rdist X₁' X₂' μ μ') by
    replace this := mul_le_mul_of_nonneg_left this
      (show 0 ≤ (Measure.real ℙ (Z ⁻¹' {z})) * (Measure.real ℙ (W ⁻¹' {w})) by positivity)
    convert this using 1
    ring
  exact distance_ge_of_min' p h h1 h2
