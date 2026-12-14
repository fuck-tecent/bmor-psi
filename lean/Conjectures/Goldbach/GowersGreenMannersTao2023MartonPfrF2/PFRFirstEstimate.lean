import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRFibring
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRTauFunctional

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/FirstEstimate.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory

variable {G : Type*} [addgroup : AddCommGroup G] [Finite G] [hG : MeasurableSpace G]
  [MeasurableSingletonClass G]

variable {Ω₀₁ Ω₀₂ : Type*} [MeasureSpace Ω₀₁] [MeasureSpace Ω₀₂]

variable (p : refPackage Ω₀₁ Ω₀₂ G)

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

variable (X₁ X₂ X₁' X₂' : Ω → G)
  (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₁' : Measurable X₁') (hX₂' : Measurable X₂')

variable (h₁ : IdentDistrib X₁ X₁') (h₂ : IdentDistrib X₂ X₂')
variable (h_indep : iIndepFun ![X₁, X₂, X₂', X₁'])
variable (h_min : TauMinimizes p X₁ X₂)

include h_indep hX₁ hX₂ hX₁' hX₂' h₁ h₂ in

lemma rdist_add_rdist_add_condMutual_eq [Module (ZMod 2) G] :
    (rdist (X₁ + X₂') (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (condRuzsaDist X₁ (X₁ + X₂') X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
      + (ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume) = 2 * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by
  cases nonempty_fintype G
  have h0 : ![X₁, X₂, X₂', X₁'] 0 = X₁ := rfl
  have h1 : ![X₁, X₂, X₂', X₁'] 1 = X₂ := rfl
  have h2 : ![X₁, X₂, X₂', X₁'] 2 = X₂' := rfl
  have h3 : ![X₁, X₂, X₂', X₁'] 3 = X₁' := rfl
  have h := sum_of_rdist_eq_char_2 ![X₁, X₂, X₂', X₁'] h_indep
    (fun i => by fin_cases i <;> assumption)
  rw [h0, h1, h2, h3] at h
  have heq : (rdist X₂' X₁' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by
    rw [rdist_symm]
    apply h₁.symm.rdist_congr h₂.symm
  rw [heq] at h
  convert h.symm using 1
  · congr 2 <;> abel
  · ring

include h_min hX₁ hX₂ hX₁' hX₂' in

lemma rdist_of_sums_ge :
    (rdist (X₁ + X₂') (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≥
      ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - p.η * ((rdist p.X₀₁ (X₁ + X₂') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))
        - p.η * ((rdist p.X₀₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) :=
  distance_ge_of_min _ h_min (hX₁.add hX₂') (hX₂.add hX₁')

include h_min hX₁ hX₂ hX₁' hX₂' in

lemma condRuzsaDist_of_sums_ge :
    (condRuzsaDist X₁ (X₁ + X₂') X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≥
      ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - p.η * ((condRuzsaDist' p.X₀₁ X₁ (X₁ + X₂') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))
        - p.η * ((condRuzsaDist' p.X₀₂ X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) :=
  condRuzsaDistance_ge_of_min _ h_min hX₁ hX₂ _ _ (by fun_prop) (by fun_prop)

variable [Module (ZMod 2) G]

include hX₁ hX₂' h_indep h₂ in

lemma diff_rdist_le_1 [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] :
    (rdist p.X₀₁ (X₁ + X₂') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))/2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/4 - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/4 := by
  have h : IndepFun X₁ X₂' := by simpa using h_indep.indepFun (show (0 : Fin 4) ≠ 2 by decide)
  convert condRuzsaDist_diff_le' ℙ p.hmeas1 hX₁ hX₂' h using 4
  · exact h₂.rdist_congr_right hX₁.aemeasurable
  · exact h₂.entropy_congr

include hX₁' hX₂ h_indep h₁ in

lemma diff_rdist_le_2 [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] :
    (rdist p.X₀₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))/2 + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/4 - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/4 := by
  have h : IndepFun X₂ X₁' := by simpa using h_indep.indepFun (show (1 : Fin 4) ≠ 3 by decide)
  convert condRuzsaDist_diff_le' ℙ p.hmeas2 hX₂ hX₁' h using 4
  · rw [rdist_symm]
    exact h₁.rdist_congr_right hX₂.aemeasurable
  · exact h₁.entropy_congr

include h_indep hX₁ hX₂' h₂ in

lemma diff_rdist_le_3 [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] :
    (condRuzsaDist' p.X₀₁ X₁ (X₁ + X₂') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))/2 + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/4 - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/4 := by
  have h : IndepFun X₁ X₂' := by simpa using h_indep.indepFun (show (0 : Fin 4) ≠ 2 by decide)
  convert condRuzsaDist_diff_le''' ℙ p.hmeas1 hX₁ hX₂' h using 3
  · rw [h₂.rdist_congr_right hX₁.aemeasurable]
  · apply h₂.entropy_congr

include h_indep hX₂ hX₁' h₁

lemma diff_rdist_le_4 [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] :
    (condRuzsaDist' p.X₀₂ X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))/2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/4 - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/4 := by
  have h : IndepFun X₂ X₁' := by simpa using h_indep.indepFun (show (1 : Fin 4) ≠ 3 by decide)
  convert condRuzsaDist_diff_le''' ℙ p.hmeas2 hX₂ hX₁' h using 3
  · rw [rdist_symm, h₁.rdist_congr_right hX₂.aemeasurable]
  · apply h₁.entropy_congr

include hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_min in

lemma first_estimate
    [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] :
    ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)) ≤ 2 * p.η * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by
  have v1 := rdist_add_rdist_add_condMutual_eq X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
  have v2 := rdist_of_sums_ge p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_› ‹_›
  have v3 := condRuzsaDist_of_sums_ge p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› (by fun_prop) (by aesop)
  have v4 := mul_le_mul_of_nonneg_left (diff_rdist_le_1 p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_›) p.hη.le
  have v5 := mul_le_mul_of_nonneg_left (diff_rdist_le_2 p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_›) p.hη.le
  have v6 := mul_le_mul_of_nonneg_left (diff_rdist_le_3 p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_›) p.hη.le
  have v7 := mul_le_mul_of_nonneg_left (diff_rdist_le_4 p X₁ X₂ X₁' X₂' ‹_› ‹_› ‹_› ‹_›) p.hη.le
  linarith [v1, v2, v3, v4, v5, v6, v7]

include hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_min in

lemma ent_ofsum_le
    [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] :
    (ProbabilityTheory.entropy (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume) ≤ (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/2 + (2+p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)) := by
  let D := (rdist (X₁ + X₂') (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  let Dcc := (condRuzsaDist X₁ (X₁ + X₂') X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  let D1 := (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  let Dc1 := (condRuzsaDist' p.X₀₁ X₁ (X₁ + X₂') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  let D2 := (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  let Dc2 := (condRuzsaDist' p.X₀₂ X₂ (X₂ + X₁') MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
  have lem68 : D + Dcc + ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)) = 2 * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) :=
    rdist_add_rdist_add_condMutual_eq _ _ _ _ hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep
  have lem610 : Dcc ≥ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - p.η * (Dc1 - D1) - p.η * (Dc2 - D2) :=
    condRuzsaDist_of_sums_ge p X₁ X₂ X₁' X₂' hX₁ hX₂ (by fun_prop) (by aesop) h_min
  have lem611c : Dc1 - D1 ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) / 2 + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 4 - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 4 :=
    diff_rdist_le_3 p X₁ X₂ X₁' X₂' hX₁ hX₂' h₂ h_indep
  have lem611d : Dc2 - D2 ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) / 2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 4 - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 4 :=
    diff_rdist_le_4 p X₁ X₂ X₁' X₂' hX₂ hX₁' h₁ h_indep
  have aux : D + ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)) ≤ (1 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by
    calc D + ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume))
       ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + p.η * (Dc1 - D1) + p.η * (Dc2 - D2) := ?_
     _ ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + p.η * (((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) / 2 + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 4 - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 4) + p.η * (((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) / 2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 4 - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 4) := ?_
     _ = (1 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by ring
    · linarith
    · gcongr <;> exact p.hη.le
  have ent_sub_eq_ent_add : (ProbabilityTheory.entropy (X₁ + X₂' - (X₂ + X₁')) MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy (X₁ + X₂' + (X₂ + X₁')) MeasureTheory.MeasureSpace.volume) := by
    simp [ZModModule.sub_eq_add]
  have rw₁ : X₁ + X₂' + (X₂ + X₁') = X₁ + X₂ + X₁' + X₂' := by abel
  have ind_aux : IndepFun (X₁ + X₂') (X₂ + X₁') := by
    exact iIndepFun.indepFun_add_add h_indep (fun i ↦ by fin_cases i <;> assumption) 0 2 1 3
      (by decide) (by decide) (by decide) (by decide)
  have ind : D = (ProbabilityTheory.entropy (X₁ + X₂' - (X₂ + X₁')) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) / 2 - (ProbabilityTheory.entropy (X₂ + X₁') MeasureTheory.MeasureSpace.volume) / 2 :=
    ind_aux.rdist_eq (by fun_prop) (by fun_prop)
  rw [ind, ent_sub_eq_ent_add, rw₁] at aux
  have obs : (ProbabilityTheory.entropy (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume) ≤ (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) / 2 + (ProbabilityTheory.entropy (X₂ + X₁') MeasureTheory.MeasureSpace.volume) / 2 + (1 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)) := by
    linarith
  have rw₂ : (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) = ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/2 := by
    have HX₂_eq : (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy X₂' MeasureTheory.MeasureSpace.volume) :=
      congr_arg (fun (μ : Measure G) ↦ measureEntropy (μ := μ)) h₂.map_eq
    have k_eq : ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) = (ProbabilityTheory.entropy (X₁ - X₂') MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 2 - (ProbabilityTheory.entropy X₂' MeasureTheory.MeasureSpace.volume) / 2 := by
      have k_eq_aux : ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) = (rdist X₁ X₂' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := h₂.rdist_congr_right hX₁.aemeasurable
      rw [k_eq_aux]
      exact (h_indep.indepFun (show (0 : Fin 4) ≠ 2 by decide)).rdist_eq hX₁ hX₂'
    rw [k_eq, ← ZModModule.sub_eq_add, ← HX₂_eq]
    ring
  have rw₃ : (ProbabilityTheory.entropy (X₂ + X₁') MeasureTheory.MeasureSpace.volume) = ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume)/2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume)/2 := by
    have HX₁_eq : (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy X₁' MeasureTheory.MeasureSpace.volume) :=
      congr_arg (fun (μ : Measure G) ↦ measureEntropy (μ := μ)) h₁.map_eq
    have k_eq' : ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) = (ProbabilityTheory.entropy (X₁' - X₂) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁' MeasureTheory.MeasureSpace.volume) / 2 - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 2 := by
      have k_eq_aux : ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) = (rdist X₁' X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := h₁.rdist_congr_left hX₂.aemeasurable
      rw [k_eq_aux]
      exact (h_indep.indepFun (show (3 : Fin 4) ≠ 1 by decide)).rdist_eq hX₁' hX₂
    rw [add_comm X₂ X₁', k_eq', ← ZModModule.sub_eq_add, ← HX₁_eq]
    ring
  calc (ProbabilityTheory.entropy (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume)
      ≤ (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) / 2 + (ProbabilityTheory.entropy (X₂ + X₁') MeasureTheory.MeasureSpace.volume) / 2 + (1 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume))  := obs
    _ = (((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 2) / 2
        + (((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 2) / 2 + (1 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume))  := by rw [rw₂, rw₃]
    _ = (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) / 2 + (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) / 2 + (2 + p.η) * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo (X₁ + X₂) (X₁' + X₂) (X₁ + X₂ + X₁' + X₂') MeasureTheory.MeasureSpace.volume))              := by ring
