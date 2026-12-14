import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRFirstEstimate
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRSecondEstimate

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/Endgame.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory

variable {G : Type*} [AddCommGroup G] [Finite G] [hG : MeasurableSpace G]
  [MeasurableSingletonClass G]

variable {Ω₀₁ Ω₀₂ : Type*} [MeasureSpace Ω₀₁] [MeasureSpace Ω₀₂]
  [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]

variable (p : refPackage Ω₀₁ Ω₀₂ G)

variable {Ω : Type*} [mΩ : MeasureSpace Ω]

variable (X₁ X₂ X₁' X₂' : Ω → G)
  (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₁' : Measurable X₁') (hX₂' : Measurable X₂')

variable (h₁ : IdentDistrib X₁ X₁') (h₂ : IdentDistrib X₂ X₂')

variable (h_indep : iIndepFun ![X₁, X₂, X₁', X₂'])

variable (h_min : TauMinimizes p X₁ X₂)

private lemma hmeas2 {G : Type*} [AddCommGroup G] [Finite G] [hG : MeasurableSpace G]
    [MeasurableSingletonClass G] :
    Measurable fun p : Fin 4 → G => ((p 0 + p 1, p 0 + p 2), p 0 + p 1 + p 2 + p 3) := by
  fun_prop

include h_indep hX₁ hX₂ hX₁' hX₂' h₁ in

lemma I₃_eq [IsProbabilityMeasure (ℙ : Measure Ω)] : (ProbabilityTheory.condMutualInfo ((X₁' + X₂)) ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) = ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume)) := by
  have h_indep2 : iIndepFun ![X₁', X₂, X₁, X₂'] := by
    exact h_indep.reindex_four_cbad
  have hident : IdentDistrib (fun a (i : Fin 4) => ![X₁, X₂, X₁', X₂'] i a)
    (fun a (j : Fin 4) => ![X₁', X₂, X₁, X₂'] j a) := by
    exact { aemeasurable_fst := by
              apply Measurable.aemeasurable
              rw [measurable_pi_iff]
              intro x
              fin_cases x;
              all_goals aesop
            aemeasurable_snd := by
              apply Measurable.aemeasurable
              rw [measurable_pi_iff]
              intro x
              fin_cases x;
              all_goals aesop
            map_eq := by
              rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
                (Fin.cases hX₁.aemeasurable <| Fin.cases hX₂.aemeasurable <|
                Fin.cases hX₁'.aemeasurable <| Fin.cases hX₂'.aemeasurable Fin.rec0)).mp h_indep,
                (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
                (Fin.cases hX₁'.aemeasurable <| Fin.cases hX₂.aemeasurable <|
                Fin.cases hX₁.aemeasurable <| Fin.cases hX₂'.aemeasurable Fin.rec0)).mp h_indep2]
              congr
              ext i
              fin_cases i
              all_goals simp [h₁.map_eq] }
  have hmeas1 : Measurable (fun p : Fin 4 → G => (p 0 + p 1, p 0 + p 1 + p 2 + p 3)) := by
    fun_prop
  have hUVS : IdentDistrib (pfrRandomPair (X₁ + X₂) (X₁ + X₂ + X₁' + X₂')) (pfrRandomPair (X₁' + X₂) (X₁ + X₂ + X₁' + X₂')) := by
    convert! hident.comp hmeas1; simp; abel
  have hUVWS : IdentDistrib (pfrRandomPair (pfrRandomPair (X₁ + X₂) (X₁' + X₁)) (X₁ + X₂ + X₁' + X₂')) (pfrRandomPair (pfrRandomPair (X₁' + X₂) (X₁' + X₁)) (X₁ + X₂ + X₁' + X₂')) := by
    convert (hident.comp hmeas2) <;> simp <;> abel
  have hU : Measurable (X₁ + X₂) := Measurable.add hX₁ hX₂
  have hV : Measurable (X₁' + X₂) := Measurable.add hX₁' hX₂
  have hW : Measurable (X₁' + X₁) := Measurable.add hX₁' hX₁
  have hS : Measurable (X₁ + X₂ + X₁' + X₂') := by fun_prop
  rw [condMutualInfo_eq hV hW hS, condMutualInfo_eq hU hW hS, chain_rule'' ℙ hU hS,
    chain_rule'' ℙ hV hS, chain_rule'' ℙ hW hS, chain_rule'' ℙ _ hS, chain_rule'' ℙ _ hS,
    hUVS.entropy_congr, hUVWS.entropy_congr]
  · exact Measurable.prod hU hW
  · exact Measurable.prod hV hW

include h_indep hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_min in

lemma sum_condMutual_le [Module (ZMod 2) G] [IsProbabilityMeasure (ℙ : Measure Ω)] :
    (ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo ((X₁' + X₂)) ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo ((X₁' + X₁)) ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume)
      ≤ 6 * p.η * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - (1 - 5 * p.η) / (1 - p.η) * (2 * p.η * ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume))) := by
  have : (ProbabilityTheory.condMutualInfo ((X₁' + X₁)) ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) = ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume)) := condMutualInfo_comm (by fun_prop) (by fun_prop) ..
  rw [I₃_eq, this]
  any_goals simpa
  have h₂ := second_estimate p X₁ X₂ X₁' X₂' hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep h_min
  have : 0 < 1 - p.η := by linarith [p.hη']
  field_simp at h₂ ⊢
  linarith

include h_indep h₁ h₂ in
lemma hU [IsProbabilityMeasure (ℙ : Measure Ω)] : (ProbabilityTheory.entropy ((X₁ + X₂)) MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy (X₁' + X₂') MeasureTheory.MeasureSpace.volume) :=
  IdentDistrib.entropy_congr (h₁.add h₂
    (h_indep.indepFun (show (0 : Fin 4) ≠ 1 by norm_cast))
     (h_indep.indepFun (show (2 : Fin 4) ≠ 3 by norm_cast)))

variable {X₁ X₂ X₁' X₂'} in
include h_indep hX₁ hX₂ hX₁' hX₂' in
lemma independenceCondition1 :
    iIndepFun ![X₁, X₂, X₁' + X₂'] :=
  h_indep.apply_two_last hX₁ hX₂ hX₁' hX₂' measurable_add

include h₁ h₂ h_indep in
lemma hV [IsProbabilityMeasure (ℙ : Measure Ω)] : (ProbabilityTheory.entropy ((X₁' + X₂)) MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) :=
  IdentDistrib.entropy_congr (h₁.symm.add h₂
    (h_indep.indepFun (show (2 : Fin 4) ≠ 1 by norm_cast))
    (h_indep.indepFun (show (0 : Fin 4) ≠ 3 by norm_cast)))

include h_indep hX₁ hX₂ hX₁' hX₂' in
variable {X₁ X₂ X₁' X₂'} in
lemma independenceCondition2 :
    iIndepFun ![X₂, X₁, X₁' + X₂'] :=
  independenceCondition1 hX₂ hX₁ hX₁' hX₂' h_indep.reindex_four_bacd

include h_indep hX₁ hX₂ hX₁' hX₂' in
variable {X₁ X₂ X₁' X₂'} in
lemma independenceCondition3 :
    iIndepFun ![X₁', X₂, X₁ + X₂'] :=
  independenceCondition1 hX₁' hX₂ hX₁ hX₂' h_indep.reindex_four_cbad

include h_indep hX₁ hX₂ hX₁' hX₂' in
variable {X₁ X₂ X₁' X₂'} in
lemma independenceCondition4 :
    iIndepFun ![X₂, X₁', X₁ + X₂'] :=
  independenceCondition1 hX₂ hX₁' hX₁ hX₂' h_indep.reindex_four_bcad

include h_indep hX₁ hX₂ hX₁' hX₂' in
variable {X₁ X₂ X₁' X₂'} in
lemma independenceCondition5 :
    iIndepFun ![X₁, X₁', X₂ + X₂'] :=
  independenceCondition1 hX₁ hX₁' hX₂ hX₂' h_indep.reindex_four_acbd

include h_indep hX₁ hX₂ hX₁' hX₂' in
variable {X₁ X₂ X₁' X₂'} in
lemma independenceCondition6 :
    iIndepFun ![X₂, X₂', X₁' + X₁] :=
  independenceCondition1 hX₂ hX₂' hX₁' hX₁ h_indep.reindex_four_bdca

include h_indep hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_min in

lemma sum_dist_diff_le [IsProbabilityMeasure (ℙ : Measure Ω)] [Module (ZMod 2) G] :
    ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤ (6 - 3 * p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + 3 * (2*p.η*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume))) := by
  let X₀₁ := p.X₀₁
  let X₀₂ := p.X₀₂
  have ineq1 : (condRuzsaDist' X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₁ ℙ))/2 := by
    have aux1 : (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁ + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁' + X₂') MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) := by
      rw [hU X₁ X₂ X₁' X₂' h₁ h₂ h_indep]; ring
    have aux2 : (condRuzsaDist' X₀₁ ((X₁ + X₂)) ((X₁ + X₂) + (X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
            ≤ ((ProbabilityTheory.entropy ((X₁ + X₂) + (X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁ + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁' + X₂') MeasureTheory.MeasureSpace.volume)) / 2 :=
      condRuzsaDist_diff_ofsum_le ℙ (hX := p.hmeas1) (hY := hX₁) (hZ := hX₂)
      (Measurable.add hX₁' hX₂') (independenceCondition1 hX₁ hX₂ hX₁' hX₂' h_indep)
    rw [← add_assoc, aux1] at aux2
    linarith [aux2]
  have ineq2 : (condRuzsaDist' X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₂ ℙ))/2 := by
    have aux1 : (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁ + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁' + X₂') MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) := by
      rw [hU X₁ X₂ X₁' X₂' h₁ h₂ h_indep] ; ring
    have aux2 : (condRuzsaDist' X₀₂ ((X₁ + X₂)) ((X₁ + X₂) + (X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
            ≤ ((ProbabilityTheory.entropy ((X₁ + X₂) + (X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁ + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁' + X₂') MeasureTheory.MeasureSpace.volume)) / 2 := by
      rw [(show (X₁ + X₂) = X₂ + X₁ from add_comm _ _)]
      apply condRuzsaDist_diff_ofsum_le ℙ (p.hmeas2) (hX₂) (hX₁)
        (Measurable.add hX₁' hX₂') (independenceCondition2 hX₁ hX₂ hX₁' hX₂' h_indep)
    rw [← add_assoc, aux1] at aux2
    linarith [aux2]
  have V_add_eq : (X₁' + X₂) + (X₁ + X₂') = (X₁ + X₂ + X₁' + X₂') := by abel
  have ineq3 : (condRuzsaDist' X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₁ ℙ))/2 := by
    have aux2 : (condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁' + X₂) + (X₁ + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁' MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
            ≤ ((ProbabilityTheory.entropy ((X₁' + X₂) + (X₁ + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁' + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁' MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume)) / 2 :=
      condRuzsaDist_diff_ofsum_le ℙ (p.hmeas1) (hX₁') (hX₂) (Measurable.add hX₁ hX₂')
      (independenceCondition3 hX₁ hX₂ hX₁' hX₂' h_indep)
    have aux1 : (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁' + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₁' MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₁ ℙ) := by
      rw [hV X₁ X₂ X₁' X₂' h₁ h₂ h_indep, h₁.entropy_congr]; ring
    rw [← h₁.rdist_congr_right p.hmeas1.aemeasurable, V_add_eq, aux1] at aux2
    linarith [aux2]
  have ineq4 : (condRuzsaDist' X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₂ ℙ))/2 := by
    have aux2 : (condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁' + X₂) + (X₁ + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)
            ≤ ((ProbabilityTheory.entropy ((X₁' + X₂) + (X₁ + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁' + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume)) / 2 := by
      rw [(show (X₁' + X₂) = X₂ + X₁' from add_comm _ _)]
      apply condRuzsaDist_diff_ofsum_le ℙ (p.hmeas2) (hX₂) (hX₁') (Measurable.add hX₁ hX₂')
        (independenceCondition4 hX₁ hX₂ hX₁' hX₂' h_indep)
    have aux1 : (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.entropy ((X₁' + X₂)) MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy X₂ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy (X₁ + X₂') MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₂ ℙ) := by
      rw [hV X₁ X₂ X₁' X₂' h₁ h₂ h_indep]; ring
    rw [V_add_eq, aux1] at aux2
    linarith [aux2]
  let W' := X₂ + X₂'
  have ineq5 : (condRuzsaDist' X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) + (ProbabilityTheory.entropy ((X₁' + X₁)) ℙ) - (ProbabilityTheory.entropy X₁ ℙ) - (ProbabilityTheory.entropy W' ℙ))/2 := by
    have := condRuzsaDist_diff_ofsum_le ℙ p.hmeas1 hX₁ hX₁' (Measurable.add hX₂ hX₂')
      (independenceCondition5 hX₁ hX₂ hX₁' hX₂' h_indep)
    grind
  have ineq6 : (condRuzsaDist' X₀₂ W' ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) + (ProbabilityTheory.entropy W' ℙ) - (ProbabilityTheory.entropy X₂ ℙ) - (ProbabilityTheory.entropy ((X₁' + X₁)) ℙ))/2 := by
    have := condRuzsaDist_diff_ofsum_le ℙ p.hmeas2 hX₂ hX₂' (Measurable.add hX₁' hX₁)
      (independenceCondition6 hX₁ hX₂ hX₁' hX₂' h_indep)
    grind
  have dist_eq : (condRuzsaDist' X₀₂ W' ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = (condRuzsaDist' X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
    have S_eq : (X₁ + X₂ + X₁' + X₂') = (X₂ + X₂') + (X₁' + X₁) := by
      rw [add_comm X₁' X₁, add_assoc _ X₂', add_comm X₂', ← add_assoc X₂, ← add_assoc X₂, add_comm X₂]
    rw [S_eq]
    apply condRuzsaDist'_of_inj_map' p.hmeas2 (hX₂.add hX₂') (hX₁'.add hX₁)

  have ineq7 : ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤
    3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - 3/2 * (ProbabilityTheory.entropy X₁ ℙ) -3/2 * (ProbabilityTheory.entropy X₂ ℙ) := by
    have step₁ : ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤ (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 :=
      calc
        _ = ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by ring
        _ ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₁ ℙ))/2 + ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₂ ℙ))/2 := add_le_add ineq1 ineq2
        _ = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 := by ring
    have step₂ : ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤ (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 :=
      calc  ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))
        _ = (condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := by ring
        _ ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₁ ℙ))/2 + ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (ProbabilityTheory.entropy X₂ ℙ))/2 := add_le_add ineq3 ineq4
        _ = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 := by ring
    have step₃ : ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤ (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 :=
      calc ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) = ((condRuzsaDist' X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + ((condRuzsaDist' X₀₂ W' ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) :=
          by rw [dist_eq]
        _ ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) + (ProbabilityTheory.entropy ((X₁' + X₁)) ℙ) - (ProbabilityTheory.entropy X₁ ℙ) - (ProbabilityTheory.entropy W' ℙ))/2
          + ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) + (ProbabilityTheory.entropy W' ℙ) - (ProbabilityTheory.entropy X₂ ℙ) - (ProbabilityTheory.entropy ((X₁' + X₁)) ℙ))/2 := add_le_add ineq5 ineq6
        _ = (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2 := by ring
    calc ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) ≤ ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2) +
      ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2) + ((ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))/2) := add_le_add (add_le_add step₁ step₂) step₃
    _ = 3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - 3/2 * (ProbabilityTheory.entropy X₁ ℙ) -3/2 * (ProbabilityTheory.entropy X₂ ℙ) := by ring
  have h_indep' : iIndepFun ![X₁, X₂, X₂', X₁'] := by
    refine .of_precomp (Equiv.swap (2 : Fin 4) 3).surjective ?_
    convert h_indep using 1
    ext x
    fin_cases x ; all_goals { aesop }
  have ineq8 : 3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) ≤ 3/2 * ((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ)) + 3*(2+p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - 3*((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume)) :=
    calc 3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) ≤ 3 * ((ProbabilityTheory.entropy X₁ ℙ) / 2 + (ProbabilityTheory.entropy X₂ ℙ) / 2 + (2+p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume))) := by
          gcongr
          exact ent_ofsum_le p X₁ X₂ X₁' X₂' hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep' h_min
      _ = 3/2 * ( (ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ)) + 3*(2+p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - 3*((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume)) := by ring

  calc
        ((condRuzsaDist' p.X₀₁ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁ + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ ((X₁' + X₁)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))
    _ ≤ 3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - 3/2 * (ProbabilityTheory.entropy X₁ ℙ) -3/2 * (ProbabilityTheory.entropy X₂ ℙ) := ineq7
    _ = 3 * (ProbabilityTheory.entropy ((X₁ + X₂ + X₁' + X₂')) ℙ) - (3/2 *((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))) := by ring
    _ ≤ (3/2 * ( (ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ)) + 3*(2+p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - 3*((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume))) - (3/2 *((ProbabilityTheory.entropy X₁ ℙ) + (ProbabilityTheory.entropy X₂ ℙ))) :=
      sub_le_sub_right ineq8 _
    _ = (6 - 3 * p.η)*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) + 3 * (2*p.η*((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) - ((ProbabilityTheory.condMutualInfo ((X₁ + X₂)) ((X₁' + X₂)) ((X₁ + X₂ + X₁' + X₂')) MeasureTheory.MeasureSpace.volume))) := by ring

omit [Finite G] hG [MeasurableSingletonClass G] mΩ in

lemma sum_uvw_eq_zero [Module (ZMod 2) G] : (X₁ + X₂) + (X₁' + X₂) + (X₁' + X₁) = 0 := by
  simp [add_assoc, ← ZModModule.sub_eq_add X₁', ZModModule.add_self]

section construct_good
variable {Ω' : Type*} [MeasureSpace Ω']

omit [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)] in
lemma cond_c_eq_integral [IsProbabilityMeasure (ℙ : Measure Ω')]
    {Y Z : Ω' → G} (hY : Measurable Y) (hZ : Measurable Z) : ((condRuzsaDist' p.X₀₁ Y Z MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ Y Z MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) =
    (Measure.map Z ℙ)[fun z => ((rdist p.X₀₁ Y MeasureTheory.MeasureSpace.volume (ℙ[|Z ← z])) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ Y MeasureTheory.MeasureSpace.volume (ℙ[|Z ← z])) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))] := by
  cases nonempty_fintype G
  simp only [integral_fintype .of_finite, smul_sub, smul_add, smul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  simp_rw [← integral_fintype .of_finite]
  rw [← condRuzsaDist'_eq_integral _ hY hZ, ← condRuzsaDist'_eq_integral _ hY hZ, integral_const,
    integral_const]
  simp

variable {T₁ T₂ T₃ : Ω' → G} (hT : T₁ + T₂ + T₃ = 0)
variable (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hT₃ : Measurable T₃)
  [IsProbabilityMeasure (ℙ : Measure Ω')] [Module (ZMod 2) G]

include hT₁ hT₂ hT₃ hT h_min in

lemma construct_good_prelim :
    ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ ((ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₃ T₁ MeasureTheory.MeasureSpace.volume)) + p.η * ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + p.η * ((ProbabilityTheory.mutualInfo T₁ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume))/2 := by
  let sum1 : ℝ := (Measure.map T₃ ℙ)[fun t ↦ (rdist T₁ T₂ (ℙ[|T₃ ⁻¹' {t}]) (ℙ[|T₃ ⁻¹' {t}]))]
  let sum2 : ℝ := (Measure.map T₃ ℙ)[fun t ↦ (rdist p.X₀₁ T₁ ℙ (ℙ[|T₃ ⁻¹' {t}])) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)]
  let sum3 : ℝ := (Measure.map T₃ ℙ)[fun t ↦ (rdist p.X₀₂ T₂ ℙ (ℙ[|T₃ ⁻¹' {t}])) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)]
  let sum4 : ℝ := (Measure.map T₃ ℙ)[fun t ↦ ((rdist T₁ T₂ (ℙ[|T₃ ⁻¹' {t}]) (ℙ[|T₃ ⁻¹' {t}])) + p.η * ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume (ℙ[|T₃ ⁻¹' {t}])) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume (ℙ[|T₃ ⁻¹' {t}])) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))))]
  have hp.η : 0 ≤ p.η := by linarith [p.hη]
  have h2T₃ : T₃ = T₁ + T₂ :=
    calc T₃ = T₁ + T₂ + T₃ - T₃ := by rw [hT, zero_sub]; simp [ZModModule.neg_eq_self]
      _ = T₁ + T₂ := by rw [add_sub_cancel_right]
  have h2T₁ : T₁ = T₂ + T₃ := by simp [h2T₃, add_left_comm, ZModModule.add_self]
  have h2T₂ : T₂ = T₃ + T₁ := by simp [h2T₁, add_left_comm, ZModModule.add_self]
  have h1 : sum1 ≤ ((ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₃ T₁ MeasureTheory.MeasureSpace.volume)) := by
    have h1 : sum1 ≤ 3 * (ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + 2 * (ProbabilityTheory.entropy T₃ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy T₁ MeasureTheory.MeasureSpace.volume) - (ProbabilityTheory.entropy T₂ MeasureTheory.MeasureSpace.volume) := by
      subst h2T₃; exact ent_bsg hT₁ hT₂
    have h2 : (ProbabilityTheory.entropy ((pfrRandomPair T₂ T₃)) MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((pfrRandomPair T₁ T₂)) MeasureTheory.MeasureSpace.volume) := by
      rw [h2T₃, entropy_add_right', entropy_comm] <;> assumption
    have h3 : (ProbabilityTheory.entropy ((pfrRandomPair T₁ T₂)) MeasureTheory.MeasureSpace.volume) = (ProbabilityTheory.entropy ((pfrRandomPair T₃ T₁)) MeasureTheory.MeasureSpace.volume) := by
      rw [h2T₃, entropy_add_left, entropy_comm] <;> assumption
    simp_rw [mutualInfo_def] at h1 ⊢; linarith
  have h2 : p.η * sum2 ≤ p.η * ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₁ T₃ MeasureTheory.MeasureSpace.volume) / 2) := by
    have : sum2 = (condRuzsaDist' p.X₀₁ T₁ T₃ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
      simp only [integral_sub .of_finite .of_finite, integral_const, smul_eq_mul, sum2]
      simp [condRuzsaDist'_eq_sum hT₁ hT₃, integral_eq_setIntegral
        (FiniteRange.ae_mem_toFinset hT₃.aemeasurable), setIntegral_finset _ .finset,
        map_measureReal_apply hT₃ (.singleton _)]
    gcongr
    linarith [condRuzsaDist_le' ℙ ℙ p.hmeas1 hT₁ hT₃]
  have h3 : p.η * sum3 ≤ p.η * ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) / 2) := by
    have : sum3 = (condRuzsaDist' p.X₀₂ T₂ T₃ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
      simp only [integral_sub .of_finite .of_finite, integral_const, smul_eq_mul, sum3]
      simp [condRuzsaDist'_eq_sum hT₂ hT₃,
        integral_eq_setIntegral (FiniteRange.ae_mem_toFinset hT₃.aemeasurable),
         setIntegral_finset _ .finset,
        map_measureReal_apply hT₃ (.singleton _)]
    gcongr
    linarith [condRuzsaDist_le' ℙ ℙ p.hmeas2 hT₂ hT₃]
  have h4 : sum4 ≤ ((ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₃ T₁ MeasureTheory.MeasureSpace.volume)) + p.η * ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + p.η * ((ProbabilityTheory.mutualInfo T₁ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume)) / 2 := by
    suffices sum4 = sum1 + p.η * (sum2 + sum3) by linarith
    simp only [sum1, sum2, sum3, sum4, integral_add .of_finite .of_finite, integral_const_mul]
  have hk : ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ sum4 := by
    suffices (Measure.map T₃ ℙ)[fun _ ↦ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))] ≤ sum4 by simpa using this
    refine integral_mono_ae .of_finite .of_finite <| ae_iff_of_countable.2 fun t ht ↦ ?_
    have : IsProbabilityMeasure (ℙ[|T₃ ⁻¹' {t}]) :=
      cond_isProbabilityMeasure (by simpa [hT₃] using ht)
    dsimp only
    linarith only [distance_ge_of_min' (μ := ℙ[|T₃ ⁻¹' {t}]) (μ' := ℙ[|T₃ ⁻¹' {t}]) p h_min hT₁ hT₂]
  exact hk.trans h4

include hT₁ hT₂ hT₃ hT h_min in

lemma construct_good :
    ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ ((ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₃ T₁ MeasureTheory.MeasureSpace.volume)) + (p.η/3) * (((ProbabilityTheory.mutualInfo T₁ T₂ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₂ T₃ MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.mutualInfo T₃ T₁ MeasureTheory.MeasureSpace.volume)) + ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((rdist p.X₀₁ T₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((rdist p.X₀₁ T₃ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₃ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))) := by
  have v2 := construct_good_prelim p X₁ X₂ h_min (by rw [← hT]; abel) hT₁ hT₃ hT₂
  have v3 := construct_good_prelim p X₁ X₂ h_min (by rw [← hT]; abel) hT₂ hT₁ hT₃
  have v6 := construct_good_prelim p X₁ X₂ h_min (by rw [← hT]; abel) hT₃ hT₂ hT₁
  simp only [mutualInfo, entropy_comm hT₂ hT₁, entropy_comm hT₃ hT₁, entropy_comm hT₃ hT₂]
    at *
  linarith

include hT₁ hT₂ hT₃ hT h_min in
omit [IsProbabilityMeasure (ℙ : Measure Ω')] in
lemma construct_good' (μ : Measure Ω') [IsProbabilityMeasure μ] :
    ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ ((ProbabilityTheory.mutualInfo T₁ T₂ μ) + (ProbabilityTheory.mutualInfo T₂ T₃ μ) + (ProbabilityTheory.mutualInfo T₃ T₁ μ)) + (p.η/3) * (((ProbabilityTheory.mutualInfo T₁ T₂ μ) + (ProbabilityTheory.mutualInfo T₂ T₃ μ) + (ProbabilityTheory.mutualInfo T₃ T₁ μ)) + ((rdist p.X₀₁ T₁ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₁ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((rdist p.X₀₁ T₂ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₂ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((rdist p.X₀₁ T₃ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((rdist p.X₀₂ T₃ MeasureTheory.MeasureSpace.volume μ) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))) := by
  let : MeasureSpace Ω' := ⟨μ⟩
  apply construct_good p X₁ X₂ h_min hT hT₁ hT₂ hT₃

variable {R : Ω' → G} (hR : Measurable R)

omit [AddCommGroup G] in
lemma delta'_eq_integral :
    ((ProbabilityTheory.condMutualInfo T₁ T₂ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₂ T₃ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₃ T₁ R MeasureTheory.MeasureSpace.volume)) = (Measure.map R ℙ)[fun r => ((ProbabilityTheory.mutualInfo T₁ T₂ (ℙ[|R⁻¹' {r}])) + (ProbabilityTheory.mutualInfo T₂ T₃ (ℙ[|R⁻¹' {r}])) + (ProbabilityTheory.mutualInfo T₃ T₁ (ℙ[|R⁻¹' {r}])))] := by
  cases nonempty_fintype G
  simp_rw [condMutualInfo_eq_integral_mutualInfo, integral_fintype .of_finite, smul_add,
    Finset.sum_add_distrib]

include hT₁ hT₂ hT₃ hT h_min hR in
lemma cond_construct_good :
    ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) ≤ ((ProbabilityTheory.condMutualInfo T₁ T₂ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₂ T₃ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₃ T₁ R MeasureTheory.MeasureSpace.volume)) + (p.η/3) * (((ProbabilityTheory.condMutualInfo T₁ T₂ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₂ T₃ R MeasureTheory.MeasureSpace.volume) + (ProbabilityTheory.condMutualInfo T₃ T₁ R MeasureTheory.MeasureSpace.volume)) + ((condRuzsaDist' p.X₀₁ T₁ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ T₁ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ T₂ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ T₂ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))) + ((condRuzsaDist' p.X₀₁ T₃ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + ((condRuzsaDist' p.X₀₂ T₃ R MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) - (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)))) := by
  cases nonempty_fintype G
  rw [delta'_eq_integral, cond_c_eq_integral _ _ _ hT₁ hR, cond_c_eq_integral _ _ _ hT₂ hR,
    cond_c_eq_integral _ _ _ hT₃ hR]
  simp_rw [integral_fintype .of_finite, ← Finset.sum_add_distrib, ← smul_add, Finset.mul_sum,
    mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  simp_rw [← integral_fintype .of_finite]
  calc
    ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) = (Measure.map R ℙ)[fun _r => ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume))] := by
      rw [integral_const]; simp
    _ ≤ _ := ?_
  simp_rw [integral_fintype .of_finite]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : ℙ (R⁻¹' {r}) = 0
  · simp [Measure.real, Measure.map_apply hR (.singleton r), hr]
  simp_rw [smul_eq_mul]
  gcongr
  have : IsProbabilityMeasure (ℙ[|R ⁻¹' {r}]) := cond_isProbabilityMeasure hr
  apply construct_good' p X₁ X₂ h_min hT hT₁ hT₂ hT₃

end construct_good

include hX₁ hX₂ h_min h₁ h₂ h_indep hX₁ hX₂ hX₁' hX₂' in

theorem tau_strictly_decreases_aux [IsProbabilityMeasure (ℙ : Measure Ω)] [Module (ZMod 2) G]
    (hpη : p.η = 1 / 9) : (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by
  have h0 := cond_construct_good p X₁ X₂ h_min (sum_uvw_eq_zero ..)
    (show Measurable (X₁ + X₂) by fun_prop) (show Measurable (X₁' + X₂) by fun_prop)
    (show Measurable (X₁' + X₁) by fun_prop) (show Measurable (X₁ + X₂ + X₁' + X₂') by fun_prop)
  have h1 := sum_condMutual_le p X₁ X₂ X₁' X₂' hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep h_min
  have h2 := sum_dist_diff_le p X₁ X₂ X₁' X₂' hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep h_min
  have h_indep' : iIndepFun ![X₁, X₂, X₂', X₁'] := by
    let σ : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 1, 3, 2]
      invFun := ![0, 1, 3, 2]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
    refine .of_precomp σ.symm.surjective ?_
    convert h_indep using 1
    ext i; fin_cases i <;> rfl
  have h3 := first_estimate p X₁ X₂ X₁' X₂' hX₁ hX₂ hX₁' hX₂' h₁ h₂ h_indep' h_min
  have hk : 0 ≤ ((rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume)) := rdist_nonneg hX₁ hX₂
  rw [hpη] at *
  linarith only [hk, h0, h1, h2, h3]
