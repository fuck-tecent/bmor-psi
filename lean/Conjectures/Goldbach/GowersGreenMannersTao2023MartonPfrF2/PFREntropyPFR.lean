import Mathlib.Algebra.Module.ZMod
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRTauFunctional
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFRHundredPercent
import Conjectures.Goldbach.GowersGreenMannersTao2023MartonPfrF2.PFREndgame

/-
Adapted from the PFR formalization by its contributors.
Source: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/PFR/EntropyPFR.lean
Apache License, Version 2.0. Licence: https://github.com/teorth/pfr/blob/54dc86a9c2eb28daf5b9f7593205cdc12345f27c/LICENSE
Adjustments: explicit ordinary declarations and expanded mathematical expressions.
-/

open MeasureTheory ProbabilityTheory
universe uG

variable {Ω₀₁ Ω₀₂ : Type*} [MeasureSpace Ω₀₁] [MeasureSpace Ω₀₂]

variable {Ω Ω' : Type*} [mΩ : MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
  [IsProbabilityMeasure (ℙ : Measure Ω₀₁)] [IsProbabilityMeasure (ℙ : Measure Ω₀₂)]

variable {G : Type uG} [AddCommGroup G] [Module (ZMod 2) G] [Finite G] [MeasurableSpace G]
  [MeasurableSingletonClass G]
variable (p : refPackage Ω₀₁ Ω₀₂ G) {X₁ : Ω → G} {X₂ : Ω → G} (hX₁ : Measurable X₁)
  (hX₂ : Measurable X₂)

include hX₁ hX₂ in

theorem tau_strictly_decreases (h_min : TauMinimizes p X₁ X₂) (hpη : p.η = 1 / 9) :
    (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := by
  cases nonempty_fintype G
  let ⟨A, mA, μ, Y₁, Y₂, Y₁', Y₂', hμ, h_indep, hY₁, hY₂, hY₁', hY₂', h_id1, h_id2, h_id1', h_id2'⟩
    := independent_copies4_nondep hX₁ hX₂ hX₁ hX₂ ℙ ℙ ℙ ℙ
  rw [← h_id1.rdist_congr h_id2]
  let : MeasureSpace A := ⟨μ⟩
  have : IsProbabilityMeasure (ℙ : Measure A) := hμ
  rw [← h_id1.tauMinimizes p h_id2] at h_min
  apply tau_strictly_decreases_aux p Y₁ Y₂ Y₁' Y₂' hY₁ hY₂ hY₁' hY₂' (h_id1.trans h_id1'.symm)
    (h_id2.trans h_id2'.symm) h_indep h_min hpη

theorem entropic_PFR_conjecture (hpη : p.η = 1 / 9) :
    ∃ H : Submodule (ZMod 2) G, ∃ Ω : Type uG, ∃ mΩ : MeasureSpace Ω, ∃ U : Ω → G,
    IsProbabilityMeasure (ℙ : Measure Ω) ∧ Measurable U ∧
    IsUniform H U ∧ (rdist p.X₀₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist p.X₀₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ 11 * (rdist p.X₀₁ p.X₀₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ∧
      (rdist p.X₀₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ 6 * (rdist p.X₀₁ p.X₀₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ∧
      (rdist p.X₀₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ 6 * (rdist p.X₀₁ p.X₀₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := by
  cases nonempty_fintype G
  obtain ⟨Ω', mΩ', X₁, X₂, hX₁, hX₂, _, htau_min⟩ := tau_minimizer_exists p
  have hdist : (rdist X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = 0 := tau_strictly_decreases p hX₁ hX₂ htau_min hpη
  obtain ⟨H, U, hU, hH_unif, hdistX₁, hdistX₂⟩ := exists_isUniform_of_rdist_eq_zero hX₁ hX₂ hdist
  have : (rdist p.X₀₁ p.X₀₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) = (rdist p.X₀₂ p.X₀₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_symm
  have h : (tau p X₁ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (tau p p.X₀₂ p.X₀₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := is_tau_min p htau_min p.hmeas2 p.hmeas1
  rw [tau, tau, hpη] at h
  norm_num at h
  have : (rdist p.X₀₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist p.X₀₁ X₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist X₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle p.hmeas1 hX₁ hU
  have : (rdist p.X₀₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist p.X₀₂ X₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist X₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle p.hmeas2 hX₂ hU
  have : (rdist p.X₀₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist p.X₀₁ p.X₀₂ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist p.X₀₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle p.hmeas1 p.hmeas2 hU
  have : (rdist p.X₀₂ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) ≤ (rdist p.X₀₂ p.X₀₁ MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) + (rdist p.X₀₁ U MeasureTheory.MeasureSpace.volume MeasureTheory.MeasureSpace.volume) := rdist_triangle p.hmeas2 p.hmeas1 hU
  exact ⟨H.toZModSubmodule _, Ω', inferInstance, U, inferInstance, hU, hH_unif,
    by linarith, by linarith, by linarith⟩
