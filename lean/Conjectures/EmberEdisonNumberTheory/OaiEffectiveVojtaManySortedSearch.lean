import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandValidity
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandPrimitiveRecursion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_SearchCorrectness

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch :
    (∀ {I O : Type} [Primcodable I] [Primcodable O]
      (c : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock) (φ ψ : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm),
      let search : I →. O := fun i => Nat.rfindOpt fun n =>
        (Encodable.decode (α := O × ℕ) n).bind fun p =>
          cond (OAI.NumberTheory.EffectiveVojta.HerbrandSearch.check c φ ψ (Encodable.encode i, Encodable.encode p.1) p.2)
            (some p.1) none
      Partrec search ∧
      (∀ i : I, (search i).Dom ↔
        ∃ o : O, OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Valid c φ ψ (Encodable.encode i, Encodable.encode o)) ∧
      (∀ (i : I) (o : O), o ∈ search i →
        OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Valid c φ ψ (Encodable.encode i, Encodable.encode o))) := by
  intro I O _ _ c φ ψ
  let cfg : OAI.NumberTheory.EffectiveVojta.ManySortedModel.Config := ⟨c, φ, ψ⟩
  change Partrec (cfg.solve : I →. O) ∧
    (∀ i : I, (cfg.solve (O := O) i).Dom ↔ ∃ o : O, cfg.Certified i o) ∧
    (∀ (i : I) (o : O), o ∈ cfg.solve i → cfg.Certified i o)
  refine ⟨cfg.solve_partrec, ?_, cfg.certified_of_mem⟩
  intro i
  constructor
  · intro h
    obtain ⟨o, ho⟩ := Part.dom_iff_mem.mp h
    exact ⟨o, cfg.certified_of_mem i o ho⟩
  · rintro ⟨o, ho⟩
    exact cfg.halts_of_certified i o ho
