import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaFiniteLabelDictionary.Extraction_Dictionary

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaFiniteLabelDictionary :
    (∀ {C : Type} (keys : List (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label C)),
      (∀ l ∈ keys, ∀ l' ∈ keys, l.key = l'.key → l = l') →
        ∃ d : ℕ → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label C, ∀ l ∈ keys, d l.key = l) := by
  intro C keys h
  let lift : List (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label C) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace C :=
    List.foldr (fun l t => OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.pair (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.leaf l) t) OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.empty
  have hl (ls : List (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Label C)) :
      OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.labels (lift ls) = ls := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      change ([l] ++ (lift ls).labels) = l :: ls
      rw [ih]
      rfl
  have hc : (lift keys).KeysCoherent := by
    unfold OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.KeysCoherent
    rw [hl]
    exact h
  refine ⟨(lift keys).keyDictionary, ?_⟩
  intro l hmem
  exact ((lift keys).map_eq_iff _).mp
    (OAI.NumberTheory.EffectiveVojta.ManySortedModel.Trace.dictionary_agrees hc) l (by rwa [hl])
