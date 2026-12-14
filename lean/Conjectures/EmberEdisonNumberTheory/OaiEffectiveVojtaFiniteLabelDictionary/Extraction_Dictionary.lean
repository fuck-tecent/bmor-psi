import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u}

def Trace.labels : Trace C → List (Label C)
  | .empty => []
  | .leaf l => [l]
  | .pair s t => s.labels ++ t.labels

def Trace.map (f : Label C → Label C) : Trace C → Trace C
  | .empty => .empty
  | .leaf l => .leaf (f l)
  | .pair s t => .pair (s.map f) (t.map f)

theorem Trace.map_id (t : Trace C) : t.map id = t := by
  induction t with
  | empty => rfl
  | leaf l => rfl
  | pair s t hs ht => simp only [Trace.map, hs, ht]

theorem Trace.map_eq_iff (t : Trace C) (f : Label C → Label C) :
    t.map f = t ↔ ∀ l ∈ t.labels, f l = l := by
  induction t with
  | empty => simp [Trace.map, Trace.labels]
  | leaf l => simp [Trace.map, Trace.labels]
  | pair s t hs ht =>
    simp only [Trace.map, Trace.labels, Trace.pair.injEq, hs, ht, List.mem_append]
    constructor
    · rintro ⟨left, right⟩ l (hl | hr)
      · exact left l hl
      · exact right l hr
    · intro h
      exact ⟨fun l hl => h l (.inl hl), fun l hl => h l (.inr hl)⟩

def Trace.KeysCoherent (t : Trace C) : Prop :=
  ∀ l ∈ t.labels, ∀ l' ∈ t.labels, l.key = l'.key → l = l'

private def findKey (n : ℕ) : List (Label C) → Option (Label C)
  | [] => none
  | l :: labels => if l.key = n then some l else findKey n labels

def Trace.keyDictionary (t : Trace C) (n : ℕ) : Label C :=
  (findKey n t.labels).getD (.sort .prop)

private theorem findKey_eq {L : List (Label C)} {l : Label C} (hl : l ∈ L)
    (h : ∀ j ∈ L, j.key = l.key → j = l) :
    findKey l.key L = some l := by
  induction L with
  | nil => simp at hl
  | cons j L ih =>
    rw [findKey]
    by_cases he : j.key = l.key
    · rw [if_pos he, h j (List.mem_cons_self ..) he]
    · exact (if_neg he).trans (ih
        ((List.mem_cons.mp hl).resolve_left (fun eq => he (congrArg Label.key eq.symm)))
        (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem Trace.dictionary_agrees {t : Trace C} (hc : t.KeysCoherent) :
    t.map (t.keyDictionary ∘ Label.key) = t := by
  apply (t.map_eq_iff _).mpr
  intro l hl
  change (findKey l.key t.labels).getD (.sort .prop) = l
  rw [findKey_eq hl (fun j hj hjl => hc j hj l hl hjl)]
  rfl

theorem traceable_iff_coherent (trail : (Label C → Label C) → Trace C)
    (hmap : ∀ k, trail k = (trail id).map k) :
    Traceable trail ↔ (trail id).KeysCoherent := by
  constructor
  · rintro ⟨dict, hdict⟩
    rw [hmap] at hdict
    have fixed := ((trail id).map_eq_iff _).mp hdict
    intro l hl j hj hkey
    exact (fixed l hl).symm.trans ((congrArg dict hkey).trans (fixed j hj))
  · intro hc
    exact ⟨(trail id).keyDictionary, (hmap _).trans ((trail id).dictionary_agrees hc)⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
