import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Language
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms.HerbrandSearch_Language
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Image

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel
open HerbrandSearch

universe u

 







def reduct (C : Type u) (w : World) : ManySortedModel C where
  ty A := Set.range (w.un A.key)
  fn A t _ :=
    ⟨w.un A.key (w.con (Nat.pair A.key t.key)), _, rfl⟩
  app {A B} g x :=
    ⟨w.un B.key (w.bin (Nat.pair A.key B.key) g.val x.val), _, rfl⟩
  truth p := w.truth p.val

 

 

inductive Label (C : Type u)
  | sort (A : Fam C)
  | sym (A : Fam C) (t : Tag) (f : ∀ c, A c)

 
inductive Trace (C : Type u)
  | empty
  | leaf (l : Label C)
  | pair (left right : Trace C)

variable {C : Type u}

def Label.key : Label C → ℕ
  | .sort A => 2 * A.key
  | .sym A t _ => 2 * Nat.pair A.key t.key + 1

 





structure Worldward (k : Label C → Label C) (M : ManySortedModel C) (w : World) where
  enc (A : Fam C) : M.ty A → w.D
  inj (A : Fam C) (h : k (.sort A) = .sort A) : Function.Injective (enc A)
  onto (A : Fam C) (h : k (.sort A) = .sort A) :
    Set.range (enc A) = Set.range (w.un A.key)
  fn (A : Fam C) (t : Tag) (f : ∀ c, A c)
      (h : k (.sort A) = .sort A) (hf : k (.sym A t f) = .sym A t f) :
    enc A (M.fn A t f) = w.un A.key (w.con (Nat.pair A.key t.key))
  app (A B : Fam C)
      (ha : k (.sort A) = .sort A) (hb : k (.sort B) = .sort B)
      (hab : k (.sort (Fam.arr (A) (B))) = .sort (Fam.arr (A) (B)))
      (g : M.ty (Fam.arr (A) (B))) (x : M.ty A) :
    enc B (M.app g x) = w.un B.key
      (w.bin (Nat.pair A.key B.key) (enc (Fam.arr (A) (B)) g) (enc A x))
  truth (hp : k (.sort .prop) = .sort .prop) (x : M.ty .prop) :
    M.truth x ↔ w.truth (enc .prop x)

def worldwardRefl (C : Type u) (w : World) : Worldward id (reduct C w) w where
  enc _ := Subtype.val
  inj _ _ := Subtype.val_injective
  onto _ _ := Subtype.range_val
  fn _ _ _ _ _ := rfl
  app _ _ _ _ _ _ _ := rfl
  truth _ _ := Iff.rfl

 

 









structure Ev (C : Type u) where
  fm : Fm
  trail : (Label C → Label C) → Trace C
  valid : ∀ k, trail k = trail id → ∀ c w, Worldward k (std c) w → fm.eval w []

 

structure Event (P : ManySortedModel C → Prop) extends Ev C where
  good : ∀ w, (reduct C w).Saturated → fm.eval w [] → P (reduct C w)

def Ev.top (C : Type u) : Ev C where
  fm := .eq (.con 0) (.con 0)
  trail _ := .empty
  valid _ _ _ _ _ := rfl

def Ev.conj (e d : Ev C) : Ev C where
  fm := .conj e.fm d.fm
  trail k := .pair (e.trail k) (d.trail k)
  valid k h c w r :=
    ⟨e.valid k (Trace.pair.inj h).1 c w r, d.valid k (Trace.pair.inj h).2 c w r⟩

variable {P Q : ManySortedModel C → Prop}

def Event.of_forall (h : ∀ M, P M) : Event P where
  toEv := Ev.top _
  good _ _ _ := h _

def Event.and (e : Event P) (d : Event Q) : Event (fun M => P M ∧ Q M) where
  toEv := e.toEv.conj d.toEv
  good _ hs h := ⟨e.good _ hs h.1, d.good _ hs h.2⟩

def Event.mono (e : Event P) (h : ∀ M, P M → Q M) : Event Q where
  toEv := e.toEv
  good _ hs hh := h _ (e.good _ hs hh)

def Event.mp (e : Event P) (d : Event (fun M => P M → Q M)) : Event Q :=
  (e.and d).mono fun _ h => h.2 h.1

def saturated (C : Type u) : Event (fun M : ManySortedModel C => M.Saturated) where
  toEv := Ev.top _
  good _ hs _ := hs

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
