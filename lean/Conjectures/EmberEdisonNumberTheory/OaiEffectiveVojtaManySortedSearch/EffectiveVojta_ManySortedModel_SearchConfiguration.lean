import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_SearchCriterion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_SolutionSearch
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

namespace Configure

section Clock
variable (C)

def z : T (C := C) [] .nat := .fn .nat (Tag.atom 1000134001253004122004737) (fun _ => (0 : ℕ))

def tick : T (C := C) [.nat] .nat :=
  .app (.fn (Fam.arr (.nat) (.nat)) (Tag.atom 1000127001206004014004635) (fun _ => Nat.succ)) (.var .zero)

def clock : Clock := ⟨(z C).raw, (tick C).raw⟩

end Clock

def trail (k : Label C → Label C) : Trace C :=
  .pair ((z C).trail k) ((tick C).trail k)

def dec (X : Type) [Primcodable X] [Nonempty X] [Named X]
    {Γ : List (Fam C)} : T Γ (Fam.arr (.nat) (.quote X)) :=
  .fn (Fam.arr (.nat) (.quote X)) (Tag.atom 148945656626621017657399521) (fun _ => decodeD X)

def query (Bad : C → I → O → Prop) : F (C := C) [.nat, .nat] :=
  let f := T.fn (Fam.arr (.quote I) (Fam.arr (.quote O) (.prop))) (Tag.atom 47447483829904575266484193) Bad
  let x := (dec I).app (.var .zero)
  let y := (dec O).app (.var (.succ .zero))
  .neg (.truth ((f.app x).app y))

end Configure

variable {P : I → Prop} {Bad : C → I → O → Prop}

 
def Request.cfg (r : Request P Bad) : Config where
  clock := Configure.clock C
  theory := r.evt.fm
  query := (Configure.query Bad).raw

def Request.trail (r : Request P Bad) (k : Label C → Label C) : Trace C :=
  .pair (r.evt.trail k) (.pair (Configure.trail k) ((Configure.query Bad).trail k))

variable {k : Label C → Label C} {M : ManySortedModel C} {w : World}

namespace Configure

theorem clock_spec (g : Worldward k M w) (h : trail k = trail id) (n : ℕ) :
    g.enc .nat (M.raw n) = w.un (Fam.nat (C := C)).key ((clock C).num w n) := by
  obtain ⟨h₁, h₂⟩ := Trace.pair.inj h
  induction n with
  | zero =>
    rw [Clock.num]
    exact (z C).correct g h₁ (.nil _)
  | succ n ih =>
    rw [Clock.num]
    exact (tick C).correct g h₂ ((Match.nil _).cons ih)

theorem query_spec (g : Worldward k M w) (hc : trail k = trail id)
    (hq : (query Bad).trail k = (query Bad).trail id) (i : I) (o : O) :
    (¬M.test Bad i o) ↔ (query Bad).raw.eval w
      [(clock C).num w (encode i), (clock C).num w (encode o)] := by
  rw [test, quote_eq, quote_eq]
  exact (query Bad).correct g hq
    (((Match.nil _).cons (clock_spec g hc _)).cons (clock_spec g hc _))

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
