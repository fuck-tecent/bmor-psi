import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms.HerbrandSearch_Language
import Mathlib.Data.Nat.Pairing

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch
namespace Herbrand

 

 
abbrev Atom := ℕ × Option ℕ

abbrev Table := Atom → Bool

 
structure Test where
  support : List Atom
  eval : Table → Bool
  ext : ∀ x y, (∀ i ∈ support, x i = y i) → eval x = eval y

namespace Test

def lit (b : Bool) (i : Atom) : Test :=
  ⟨[i], fun x => x i == b, fun _ _ h => congrArg (· == b) (h _ (List.mem_cons_self ..))⟩

def lift (f : Bool → Bool → Bool) (p q : Test) : Test :=
  ⟨p.support ++ q.support, fun x => f (p.eval x) (q.eval x), fun x y h =>
    congr (congrArg f (p.ext x y fun i hi => h i (List.mem_append.mpr (.inl hi))))
      (q.ext x y fun i hi => h i (List.mem_append.mpr (.inr hi)))⟩

def and := lift (· && ·)

def or := lift (· || ·)

def imp := lift (fun a b => (!a) || b)

def top : Test := ⟨[], fun _ => true, fun _ _ _ => rfl⟩

def meet (n : ℕ) (f : ℕ → Test) : Test :=
  (List.range n).foldr (fun i p => (f i).and p) top

def setBit (i : Atom) (t : Table) (b : Bool) : Table :=
  fun j => if j = i then b else t j

def options (support : List Atom) : List Table :=
  support.foldr (fun i l => l.flatMap (fun t => [setBit i t false, setBit i t true]))
    [fun _ => false]

def feasible (p : Test) : Bool :=
  (options p.support).any p.eval

end Test

 






def pack (l : List ℕ) : ℕ :=
  l.foldr (fun i j => Nat.pair i j + 1) 0

def term (key args : List ℕ) : ℕ :=
  Nat.pair (pack key) (pack args) + 1

 
abbrev ground : World where
  D := ℕ
  con k := term [0, k] []
  un k x := term [1, k] [x]
  bin k x y := term [2, k] [x, y]
  truth _ := True

def witness (path args : List ℕ) : ℕ :=
  term (3 :: path) args

 

 

def game (n : ℕ) (φ : Fm) (b : Bool) (path e : List ℕ) : Test :=
  match φ with
  | .eq t u => .lit b (t.eval ground e, some (u.eval ground e))
  | .truth t => .lit b (t.eval ground e, none)
  | .neg ψ => game n ψ (!b) (0 :: path) e
  | .conj ψ χ =>
    let p := game n ψ b (0 :: path) e
    let q := game n χ b (1 :: path) e
    if b then p.and q else p.or q
  | .all ψ =>
    if b then Test.meet n (fun x => game n ψ b (0 :: path) (x :: e))
    else game n ψ b (0 :: path) (witness path e :: e)

def eqTest (x y : ℕ) : Test := .lit true (x, some y)

def truthTest (x : ℕ) : Test := .lit true (x, none)

def laws (k x y z w : ℕ) : Test :=
  Test.and (eqTest x x)
    (Test.and (Test.imp (eqTest x y) (eqTest y x))
      (Test.and (Test.imp (eqTest x y) (Test.imp (eqTest y z) (eqTest x z)))
        (Test.and (Test.imp (eqTest x y) (eqTest (ground.un k x) (ground.un k y)))
          (Test.and
            (Test.imp (eqTest x y) (Test.imp (eqTest z w)
              (eqTest (ground.bin k x z) (ground.bin k y w))))
            (Test.imp (eqTest x y) (Test.imp (truthTest x) (truthTest y)))))))

def congrTest (n : ℕ) : Test :=
  .meet n fun k => .meet n fun x => .meet n fun y => .meet n fun z =>
    .meet n fun w => laws k x y z w

 
def goal (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Test :=
  Test.and (congrTest n)
    (Test.and (game n φ true [0] [])
      (game n ψ false [1] [c.num ground p.1, c.num ground p.2]))

end Herbrand

 

def check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Bool :=
  !(Herbrand.goal c φ ψ p n).feasible

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
