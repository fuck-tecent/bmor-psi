import Mathlib
namespace Four
open scoped Classical
variable {V C : Type} [DecidableEq V] [DecidableEq C]
def ok (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) : Prop :=
  (∀ e ∈ P, ∀ u ∈ e, p e ∈ L u) ∧
  ∀ e ∈ P, ∀ f ∈ P, ∀ u ∈ e, u ∈ f → p e = p f → e = f
def Z (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) (u : V) :=
  (L u).filter (fun j => ∀ e ∈ P, u ∈ e → p e ≠ j)
def common (R : V → Finset C) (e : Finset V) := ∃ j : C, ∀ u ∈ e, j ∈ R u
def step (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) (u : V) (i j : C) :=
  j ∈ L u ∧ ∃ e ∈ P, u ∈ e ∧ p e = i ∧ ∀ w ∈ e, w ≠ u → j ∈ Z P L p w
noncomputable def R (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) (u : V) :=
  (L u).filter fun i => ∃ j, Relation.ReflTransGen (step P L p u) i j ∧ j ∈ Z P L p u
noncomputable def bad (P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) :=
  P.filter fun e => (∀ u ∈ e, p e ∉ R P L p u) ∧ common (R P L p) e
structure Maximal (E P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) : Prop where
  he : ∀ e ∈ E, e.card = 2
  hp : P ⊆ E
  hok : ok P L p
  maximal : ∀ e ∈ E, e ∉ P → ∀ q : Finset V → C, ¬ ok (insert e P) L q
structure Release (E P : Finset (Finset V)) (L : V → Finset C) (p : Finset V → C) : Prop extends Maximal E P L p where
  sub : ∀ u, Z P L p u ⊆ R P L p u ∧ R P L p u ⊆ L u
  meet : ∀ e ∈ E, common (R P L p) e → e ∈ P
  rel : ∀ e ∈ P, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
    (p e ∈ R P L p u ↔ ∃ j ∈ R P L p u, j ∈ Z P L p v)
  first : ∀ u, (∃ i ∈ R P L p u, i ∉ Z P L p u) → ∃ e ∈ P, u ∈ e ∧ common (Z P L p) e
end Four
