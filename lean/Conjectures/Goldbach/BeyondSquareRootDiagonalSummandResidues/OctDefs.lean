import Mathlib

namespace GBDiag.Oct
open Finset
open scoped BigOperators

abbrev Slot := Bool × Bool
abbrev Edge := Fin 3 → Bool
abbrev Label := Fin 3 → Slot
abbrev Trip (G : Type) := Fin 3 → G
abbrev Table (G : Type) := Fin 3 × Slot → G
abbrev origin : Edge := fun _ => false

variable {G : Type} [Fintype G] [AddCommGroup G]

def Grid (ρ : G → ℝ) (η : ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∀ S : Finset Label,
    |(𝔼 X : Table G, ∏ a ∈ S, ρ (∑ i, X (i, a i))) - 1| ≤ η

noncomputable def count {P : ℕ} [NeZero P] (h : Edge → Trip (ZMod P) → ℝ) : ℝ :=
  𝔼 Y : Fin 3 × Bool → ZMod P, ∏ e : Edge, h e (fun i => Y (i, e i))

noncomputable def dens (h : Edge → Trip G → ℝ) (y : Trip G) : ℝ :=
  𝔼 z : Trip G, ∏ e ∈ univ.erase origin, h e (fun i => if e i then z i else y i)

def Admissible (ρ : G → ℝ) (h : Edge → Trip G → ℝ) : Prop :=
  ∀ e, (∀ v, |h e v| ≤ ρ (∑ i, v i)) ∨ (∀ v, |h e v| ≤ 1)

end GBDiag.Oct
