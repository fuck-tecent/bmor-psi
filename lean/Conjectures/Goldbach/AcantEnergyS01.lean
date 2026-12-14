import Mathlib

/-
Acant energy, statement 01.

Over a four-fold product of a single point every tuple is the constant tuple,
so the tuples whose two-term sums agree are exactly one point.
-/

theorem Conjectures.Goldbach.AcantEnergyS01 : (by
  classical
  exact ∀ a : ℤ, ((Fintype.piFinset (fun _ : Fin 4 => (({a} : Finset ℤ)))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = 1) := by
  intro a
  have hset :
      (Fintype.piFinset (fun _ : Fin 4 => (({a} : Finset ℤ)))).filter
          (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3) = {fun _ => a} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, -⟩
      funext i
      exact h1 i
    · rintro rfl
      exact ⟨fun _ => by simp, rfl⟩
  rw [hset, Finset.card_singleton]
