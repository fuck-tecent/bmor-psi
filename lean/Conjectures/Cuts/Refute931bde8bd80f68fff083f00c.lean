import Mathlib

theorem Conjectures.Cuts.Refute931bde8bd80f68fff083f00c : ¬ (by
  classical
  exact ∀ A B : Finset ℤ, ((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card + ((Fintype.piFinset (fun _ : Fin 4 => (B))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card ≤ ((Fintype.piFinset (fun _ : Fin 4 => (A ∪ B))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card) := by
  classical
  intro h
  have bad := h ({0} : Finset ℤ) {0}
  simpa [Fintype.piFinset_singleton] using bad
