import Mathlib

theorem Conjectures.Goldbach.Anon15Flags : (by
  classical
  exact
    ∀ (n : ℕ) [NeZero n] (B : Matrix (Fin 4) (Fin 4) (ZMod n)), Function.Injective (fun t : ZMod n => {w : (Fin 4 → ZMod n) × (Fin 4 → ZMod n) | w.2 = B.mulVec w.1 ∧ w.1 3 = t * w.1 0})) := by
  intro n _ B t t' h
  have hx : ((![1, 0, 0, t] : Fin 4 → ZMod n), B.mulVec ![1, 0, 0, t]) ∈ {w : (Fin 4 → ZMod n) × (Fin 4 → ZMod n) | w.2 = B.mulVec w.1 ∧ w.1 3 = t * w.1 0} := by
    simp
  have hy : ((![1, 0, 0, t] : Fin 4 → ZMod n), B.mulVec ![1, 0, 0, t]) ∈ {w : (Fin 4 → ZMod n) × (Fin 4 → ZMod n) | w.2 = B.mulVec w.1 ∧ w.1 3 = t' * w.1 0} := by
    have h' : {w : (Fin 4 → ZMod n) × (Fin 4 → ZMod n) | w.2 = B.mulVec w.1 ∧ w.1 3 = t * w.1 0} = {w : (Fin 4 → ZMod n) × (Fin 4 → ZMod n) | w.2 = B.mulVec w.1 ∧ w.1 3 = t' * w.1 0} := h
    rw [← h']
    exact hx
  simpa using hy
