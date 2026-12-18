import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs07WythoffNoEdge : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      ∀ z ∈ S, (N z = ∅ ↔ (∀ w ∈ S, w.1+w.2 < z.1+z.2 → w.1 ≠ z.1 ∧ w.2 ≠ z.2 ∧ w.1+z.2 ≠ w.2+z.1))) := by
  intro S N z _
  dsimp only [N]
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h w hw hlt
    have hn := h hw
    omega
  · intro h w hw hmove
    have hoff := h w hw (by omega)
    omega
