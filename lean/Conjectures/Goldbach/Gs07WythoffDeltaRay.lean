import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.Gs07WythoffDeltaRay : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      ∀ z ∈ S, ∀ w ∈ S, w.1 < z.1 → w.2 < z.2 → (w ∈ N z ↔ w.1+z.2=w.2+z.1)) := by
  intro S N z _ w hw hx hy
  simp only [N, Finset.mem_filter, hw, true_and]
  omega
