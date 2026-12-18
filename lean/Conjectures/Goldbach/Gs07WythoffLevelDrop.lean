import Mathlib

theorem Conjectures.Goldbach.Gs07WythoffLevelDrop : (by
  classical
  exact
    ∀ S : Finset (ℕ × ℕ),
      let N := fun z : ℕ × ℕ => S.filter (fun w =>
        (w.1=z.1 ∧ w.2<z.2) ∨ (w.1<z.1 ∧ w.2=z.2) ∨
        (w.1<z.1 ∧ w.2<z.2 ∧ z.1-w.1=z.2-w.2))
      ∀ z ∈ S, ∀ w ∈ N z, w.1+w.2 < z.1+z.2) := by
  classical
  intro S N z _ w hw
  have h := (Finset.mem_filter.mp hw).2
  omega
