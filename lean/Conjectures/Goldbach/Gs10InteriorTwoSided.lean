import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.Order.Ring.Int

theorem Conjectures.Goldbach.Gs10InteriorTwoSided : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T x, x ∈ F T → ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, ∃ z ∈ T, H a b y < H a b x ∧ H a b x < H a b z) := by
  classical
  intro u H F T x hx a b hab
  have h := (Finset.mem_filter.mp hx).2
  obtain ⟨z, hz, hZ⟩ := h a b hab
  obtain ⟨y, hy, hY⟩ := h (-a) (-b) (by simpa using hab)
  refine ⟨y, hy, z, hz, ?_, hZ⟩
  simp only [H, Int.neg_mul] at hY
  unfold H
  omega
