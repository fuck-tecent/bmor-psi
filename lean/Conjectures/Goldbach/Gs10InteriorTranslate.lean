import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.Order.Group.Int

theorem Conjectures.Goldbach.Gs10InteriorTranslate : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ T : Finset ℕ, ∀ t : ℕ, (T.filter (fun x => ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x+b*t < H a b y+b*t)) = F T) := by
  classical
  intro u H F T t
  simp only [F, Int.add_lt_add_iff_right]
