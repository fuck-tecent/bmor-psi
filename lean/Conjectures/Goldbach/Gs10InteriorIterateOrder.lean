import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Function.Iterate

theorem Conjectures.Goldbach.Gs10InteriorIterateOrder : (by
  classical
  exact
    ∀ u : ℕ → ℕ,
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ S T : Finset ℕ, S ⊆ T → ∀ j : ℕ, (F^[j]) S ⊆ (F^[j]) T) := by
  classical
  intro u H F S T sub j
  induction j with
  | zero => exact sub
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro x hx
    obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨ih hx, ?_⟩
    intro a b hab
    obtain ⟨y, hy, ht⟩ := h a b hab
    exact ⟨y, ih hy, ht⟩
