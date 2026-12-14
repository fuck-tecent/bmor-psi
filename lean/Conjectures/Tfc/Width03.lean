import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

theorem Conjectures.Tfc.Width03 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ConcaveOn ℝ Set.univ f) := by
  classical
  intro X K A h f hmin
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨w, hw, hwmin⟩ := (hmin (a * s + b * t)).1
  have hs : f s ≤ A w + s * h w := (hmin s).2 ⟨w, hw, rfl⟩
  have ht : f t ≤ A w + t * h w := (hmin t).2 ⟨w, hw, rfl⟩
  calc
    a * f s + b * f t ≤ a * (A w + s * h w) + b * (A w + t * h w) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)
    _ = A w + (a * s + b * t) * h w := by linear_combination (A w) * hab
    _ = f (a * s + b * t) := hwmin
