import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Tfc.Width10 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ (t : ℝ) (x z : X), 0 < t → x ∈ K → z ∈ K → A x = f 0 → A z = f 0 → h z - h x ≤ (2 * f 0 - f t - f (-t)) / t) := by
  intro X K A h f hmin t x z ht hx hz hxmin hzmin
  have hp : f t ≤ A x + t * h x := (hmin t).2 ⟨x, hx, rfl⟩
  have hn : f (-t) ≤ A z + (-t) * h z := (hmin (-t)).2 ⟨z, hz, rfl⟩
  apply (le_div_iff₀ ht).2
  linarith only [hp, hn, hxmin, hzmin]
