import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Tfc.Width05 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ (t : ℝ) (x z : X), 0 < t → x ∈ K → z ∈ K → A z = f 0 → A x + t * h x = f t → h x ≤ (f t - f 0) / t ∧ (f t - f 0) / t ≤ h z) := by
  intro X K A h f hmin t x z ht hx hz hzmin hxmin
  have hzero : f 0 ≤ A x := by
    have hbound : f 0 ≤ A x + 0 * h x := (hmin 0).2 ⟨x, hx, rfl⟩
    simpa only [zero_mul, add_zero] using hbound
  have htilt : f t ≤ A z + t * h z := (hmin t).2 ⟨z, hz, rfl⟩
  constructor
  · apply (le_div_iff₀ ht).2
    rw [mul_comm (h x) t]
    linarith only [hzero, hxmin]
  · apply (div_le_iff₀ ht).2
    rw [mul_comm (h z) t]
    linarith only [htilt, hzmin]
