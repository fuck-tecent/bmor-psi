import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

theorem Conjectures.Tfc.Width04 : (by
    classical
    exact ∀ {X : Type*} (K : Set X) (A h : X → ℝ) (f : ℝ → ℝ), (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ C : NNReal, (∀ x ∈ K, |h x| ≤ C) → LipschitzWith C f) := by
  intro X K A h f hf C hC
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [Real.dist_eq, Real.dist_eq]
  have hstep : ∀ s t : ℝ, f t - f s ≤ (C : ℝ) * |t - s| := by
    intro s t
    obtain ⟨⟨x, hxK, hxs⟩, _⟩ := hf s
    have htle : f t ≤ A x + t * h x := (hf t).2 ⟨x, hxK, rfl⟩
    have hdiff : f t - f s ≤ (t - s) * h x := by linarith
    have hmul : (t - s) * h x ≤ |t - s| * |h x| := by
      rw [← abs_mul]
      exact le_abs_self _
    have hbd : |t - s| * |h x| ≤ |t - s| * (C : ℝ) :=
      mul_le_mul_of_nonneg_left (hC x hxK) (abs_nonneg _)
    linarith
  have h1 := hstep t₂ t₁
  have h2 := hstep t₁ t₂
  rw [abs_sub_comm] at h2
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩
