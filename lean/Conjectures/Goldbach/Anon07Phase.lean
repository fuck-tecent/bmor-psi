import Mathlib

theorem Conjectures.Goldbach.Anon07Phase : (by
  classical
  exact
    ∀ (S : Finset ℕ) (f : ℕ → ℂ), ∃ w : ℕ → ℂ, (∀ y, ‖w y‖ ≤ 1) ∧ (∑ y ∈ S, w y * f y) = ((∑ y ∈ S, ‖f y‖) : ℂ)) := by
  intro S f
  have key : ∀ z : ℂ, (if z = 0 then (0:ℂ) else star z / (‖z‖ : ℂ)) * z = ((‖z‖ : ℝ) : ℂ) := by
    intro z
    by_cases h : z = 0
    · simp [h]
    · rw [if_neg h]
      have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, div_eq_iff hn, Complex.star_def, Complex.conj_mul']
      push_cast
      ring
  refine ⟨fun y => if f y = 0 then (0:ℂ) else star (f y) / (‖f y‖ : ℂ), ?_, ?_⟩
  · intro y
    dsimp only
    by_cases h : f y = 0
    · simp [h]
    · rw [if_neg h, norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]
  · push_cast
    exact Finset.sum_congr rfl (fun y _ => key (f y))
