import Mathlib

-- Source: Zhe Wei (nabla), Higgsinos/goldbach at 8e970333, chen-spectral/README.md
theorem Conjectures.Goldbach.ZwsCharge : (by
  classical
  exact
    ∀ s r : ℝ, 1 < s → 0 ≤ r → ∃! h : ℝ, 0 ≤ h ∧ s*h + h^2/(4*(3/10)) = r ∧ h ≤ r/s) := by
  intro s r hs hr
  have hs0 : 0 < s := by linarith
  let f : ℝ → ℝ := fun x => s*x + x^2/(4*(3/10))
  have hc : Continuous f := by unfold f; fun_prop
  have hb : 0 ≤ r / s := div_nonneg hr hs0.le
  have hl : f 0 ≤ r := by simpa [f] using hr
  have hu : r ≤ f (r/s) := by
    unfold f
    rw [mul_div_cancel₀ _ hs0.ne']
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc hb hc.continuousOn (show r ∈ Set.Icc (f 0) (f (r/s)) from ⟨hl, hu⟩)
  refine ⟨h, ⟨hh.1, he, hh.2⟩, ?_⟩
  rintro y ⟨hy, e, _⟩
  have hp : 0 < s + (y+h)/(4*(3/10)) := by
    have := hh.1
    positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-h)*(s+(y+h)/(4*(3/10))) = 0 from ?_)).resolve_right hp.ne'
  unfold f at he
  linear_combination e - he
