import Mathlib

theorem Conjectures.Goldbach.OaiStepContinuationUnique : (by
  classical
  exact
    ∀ f g : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ → DifferentiableOn ℂ g {1}ᶜ → (∀ z : ℂ, 1 < z.re → f z = g z) → Set.EqOn f g {1}ᶜ) := by
  intro f g hf hg h
  have hc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
  refine (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_compl_singleton) hc (by simp : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) ?_
  filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
    (by simp : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
  exact h z hz
