import Mathlib

theorem Conjectures.Goldbach.OaiDec12A11MeroAt : (by
  classical
  exact
    ∀ {f g : ℂ → ℂ} , ∀ (h : f =ᶠ[Filter.codiscrete ℂ] g) (x), f =ᶠ[nhdsWithin x {x}ᶜ] g) := by
  intro f g h x
  exact (Filter.EventuallyEq.filter_mono h (by exact?))
