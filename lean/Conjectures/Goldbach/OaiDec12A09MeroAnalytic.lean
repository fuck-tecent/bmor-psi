import Mathlib

theorem Conjectures.Goldbach.OaiDec12A09MeroAnalytic : (by
  classical
  exact
    ∀ {f g : ℂ → ℂ} {x : ℂ} , ∀ (hf : MeromorphicNFAt f x) (hg : AnalyticAt ℂ g x)
        (h : f =ᶠ[nhdsWithin x {x}ᶜ] g), AnalyticAt ℂ f x) := by
  intro f g x hf hg h
  rw [← hf.meromorphicOrderAt_nonneg_iff_analyticAt, meromorphicOrderAt_congr h]
  exact hg.meromorphicOrderAt_nonneg
