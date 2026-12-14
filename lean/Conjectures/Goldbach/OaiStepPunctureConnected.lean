import Mathlib

theorem Conjectures.Goldbach.OaiStepPunctureConnected : (by
  classical
  exact
    ∀ a : ℂ, IsPreconnected ({a}ᶜ : Set ℂ)) := by
  intro a
  exact (isConnected_compl_singleton_of_one_lt_rank (by simp) a).isPreconnected
