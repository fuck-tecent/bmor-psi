import Mathlib
import Conjectures.Millennium.CompactBorelBanach.BorelExtension

theorem Conjectures.Millennium.CompactBorelBanach : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ a : ℕ → E, ∃ f : ℝ → E, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧
      tsupport f ⊆ Set.Icc (-1:ℝ) 1 ∧ (∀ k : ℕ, iteratedDeriv k f 0 = a k)
) := by
  classical
  intro E _ _ _ a
  exact NavierStokes.BorelExtension.exists_smooth_compact_extension a
