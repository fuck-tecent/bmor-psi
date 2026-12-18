import Mathlib
import Conjectures.Millennium.CompactIntervalParameterSmooth.SmoothParameterIntegral

theorem Conjectures.Millennium.CompactIntervalParameterSmooth : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H], ∀ [ProperSpace H], ∀ F : H → ℝ → E, ∀ s : Set H, ∀ a b : ℝ, IsOpen s →
      (∀ t ∈ Set.Icc a b, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun x => F x t) s) →
      (∀ k : ℕ, ContinuousOn (fun z : H × ℝ => iteratedFDeriv ℝ k (fun y => F y z.2) z.1)
        (s ×ˢ Set.Icc a b)) →
      ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun x => ∫ t in Set.Ioc a b, F x t) s
) := by
  classical
  intro E _ _ H _ _ _ F s a b hs h_smooth h_jet
  exact NavierStokes.SmoothParameterIntegral.contDiffOn_integral_Ioc_of_continuous_jet hs h_smooth h_jet
