import Mathlib
import Conjectures.Millennium.OpenDomainTaylorIntegral.SmoothParameterIntegral

theorem Conjectures.Millennium.OpenDomainTaylorIntegral : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (α : Type*) [MeasurableSpace α], ∀ μ : MeasureTheory.Measure α,
    ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H], ∀ F : H → α → E,
      let J := fun (k : ℕ) (x : H) (t : α) => iteratedFDeriv ℝ k (fun y => F y t) x
      ∀ s : Set H, IsOpen s →
      (∀ᵐ t ∂μ, ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun x => F x t) s) →
      (∀ k x, x ∈ s → MeasureTheory.AEStronglyMeasurable (J k x) μ) →
      (∀ k x, x ∈ s → ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ s ∧
        ∃ b : α → ℝ, MeasureTheory.Integrable b μ ∧
        ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x ε, ‖J k y t‖ ≤ b t) →
      HasFTaylorSeriesUpToOn ((⊤ : ENat) : WithTop ENat) (fun x => ∫ t, F x t ∂μ) (fun x k => ∫ t, J k x t ∂μ) s
) := by
  classical
  intro E _ _ _ α _ μ H _ _ F s hs h_smooth h_meas h_dom
  exact NavierStokes.SmoothParameterIntegral.hasFTaylorSeriesUpToOn_integral hs h_smooth h_meas h_dom
