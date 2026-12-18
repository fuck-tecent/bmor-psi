import Mathlib
import Conjectures.Millennium.RealParameterIntegralJets.SmoothParameterIntegral

theorem Conjectures.Millennium.RealParameterIntegralJets : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (α : Type*) [MeasurableSpace α], ∀ μ : MeasureTheory.Measure α,
    ∀ F : ℝ → α → E,
      let J := fun (k : ℕ) (x : ℝ) (t : α) => iteratedDeriv k (fun y => F y t) x
      (∀ᵐ t ∂μ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => F x t)) →
      (∀ k x, MeasureTheory.AEStronglyMeasurable (J k x) μ) →
      (∀ k x, ∃ ε : ℝ, 0 < ε ∧ ∃ b : α → ℝ, MeasureTheory.Integrable b μ ∧
        ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x ε, ‖J k y t‖ ≤ b t) →
      ∀ k : ℕ, ∀ x : ℝ, iteratedDeriv k (fun y => ∫ t, F y t ∂μ) x = ∫ t, J k x t ∂μ
) := by
  classical
  intro E _ _ _ α _ μ F h_smooth h_meas h_dom k x
  exact NavierStokes.SmoothParameterIntegral.iteratedDeriv_integral h_smooth h_meas h_dom k x
