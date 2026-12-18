import Mathlib
import Conjectures.Millennium.IntegralJetCurry.SmoothParameterIntegral

theorem Conjectures.Millennium.IntegralJetCurry : (
by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (α : Type*) [MeasurableSpace α], ∀ μ : MeasureTheory.Measure α,
    ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H], ∀ F : H → α → E,
      let J := fun (k : ℕ) (x : H) (t : α) => iteratedFDeriv ℝ k (fun y => F y t) x
      (∀ᵐ t ∂μ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => F x t)) →
      (∀ k x, MeasureTheory.AEStronglyMeasurable (J k x) μ) →
      (∀ k x, ∃ ε : ℝ, 0 < ε ∧ ∃ b : α → ℝ, MeasureTheory.Integrable b μ ∧
        ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x ε, ‖J k y t‖ ≤ b t) →
      ∀ k : ℕ, ∀ x : H, HasFDerivAt (fun y => ∫ t, J k y t ∂μ)
        (∫ t, J (k+1) x t ∂μ).curryLeft x
) := by
  classical
  intro E _ _ _ α _ μ H _ _ F h_smooth h_meas h_dom k x
  exact NavierStokes.SmoothParameterIntegral.hasFDerivAt_integral_jet h_smooth h_meas h_dom k x
