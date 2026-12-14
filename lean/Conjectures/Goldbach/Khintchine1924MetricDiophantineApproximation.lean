import Mathlib
import Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation.Conv
import Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation.Overlap
import Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation.ChungErdos
import Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation.TotientSum
import Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation.Div

theorem Conjectures.Goldbach.Khintchine1924MetricDiophantineApproximation : (letI := Classical.propDecidable;
∀ ψ : ℕ → ℝ, (∀ q : ℕ, 0 ≤ ψ q) → Antitone ψ →
  let W : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
    ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧ ∃ a : ℤ, |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)}
  (Summable (fun q : ℕ => ψ (q + 1)) → MeasureTheory.volume W = 0) ∧
  (¬Summable (fun q : ℕ => ψ (q + 1)) → MeasureTheory.volume W = 1)) := by
  intro ψ hψ0 hanti
  exact ⟨K1924.conv_half ψ hψ0,
    K1924.div_half (fun ψ h => K1924.overlap ψ h) (fun ψ h => K1924.measure_approx_le ψ h)
      (fun ψ h => K1924.measure_approx_ge ψ h)
      (fun A hA s => K1924.chung_erdos MeasureTheory.volume A hA s)
      K1924.antitone_totient_sum ψ hψ0 hanti⟩
