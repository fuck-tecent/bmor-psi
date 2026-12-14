import Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation.ChungErdos
import Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation.TotientSum
import Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation.Overlap
import Conjectures.Goldbach.Khinchin1924MetricDiophantineApproximation.Div

open MeasureTheory

namespace Khinchin1924Aux

theorem full_measure (ψ : ℕ → ℝ) (hψ : ∀ q, 0 ≤ ψ q) (hm : Antitone ψ)
    (hd : ¬ Summable (fun q : ℕ => ψ (q + 1))) :
    volume {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
      ∀ Q : ℕ, ∃ q : ℕ, q ≥ Q ∧ q ≥ 1 ∧
        ∃ a : ℤ, |α - (a : ℝ) / (q : ℝ)| ≤ ψ q / (q : ℝ)} = 1 :=
  div_half (fun f h => overlap f h) (fun f h => measure_approx_le f h)
    (fun f h => measure_approx_ge f h)
    (fun A hA s => chung_erdos volume A hA s) antitone_totient_sum ψ hψ hm hd

end Khinchin1924Aux
