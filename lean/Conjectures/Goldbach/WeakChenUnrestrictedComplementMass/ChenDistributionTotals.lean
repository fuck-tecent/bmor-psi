import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistribution
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionFinite
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRounded

/-! The preliminary grid and the full mark grid use their separate
rounded price bounds and the same single-mark distribution theorem. -/
namespace ChenMass.Grid
open Finset Filter

theorem sum_of_total {n : ℕ} {f : ℕ → Row} {B : ℝ}
    (valid : ∀ j < n, test (f j) = true) (hB : (total f n : ℝ) / 10^9 < B) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range n, charge N (f j)) ≤ B * WangSieve.H N :=
  sum_of_estimates valid ((total_bound valid).trans_lt hB)
    (fun j hj => single_mark (cell (valid j hj)))

theorem first_sum :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 100, charge N (first j)) ≤ (1260/1000:ℝ) * WangSieve.H N :=
  sum_of_total validFirst (by rw [totalFirst]; norm_num)

theorem second_sum :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 700, charge N (second j)) ≤ (14925/1000:ℝ) * WangSieve.H N :=
  sum_of_total validSecond (by rw [totalSecond]; norm_num)

theorem first_sum_sharp :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 100, charge N (first j)) ≤ (1253/1000:ℝ) * WangSieve.H N :=
  sum_of_total validFirst (by rw [totalFirst]; norm_num)

theorem second_sum_sharp :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range 700, charge N (second j)) ≤ (149028/10000:ℝ) * WangSieve.H N :=
  sum_of_total validSecond (by rw [totalSecond]; norm_num)

end ChenMass.Grid
