import Conjectures.Goldbach.BuchstabD1aMultibandL1.DenseFees
import Conjectures.Goldbach.BuchstabD1aMultibandL1.DenseLedger
open Filter Finset OC
namespace Wedge717.Pack.Dense

theorem control : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ c ∈ patterns, (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card) / WangSieve.H N ≤
      15.712845 := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ c ∈ patterns, Even N →
      (coeff c.2:ℝ) * (targets (c.1-1) c.2 N).card / WangSieve.H N ≤
        6.78273257 * ((fee (c.1-1) c.2:ℝ) / S) := by
    apply (eventually_all_finset _).mpr
    intro c hc
    obtain ⟨hl,hu,_⟩ := (enumeration.1 c.1 c.2).mp (List.mem_toFinset.mp hc)
    exact per_pattern (by omega) (by omega) c.2
  filter_upwards [h] with N hn he
  rw [Finset.sum_div]
  refine (sum_le_sum fun c hc => hn c hc he).trans ?_
  rw [← mul_sum, ← Finset.sum_div, ← Nat.cast_sum, paid]
  norm_num [S]


end Wedge717.Pack.Dense
