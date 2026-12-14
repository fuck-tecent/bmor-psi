import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenGridCharge
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPriceRate

/-! A fixed finite set of cells allows the distribution tolerances
to share the gap between the sum of prices and the final budget. -/
noncomputable section
namespace ChenMass.Grid
open Filter Finset WangSieve

private theorem H_nonneg (N : ℕ) : 0 ≤ WangSieve.H N := by
  have hs : 0 ≤ sing N := le_trans (by norm_num) (sing_half N)
  exact div_nonneg (mul_nonneg hs (Nat.cast_nonneg N)) (sq_nonneg _)

theorem sum_of_estimates {n : ℕ} {f : ℕ → Row} {B : ℝ}
    (valid : ∀ j < n, test (f j) = true)
    (price : (∑ j ∈ range n, Pure (unit (f j).z) (unit (f j).x) (unit (f j).y)
      (scale (f j))) < B)
    (estimate : ∀ j < n, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      charge N (f j) ≤ (rate0 (unit (f j).z) (unit (f j).x) (unit (f j).y)
        (scale (f j)) + ε) * WangSieve.H N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ j ∈ range n, charge N (f j)) ≤ B * WangSieve.H N := by
  let r := fun j => rate0 (unit (f j).z) (unit (f j).x) (unit (f j).y) (scale (f j))
  have hr : (∑ j ∈ range n, r j) < B :=
    lt_of_le_of_lt (sum_le_sum fun j hj =>
      rate0_le_Pure (cell (valid j (mem_range.mp hj)))) price
  let δ := (B - ∑ j ∈ range n, r j) / ((n:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr) (by positivity)
  have ht : ((n:ℝ)+1)*δ = B - ∑ j ∈ range n, r j := mul_div_cancel₀ _ (by positivity)
  have he : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range n, Even N →
      charge N (f j) ≤ (r j + δ) * WangSieve.H N :=
    (eventually_all_finset _).mpr fun j hj => estimate j (mem_range.mp hj) δ hδ
  filter_upwards [he] with N hN hEven
  refine (sum_le_sum (fun j hj => hN j hj hEven)).trans ?_
  rw [← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht,hδ]) (H_nonneg N)

end ChenMass.Grid
end
