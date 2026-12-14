import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.ExpectedData
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RowPower
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RowBound
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Rigidity
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.UpperBudget

open Finset
namespace TFI

theorem rows {K q : ℕ} [Fact q.Prime] (hK : 10^6 ≤ K) (hq : 10^12 ≤ q)
    (hup : q ≤ 2*K^20) (h8 : q % 8 = 3)
    (hl : ∀ N : ℕ, 1 ≤ N → N ≤ K^80 → Real.log N ^ 2 ≤ (K:ℝ) / 1000000)
    (he : ∀ N, q^2 ≤ N → N ≤ K^80 → Even N → Expected N q) : RowBounds K q := by
  intro N hlN huN heN
  have hq0 : 0 < q := by omega
  have hN : 1 ≤ N := (Nat.one_le_pow 2 q hq0).trans hlN
  have d := expected_data hlN hq h8 (he N hlN huN heN)
  have hr := row_bound hq h8 hlN huN heN
  refine row_power hK hup hq0 hN (hl N hN huN) ?_ ?_ ?_
  · exact hr.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (d.small hq h8) (by norm_num)) _)
  · intro hb
    exact hr.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (d.large hq h8 hb) (by norm_num)) _)
  · apply card_pos.mpr
    by_cases h : N % q = 1
    · exact ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩
    · exact ⟨1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩⟩

end TFI
