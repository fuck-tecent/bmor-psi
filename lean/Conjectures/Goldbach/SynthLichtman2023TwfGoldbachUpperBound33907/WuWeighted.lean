import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuRankDist
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuClosePair
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuCombine
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchFinal
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFinish

/-!
SPDX-License-Identifier: Apache-2.0

Sum the pointwise bound with nonnegative von Mangoldt weights.
For fixed depth the collision multiplier is a single absolute constant.
The mesh can therefore be chosen before the threshold for even N.
-/
noncomputable section
namespace WuChen
open Finset Filter WuChen.Tree Peel Mesh WangSieve
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open Goldbach.Dyadic2k.HighModulus (DirichletGRH)
open scoped Classical

theorem weighted_pointwise {N : ℕ} (hN : 1 < N) (n : ℕ) :
    signed N ≤ (∑ k ∈ Ico 1 N with Odd k, vonMangoldt k *
      account n (X n N (N-k)) (Tree.read N (N-k))) + closePairs n N * collisionFactor := by
  rw [signed,closePairs,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp (mem_filter.mp hk).1
  have hh := finite_sieve (m := N-k) hN (by omega) (by omega) n
  have hp := mul_le_mul_of_nonneg_left hh (vonMangoldt_nonneg (n := k))
  rw [mul_add,← mul_assoc,penalty,← mul_assoc] at hp
  exact hp

theorem scaled_pairs (hgrh : DirichletGRH) {C ε : ℝ}
    (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, Even N → closePairs n N * C ≤ ε * base N := by
  filter_upwards [closePairs_small hgrh (div_pos he hC)] with n hn
  filter_upwards [hn] with N hk hEven
  have hk' := mul_le_mul_of_nonneg_right (hk hEven) hC.le
  rw [mul_right_comm,div_mul_cancel₀ _ hC.ne'] at hk'
  exact hk'

theorem scaled_finite (hgrh : DirichletGRH) (m : ℕ) (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, Even N →
      closePairs n N * (∑ j ∈ range m, (1250:ℝ)^j) ≤ ε * base N := by
  refine scaled_pairs hgrh ?_ he
  refine sum_pos ?_ ⟨0,mem_range.mpr hm⟩
  intro i _
  positivity

theorem weighted_bound (hgrh : DirichletGRH)
    (hi : ∀ᶠ n : ℕ in atTop, account n (wt n) ideal ≤ 65918/10000) :
    ∀ᶠ N : ℕ in atTop, Even N → signed N ≤ (65919/10000) * base N := by
  let ε : ℝ := 1/20000
  have he : 0 < ε := by norm_num [ε]
  have hc := scaled_finite hgrh 729 (by decide) he
  obtain ⟨n,hn,hclose⟩ := (hi.and hc).exists
  filter_upwards [Rank.actual_account hgrh n he,hclose,eventually_gt_atTop 1] with N ha hk hN hEven
  have hp : 0 ≤ base N := (base_pos universal_half hN).le
  have hh := weighted_pointwise hN n
  rw [collisionFactor] at hh
  refine hh.trans ((add_le_add (ha hEven) (hk hEven)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold ε; linarith only [hn]) hp

theorem count_bound (hgrh : DirichletGRH)
    (hi : ∀ᶠ n : ℕ in atTop, account n (wt n) ideal ≤ 65918/10000) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (67813 / 10000 : ℝ) * WangSieve.H N :=
  combine (weighted_bound hgrh hi) (switched_upper_strong hgrh) (by norm_num)

end WuChen
end
