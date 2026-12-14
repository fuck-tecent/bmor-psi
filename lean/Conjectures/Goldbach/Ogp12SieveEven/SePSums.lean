import Conjectures.Goldbach.Ogp12SieveEven.SeSLocal
import Conjectures.Goldbach.Ogp12SieveShift.SsSSums

/-!
SPDX-License-Identifier: Apache-2.0

Uniform comparison with the two fixed-shift sums from
Conjectures.Goldbach.Ogp12SieveShift.SsSSums.
-/

namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux Finset Filter GaussianChen
noncomputable section

lemma seG_le_one_shift (c : ℤ) {p : ℕ} (hp : p.Prime) (h : 100000000 ≤ (p:ℝ)) :
    ssG c p ≤ 1.00001 * ssG 1 p := by
  have h11 : 11 ≤ p := by exact_mod_cast (show (11:ℝ) ≤ p by linarith)
  by_cases hcop : (ssRes c p).Coprime p
  · have h₁ := (abs_le.mp (seG_est hp h11 hcop)).2
    have h₂ := (abs_le.mp (ssG_est (by norm_num : (1:ℤ) ≠ 0) hp h11
      (show (1:ℤ).natAbs < p by simpa using hp.one_lt))).1
    have h₃ : 1/(p:ℝ) + 16/(p:ℝ)^2 ≤
        1.00001 * (1/(p:ℝ) - 16 * (1/(p:ℝ)^2)) := by
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      field_simp
      linarith only [h]
    linarith only [h₁,h₂,h₃]
  · rw [seG_zero hcop]
    exact mul_nonneg (by norm_num) (ssG_mem 1 hp).1

lemma se_compare_sum {X : ℕ} {a b : ℝ} (ha : 100000000 ≤ (X:ℝ)^a)
    (f : ℕ → ℝ) (hf : ∀ p ∈ ssBlock X a b, 0 ≤ f p) :
    (∑ p ∈ ssBlock X a b, ssG X p * f p) ≤
      1.00001 * (∑ p ∈ ssBlock X a b, ssG 1 p * f p) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (seG_le_one_shift X (ssBlock_mem.mp hp).1 (ha.trans (ssBlock_mem.mp hp).2.1))
    (hf p hp)

theorem se_small_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X (1/56) 0.102,
      ssG X q * (ssWeight X q * (sieveF ((1/8 - ssT X q)*56) + 0.00002))) ≤ 1.64618 := by
  filter_upwards [ss_small_sum (by norm_num : (1:ℤ) ≠ 0),eventually_gt_atTop 1,
    (ssPower (by norm_num : (0:ℝ) < 1/56)).eventually (eventually_ge_atTop 100000000)]
    with X h hx he
  refine le_trans (se_compare_sum (b:=0.102) he _ ?_) ?_
  · intro p hp
    have ht := (ssT_range hx hp).2
    have hs : 1 ≤ (1/8 - ssT X p)*56 := by linarith
    have hf := sievePhi_nonneg hs
    unfold sievePhi at hf
    exact mul_nonneg (ssWeight_mem hx hp (by norm_num) (by norm_num)).1 (by linarith only [hf])
  · linarith only [h]

theorem se_large_sum :
    ∀ᶠ X : ℕ in atTop, (∑ q ∈ ssBlock X 0.102 0.289,
      ssG X q * (ssWeight X q * (1.00030/(1/2-2/56-ssT X q)))) ≤ 1.29545 := by
  filter_upwards [ss_large_sum (by norm_num : (1:ℤ) ≠ 0),eventually_gt_atTop 1,
    (ssPower (by norm_num : (0:ℝ) < 0.102)).eventually (eventually_ge_atTop 100000000)]
    with X h hx he
  refine le_trans (se_compare_sum (b:=0.289) he _ ?_) ?_
  · intro p hp
    have ht := (ssT_range hx hp).2
    exact mul_nonneg (ssWeight_mem hx hp (by norm_num) le_rfl).1
      (div_nonneg (by norm_num) (by linarith))
  · linarith only [h]

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
