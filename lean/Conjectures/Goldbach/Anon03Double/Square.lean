import Conjectures.Goldbach.Anon03Double.Shift

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, ChowlaLiouvilleUniformShifts.CuRamare.
In the positive translate the quotient contributes at +q. The dyadic range
can reach 2X, and the resulting interpolation factor remains bounded by 3.
-/

open Finset
open scoped Classical
namespace ADouble

lemma card_psq_dvd_shift_le {h M N p : ℕ} (hp : p.Prime) (hph : p.Coprime h)
    (hp2M : p ^ 2 ≤ M) :
    (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
      (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card : ℝ) ≤
      2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hper_n : ∀ n ∈ Ioc N (2 * N),
      ((Ioc M (2 * M)).filter (fun m => 0 < m * n + h ∧ p ^ 2 ∣ m * n + h)).card ≤
        M / p ^ 2 + 1 := by
    intro n _
    set S := (Ioc M (2 * M)).filter (fun m => 0 < m * n + h ∧ p ^ 2 ∣ m * n + h)
    by_cases hne : S.Nonempty
    · let m₀ := S.min' hne
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hne
      have hm₀_I := mem_Ioc.mp (mem_filter.mp hm₀).1
      have hm₀_lt := (mem_filter.mp hm₀).2.1
      have hm₀_dvd := (mem_filter.mp hm₀).2.2
      have hnp : ¬ p ∣ n := by
        intro hpn
        have hp_diff : p ∣ m₀ * n + h := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hm₀_dvd
        have hp_mn : p ∣ m₀ * n := dvd_mul_of_dvd_right hpn m₀
        have hp_h : p ∣ h := (Nat.dvd_add_iff_right hp_mn).mpr hp_diff
        exact hp.not_dvd_one (hph.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_h)
      have hcop_p2 : (p ^ 2).Coprime n := (hp.coprime_iff_not_dvd.mpr hnp).pow_left 2
      have hmaps : ∀ m ∈ S, (m - m₀) / p ^ 2 ∈ range (M / p ^ 2 + 1) := fun m hm => by
        have hm_I := mem_Ioc.mp (mem_filter.mp hm).1
        have hle : m₀ ≤ m := Finset.min'_le S m hm
        have hdiff_le : m - m₀ ≤ M := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hdiff_le))
      have hinj : Set.InjOn (fun m => (m - m₀) / p ^ 2) (S : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ hq
        have h1_ge : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁
        have h2_ge : m₀ ≤ m₂ := Finset.min'_le S m₂ hm₂
        have hdvd_diff : ∀ m ∈ S, p ^ 2 ∣ (m - m₀) := fun m hm => by
          have hge : m₀ ≤ m := Finset.min'_le S m hm
          have hlt := (mem_filter.mp hm).2.1
          have hd := (mem_filter.mp hm).2.2
          have hsub : (m - m₀) * n = (m * n + h) - (m₀ * n + h) := by
            rw [Nat.sub_mul]
            omega
          have hdvd_mul : p ^ 2 ∣ (m - m₀) * n := by
            rw [hsub]; exact Nat.dvd_sub hd hm₀_dvd
          exact hcop_p2.dvd_of_dvd_mul_right hdvd_mul
        have h1_mul := Nat.div_mul_cancel (hdvd_diff m₁ hm₁)
        have h2_mul := Nat.div_mul_cancel (hdvd_diff m₂ hm₂)
        dsimp only at hq
        have heq_sub : m₁ - m₀ = m₂ - m₀ := by rw [← h1_mul, ← h2_mul, hq]
        omega
      calc S.card ≤ (range (M / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = M / p ^ 2 + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  have hfib : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card =
      ∑ n ∈ Ioc N (2 * N),
        ((Ioc M (2 * M)).filter (fun m => 0 < m * n + h ∧ p ^ 2 ∣ m * n + h)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.card_filter]
  have hcard_le : ((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
        (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card ≤
      N * (M / p ^ 2 + 1) := by
    rw [hfib]
    calc ∑ n ∈ Ioc N (2 * N),
            ((Ioc M (2 * M)).filter (fun m => 0 < m * n + h ∧ p ^ 2 ∣ m * n + h)).card
        ≤ ∑ _n ∈ Ioc N (2 * N), (M / p ^ 2 + 1) := sum_le_sum hper_n
      _ = (Ioc N (2 * N)).card * (M / p ^ 2 + 1) := by simp
      _ = N * (M / p ^ 2 + 1) := by rw [Nat.card_Ioc]; congr 1; omega
  have h2div : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by
    have h1 : 1 ≤ M / p ^ 2 := Nat.div_pos hp2M hp2_pos
    have h2 : M / p ^ 2 + 1 ≤ 2 * (M / p ^ 2) := by omega
    have h3 : ((M / p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((p : ℝ) ^ 2) := by
      have hp2R : (0 : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast hp2_pos
      rw [le_div_iff₀ hp2R]
      exact_mod_cast Nat.div_mul_le_self M (p ^ 2)
    have h2R : ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    calc ((M / p ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * ((M / p ^ 2 : ℕ) : ℝ) := h2R
      _ ≤ 2 * ((M : ℝ) / ((p : ℝ) ^ 2)) := by linarith
      _ = 2 * (M : ℝ) / ((p : ℝ) ^ 2) := by ring
  calc (((Ioc M (2 * M) ×ˢ Ioc N (2 * N)).filter
          (fun mn => 0 < mn.1 * mn.2 + h ∧ p ^ 2 ∣ mn.1 * mn.2 + h)).card : ℝ)
      ≤ ((N * (M / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = (N : ℝ) * ((M / p ^ 2 + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) * (2 * (M : ℝ) / ((p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2div (Nat.cast_nonneg N)
    _ = 2 * ((M * N : ℕ) : ℝ) / ((p : ℝ) ^ 2) := by push_cast; ring

end ADouble
