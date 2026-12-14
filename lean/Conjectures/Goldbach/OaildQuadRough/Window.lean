import Mathlib

namespace Conjectures.Goldbach.OaildQuadRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

theorem fourth_root {x k p : ℕ} (hx : 100 ^ 15 ≤ x) (hk : k ≤ x)
    (hp : p.Prime) (hpz : ⌊(x : ℝ) ^ (8 / 15 : ℝ)⌋₊ ≤ p) :
    4 * k ^ 2 + 1 < p ^ 4 := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hxR
  have hz : (x : ℝ) ^ (8 / 15 : ℝ) ≤ 2 * p := by
    have h := Nat.lt_floor_add_one ((x : ℝ) ^ (8 / 15 : ℝ))
    have hc : (⌊(x : ℝ) ^ (8 / 15 : ℝ)⌋₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpz
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith only [h, hc, hp2]
  have h100 : (100 : ℝ) ≤ (x : ℝ) ^ (2 / 15 : ℝ) := by
    calc
      (100 : ℝ) ≤ ((100 : ℝ)^ (15 : ℕ)) ^ (2 / 15 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 100),
          show (↑(15 : ℕ) : ℝ) * (2 / 15) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hx) (by norm_num)
  have hbase : (100 : ℝ) * (x : ℝ)^2 ≤ (2 * (p : ℝ))^4 := by
    refine le_trans (mul_le_mul_of_nonneg_right h100 (sq_nonneg (x : ℝ))) ?_
    rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_add hx0,
      show (2 / 15 : ℝ) + ↑(2 : ℕ) = (8 / 15) * ↑(4 : ℕ) by norm_num,
      Real.rpow_mul hx0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hz 4
  have hkn : (k : ℝ)^2 ≤ (x : ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) 2
  have hx2 := one_le_pow₀ hxR (n := 2)
  have h : 4 * (k : ℝ) ^ 2 + 1 < (p : ℝ) ^ 4 := by
    linarith only [hbase, hkn, hx2]
  exact_mod_cast h

theorem block_to_interval
    (hs : ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x → Even x →
      ∃ k ∈ Finset.Ioc (x / 2) x, ∀ p : ℕ, p.Prime → p ∣ 4 * k ^ 2 + 1 →
        ⌊(x : ℝ) ^ (8 / 15 : ℝ)⌋₊ ≤ p) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → ∃ n ∈ Finset.Ioc N (2*N), Even n ∧
      1 < n ^ 2 + 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n ^ 2 + 1 → n ^ 2 + 1 < p ^ 4 := by
  obtain ⟨X, h⟩ := hs
  refine ⟨max X (100 ^ 15) + 2, fun N hN => ?_⟩
  let x := 2 * (N / 2)
  have hx : 100 ^ 15 ≤ x := by unfold x; omega
  obtain ⟨k, hk, hrough⟩ := h x (by unfold x; omega) (even_two_mul _)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
  have hk : 0 < k := by omega
  refine ⟨2 * k, Finset.mem_Ioc.mpr (by unfold x at *; omega), even_two_mul k, ?_⟩
  rw [show (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 by ring]
  exact ⟨by have : 0 < 4 * k ^ 2 := by positivity
            omega, fun p hp hdiv => fourth_root hx hhi hp (hrough p hp hdiv)⟩

end
end Conjectures.Goldbach.OaildQuadRough_aux
