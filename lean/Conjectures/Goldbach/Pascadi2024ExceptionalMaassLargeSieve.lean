import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline

-- 将已验证的 1323/1000 指数界减弱到冻结目标所需的 13/10。
private theorem weaken_prime_factor_exponent {n p a b : ℕ} (hn : 1 ≤ n)
    (hb : 0 < b) (h : n ^ a < p ^ b) {x : ℝ} (hx : x * b ≤ a) :
    (n : ℝ) ^ x < (p : ℝ) := by
  have hc : ((n ^ a : ℕ) : ℝ) < ((p ^ b : ℕ) : ℝ) := Nat.cast_lt.mpr h
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast] at hc
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hxp : ((n : ℝ) ^ x) ^ (b : ℝ) < (p : ℝ) ^ (b : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    exact (Real.rpow_le_rpow_of_exponent_le hn' hx).trans_lt hc
  exact (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg p) hb').mp hxp

theorem Conjectures.Goldbach.Pascadi2024ExceptionalMaassLargeSieve :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ (n ^ 2 + 1) ∧
      (n : ℝ) ^ ((13 : ℝ) / 10) < (p : ℝ) := by
  intro N
  obtain ⟨n, p, hn, hp, hd, hpow⟩ := Conjectures.QuadraticPrimes.LpfBaseline N
  refine ⟨n, hn.le, p, hp, hd, ?_⟩
  exact weaken_prime_factor_exponent (a := 1323) (b := 1000) (by omega) (by decide) hpow (by norm_num)
