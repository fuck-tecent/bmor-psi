import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

namespace Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux

theorem log_sq_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 256 * y ^ (1 / 8 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog : Real.log y ≤ 16 * y ^ (1 / 16 : ℝ) := by
    have h := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 16)
    have e : y ^ (1 / 16 : ℝ) / (1 / 16) = 16 * y ^ (1 / 16 : ℝ) := by ring
    linarith
  have h := pow_le_pow_left₀ hlog0 hlog 2
  have e1 : (y ^ (1 / 16 : ℝ)) ^ 2 = y ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    norm_num
  rw [mul_pow, e1] at h
  linarith

theorem psi_bound {C : ℝ} (hC : 0 < C) (ψ : ℕ → ℝ)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (Y : ℕ) (hY : 2 ≤ Y) : |ψ Y - (Y : ℝ)| ≤ 512 * C * (Y : ℝ) ^ (5 / 8 : ℝ) := by
  have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY0 : (0 : ℝ) < (Y : ℝ) := by linarith
  have h1 := log_sq_le (y := 2 * (Y : ℝ)) (by linarith)
  have h2 : (2 * (Y : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hY0.le]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hY0.le _)
  have h3 : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ) = (Y : ℝ) ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  have h8 : 0 ≤ (Y : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hY0.le _
  calc |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := hψ Y hY
    _ ≤ C * Real.sqrt (Y : ℝ) * (512 * (Y : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC.le (Real.sqrt_nonneg _))
    _ = 512 * C * (Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ = 512 * C * (Y : ℝ) ^ (5 / 8 : ℝ) := by rw [h3]

theorem core (C : ℝ) (hC : 0 < C) (ψ : ℕ → ℝ)
    (hψ : ∀ Y : ℕ, 2 ≤ Y →
      |ψ Y - (Y : ℝ)| ≤ C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ X0 : ℕ, 4 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      |ψ (X + ⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊) - ψ X - (⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ)| ≤
        δ * (⌊(X : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 3072 * C / δ := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hKdef]
    positivity
  refine ⟨max 4 ⌈K ^ 8⌉₊, le_max_left _ _, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXK : ⌈K ^ 8⌉₊ ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (X : ℝ) := ⟨_, rfl⟩
  have hx4 : (4 : ℝ) ≤ x := by
    rw [hxdef]
    exact_mod_cast hX4
  have hx0 : (0 : ℝ) < x := by linarith
  have hxK : K ^ 8 ≤ x := by
    rw [hxdef]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hXK)
  have hK8 : K ≤ x ^ (1 / 8 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hxK (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have e : (K ^ 8) ^ (1 / 8 : ℝ) = K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
      norm_num
    rwa [e] at h
  have h58 : 0 < x ^ (5 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h34 : x ^ (3 / 4 : ℝ) = x ^ (5 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h34le : x ^ (3 / 4 : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have h34ge : (2 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hx4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have e : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    linarith
  rw [← hxdef]
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊x ^ (3 / 4 : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hHdef]
  have hHle : (H : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    rw [hHdef]
    exact Nat.floor_le (by linarith)
  have hHgt : x ^ (3 / 4 : ℝ) < (H : ℝ) + 1 := by
    rw [hHdef]
    exact Nat.lt_floor_add_one _
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hcast : ((X + H : ℕ) : ℝ) = x + (H : ℝ) := by
    rw [hxdef]
    push_cast
    ring
  have hb1 := psi_bound hC ψ hψ (X + H) (by omega)
  have hb2 := psi_bound hC ψ hψ X (by omega)
  rw [hcast] at hb1
  rw [← hxdef] at hb2
  have hpow : (x + (H : ℝ)) ^ (5 / 8 : ℝ) ≤ 2 * x ^ (5 / 8 : ℝ) := by
    have h1 : (x + (H : ℝ)) ^ (5 / 8 : ℝ) ≤ (2 * x) ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h1
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (5 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 h58.le
    linarith
  have hC512 : (0 : ℝ) ≤ 512 * C := by linarith
  have hb1' : |ψ (X + H) - (x + (H : ℝ))| ≤ 1024 * C * x ^ (5 / 8 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow hC512
    linarith
  have hmain : 1536 * C * x ^ (5 / 8 : ℝ) ≤ δ * (H : ℝ) := by
    have h1 : K * x ^ (5 / 8 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      rw [h34, mul_comm]
      exact mul_le_mul_of_nonneg_left hK8 h58.le
    have h2 : x ^ (3 / 4 : ℝ) / 2 ≤ (H : ℝ) := by linarith
    have h3 : δ * (K * x ^ (5 / 8 : ℝ)) = 3072 * C * x ^ (5 / 8 : ℝ) := by
      rw [hKdef]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : x ^ (3 / 4 : ℝ) ≤ 2 * (H : ℝ)))
      hδ.le
    linarith
  rw [abs_le] at hb1' hb2 ⊢
  constructor <;> linarith [hb1'.1, hb1'.2, hb2.1, hb2.2]

theorem sum_Ioc_eq (f : ℕ → ℝ) (X H : ℕ) :
    ∑ n ∈ Finset.Ioc X (X + H), f n =
      ∑ k ∈ Finset.range (X + H + 1), f k - ∑ k ∈ Finset.range (X + 1), f k := by
  have e : Finset.Ioc X (X + H) = Finset.Ico (X + 1) (X + H + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [e, Finset.sum_Ico_eq_sub _ (by omega)]

theorem ap_one (C : ℝ) (Y : ℕ)
    (h : |(Finset.sum ((Finset.range (Y + 1)).filter (fun k => k % 1 = 0 % 1))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (Y : ℝ) / (Nat.totient 1 : ℝ)| ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * ((1 : ℕ) : ℝ) * (Y : ℝ))) ^ 2) :
    |(∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k) - (Y : ℝ)| ≤
      C * Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 2 := by
  have e : (Finset.range (Y + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (Y + 1) :=
    Finset.filter_true_of_mem (fun k _ => by rw [Nat.mod_one, Nat.mod_one])
  rw [e, Nat.totient_one, Nat.cast_one, div_one, mul_one] at h
  exact h

end Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux

theorem Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPower : (letI := Classical.propDecidable;
∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
  ∀ δ : ℝ, 0 < δ →
    ∃ X0 : ℕ, 4 ≤ X0 ∧
      ∀ X : ℕ, X0 ≤ X →
        let H : ℕ := Nat.floor ((X : ℝ) ^ θ)
        |(Finset.sum (Finset.Ioc X (X + H)) (fun n => ArithmeticFunction.vonMangoldt n)) - (H : ℝ)| ≤
          δ * (H : ℝ)) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨3 / 4, by norm_num, by norm_num, fun δ hδ => ?_⟩
  obtain ⟨X0, h4, hX⟩ := Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux.core C hC
    (fun Y => ∑ k ∈ Finset.range (Y + 1), ArithmeticFunction.vonMangoldt k)
    (fun Y hY => Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux.ap_one C Y
      (hAP 1 0 Y Nat.one_pos (Nat.coprime_one_right 0) hY)) δ hδ
  refine ⟨X0, h4, fun X hX0 => ?_⟩
  intro H
  rw [Conjectures.Goldbach.Hoheisel1930FirstSublinearPrimeGapPowerAux.sum_Ioc_eq]
  exact hX X hX0
