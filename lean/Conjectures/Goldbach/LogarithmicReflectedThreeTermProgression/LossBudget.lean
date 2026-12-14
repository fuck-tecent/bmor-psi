import Mathlib

/-! ## Loss from repeated entries

For each admissible arity the penalty in the group order absorbs the
entire logarithmic weight and at least one further factor of the scale.
-/

namespace ShortAP
open Filter Finset

private theorem order_penalty {n q m : ℕ} (hn : 1 ≤ n)
    (h : n^59 ≤ q^10) (hm : m ≤ 12) :
    (n:ℝ)^(2*m) * n ≤ (q:ℝ)^(m/3 + 1) := by
  have e : (2*m+1)*10 ≤ 59*(m/3+1) := by omega
  have hpow : (n^(2*m+1))^10 ≤ (q^(m/3+1))^10 := by
    calc
      _ = n^((2*m+1)*10) := (pow_mul _ _ _).symm
      _ ≤ n^(59*(m/3+1)) := Nat.pow_le_pow_right hn e
      _ = (n^59)^(m/3+1) := pow_mul _ _ _
      _ ≤ (q^10)^(m/3+1) := Nat.pow_le_pow_left h _
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm 10]
  have hle : n^(2*m+1) ≤ q^(m/3+1) := le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) hpow
  rw [← pow_succ]
  exact_mod_cast hle

private theorem loss_one (C : ℝ) (hC : 0 ≤ C)
    {n q m : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (h : n^59 ≤ q^10) (hm : m ≤ 12) :
    (3 * (((40 * (n:ℝ))^2)^m)) * (C / (q:ℝ)^(m/3 + 1)) ≤
      (3 * (40:ℝ)^24 * C) / n := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := order_penalty hn h hm
  have hb : (40:ℝ)^(2*m) ≤ 40^24 := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← pow_mul, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hn0]
  calc
    _ = 3 * (40:ℝ)^(2*m) * C * ((n:ℝ)^(2*m) * n) := by ring
    _ ≤ _ := by gcongr

theorem loss_budget (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 0 < q → n^59 ≤ q^10 →
      (∑ m ∈ Finset.Icc 1 12, (3 * (((40 * (n:ℝ))^2)^m)) * (C / (q:ℝ)^(m/3 + 1))) ≤ ε := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((12 * (3 * (40:ℝ)^24 * C)) / ε))] with n hn hn'
  intro q hq h
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 (12:ℕ), (3 * (40:ℝ)^24 * C) / n :=
      sum_le_sum fun _ hm => loss_one C hC hn hq h (mem_Icc.mp hm).2
    _ = 12 * (3 * (40:ℝ)^24 * C) / n := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, ← mul_div_assoc]
      norm_num
    _ ≤ ε := by
      rw [div_le_iff₀ hn0, mul_comm ε]
      exact (div_le_iff₀ hε).mp hn'

end ShortAP
