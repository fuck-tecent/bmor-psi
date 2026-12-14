import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLowProjection
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGrowth

/-! Progression errors for small moduli and the low-conductor subtraction
on the near-square-root range. -/

namespace TDAP.Low

open Finset Filter

theorem original_bound : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∀ q y : ℕ,
    y ≤ x → 1 ≤ q → q ≤ x → Nat.Coprime q a.natAbs →
    |original a q y x| ≤ Real.sqrt x * L x ^ 30 := by
  obtain ⟨C, hC, hb⟩ := comparison
  filter_upwards [eventually_ge_atTop 4, tendsto_L.eventually_ge_atTop C, log_small 2]
    with x hx hcx hlog
  intro a q y hy hq hqx ha
  have hl : 1 ≤ L x := hC.trans hcx
  calc
    _ ≤ C * Real.sqrt x * (Real.log x)^2 := (hb hx hy hq hqx ha).1
    _ = Real.sqrt x * (C * (Real.log x)^2) := by ring
    _ ≤ Real.sqrt x * (L x * L x) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_two _).symm.le.trans (pow_le_pow_right₀ hl (by decide : 2 ≤ 30)))
      (Real.sqrt_nonneg _)

private theorem scale_div {x q : ℕ} (hl : 1 ≤ L x) (hq : 1 ≤ q)
    (hn : Near x q) (hp : (q : ℝ) ≤ L x * q.totient) :
    Real.sqrt x / q.totient ≤ L x ^ 501 := by
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht := (div_le_iff₀ (by positivity : 0 < L x ^ 500)).mp hn.1
  apply (div_le_iff₀ hphi).mpr
  refine ht.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_)
  rw [pow_succ (L x) 500]
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

theorem ker_bound : ∀ᶠ x : ℕ in atTop, ∀ a : ℤ, ∀ q y : ℕ,
    y ≤ x → 1 ≤ q → q ≤ x → Nat.Coprime q a.natAbs → Near x q →
    |original a q y x - ∑ t ∈ Ioc y x, ArithmeticFunction.vonMangoldt t * ker (Z x) a q t| ≤
      L x ^ 11000 := by
  obtain ⟨C, hC, hb⟩ := comparison
  filter_upwards [eventually_ge_atTop 4, tendsto_L.eventually_ge_atTop C,
    log_small 2, tau_small, phi_small] with x hx hcx hlog ht hp
  intro a q y hy hq hqx ha hn
  have hl : 1 ≤ L x := hC.trans hcx
  have hq' : q ≤ x^10 := hqx.trans (Nat.le_self_pow (by decide) _)
  have ht' := ht q hq'
  have hdiv := scale_div hl hq hn (hp q hq')
  have hz : 1 ≤ Z x := Nat.le_floor (by simpa only [Nat.cast_one] using
    (one_le_pow₀ hl (n := 10000)))
  have hz' : (Z x : ℝ) ≤ L x ^ 10000 := Nat.floor_le (by positivity)
  calc
    _ ≤ (q.divisors.card : ℝ)^2 *
        ((Z x : ℝ) / q.totient * (C * Real.sqrt x * (Real.log x)^2)) :=
      (hb hx hy hq hqx ha).2 _ hz
    _ = (q.divisors.card : ℝ)^2 * (Z x : ℝ) * (C * (Real.log x)^2) *
        (Real.sqrt x / q.totient) := by ring
    _ ≤ L x ^ 2 * L x ^ 10000 * (L x * L x) * L x ^ 501 := by
      have h0 := zero_le_one.trans hl
      exact mul_le_mul (mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ht' 2) hz'
          (Nat.cast_nonneg _) (sq_nonneg _))
        (mul_le_mul hcx hlog (sq_nonneg _) h0) (by positivity)
        (mul_nonneg (sq_nonneg _) (pow_nonneg h0 _))) hdiv (by positivity)
          (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h0 _)) (mul_nonneg h0 h0))
    _ = L x ^ (2 + 10000 + 2 + 501) := by
      rw [pow_add _ (2 + 10000 + 2), pow_add _ (2 + 10000) 2, pow_add _ 2 10000, pow_two]
    _ ≤ _ := pow_le_pow_right₀ hl (by decide)

end TDAP.Low
