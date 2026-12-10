import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.GrhProgressionError

open Finset Filter
open scoped BigOperators

namespace LinnikLeastPrime

theorem log_budget (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ n : ℝ, (M : ℝ) ≤ n →
      1 ≤ Real.log n ∧ (36*C+9) * (Real.log n)^2 < n := by
  have hD : 0 < 36*C+9 := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (show 0 < (2*(36*C+9))⁻¹ by positivity)
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ Real.log n ∧ (36*C+9) * (Real.log n)^2 < n := by
    filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with n hn hl hn0
    refine ⟨hl, ?_⟩
    simp only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log n)),
      abs_of_pos hn0] at hn
    have hstep : (Real.log n)^2 ≤ n / (2*(36*C+9)) := by simpa only [div_eq_inv_mul] using hn
    have := (le_div_iff₀ (by positivity : 0 < 2*(36*C+9))).mp hstep
    nlinarith
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  refine ⟨max 4 ⌈R⌉₊, le_max_left _ _, fun n hn => hR n ?_⟩
  exact (Nat.le_ceil R).trans ((Nat.cast_le.mpr (le_max_right 4 ⌈R⌉₊)).trans hn)

theorem upper_without_prime (q a X : ℕ)
    (hmiss : ∀ p : ℕ, p.Prime → p % q = a % q → ¬ p ≤ X) (hX : 2 ≤ X) :
    (∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) ≤
      Real.log 4 * Real.sqrt (X : ℝ) + 2 * (X : ℝ) ^ (1/3 : ℝ) * Real.log X := by
  classical
  let T := Icc 1 X
  have hsub : ((range (X+1)).filter (fun k => k % q = a % q)).erase 0 ⊆
      T.filter (fun k => ¬ k.Prime) := by
    intro k hk
    obtain ⟨hk0, hk⟩ := mem_erase.mp hk
    obtain ⟨hkr, hmod⟩ := mem_filter.mp hk
    have hkX : k ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hkr)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hkX⟩, fun hp => hmiss k hp hmod hkX⟩
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := i))
  let A := (range (X+1)).filter (fun k => k % q = a % q)
  have herase : (∑ k ∈ A.erase 0, ArithmeticFunction.vonMangoldt k) = ∑ k ∈ A, ArithmeticFunction.vonMangoldt k := by
    apply sum_subset (erase_subset ..)
    intro k hk hnot
    have hk0 : k = 0 := by
      by_contra hn
      exact hnot (mem_erase.mpr ⟨hn, hk⟩)
    subst k
    simp
  change (∑ k ∈ A.erase 0, ArithmeticFunction.vonMangoldt k) ≤ _ at hle
  rw [herase] at hle
  dsimp only [A] at hle
  have hsplit := sum_filter_add_sum_filter_not T Nat.Prime ArithmeticFunction.vonMangoldt
  have hprime : (∑ p ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
      ∑ p ∈ T.filter Nat.Prime, Real.log (p : ℝ) :=
    sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2)
  have hb := (Conjectures.Goldbach.ExplicitPsiSubTheta (X : ℝ) (by exact_mod_cast hX)).2
  simp only [Nat.floor_natCast] at hb
  dsimp only [T] at hsplit hprime hle
  linarith

theorem least_prime_bound
    (grh : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ (p : ℝ) ≤ C * (q : ℝ)^5 := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError grh
  obtain ⟨M, hM, hbudget⟩ := log_budget C hC
  refine ⟨(M : ℝ)^4, by positivity, ?_⟩
  intro q a hq hcop
  let n := M*q
  have hMn : M ≤ n := Nat.le_mul_of_pos_right M (by omega)
  have hqn : q ≤ n := Nat.le_mul_of_pos_left q (by omega)
  have hn4 : 4 ≤ n := hM.trans hMn
  have ht : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hlog, hsmall⟩ := hbudget n (by exact_mod_cast hMn)
  have hex : ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ p ≤ n^4 := by
    by_contra! hmiss
    have hX : 2 ≤ n^4 := by calc
      2 ≤ 4^4 := by decide
      _ ≤ n^4 := Nat.pow_le_pow_left hn4 4
    have hbound := upper_without_prime q a (n^4) (fun p hp hr => not_le.mpr (hmiss p hp hr)) hX
    have herr := (abs_le.mp (hAP q a (n^4) (by omega) hcop hX)).1
    push_cast at hbound herr
    have hsqrt : Real.sqrt ((n : ℝ)^4) = (n : ℝ)^2 := by
      rw [show (n : ℝ)^4 = ((n : ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have hcube : ((n : ℝ)^4)^(1/3 : ℝ) ≤ (n : ℝ)^2 := by
      rw [← hsqrt, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ht) (by norm_num)
    have hl4 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn4)
    have hl2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
    have hlq : Real.log q ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hqn)
    have hlarge : Real.log (2 * (q : ℝ) * (n : ℝ)^4) ≤ 6 * Real.log n := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [hl2, hlq]
    have harg : 1 ≤ 2 * (q : ℝ) * (n : ℝ)^4 := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      have hn1 := one_le_pow₀ (n := 4) ht
      nlinarith [mul_le_mul hq1 hn1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ q)]
    have hsq := pow_le_pow_left₀ (Real.log_nonneg harg) hlarge 2
    rw [hsqrt] at herr hbound
    rw [Real.log_pow] at hbound
    norm_num only [Nat.cast_ofNat] at hbound
    have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
    have hpn : (q.totient : ℝ) ≤ n := by exact_mod_cast (Nat.totient_le q).trans hqn
    have hmain : (n : ℝ)^3 ≤ (n : ℝ)^4 / q.totient :=
      (le_div_iff₀ hphi).mpr (by nlinarith [mul_le_mul_of_nonneg_left hpn (by positivity : 0 ≤ (n : ℝ)^3)])
    have he := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C*(n : ℝ)^2)
    have hc := mul_le_mul_of_nonneg_right hcube (by positivity : 0 ≤ 2*(4*Real.log n))
    have hll : Real.log n ≤ (Real.log n)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (by linarith : 0 ≤ Real.log n)]
    have hp := mul_le_mul_of_nonneg_right (hl4.trans hll) (sq_nonneg (n : ℝ))
    have hp' := mul_le_mul_of_nonneg_right hll (sq_nonneg (n : ℝ))
    have hstrict := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < (n : ℝ)^2)
    nlinarith only [hbound, herr, hmain, he, hc, hp, hp', hstrict]
  obtain ⟨p, hp, hr, hle⟩ := hex
  refine ⟨p, hp, hr, (show (p : ℝ) ≤ (n : ℝ)^4 by exact_mod_cast hle).trans ?_⟩
  dsimp only [n]
  rw [Nat.cast_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega) : (1 : ℝ) ≤ q) (by decide : 4 ≤ 5)) (by positivity)

end LinnikLeastPrime
