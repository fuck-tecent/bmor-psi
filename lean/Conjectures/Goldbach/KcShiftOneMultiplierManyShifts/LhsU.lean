import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Lhs
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift LHS prime-power trimming (`KcShiftUnif.lhsU`)

Uniform-in-`N` upgrade of `KcShiftP71.lhs` for nonzero even shifts `N` satisfying
`(N.natAbs : ℝ) ≤ (Real.log x) ^ β` with fixed `0 < β < 1`.
-/

namespace KcShiftP71

open Finset

section LhsU

open Classical

private theorem lhsU_aux : KcShiftUnif.LhsUStmt := by
  intro β θ₂ ζ' k hβ0 hβ1 _ _ hζ1 _ B₀ _
  obtain ⟨Cτ, hCτ, hτ⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 24) (by norm_num)
  set M : ℝ := (4 / 3 : ℝ) ^ ((1 - ζ')⁻¹) with hM
  refine ⟨max (Real.exp M) (max 3 ((100 * Cτ + 1) ^ 24)),
    le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro x hx N _ _ hNle lam _ W u v hWJ
  obtain ⟨hWb, _, hJ⟩ := hWJ
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxM : Real.exp M ≤ x := le_trans (le_max_left _ _) hx
  have hxC : (100 * Cτ + 1) ^ 24 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hxN : (N.natAbs : ℝ) ≤ x := by
    have hL1 : (1 : ℝ) ≤ Real.log x := by
      have h3 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h1 : (1 : ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
      linarith
    have hLbL : Real.log x ^ β ≤ Real.log x := by
      conv_rhs => rw [← Real.rpow_one (Real.log x)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hβ1.le
    have hLx : Real.log x ≤ x := by
      have h := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log hx0] at h
      linarith
    exact le_trans hNle (le_trans hLbL hLx)
  have hLM : M ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hxM
  have hz := z_lt ζ' hζ1 x (by linarith) hLM
  set z := Real.exp (Real.log x ^ ζ') with hzdef
  set A := Aset71 k lam with hAdef
  have hA1 : ∀ a ∈ A, 1 ≤ a := fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  -- g(n)
  set g : ℕ → ℝ := fun n => ∑ a ∈ A, ∑ q ∈ rng x N,
    (if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      then W (q : ℝ) else 0) with hgdef
  have hg : ∀ n : ℕ, 0 ≤ g n ∧ g n ≤ ((((n : ℤ) - N).natAbs.divisors.card : ℕ) : ℝ) :=
    fun n => sum_g_le A hA1 ((n : ℤ) - N) (fun a => u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a) W hWb (rng x N)
  -- V F71 = g
  by_cases hV : Vmass71 k lam = 0
  · have hAe : A = ∅ := Aset_empty_of_V_zero k lam hV
    have hl : lhs71 x N k lam W u v = 0 := by
      unfold lhs71; rw [← hAdef, hAe, sum_empty]
    rw [hV, hl]
    simp only [zero_mul, sub_self, abs_zero]
    exact Real.rpow_nonneg hx0.le _
  have hVF : Vmass71 k lam * (∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n *
      F71 x N k lam W u v n) = ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n * Rz z n * g n := by
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [F71, hgdef, ← hAdef]
    field_simp
  rw [hVF]
  -- the prime part equals lhs71
  have hprime : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n * Rz z n * g n =
      lhs71 x N k lam W u v := by
    unfold lhs71
    rw [← hAdef]
    simp only [hgdef, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (s := (Icc 1 ⌊x⌋₊).filter Nat.Prime) (t := rng x N),
      Finset.sum_comm (s := rng x N) (t := rng x N)]
    refine sum_congr rfl fun q _ => ?_
    -- both sides: sums over n (resp. p) with at most the term n = a q + N
    have hsub : (Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ rng x N := by
      intro n hn
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      rw [rng, mem_range]
      have : ⌊x⌋₊ ≤ ⌊x + (N.natAbs : ℝ)⌋₊ :=
        Nat.floor_le_floor (by have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _; linarith)
      omega
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun n hn => ?_
      have hnp : Nat.Prime n := (mem_filter.mp hn).2
      by_cases hc : (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
      · have hRz : Rz z n = 1 := by
          unfold Rz
          rw [if_pos]
          right
          rw [Nat.Prime.minFac_eq hnp]
          have := (hJ a ha).1
          linarith [hc.2.2.1]
        rw [if_pos hc, if_pos ⟨hnp, hc.1, hc.2.2.1, hc.2.2.2, by linarith [hc.2.1]⟩, hRz,
          ArithmeticFunction.vonMangoldt_apply_prime hnp]
        ring
      · rw [if_neg hc, if_neg]
        · ring
        · rintro ⟨_, hq, h1, h2, h3⟩
          exact hc ⟨hq, by linarith, h1, h2⟩
    · intro p hp hpn
      rw [if_neg]
      rintro ⟨hpp, _, h1, h2, _⟩
      apply hpn
      rw [mem_filter, mem_Icc]
      refine ⟨⟨hpp.one_lt.le, Nat.le_floor ?_⟩, hpp⟩
      exact le_trans h2 (hJ a ha).2.2
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊) Nat.Prime, hprime, add_sub_cancel_left]
  -- the non-prime part
  set D := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n),
    ArithmeticFunction.vonMangoldt n * Rz z n * g n with hD
  have hτx : ∀ n ∈ Icc 1 ⌊x⌋₊, g n ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) := by
    intro n hn
    have hn' := mem_Icc.mp hn
    refine le_trans (hg n).2 (le_trans (hτ _) ?_)
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn'.2) (Nat.floor_le hx0.le)
    have : (((n : ℤ) - N).natAbs : ℝ) = |(n : ℝ) - (N : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
    rw [this]
    have hNabs : |(N : ℝ)| = (N.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    calc |(n : ℝ) - (N : ℝ)| ≤ |(n : ℝ)| + |(N : ℝ)| := abs_sub _ _
      _ ≤ 2 * x := by
          rw [abs_of_nonneg (Nat.cast_nonneg n), hNabs]; linarith
  have hD0 : 0 ≤ D := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ?_) (hg n).1
    unfold Rz; split_ifs <;> norm_num
  have hDle : D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [← sum_nonprime_vonMangoldt, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hR : 0 ≤ Rz z n ∧ Rz z n ≤ 1 := by unfold Rz; split_ifs <;> norm_num
    have hgn := hτx n (mem_filter.mp hn).1
    have hg0 := (hg n).1
    calc ArithmeticFunction.vonMangoldt n * Rz z n * g n ≤ ArithmeticFunction.vonMangoldt n * 1 * g n := by
          apply mul_le_mul_of_nonneg_right _ hg0
          exact mul_le_mul_of_nonneg_left hR.2 hΛ
      _ ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * ArithmeticFunction.vonMangoldt n := by
          rw [mul_one, mul_comm]; exact mul_le_mul_of_nonneg_right hgn hΛ
  obtain ⟨_, hψθ⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by linarith : (2 : ℝ) ≤ x)
  -- arithmetic with y = x^(1/24)
  set y := x ^ (1 / 24 : ℝ) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hpow : ∀ r : ℕ, x ^ ((r : ℝ) / 24) = y ^ r := by
    intro r
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hsq : Real.sqrt x = y ^ 12 := by
    rw [Real.sqrt_eq_rpow, ← hpow 12]; norm_num
  have h13 : x ^ (1 / 3 : ℝ) = y ^ 8 := by rw [← hpow 8]; norm_num
  have h23 : x ^ (2 / 3 : ℝ) = y ^ 16 := by rw [← hpow 16]; norm_num
  have hlog : Real.log x ≤ 24 * y := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 24)
    rw [← hydef] at this; linarith
  have h2x : (2 * x) ^ (1 / 24 : ℝ) ≤ 2 * y := by
    rw [Real.mul_rpow (by norm_num) hx0.le, ← hydef]
    apply mul_le_mul_of_nonneg_right _ hy0.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 24 : ℝ) ≤ 1)
    simpa using this
  have hyC : 100 * Cτ + 1 ≤ y := by
    have := Real.rpow_le_rpow (by positivity) hxC (by norm_num : (0 : ℝ) ≤ 1 / 24)
    rw [← hydef] at this
    have e : ((100 * Cτ + 1) ^ 24) ^ (1 / 24 : ℝ) = 100 * Cτ + 1 := by
      have := Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 100 * Cτ + 1) (by norm_num : (24 : ℕ) ≠ 0)
      rw [show ((24 : ℕ) : ℝ)⁻¹ = 1 / 24 by norm_num] at this
      exact this
    rw [e] at this; exact this
  have hy1 : 1 ≤ y := by linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  rw [abs_of_nonneg hD0, h23]
  rw [hsq, h13] at hψθ
  have hψθ' : Chebyshev.psi x - Chebyshev.theta x ≤ 50 * y ^ 13 := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have e1 : Real.log 4 * y ^ 12 ≤ 2 * y ^ 13 := by
      have : y ^ 12 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 12 := by positivity
      nlinarith
    have e2 : 2 * y ^ 8 * Real.log x ≤ 48 * y ^ 13 := by
      have : y ^ 9 ≤ y ^ 13 := pow_le_pow_right₀ hy1 (by norm_num)
      have : 0 ≤ y ^ 8 := by positivity
      calc 2 * y ^ 8 * Real.log x ≤ 2 * y ^ 8 * (24 * y) := by gcongr
        _ = 48 * y ^ 9 := by ring
        _ ≤ 48 * y ^ 13 := by linarith
    linarith
  have hpt : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [← sum_nonprime_vonMangoldt]
    exact sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  calc D ≤ Cτ * (2 * x) ^ (1 / 24 : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := hDle
    _ ≤ Cτ * (2 * y) * (50 * y ^ 13) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2x hCτ.le) hψθ' hpt (by positivity)
    _ = (100 * Cτ) * y ^ 14 := by ring
    _ ≤ y * y ^ 14 := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ y ^ 16 := by
        have : y ^ 15 ≤ y ^ 16 := pow_le_pow_right₀ hy1 (by norm_num)
        calc y * y ^ 14 = y ^ 15 := by ring
          _ ≤ y ^ 16 := this

end LhsU

end KcShiftP71

namespace KcShiftUnif

/-- Uniform-in-`N` LHS prime-power trimming. -/
theorem lhsU : LhsUStmt := KcShiftP71.lhsU_aux

end KcShiftUnif
