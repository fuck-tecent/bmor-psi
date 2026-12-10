import Mathlib

/-! The factor `ς(c)` for the primes: for `c = W 1_primes` with `0 ≤ W ≤ 1` and every
`Q ≥ x^(1/2)`, `Σ_(q ≤ Q) |c(q)|² ≤ π(Q) ≤ 2 Q / log Q ≤ 4 Q / log x`, by Chebyshev's upper
bound `π(Q) ≤ (log 4 + 3/5) Q / log Q` for large `Q` (Mathlib, Chebyshev.eventually_primeCounting_le);
so `ς(c) ≤ 2 (log x)^(-1/2)`. -/

namespace KcShiftP71

open Real

theorem sum_sq_le_primeCounting (W : ℝ → ℝ) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1) (n : ℕ) :
    ∑ q ∈ Finset.Icc 1 n, ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
      (Nat.primeCounting n : ℝ) := by
  classical
  have h1 : ∀ q ∈ Finset.Icc 1 n, ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
      (if Nat.Prime q then (1 : ℝ) else 0) := by
    intro q _
    by_cases hq : Nat.Prime q
    · rw [if_pos hq, if_pos hq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW _).1]
      have := hW (q : ℝ)
      nlinarith
    · rw [if_neg hq, if_neg hq]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.primesLE_card_eq_primeCounting]
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Nat.primesLE n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  exact_mod_cast Finset.card_le_card hsub

theorem sigma_primes : ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ W : ℝ → ℝ, (∀ y, 0 ≤ W y ∧ W y ≤ 1) →
    ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
        (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q := by
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 3 / 5) (by norm_num))
  set Q₁ : ℝ := max Q₀ 1 with hQ₁
  refine ⟨max 3 (Q₁ ^ 2), le_max_left _ _, ?_⟩
  intro x hx W hW Q hQ
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_max_right _ _
  have hsq : Q₁ ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : Q₁ ^ 2 ≤ x := (le_max_right _ _).trans hx
    have h2 : (Q₁ ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one] at h2
  have hQge : Q₀ ≤ Q := (le_max_left _ _).trans (hsq.trans hQ)
  have hQpos : 0 < Q := by linarith
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_d9]
  have hlogQ : Real.log x / 2 ≤ Real.log Q := by
    have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ Real.log Q :=
      Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hQ
    rw [Real.log_rpow hx0] at h1
    linarith
  have hlogQpos : 0 < Real.log Q := by linarith
  have hπ := hQ₀ Q hQge
  have hlog4 : Real.log 4 + 3 / 5 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hs := sum_sq_le_primeCounting W hW (Nat.floor Q)
  have hrhs : (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q = 4 * Q / Real.log x := by
    have e : (Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.log x)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
      exact Real.rpow_neg_one _
    rw [mul_pow, e]
    field_simp
    ring
  rw [hrhs]
  calc _ ≤ (Nat.primeCounting (Nat.floor Q) : ℝ) := hs
    _ ≤ (Real.log 4 + 3 / 5) * Q / Real.log Q := hπ
    _ ≤ 2 * Q / Real.log Q := by
        apply div_le_div_of_nonneg_right _ hlogQpos.le
        nlinarith
    _ ≤ 2 * Q / (Real.log x / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) hlogQ
    _ = 4 * Q / Real.log x := by field_simp; ring

end KcShiftP71
