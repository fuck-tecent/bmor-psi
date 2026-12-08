import Mathlib

namespace KCRMU

theorem core :
    ∀ (α A : ℝ), 0 < α → α ≤ 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ A → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
        ∀ t : ℝ, |t| ≤ X → ∀ u v : ℕ, u ≤ v → X ^ α ≤ (u : ℝ) → (v : ℝ) ≤ 2 * X ^ α →
          ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
            ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤
          C * X ^ (α / 2) * (Real.log X) ^ A := by
  intro α A hα0 hα1 hA
  refine ⟨2, by norm_num, ?_⟩
  intro X hX q hq1 hq inst χ t ht u v huv hu hv
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h2 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlogX : (1 : ℝ) < Real.log X := by
    have h : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogX0 : (0 : ℝ) < Real.log X := by linarith
  have hXa1 : (1 : ℝ) ≤ X ^ α := Real.one_le_rpow (by linarith) hα0.le
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := le_trans hXa1 hu
  have hu1n : 1 ≤ u := by exact_mod_cast hu1
  have hu0 : (0 : ℝ) < (u : ℝ) := by linarith
  have hXu : (0 : ℝ) < X ^ α := by linarith
  have hterm : ∀ n ∈ Finset.Icc u v,
      ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖
      ≤ (u : ℝ) ^ (-((1 : ℝ) / 2)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnu : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans hu1 hnu)
    have hμ : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      have h := ArithmeticFunction.abs_moebius_le_one (n := n)
      exact_mod_cast h
    have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hcp : ‖(n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I)‖
        = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
      rw [show (n : ℂ) = (((n : ℝ)) : ℂ) by push_cast; rfl]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      congr 1
      norm_num
    have hnu' : (n : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (u : ℝ) ^ (-((1 : ℝ) / 2)) := by
      rw [Real.rpow_neg hn0.le, Real.rpow_neg hu0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hu0 _) ?_
      exact Real.rpow_le_rpow hu0.le hnu (by norm_num)
    rw [norm_mul, norm_mul, hcp]
    calc ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ (n : ZMod q)‖ * (n : ℝ) ^ (-((1 : ℝ) / 2))
        ≤ 1 * 1 * (u : ℝ) ^ (-((1 : ℝ) / 2)) := by
          have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ‖χ (n : ZMod q)‖ ≤ 1 * 1 :=
            mul_le_mul hμ hχ (norm_nonneg _) (by norm_num)
          exact mul_le_mul h1 hnu' (Real.rpow_nonneg hn0.le _) (by norm_num)
      _ = (u : ℝ) ^ (-((1 : ℝ) / 2)) := by ring
  have hcard : ((Finset.Icc u v).card : ℝ) ≤ 2 * X ^ α := by
    have h1 : (Finset.Icc u v).card ≤ v := by
      rw [Nat.card_Icc]
      omega
    have h2 : (v : ℝ) ≤ 2 * X ^ α := hv
    calc ((Finset.Icc u v).card : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * X ^ α := h2
  have hsum : (∑ _n ∈ Finset.Icc u v, (u : ℝ) ^ (-((1 : ℝ) / 2)))
      = ((Finset.Icc u v).card : ℝ) * (u : ℝ) ^ (-((1 : ℝ) / 2)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖
      ≤ ∑ n ∈ Finset.Icc u v, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc u v, (u : ℝ) ^ (-((1 : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc u v).card : ℝ) * (u : ℝ) ^ (-((1 : ℝ) / 2)) := hsum
    _ ≤ (2 * X ^ α) * (X ^ α) ^ (-((1 : ℝ) / 2)) := by
        have h1 : (u : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (X ^ α) ^ (-((1 : ℝ) / 2)) := by
          rw [Real.rpow_neg hu0.le, Real.rpow_neg hXu.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hXu _) ?_
          exact Real.rpow_le_rpow hXu.le hu (by norm_num)
        exact mul_le_mul hcard h1 (Real.rpow_nonneg hu0.le _) (by positivity)
    _ = 2 * (X ^ α * (X ^ α) ^ (-((1 : ℝ) / 2))) := by ring
    _ = 2 * X ^ (α / 2) := by
        have hpow : (X ^ α) ^ (-((1 : ℝ) / 2)) = X ^ (α * (-((1 : ℝ) / 2))) := by
          rw [← Real.rpow_mul hX0.le]
        rw [hpow, ← Real.rpow_add hX0]
        congr 1
        ring
    _ ≤ 2 * X ^ (α / 2) * (Real.log X) ^ A := by
        have h1 : (1 : ℝ) ≤ (Real.log X) ^ A := Real.one_le_rpow hlogX.le hA.le
        have h2 : (0 : ℝ) ≤ X ^ (α / 2) := Real.rpow_nonneg hX0.le _
        nlinarith

end KCRMU

theorem Conjectures.Goldbach.KcTargetLem115MoebiusCharacters : (∀ (α A : ℝ), 0 < α → α ≤ 1 → 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
  ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ A → ∀ [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ t : ℝ, |t| ≤ X → ∀ u v : ℕ, u ≤ v → X ^ α ≤ (u : ℝ) → (v : ℝ) ≤ 2 * X ^ α →
      ‖∑ n ∈ Finset.Icc u v, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (χ (n : ZMod q)) *
        ((n : ℂ) ^ ((-((1 : ℝ) / 2) : ℂ) + ((t : ℝ) : ℂ) * Complex.I))‖ ≤
      C * X ^ (α / 2) * (Real.log X) ^ A) := by
  classical
  exact KCRMU.core
