import Mathlib

/-!
# 首一复多项式的根界
原作 Levent Alpöge、匿名合作者与 Claude，Arithmetic/project-10/src/P/M57370.lean 第 42 行。
原名 w521418 对应下述 AlpieceMonicRootBound。此处独立重写，采用升幂估计。
-/

/-- 首一多项式的根的模不超过一与低次项系数模之和的较大者。 -/
theorem Conjectures.Goldbach.AlpieceMonicRootBound : (by
  classical
  exact
    ∀ {P : Polynomial ℂ} (hP : P.Monic) {x : ℂ}
        (hx : P.eval x = 0), ‖x‖ ≤ max 1 (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k‖)) := by
  classical
  intro P hP x hx
  -- 单位圆内直接取上界的第一项。
  rcases le_or_gt ‖x‖ 1 with hsmall | hlarge
  · exact le_max_of_le_left hsmall
  apply le_max_of_le_right
  -- 利用首一性分离最高次项，低次项之和就是它的相反数。
  have htop : P.coeff P.natDegree = 1 := hP
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, htop, one_mul] at hx
  have hsum := eq_neg_of_add_eq_zero_left hx
  have hpos : 0 < ‖x‖ := zero_lt_one.trans hlarge
  -- 两边同乘正数 ‖x‖^n，避免对次数为零的情形单独讨论。
  apply le_of_mul_le_mul_right _ (pow_pos hpos P.natDegree)
  calc
    ‖x‖ * ‖x‖ ^ P.natDegree =
        ‖(∑ k ∈ Finset.range P.natDegree, P.coeff k * x ^ k)‖ * ‖x‖ := by
      rw [hsum, norm_neg, norm_pow, mul_comm]
    _ ≤ (∑ k ∈ Finset.range P.natDegree, ‖P.coeff k * x ^ k‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) hpos.le
    _ ≤ _ := by
      -- 低次项再乘一次根的模后，指数仍不超过 n。
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_mul, norm_pow, mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hlarge.le (Finset.mem_range.mp hk)) (norm_nonneg _)
