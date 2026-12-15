import Mathlib

/-!
# 连续中点凸函数的凸性

题源为 Levent Alpöge、匿名合作者与 Claude 的算术项目第十部分，
原文件 Arithmetic/project-10/src/P/M68907.lean 第 11 行。
原名 w908247 对应下方 AlpieceMidpointConvexity。这里独立使用弦差最大值法证明。
-/

/-- 连续实函数若对每个非负步长满足中点不等式，则在整条实线上凸。 -/
theorem Conjectures.Goldbach.AlpieceMidpointConvexity : (by
  classical
  exact
    ∀ {f : ℝ → ℝ} (hc : Continuous f)
        (hm : ∀ z h, 0 ≤ h → 2 * f z ≤ f (z - h) + f (z + h)), ConvexOn ℝ Set.univ f) := by
  intro f hc hm
  -- 负步长只会交换两端，因此中点不等式对任意实步长成立。
  have signedStep (z h : ℝ) : 2 * f z ≤ f (z - h) + f (z + h) := by
    rcases le_total 0 h with hh | hh
    · exact hm z h hh
    · simpa only [sub_neg_eq_add, ← sub_eq_add_neg, add_comm (f (z + h))]
        using hm z (-h) (neg_nonneg.mpr hh)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- 用参数 t 表示线段上的点，g 是函数值减去弦上的线性插值。
  let g (t : ℝ) := f (t * x + (1 - t) * y) - (t * f x + (1 - t) * f y)
  have continuousGap : Continuous g := by
    unfold g
    fun_prop
  have leftZero : g 0 = 0 := by simp [g]
  have rightZero : g 1 = 0 := by simp [g]
  -- 参数步长 h 在线段上对应步长 h * (x - y)，弦的贡献恰好抵消。
  have gapMid (t h : ℝ) : 2 * g t ≤ g (t - h) + g (t + h) := by
    have H := signedStep (t * x + (1 - t) * y) (h * (x - y))
    rw [show t * x + (1 - t) * y - h * (x - y) =
          (t - h) * x + (1 - (t - h)) * y by ring,
        show t * x + (1 - t) * y + h * (x - y) =
          (t + h) * x + (1 - (t + h)) * y by ring] at H
    unfold g
    linarith only [H]
  -- 取最大点 t，以较近端点为一端。另一端仍在区间内，故最大值非正。
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) continuousGap.continuousOn
  have nonpos : g t ≤ 0 := by
    rcases le_total t (1 - t) with h | h
    · have H := gapMid t t
      rw [sub_self, leftZero] at H
      have bound : g (t + t) ≤ g t := hmax ⟨add_nonneg ht.1 ht.1, by linarith⟩
      linarith only [bound, H]
    · have H := gapMid t (1 - t)
      rw [show t + (1 - t) = 1 by ring, rightZero] at H
      have bound : g (t - (1 - t)) ≤ g t :=
        hmax ⟨sub_nonneg.mpr h, by linarith [ht.2]⟩
      linarith only [bound, H]
  -- 把参数 a 代回，并用权重之和为一消去 b。
  have ga : g a ≤ 0 := (hmax (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨ha, by linarith⟩)).trans nonpos
  rw [show b = 1 - a by linarith]
  exact sub_nonpos.mp ga
