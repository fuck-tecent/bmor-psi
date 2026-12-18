import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftPackage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# 单行系数除以纵坐标幂后的变化

在 v≤w≤2v 时，分子的变化由固定多项式的增长估计控制，分母变化由幂差控制。
下述相对变化界只依赖于较小端点处的函数值，并允许该值为零。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 用一行系数和一个固定缩放常数定义纵坐标的函数。 -/
noncomputable def rowRatio (d : ℕ) (c : ℕ → ℕ → ℝ) (i k : ℕ) (r v : ℝ) : ℝ :=
  r*shiftRow d c i v/v^k

/-- 将商的变化拆成两项，用 w 的幂统一通分。 -/
theorem ratio_diff_aux (v w F G r B : ℝ) (k : ℕ)
    (hv : 1 ≤ v) (hw : v ≤ w) (hw' : w ≤ 2*v) (hb : 0 < B)
    (hd : |G-F| * v ≤ B*(1+|F|)*(w-v)) :
    |r*G/w^k-r*F/v^k| * v ≤
      (B*(1+|r|)+3^k)*(1+|r*F/v^k|)*(w-v) := by
  have hp := zero_lt_one.trans_le hv
  have hp' := hp.trans_le hw
  have hpow := pow_le_pow_left₀ hp.le hw k
  have ho := one_le_pow₀ (n := k) hv
  have hdel := sub_nonneg.mpr hw
  -- 用左端点的归一化值 R 表示分子，使最终变化界只依赖该端点。
  let R := r*F/v^k
  have hr : |r| * |F| = |R| * v^k := by
    rw [← abs_mul,← abs_of_pos (pow_pos hp k),← abs_mul]
    unfold R
    rw [div_mul_cancel₀ _ (by positivity)]
  -- 把分子变化界中的两个量都放大到以 w 的 k 次幂为公共因子的尺度。
  have h₁ : |r| * (1+|F|) ≤ (1+|r|)*(1+|R|)*w^k := by
    rw [mul_add,mul_one,hr]
    calc
      _ ≤ |r| * w^k + |R| * w^k := by
        exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (ho.trans hpow))
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
      _ ≤ _ := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (abs_nonneg r) (abs_nonneg R)]
  -- 分母变化由同一倍长区间内的幂差估计控制。
  have hpw := power_diff k v w hv hw hw'
  have h₂ : |R| * |w^k-v^k| * v ≤ 3^k * (1+|R|) * (w-v) * w^k := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hpw (abs_nonneg R)).trans ?_
    calc
      _ ≤ (1+|R|)*(3^k*w^k*(w-v)) := by gcongr; linarith
      _ = _ := by ring
  -- 乘以 w 的 k 次幂后，商的变化恰分为分子之差和分母幂次之差。
  have he : (r*G/w^k - R)*w^k = r*(G-F)-R*(w^k-v^k) := by
    unfold R
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (show 0 < w^k by positivity)
  calc
    _ = |r*(G-F)-R*(w^k-v^k)| * v := by
      rw [← he,abs_mul,abs_of_pos (pow_pos hp' k)]
      unfold R
      ring
    _ ≤ (|r| * |G-F| + |R| * |w^k-v^k|)*v := by
      rw [← abs_mul,← abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le
    _ ≤ B*((1+|r|)*(1+|R|)*w^k)*(w-v) + 3^k*(1+|R|)*(w-v)*w^k := by
      -- 分母部分已有估计，剩余的分子部分直接使用给定的行差上界。
      rw [add_mul]
      refine add_le_add ?_ h₂
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hd (abs_nonneg r)).trans ?_
      rw [← mul_assoc,mul_left_comm |r| B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hb.le) hdel
    _ = _ := by unfold R; ring

/-- 固定有理函数在同一尺度上的相对变化估计。 -/
theorem rowRatio_diff (d : ℕ) (c : ℕ → ℕ → ℝ) (i k : ℕ) (r : ℝ) :
    ∃ C V : ℝ, 0 < C ∧ 1 ≤ V ∧ ∀ v w : ℝ, V ≤ v → v ≤ w → w ≤ 2*v →
      |rowRatio d c i k r w - rowRatio d c i k r v| * v ≤
      C*(1+|rowRatio d c i k r v|)*(w-v) := by
  -- 先对原系数行取得差值界，再用商的比较式处理固定缩放与分母。
  obtain ⟨B,V,hb,hV,h⟩ := shiftRow_diff d c i
  refine ⟨B*(1+|r|)+3^k,V,by positivity,hV,?_⟩
  intro v w hv hw hw'
  exact ratio_diff_aux _ _ _ _ _ _ k (hV.trans hv) hw hw' hb (h v w hv hw hw')

end Conjectures.Goldbach.SectorPacking.Newton
