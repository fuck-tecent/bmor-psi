import Conjectures.Goldbach.AlreadSectorSlope.SectorVertical
import Conjectures.Goldbach.AlreadSectorSlope.SectorJacobianDerivatives

/-!
# 用整数雅可比界限制含有小值点的盒尺度

纵向偏导既有来自最高权项的下界，也有来自统一雅可比估计的上界。
比较二者并消除公共幂，便得到 Y^(M-m(1+L)-ε) 至多是 N 的常数倍。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 输入坐标都被盒尺度的一个固定倍数控制。 -/
theorem box_radius (z : Pt) (B L Y : ℝ) (hb : 0 < B) (hl : L ≤ 1) (hy : 1 ≤ Y)
    (hx : 0 < z.1) (hw : (z.1:ℝ) ≤ B*Y^L) (h₁ : Y ≤ (z.2:ℝ)) (h₂ : (z.2:ℝ) < 2*Y) :
    max 1 (max |(z.1:ℝ)| |(z.2:ℝ)|) ≤ (B+2)*Y := by
  have hp : 0 < Y := zero_lt_one.trans_le hy
  -- 尺度至少为一且 L 不超过一，因此横向尺度也至多线性增长。
  have h : Y^L ≤ Y := by simpa using Real.rpow_le_rpow_of_exponent_le hy hl
  have hx' : 0 < (z.1:ℝ) := by exact_mod_cast hx
  rw [abs_of_pos hx',abs_of_pos (hp.trans_le h₁),add_mul]
  exact max_le (by nlinarith) (max_le
    (hw.trans ((mul_le_mul_of_nonneg_left h hb.le).trans (le_add_of_nonneg_right (by positivity))))
    (h₂.le.trans (le_add_of_nonneg_left (by positivity))))

/-- 在去掉固定例外曲线后，对任何含有指定小值点的盒子都给出尺度界。 -/
theorem derivative_height (P : Poly) (m : ℕ) (L M B c ε : ℝ)
    (hl : L ≤ 1) (hb : 0 < B) (hc : 0 < c) (he : 0 < ε) :
    ∃ (H : Poly) (D : ℝ), H ≠ 0 ∧ 0 < D ∧ ∀ (z : Pt) (N Y : ℝ),
      value H z ≠ 0 → |(value P z:ℝ)| ≤ N → 1 ≤ Y → 0 < z.1 →
      (z.1:ℝ) ≤ B*Y^L → Y ≤ (z.2:ℝ) → (z.2:ℝ) < 2*Y →
      c*Y^(M-m) ≤ |aeval ![(z.1:ℝ),(z.2:ℝ)] ((pderiv 1)^[m] P)| →
      Y^(M-m*(1+L)-ε) ≤ D*N := by
  -- 从统一雅可比估计中取零阶横导与 m 阶纵导，共用一个例外多项式。
  obtain ⟨H,A,hH,ha,h⟩ := jacobian_derivatives P m ε he
  refine ⟨H,A*(B+2)^ε*B^m/c,hH,by positivity,?_⟩
  intro z N Y hz hn hy hx hw h₁ h₂ hd
  have hp := zero_lt_one.trans_le hy
  have hx' : 0 < (z.1:ℝ) := by exact_mod_cast hx
  have hr := box_radius z B L Y hb hl hy hx hw h₁ h₂
  have hu := h z hz 0 m (by omega)
  rw [Function.iterate_zero_apply,pow_zero,mul_one] at hu
  -- 把实数代入的导数下界转为整数点值，再与曲线外上界比较。
  rw [real_value] at hd
  have hh := hd.trans hu
  have hm : |(z.1:ℝ)| ≤ B*Y^L := by rwa [abs_of_pos hx']
  -- 将半径、横坐标和函数值分别替换成该盒的统一上界。
  have hh' : c*Y^(M-m) ≤ A*((B+2)*Y)^ε * (B*Y^L)^m * N := by
    refine hh.trans ?_
    change _ * _ * _ * |(value P z:ℝ)| ≤ _
    gcongr
  rw [Real.mul_rpow (by positivity) hp.le, mul_pow,← Real.rpow_mul_natCast hp.le] at hh'
  -- 消去两边共有的正尺度因子，剩下的 Y 次幂给出高度限制。
  apply le_of_mul_le_mul_left _ (show 0 < c*Y^(ε+L*m) by positivity)
  calc
    _ = c*Y^(M-m) := by
      rw [mul_assoc,← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ _ := hh'
    _ = _ := by rw [Real.rpow_add hp]; field_simp

end Conjectures.Goldbach.SectorPacking.Newton
