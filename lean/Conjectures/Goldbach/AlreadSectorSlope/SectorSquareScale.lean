import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftSquare
import Conjectures.Goldbach.AlreadSectorSlope.SectorHorizontal

/-!
# 平方偏差与纵向变化的统一尺度

在 N≤Y^(1+η) 的盒内，先得 |s|≤K Y^(2η)。代入平方误差估计后，
余项至多为常数乘 N Y^(5η)。再用高度界 Y^(12η)≤D N 和 |s| v 的上界，
将固定函数的相对变化量换成只含 N、Y 及纵坐标差的量。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 在低值域，平方误差里的因子 (1+|s|)² 至多多出 4η 次幂。 -/
theorem square_scale (s v Y N η K C : ℝ) (hv : Y ≤ v) (hy : 1 ≤ Y) (hn : 1 ≤ N)
    (he : 0 < η) (hk : 0 < K) (hc : 0 < C)
    (hN : N ≤ Y^(1+η)) (hs : |s| * v ≤ K*(N*Y^η)) :
    C*(N*Y^η)*(1+|s|)^2 ≤ C*(1+K)^2*N*Y^(5*η) := by
  have hp := zero_lt_one.trans_le hy
  have np := zero_lt_one.trans_le hn
  -- 利用 v≥Y 和 N 的上界消去一份 Y，将偏移量控制在 Y 的 2η 次幂尺度。
  have h₁ : |s| ≤ K*Y^(2*η) := by
    apply le_of_mul_le_mul_right _ hp
    refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (hs.trans ?_)
    calc
      _ ≤ K*(Y^(1+η)*Y^η) := by gcongr
      _ = _ := by rw [← Real.rpow_add hp,show 1+η+η=2*η+1 by ring,
                        Real.rpow_add hp,Real.rpow_one,mul_assoc]
  -- 把常数一也吸收入同一尺度，平方后与原有的 η 次幂合并。
  have h₂ : 1+|s| ≤ (1+K)*Y^(2*η) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_rpow hy (by positivity)) h₁
  calc
    _ ≤ C*(N*Y^η)*((1+K)*Y^(2*η))^2 := by gcongr
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le,
        show 5*η=η+(2*η)*((2:ℕ):ℝ) by norm_num; ring,Real.rpow_add hp]
      ring

/-- 同一格点上，纵向固定函数本身由平方主项加上平方偏差来控制。 -/
theorem ratio_size (s v Y N η K B D R : ℝ) (hv : 0 < v) (hy : 1 ≤ Y) (hn : 1 ≤ N)
    (he : 0 < η) (hb : 0 < B)
    (hY : Y^(12*η) ≤ D*N) (hs : |s| * v ≤ K*(N*Y^η))
    (hR : |(s*v)^2+R| ≤ B*N*Y^(5*η)) :
    1+|R| ≤ (1+B*D+K^2)*N^2*Y^(2*η) := by
  have hp := zero_lt_one.trans_le hy
  have np := zero_lt_one.trans_le hn
  -- 先将一阶估计平方，确定纵向函数应当比较的尺度。
  have h₁ : |(s*v)^2| ≤ K^2*N^2*Y^(2*η) := by
    rw [abs_pow,abs_mul,abs_of_pos hv]
    refine (pow_le_pow_left₀ (by positivity) hs 2).trans (le_of_eq ?_)
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le,show η*((2:ℕ):ℝ)=2*η by norm_num; ring]
    ring
  -- 误差比目标多出 Y 的 3η 次幂，可用高度界把这部分换成一个 N 因子。
  have h₂ : B*N*Y^(5*η) ≤ B*D*N^2*Y^(2*η) := by
    have h₀ := (Real.rpow_le_rpow_of_exponent_le hy (show 3*η ≤ 12*η by linarith)).trans hY
    rw [show 5*η=3*η+2*η by ring,Real.rpow_add hp]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (by positivity))
      (show 0 ≤ B*N by positivity)).trans (le_of_eq ?_)
    ring
  -- 从已控制的平方偏差中减去平方主项，再单独吸收常数一。
  have hr := abs_sub ((s*v)^2+R) ((s*v)^2)
  rw [add_sub_cancel_left] at hr
  have ho : 1 ≤ N^2*Y^(2*η) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn)
    (Real.one_le_rpow hy (by positivity))
  linarith

/-- 在同盒的另一个纵坐标处，以较小端点的函数值控制差值。 -/
theorem ratio_variation (R : ℝ → ℝ) (Y N v w η E L : ℝ) (hv : Y ≤ v)
    (hw : v ≤ w) (hl : 0 < L)
    (hR : 1+|R v| ≤ E*N^2*Y^(2*η))
    (hd : |R w-R v| * v ≤ L*(1+|R v|)*(w-v)) :
    |R v-R w| * Y ≤ L*E*N^2*Y^(2*η)*|w-v| := by
  -- 用较小端点 v 控制盒尺度 Y，再将该端点的函数值上界代入差值估计。
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hw)]
  refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (hd.trans ?_)
  rw [mul_assoc L E,mul_assoc L (E*N^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hl.le) (sub_nonneg.mpr hw)

end Conjectures.Goldbach.SectorPacking.Newton
