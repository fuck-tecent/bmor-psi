import Conjectures.Goldbach.AlreadSectorSlope.SectorOffHeight
import Conjectures.Goldbach.AlreadSectorSlope.SectorRowRatio

/-!
# 二次无理根方向的平方约束

在 d=2m 的情形，将第 m−2 阶横向导数依次分离常数行、线性行和主行。
主行除去固定非零系数与 v^(m−2) 后正好为 (sv)²。常数行只依赖 v，
其余误差由一阶估计 |s|v≤KT 与尾部增长界共同控制。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 两个误差项中保留 |s|v，以便用一阶估计代入。 -/
theorem square_errors (m : ℕ) (s v T K B D J R : ℝ)
    (hm : 2 ≤ m) (hp : 0 < v) (hT : 0 < T) (hK : 0 < K) (hB : 0 ≤ B) (hD : 0 < D)
    (hs : |s| * v ≤ K*T) (hj : |J| ≤ B*v^(m-1))
    (hr : |R| ≤ D*(1+|s|)*v^(m-1)) :
    |s*J| ≤ B*K*(T*(1+|s|)^2*v^(m-2)) ∧
    |s^2*R| ≤ D*K*(T*(1+|s|)^2*v^(m-2)) := by
  -- 从纵向幂中提出一个 v，与横向偏移配对，便可使用给定的一阶界。
  have hv : v^(m-1) = v*v^(m-2) := by rw [← pow_succ',show m-2+1=m-1 by omega]
  have hl : 1 ≤ (1+|s|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  constructor
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans ?_
    rw [hv]
    calc
      _ = B*(|s| * v)*v^(m-2) := by ring
      _ ≤ B*(K*T)*v^(m-2) := by gcongr
      _ = B*K*(T*1*v^(m-2)) := by ring
      _ ≤ _ := by gcongr
  · rw [abs_mul,abs_pow]
    -- 二次误差配对一次后还剩一个偏移因子，用一加偏移绝对值控制它。
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    rw [hv]
    calc
      _ = D*(|s| * v)* |s| *(1+|s|)*v^(m-2) := by ring
      _ ≤ D*(K*T)*(1+|s|)*(1+|s|)*v^(m-2) := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      _ = _ := by ring

/-- 三个加数分别受控时，约去非零主系数与公共纵向幂。 -/
theorem square_combine (v A B D K T s W J R H U : ℝ) (k : ℕ)
    (hp : 0 < v) (hT : 0 < T) (hA : 0 < A) (hH : H ≠ 0)
    (hw : |W| ≤ A*T*v^k)
    (hj : |s*J| ≤ B*K*(T*(1+|s|)^2*v^k))
    (hr : |s^2*R| ≤ D*K*(T*(1+|s|)^2*v^k))
    (he : H*v^k*((s*v)^2+U) = W-s*J-s^2*R) :
    |(s*v)^2+U| ≤ ((A+B*K+D*K)/|H|)*T*(1+|s|)^2 := by
  -- 让完整偏导和两项余量共享同一个尺度，便于直接相加。
  let X := T*(1+|s|)^2*v^k
  have hl : 1 ≤ (1+|s|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hw' : |W| ≤ A*X := by
    refine hw.trans ?_
    unfold X
    rw [mul_assoc A T]
    simpa only [mul_one] using (show A*(T*1*v^k) ≤ A*(T*(1+|s|)^2*v^k) by gcongr)
  -- 连续两次应用三角不等式，把三项的系数相加。
  have h : |W-s*J-s^2*R| ≤ (A+B*K+D*K)*X := by
    rw [add_mul,add_mul]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hw' hj)) hr)
  -- 用代数恒等式换回平方偏差，主系数非零保证可以消去公共因子。
  rw [← he,abs_mul,abs_mul,abs_of_pos (pow_pos hp k)] at h
  have hh := abs_pos.mpr hH
  apply le_of_mul_le_mul_left _ (mul_pos hh (pow_pos hp k))
  refine h.trans (le_of_eq ?_)
  unfold X
  field_simp

end Conjectures.Goldbach.SectorPacking.Newton
