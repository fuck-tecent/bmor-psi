import Conjectures.Goldbach.AlreadSectorSlope.SectorChart
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# 从两种盒内上界得到总体的幂次节省

在尺度 Y 的盒子里先使用平凡的多项式点数界，又用含负次幂的线性界。
选择共同的正数 δ，使两者的较小者至多为常数乘 N^(1-δ)Y^(-δ)。
沿着二的幂把这些界求和，无需另行限制 Y 关于 N 的增长。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

/-- 指数的明确选取，使两种上界在 N=Y^(A+b) 处相接。 -/
theorem choose_saving (A b : ℝ) (ha : 0 ≤ A) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (A+b)*(1-d)-d = A ∧ (A+b)*d-b = -d := by
  -- 令节省指数为 b 除以 1+A+b，使两种盒估计在切换处留下相同的尺度衰减。
  have hp : 0 < 1+A+b := by positivity
  refine ⟨b/(1+A+b),by positivity,(div_lt_one hp).mpr (by linarith),?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- 对任一盒子，按 N 的大小选用合适的上界。 -/
theorem interpolate_box (A b d C N Y n : ℝ) (hd : 0 < d) (hd' : d < 1)
    (he : (A+b)*(1-d)-d = A) (he' : (A+b)*d-b = -d)
    (hc : 0 < C) (hn : 0 < N) (hy : 0 < Y)
    (triv : n ≤ C*Y^A) (lin : n ≤ C*N*Y^(-b)) :
    n ≤ C*N^(1-d)*Y^(-d) := by
  -- 按 Y 的 A+b 次幂与 N 的大小选取较强的估计。
  rcases le_total (Y^(A+b)) N with h | h
  · refine triv.trans ?_
    calc
      C*Y^A = C*(Y^(A+b))^(1-d)*Y^(-d) := by
        rw [← Real.rpow_mul hy.le, mul_assoc, ← Real.rpow_add hy,← sub_eq_add_neg,he]
      _ ≤ _ := by gcongr
  -- 大尺度上单独提出 N 的 d 次幂，用尺度上界吸收这一因子。
  · refine lin.trans ?_
    calc
      C*N*Y^(-b) = C*N^(1-d)*(N^d * Y^(-b)) := by
        rw [← mul_assoc, mul_assoc C (N^(1-d)) (N^d),← Real.rpow_add hn,sub_add_cancel,
          Real.rpow_one]
      _ ≤ C*N^(1-d)*((Y^(A+b))^d * Y^(-b)) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hy.le,← Real.rpow_add hy,← sub_eq_add_neg,he']

/-- 以第二坐标的整数对数标记所属的二进制尺度。 -/
def boxIndex (z : Pt) : ℕ := Nat.log 2 z.2.toNat

/-- 正的第二坐标一定落在对应尺度的左闭右开区间内。 -/
theorem in_box (z : Pt) (hz : 0 < z.2) :
    (2:ℝ)^boxIndex z ≤ (z.2:ℝ) ∧ (z.2:ℝ) < 2*(2:ℝ)^boxIndex z := by
  -- 纵坐标为正，取整对数的上下界恰好给出左闭右开的二进制区间。
  have h₀ : z.2.toNat ≠ 0 := by omega
  have h₁ : (2:ℕ)^boxIndex z ≤ z.2.toNat := Nat.pow_log_le_self 2 h₀
  have h₂ : z.2.toNat < (2:ℕ)^(boxIndex z+1) := Nat.lt_pow_succ_log_self (by decide) _
  have he : (z.2:ℝ) = (z.2.toNat:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz.le).symm
  rw [he,mul_comm,← pow_succ]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

/-- 在所有尺度上，负次幂组成一个收敛几何级数。 -/
theorem box_sum (d : ℝ) (hd : 0 < d) :
    Summable (fun j : ℕ => ((2:ℝ)^j)^(-d)) := by
  -- 负指数使几何级数的公比严格小于一。
  have hx := Real.rpow_lt_one_of_one_lt_of_neg (show (1:ℝ) < 2 by norm_num) (neg_lt_zero.mpr hd)
  refine (summable_geometric_of_lt_one (by positivity) hx).congr ?_
  intro j
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_natCast_mul (by norm_num)]

end Conjectures.Goldbach.SectorPacking.Newton
