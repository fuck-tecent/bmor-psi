import Conjectures.Goldbach.AlreadSectorSlope.SectorShiftPackage
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# 斜率一的根方向，移位后按横坐标分行

把 x=a v+b+s 代回原式，逐行抽出给定次数的 s。保留横向求导的下降阶乘。
这样在估计高次尾项时可以利用 |s|≤v，并保留外侧的一次或二次因子。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial

/-- 移位展开对横坐标求 k 次偏导，取第 r 行起的尾部，约去 s 的公共幂。 -/
noncomputable def shiftTail (d : ℕ) (c : ℕ → ℕ → ℝ) (k r : ℕ) (s v : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc r d, (i.descFactorial k : ℝ)*shiftRow d c i v*s^(i-r)

variable {P : Poly} {a b : ℝ} {m d : ℕ} {c : ℕ → ℕ → ℝ}

/-- 分离最低尚未抽出的行。 -/
theorem shiftTail_step (d : ℕ) (c : ℕ → ℕ → ℝ) (k r : ℕ) (s v : ℝ) (hr : r ≤ d) :
    shiftTail d c k r s v =
    (r.descFactorial k:ℝ)*shiftRow d c r v + s*shiftTail d c k (r+1) s v := by
  -- 把闭区间拆成首行和剩余各行，后者的每项都含一个公共因子 s。
  have hset : insert r (Finset.Icc (r+1) d) = Finset.Icc r d :=
    Finset.insert_Icc_succ_left_eq_Icc hr
  unfold shiftTail
  rw [← hset,Finset.sum_insert (by simp),Nat.sub_self,pow_zero,mul_one,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h₁ := (Finset.mem_Icc.mp hi).1
  rw [show i-r = i-(r+1)+1 by omega,pow_succ]
  ring

/-- 在第 k 阶偏导中，之前的各行都因下降阶乘而消失。 -/
theorem ShiftExpansion.as_tail (h : ShiftExpansion P a b m d c) (k : ℕ) (s v : ℝ) :
    aeval ![s+a*v+b,v] ((pderiv 0)^[k] P) = shiftTail d c k k s v := by
  rw [h.eval,shiftTail]
  -- 先把求和域扩至全部行，再核对新增的项均为零。
  have he : Finset.Icc k d ⊆ Finset.range (d+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  refine Eq.trans ?_ (Finset.sum_subset he ?_).symm
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [shiftRow,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  · intro i hi hnot
    -- 范围内未被选中的行号小于求导阶数，因此下降阶乘为零。
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mem_Icc] at hnot
    rw [Nat.descFactorial_of_lt (by omega : i < k),Nat.cast_zero,zero_mul,zero_mul]

/-- 每行的总次数限制给出统一的多项式增长界。 -/
theorem ShiftExpansion.row_growth (h : ShiftExpansion P a b m d c) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v → |shiftRow d c i v| ≤ C*v^(d-i) := by
  -- 第 i 行中，纵向次数超过 d−i 就会违反总次数界。
  refine shiftRow_upper d c i (d-i) ?_
  intro j hj
  exact h.degree i j (by omega)

/-- 当横向偏移不超过纵坐标时，尾部的全部行都由同一个幂控制。 -/
theorem ShiftExpansion.tail_growth (h : ShiftExpansion P a b m d c) (k r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s v : ℝ, 1 ≤ v → |s| ≤ v →
      |shiftTail d c k r s v| ≤ C*v^(d-r) := by
  -- 先选定各行的增长常数，再把下降阶乘吸收到这些常数里。
  choose A ha hu using h.row_growth
  let B (i : ℕ) := (i.descFactorial k:ℝ) * A i
  have hnn (i : ℕ) : 0 ≤ B i := mul_nonneg (Nat.cast_nonneg _) (ha _).le
  let D := ∑ i ∈ Finset.Icc r d, B i
  have hd : 0 ≤ D := Finset.sum_nonneg (fun i _ => hnn i)
  refine ⟨D+1,by positivity,?_⟩
  intro s v hv hs
  have hp := zero_lt_one.trans_le hv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := D*v^(d-r)) ?_
    (mul_le_mul_of_nonneg_right (lt_add_one D).le (by positivity)))
  unfold D
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hri,hid⟩ := Finset.mem_Icc.mp hi
  -- 用纵坐标控制横向偏移的绝对值，使每行的两部分幂次恰好合为 d−r。
  rw [abs_mul,abs_mul,abs_pow,Nat.abs_cast]
  calc
    _ ≤ (i.descFactorial k:ℝ)*(A i*v^(d-i))*v^(i-r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hu i v hv) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (abs_nonneg _) hs _) (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha _).le (by positivity)))
    _ = B i * v^(d-r) := by
      rw [show d-r = d-i+(i-r) by omega,pow_add]
      unfold B
      ring

end Conjectures.Goldbach.SectorPacking.Newton
