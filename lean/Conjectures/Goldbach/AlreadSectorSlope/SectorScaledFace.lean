import Conjectures.Goldbach.AlreadSectorSlope.SectorScaled
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# 极限面的欧拉恒等式和首个非零偏导

沿最高层求混合偏导，带权齐次性给出欧拉递推。
设 a 是横向面多项式的 m 重正根。递推表明在 (a,1) 处总阶数低于 m 的偏导都为零，
而 m 阶纯纵向偏导与 m 阶纯横向偏导相差显式非零倍数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {n k M : ℕ}

/-- 用下降阶乘和截断减法写出一元单项式的任意阶导数。 -/
private theorem derivative_mono (i e : ℕ) (a : ℝ) :
    derivative^[i] (monomial e a) = monomial (e-i) (a * e.descFactorial i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,derivative_monomial,tsub_tsub,
      Nat.descFactorial_succ,Nat.cast_mul,mul_assoc,mul_comm (e.descFactorial i : ℝ)]

/-- 取纵坐标为一时，最高层的纯横向偏导等于横向面多项式的同阶导数。 -/
theorem TopLayer.horizontal (h : TopLayer P n k M) (i : ℕ) (x : ℝ) :
    rescale P n k M i 0 0 x 1 =
      (derivative^[i] (asReal (face P n k M 0))).eval x := by
  rw [h.limit,asReal,face,Polynomial.map_sum,iterate_derivative_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_monomial,derivative_mono,eval_monomial]
  simp

/-- 取横坐标为一时，最高层的纯纵向偏导等于纵向面多项式的同阶导数。 -/
theorem TopLayer.vertical (h : TopLayer P n k M) (i : ℕ) (x : ℝ) :
    rescale P n k M 0 i 0 1 x =
      (derivative^[i] (asReal (face P n k M 1))).eval x := by
  rw [h.limit,asReal,face,Polynomial.map_sum,iterate_derivative_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_monomial,derivative_mono,eval_monomial]
  simp

/-- 将坐标乘较高一阶导数改写成剩余次数乘当前导数，并涵盖求导超出次数的情形。 -/
private theorem descending_power (p i : ℕ) (x : ℝ) :
    x * ((p.descFactorial (i+1) : ℝ) * x^(p-(i+1))) =
      ((p:ℝ)-i) * ((p.descFactorial i : ℝ) * x^(p-i)) := by
  -- 指数尚有余量时可以多求一次导数，否则须单独处理零因子。
  rcases lt_trichotomy i p with hi|hi|hi
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hi.le,
      show p-(i+1) = p-i-1 by omega]
    have eq : x * x^(p-i-1) = x^(p-i) := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    linear_combination ((p:ℝ)-i) * (p.descFactorial i:ℝ)*eq
  · subst p
    simp
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi]

/-- 最高层混合偏导满足欧拉恒等式，求导后的权重为 M−ni−kj。 -/
theorem TopLayer.euler (h : TopLayer P n k M) (i j : ℕ) (x y : ℝ) :
    (k:ℝ)*y*rescale P n k M i (j+1) 0 x y =
      ((M:ℝ)-n*i-k*j)*rescale P n k M i j 0 x y -
      (n:ℝ)*x*rescale P n k M (i+1) j 0 x y := by
  rw [h.limit,h.limit,h.limit,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  -- 对每个最高层单项式使用 ni+kj 型等权关系。
  apply Finset.sum_congr rfl
  intro e he
  have hw := (layer_mem.mp he).2
  have eq : (n:ℝ)*e 0+k*e 1 = M := by exact_mod_cast (show n*e 0+k*e 1 = M from hw)
  rw [← eq]
  linear_combination
    (k:ℝ)*(P.coeff e:ℝ)*((e 0).descFactorial i:ℝ)*x^(e 0-i)*descending_power (e 1) j y +
    (n:ℝ)*(P.coeff e:ℝ)*((e 1).descFactorial j:ℝ)*y^(e 1-j)*descending_power (e 0) i x

/-- 在总阶数不超过根重数时，将混合偏导逐次消去纵向求导，化为一元面多项式的导数。 -/
theorem TopLayer.mixed (h : TopLayer P n k M) (hk : 0 < k) (i j : ℕ) (x : ℝ)
    (hm : i+j ≤ (asReal (face P n k M 0)).rootMultiplicity x) :
    (k:ℝ)^j * rescale P n k M i j 0 x 1 =
      (-(n:ℝ)*x)^j * (derivative^[i+j] (asReal (face P n k M 0))).eval x := by
  -- 按纵向求导阶数归纳，横向阶数随递推改变。
  induction j generalizing i with
  | zero => simp [h.horizontal]
  | succ j ih =>
    -- 当前总阶数严格低于重数，一元导数为零。
    have low := ih i (by omega)
    have bound : i+j < (asReal (face P n k M 0)).rootMultiplicity x := by omega
    rw [show (derivative^[i+j] (asReal (face P n k M 0))).eval x = 0 from
      isRoot_iterate_derivative_of_lt_rootMultiplicity bound, mul_zero] at low
    have hz := (mul_eq_zero.mp low).resolve_left (by positivity)
    -- 欧拉式只剩横向下一阶项，归纳后得到精确倍数。
    have recu := h.euler i j x 1
    rw [hz,mul_zero,zero_sub,mul_one] at recu
    rw [pow_succ,mul_assoc,recu,pow_succ]
    have next := ih (i+1) (by omega)
    rw [show i+1+j=i+j.succ by omega] at next
    linear_combination (-(n:ℝ)*x) * next

/-- 非零实系数多项式在任一点处，阶数等于根重数的导数非零。 -/
theorem leading_derivative_ne {p : ℝ[X]} (hp : p ≠ 0) (x : ℝ) :
    (derivative^[p.rootMultiplicity x] p).eval x ≠ 0 := by
  intro he
  apply (lt_irrefl (p.rootMultiplicity x))
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative hp
  intro j hj
  rcases hj.eq_or_lt with rfl|hl
  · exact he
  · exact isRoot_iterate_derivative_of_lt_rootMultiplicity hl

/-- 重数阶的纯横向和纯纵向偏导在对应正方向均非零。 -/
theorem TopLayer.leading_partials (h : TopLayer P n k M) (hn : 0 < n) (hk : 0 < k)
    {x : ℝ} (hx : x ≠ 0) {m : ℕ} (hm : m = (asReal (face P n k M 0)).rootMultiplicity x) :
    rescale P n k M m 0 0 x 1 ≠ 0 ∧ rescale P n k M 0 m 0 x 1 ≠ 0 := by
  have ld := leading_derivative_ne (asReal_ne ((face_nonzero hn hk 0).mpr h.1)) x
  have eq := h.mixed hk 0 m x (by omega)
  -- 首个非零的一元导数控制两个纯方向，因 k、n、x 均非零。
  rw [zero_add] at eq
  rw [← hm] at ld
  constructor
  · rwa [h.horizontal]
  · intro hz
    have ne : (-(n:ℝ)*x)^m * (derivative^[m] (asReal (face P n k M 0))).eval x ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hx)) ld
    exact ne (by rw [← eq,hz,mul_zero])

end Conjectures.Goldbach.SectorPacking.Newton
