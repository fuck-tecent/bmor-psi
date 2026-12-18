import Conjectures.Goldbach.AlreadSectorSlope.SectorNewtonStep
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# 混合偏导的加权缩放

把自变量写成 (R^n x,R^k y)，并以 t=1/R 表示尺度的倒数。
对 i、j 阶混合偏导乘 R^(ni+kj−M) 后，每一项只含 t 的非负整数次幂。
所得多项式在 t=0 连续，并且恰好保留最高权重层。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 各单项式用下降阶乘记录混合偏导，再乘相应尺度倒数的幂。 -/
noncomputable def rescale (P : Poly) (n k M i j : ℕ) (t x y : ℝ) : ℝ :=
  ∑ e ∈ P.support, (P.coeff e : ℝ) *
    ((e 0).descFactorial i : ℝ) * ((e 1).descFactorial j : ℝ) *
    (x^(e 0-i) * y^(e 1-j)) * t^(M-weight n k e)

variable {P : Poly} {n k M : ℕ}

/-- 缩放后的表达式关于三个实参数连续。 -/
theorem rescale_continuous (P : Poly) (n k M i j : ℕ) :
    Continuous (fun z : ℝ × ℝ × ℝ => rescale P n k M i j z.1 z.2.1 z.2.2) := by
  unfold rescale
  exact continuous_finsetSum _ (fun _ _ => by fun_prop)

/-- 把连续性写成共用半径的三坐标估计，中心为 (0,a,b)。 -/
theorem rescale_box (P : Poly) (n k M i j : ℕ) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t x y : ℝ, |t| < δ → |x-a| < δ → |y-b| < δ →
      |rescale P n k M i j t x y - rescale P n k M i j 0 a b| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((rescale_continuous P n k M i j).continuousAt (x := (0,a,b))) ε he
  refine ⟨δ,hδ,fun t x y ht hx hy => ?_⟩
  rw [← Real.dist_eq]
  apply h (x := (t,x,y))
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
  exact ⟨ht,hx,hy⟩

/-- 任意固定阶数的偏导与有限求和交换。 -/
theorem partial_sum (r : Fin 2) (i : ℕ) (s : Finset Exponent) (f : Exponent → Poly) :
    (pderiv r)^[i] (∑ e ∈ s, f e) = ∑ e ∈ s, (pderiv r)^[i] (f e) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply',ih,map_sum]

/-- 单项式的迭代偏导由指数截断相减及下降阶乘给出。 -/
theorem partial_monomial (r : Fin 2) (i : ℕ) (e : Exponent) (a : ℤ) :
    (pderiv r)^[i] ((monomial e) a) =
      monomial (e - Finsupp.single r i) (a * (e r).descFactorial i) := by
  induction i with
  | zero => simp
  -- 再求一次偏导，对应于下降阶乘再乘当前剩余指数。
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,pderiv_monomial,Finsupp.tsub_apply,
      Finsupp.single_eq_same,Nat.descFactorial_succ,Nat.cast_mul,tsub_tsub,
      ← Finsupp.single_add,mul_assoc,mul_comm ((e r).descFactorial i : ℤ)]

/-- 混合偏导在任意实点处的值等于支撑上的显式有限和。 -/
theorem mixed_sum (P : Poly) (i j : ℕ) (x y : ℝ) :
    aeval ![x,y] ((pderiv 0)^[i] ((pderiv 1)^[j] P)) =
    ∑ e ∈ P.support, (P.coeff e : ℝ) *
      ((e 0).descFactorial i : ℝ) * ((e 1).descFactorial j : ℝ) *
      (x^(e 0-i) * y^(e 1-j)) := by
  conv_lhs => rw [MvPolynomial.as_sum P,partial_sum,partial_sum,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [partial_monomial,partial_monomial,aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  simp [Finsupp.tsub_apply,mul_assoc,mul_left_comm,mul_comm]

/-- 在两个偏导阶数均未超过相应指数时，将全部 R 的幂归并成权重差。 -/
private theorem exponent_scale (R : ℝ) (hr : R ≠ 0) (n k i j p q M : ℕ)
    (hi : i ≤ p) (hj : j ≤ q) (hm : n*p+k*q ≤ M) :
    R^(n*i+k*j) * ((R^n)^(p-i)*(R^k)^(q-j)) =
    R^M * R⁻¹^(M-(n*p+k*q)) := by
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,
    show n*i+k*j + (n*(p-i)+k*(q-j)) = n*p+k*q by
      -- 先把乘方改写为指数乘法，再用阶数和权重上界消去截断减法。
      rw [Nat.mul_sub,Nat.mul_sub]
      have := Nat.mul_le_mul_left n hi
      have := Nat.mul_le_mul_left k hj
      omega,
    inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hr),← pow_add,Nat.add_sub_of_le hm]

/-- 原多项式的混合偏导与重标定表达式之间的精确乘法恒等式。 -/
theorem TopLayer.scale (h : TopLayer P n k M) (i j : ℕ)
    (R x y : ℝ) (hr : R ≠ 0) :
    R^(n*i+k*j) * aeval ![R^n*x,R^k*y] ((pderiv 0)^[i] ((pderiv 1)^[j] P)) =
      R^M * rescale P n k M i j R⁻¹ x y := by
  -- 先把左右两边都展开到同一有限支撑。
  rw [mixed_sum,rescale,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  -- 若求导阶数超过任一坐标指数，下降阶乘已经为零。
  by_cases hi : e 0 < i
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
  by_cases hj : e 1 < j
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj]
  -- 其余项的尺度因子由指数恒等式消去。
  have hs := exponent_scale R hr n k i j (e 0) (e 1) M (by omega) (by omega) (h.2 e he)
  rw [mul_pow,mul_pow,weight]
  linear_combination (P.coeff e:ℝ) * ((e 0).descFactorial i : ℝ) *
    ((e 1).descFactorial j : ℝ) * x^(e 0-i) * y^(e 1-j) * hs

/-- 尺度倒数为零时，所有严格低于 M 的项消失，只剩最高层的混合偏导。 -/
theorem TopLayer.limit (h : TopLayer P n k M) (i j : ℕ) (x y : ℝ) :
    rescale P n k M i j 0 x y =
      ∑ e ∈ layer P n k M, (P.coeff e : ℝ) *
       ((e 0).descFactorial i : ℝ) * ((e 1).descFactorial j : ℝ) *
       (x^(e 0-i) * y^(e 1-j)) := by
  rw [rescale,layer,Finset.sum_filter]
  apply Finset.sum_congr rfl
  -- 在最高层之外，尺度倒数的指数严格为正。
  intro e he
  by_cases hu : weight n k e = M
  · simp [hu]
  have hp := Nat.sub_pos_of_lt (lt_of_le_of_ne (h.2 e he) hu)
  simp [hu,zero_pow hp.ne']

end Conjectures.Goldbach.SectorPacking.Newton
