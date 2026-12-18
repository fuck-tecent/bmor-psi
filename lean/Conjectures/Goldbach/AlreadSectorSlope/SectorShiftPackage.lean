import Conjectures.Goldbach.AlreadSectorSlope.SectorScaledFace
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Polynomial

/-!
# 牛顿分支的移位展开和二次域排除

本文件从最高权层的根重数构造平移系数，并给出行多项式估计。
奇数次分支使用 odd_shift，二次无理根分支使用 quadratic_shift。
后者用有理二次式合成与一元格点计数排除全部 i<j 项同时消失的情形。
-/

/-!
# 移位展开的公共接口

取 s=u−av−b，保留第二坐标 v。该结构把展开式和两条系数消失条件传给后续估计，
从而让奇次、偶次两个入口共用同一套实变量不等式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 记录偏导数的有限展开、最高层的首个非零系数、相邻层的消去及次数约束。 -/
structure ShiftExpansion (P : Poly) (a b : ℝ) (m d : ℕ) (c : ℕ → ℕ → ℝ) : Prop where
  /-- 偏导数的逐项表达式。 -/
  eval : ∀ k : ℕ, ∀ s v : ℝ,
    MvPolynomial.aeval ![s+a*v+b,v] ((MvPolynomial.pderiv 0)^[k] P) =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        c i j * (i.descFactorial k : ℝ) * s^(i-k) * v^j
  /-- 最高层中第 m 项非零。 -/
  leader : c m (d-m) ≠ 0
  /-- 选定的次高层项消失。 -/
  center : c (m-1) (d-m) = 0
  /-- 权层以上没有系数。 -/
  degree : ∀ i j, d < i+j → c i j = 0
  /-- 最高层中横向次数低于 m 的项消失。 -/
  vanish : ∀ i j, i+j = d → i < m → c i j = 0


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 单行多项式和首项下界

固定 s 的次数 i，把其系数视为 v 的一元多项式。只要该行有非零的 j>i 项，
实际次数就至少为 i+1。由首项极限可在正半轴的尾部得到一致下界。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

open Filter Topology

/-- 固定横向次数 i，求相应系数行在 v 的值。 -/
noncomputable def shiftRow (d : ℕ) (c : ℕ → ℕ → ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d+1), c i j*v^j

/-- 将系数行写成实系数一元多项式，便于使用次数与首项极限。 -/
noncomputable def shiftRowPoly (d : ℕ) (c : ℕ → ℕ → ℝ) (i : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1), monomial j (c i j)

/-- 形式多项式求值和按行求和相同。 -/
theorem shiftRowPoly_eval (d : ℕ) (c : ℕ → ℕ → ℝ) (i : ℕ) (v : ℝ) :
    (shiftRowPoly d c i).eval v=shiftRow d c i v := by
  simp [shiftRowPoly,shiftRow,eval_finsetSum,eval_monomial]

/-- 在截断范围内，按行多项式的系数就是给定数组的元素。 -/
theorem shiftRowPoly_coeff (d : ℕ) (c : ℕ → ℕ → ℝ) (i j : ℕ) (hj : j ≤ d) :
    (shiftRowPoly d c i).coeff j=c i j := by
  rw [shiftRowPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem j
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),coeff_monomial_same]
  exact fun n _ hn => coeff_monomial_of_ne _ (Ne.symm hn)

/-- 非零多项式在充分大的正数处，绝对值至少为任一不超过其次数的幂乘正数。 -/
theorem abs_poly_lower (Q : ℝ[X]) (k : ℕ) (hne : Q ≠ 0) (hk : k ≤ Q.natDegree) :
    ∃ C V : ℝ, 0 < C ∧ 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → C*v^k ≤ |Q.eval v| := by
  have hp := abs_pos.mpr (leadingCoeff_ne_zero.mpr hne)
  -- 将首项系数绝对值的一半作为正下界。
  obtain ⟨V,hV⟩ := eventually_atTop.1
    (Q.tendsTo_atTop_div_nhds_leadingCoeff.abs.eventually
      (eventually_gt_nhds (half_lt_self hp)))
  refine ⟨|Q.leadingCoeff|/2,max 1 V,by positivity,le_max_left _ _,?_⟩
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := max_le_iff.mp hv
  have hv₀ := zero_lt_one.trans_le hv₁
  have h := hV v hv₂
  rw [abs_div,abs_of_pos (pow_pos hv₀ _),lt_div_iff₀ (pow_pos hv₀ _)] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv₁ hk) (by positivity)) h.le

variable {c : ℕ → ℕ → ℝ} {i j : ℕ}

/-- 若第 i 行有次数严格大于 i 的非零项，则该行最终具有 i+1 次幂下界。 -/
theorem ShiftExpansion.lower (h : ShiftExpansion P a b m d c)
    (hij : i < j) (hne : c i j ≠ 0) :
    ∃ C V : ℝ, 0 < C ∧ 1 ≤ V ∧ ∀ v : ℝ, V ≤ v → C*v^(i+1) ≤ |shiftRow d c i v| := by
  -- 非零项必在截断范围内，它给出实际次数的下界。
  have hj : j ≤ d := by
    by_contra! hj
    exact hne (h.degree _ _ (by omega))
  have h₁ : (shiftRowPoly d c i).coeff j ≠ 0 := by
    rwa [shiftRowPoly_coeff d c i j hj]
  have h₂ : shiftRowPoly d c i ≠ 0 := by
    intro h₂
    exact h₁ (by rw [h₂,coeff_zero])
  simpa only [shiftRowPoly_eval] using abs_poly_lower _ (i+1) h₂
    (le_trans hij (le_natDegree_of_ne_zero h₁))


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 系数行的上界和幂差

高次项消失时可直接按项估计多项式。对于同一倍长区间内的两点，
通过递推幂差可避免额外的中值定理假设。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 设第 i 行在 k 次以上的项均消失。在 v≥1 时，其绝对值至多为常数乘 vᵏ。 -/
theorem shiftRow_upper (d : ℕ) (c : ℕ → ℕ → ℝ) (i k : ℕ)
    (h : ∀ j, k < j → c i j = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v → |shiftRow d c i v| ≤ C*v^k := by
  let A := ∑ j ∈ Finset.range (d+1), |c i j|
  have ha : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨A+1,by positivity,?_⟩
  intro v hv
  have hv' := zero_lt_one.trans_le hv
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (b := A*v^k) ?_ (mul_le_mul_of_nonneg_right (lt_add_one A).le (by positivity)))
  rw [show A=∑ j ∈ Finset.range (d+1), |c i j| by rfl,Finset.sum_mul]
  -- 逐项比较，超过 k 的项用假设消去。
  refine Finset.sum_le_sum ?_
  intro j _
  rcases le_or_gt j k with hj|hj
  · rw [abs_mul,abs_of_pos (pow_pos hv' _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv hj) (abs_nonneg _)
  · simp [h j hj]

/-- 在 1≤v≤w≤2v 时，用幂次 j 的递推式控制 v 乘以两点幂值之差。 -/
theorem power_diff (j : ℕ) (v w : ℝ) (hv : 1 ≤ v) (hw : v ≤ w) (hw' : w ≤ 2*v) :
    |w^j-v^j| * v ≤ 3^j*v^j*(w-v) := by
  have hv' := zero_lt_one.trans_le hv
  have hw₀ := hv'.trans_le hw
  have hdiff := sub_nonneg.mpr hw
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv'.le hw _))]
  induction j with
  | zero => simp [hdiff]
  | succ j ih =>
    -- 由 w≤2v 控制递推中的旧幂差，多出的一项由 3ʲ≥1 控制。
    have h₁ := mul_le_mul_of_nonneg_left ih hw₀.le
    have h₂ := mul_le_mul_of_nonneg_right hw'
      (show 0 ≤ (3:ℝ)^j*v^j*(w-v) by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := j))
      (show 0 ≤ v^(j+1)*(w-v) by positivity)
    rw [pow_succ] at h₃
    rw [pow_succ,pow_succ,pow_succ]
    linarith


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 同一行在相邻尺度上的变化

将幂差估计按单项式求和，再用实际次数的下界控制得到的绝对值多项式。
常数可随给定系数行变化，区间内的 v、w 则可以任取。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 当 v 充分大且 v≤w≤2v 时，行值之差具有按 w−v 一次增长的统一上界。 -/
theorem shiftRow_diff (d : ℕ) (c : ℕ → ℕ → ℝ) (i : ℕ) :
    ∃ C V : ℝ, 0 < C ∧ 1 ≤ V ∧ ∀ v w : ℝ, V ≤ v → v ≤ w → w ≤ 2*v →
      |shiftRow d c i w - shiftRow d c i v| * v ≤
        C * (1+|shiftRow d c i v|) * (w-v) := by
  let Q := shiftRowPoly d c i
  by_cases hz : Q=0
  · refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
    intro v w _ h _
    rw [←shiftRowPoly_eval,←shiftRowPoly_eval]
    unfold Q at hz
    simp [hz,sub_nonneg.mpr h]
  -- 用 3ʲ 放大绝对值系数，不改变最高可能幂次。
  let f := fun i j => if j ≤ d then |c i j| * 3^j else 0
  have h : ∀ j, Q.natDegree < j → f i j=0 := by
    intro j hj
    unfold f
    split
    next hj' =>
      have h₁ := coeff_eq_zero_of_natDegree_lt hj
      rw [shiftRowPoly_coeff d c i j hj'] at h₁
      simp [h₁]
    next => rfl
  obtain ⟨B,hB,h₁⟩ := shiftRow_upper d f i Q.natDegree h
  obtain ⟨A,V,hA,hV,h₂⟩ := abs_poly_lower Q Q.natDegree hz le_rfl
  refine ⟨B/A,V,by positivity,hV,?_⟩
  intro v w hv hw hw'
  have hv₁ := hV.trans hv
  have hv₀ := zero_lt_one.trans_le hv₁
  -- 比较两条次数相同的行，把 v 的最高次幂换成原行的绝对值。
  have hb : shiftRow d f i v ≤ B/A*(1+|shiftRow d c i v|) := by
    have h₃ := h₂ v hv
    rw [shiftRowPoly_eval] at h₃
    refine (le_abs_self _).trans ((h₁ v hv₁).trans ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ hA]
    linarith [mul_le_mul_of_nonneg_left h₃ hB.le]
  refine le_trans (b := shiftRow d f i v*(w-v)) ?_
    (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hw))
  -- 展开有限和，并对每个单项式应用幂差估计。
  unfold shiftRow
  rw [←Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hv₀.le).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [←mul_sub,abs_mul,mul_assoc]
  have hdiff := mul_le_mul_of_nonneg_left (power_diff j v w hv₁ hw hw') (abs_nonneg (c i j))
  have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  dsimp only [f]
  rw [ite_eq_left hj']
  linarith


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 第一偏导数与平移的相容性

固定 a、b 及第二坐标 v，在 ℝ[X] 中以 X+av+b 表示第一坐标。
验证形式求导后，任意次数的偏导展开都可从零阶恒等式推出。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 把第一坐标换成 X+av+b，所得一元实多项式记作射线限制。 -/
noncomputable def rayPoly (P : Poly) (a b v : ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![X+C (a*v+b), C v] P

/-- 先取射线限制再求值，等同于直接代入原二元多项式。 -/
theorem rayPoly_eval (P : Poly) (a b s v : ℝ) :
    (rayPoly P a b v).eval s=MvPolynomial.aeval ![s+a*v+b,v] P := by
  unfold rayPoly
  induction P using MvPolynomial.induction_on with
  | C i => simp
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i <;> simp [add_assoc]

/-- 第一坐标上的仿射代换斜率为一，因此形式导数与该代换可交换。 -/
theorem rayPoly_derivative (P : Poly) (a b v : ℝ) :
    derivative (rayPoly P a b v)=rayPoly (MvPolynomial.pderiv 0 P) a b v := by
  unfold rayPoly
  induction P using MvPolynomial.induction_on with
  | C i => simp
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq]
    simp only [map_add]
  | mul_X p i hp =>
    rw [map_mul,derivative_mul,hp,Derivation.leibniz]
    fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- 迭代射线上的形式求导，得到原多项式第一方向的反复偏导。 -/
theorem rayPoly_iterate (P : Poly) (a b v : ℝ) (k : ℕ) :
    derivative^[k] (rayPoly P a b v)=rayPoly ((MvPolynomial.pderiv 0)^[k] P) a b v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,rayPoly_derivative]

/-- 单项式的 k 阶导数由下降阶乘给出，过度求导时系数自动为零。 -/
theorem repeated_monomial (i k : ℕ) (x : ℝ) :
    derivative^[k] (monomial i x)=monomial (i-k) (x*i.descFactorial k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,derivative_monomial,tsub_tsub,
      Nat.descFactorial_succ,Nat.cast_mul,mul_assoc,mul_comm (i.descFactorial k : ℝ)]

/-- 仅记录零阶移位展开，暂不要求偏导或系数的消失条件。 -/
def RawShift (P : Poly) (a b : ℝ) (d : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ s v : ℝ, MvPolynomial.aeval ![s+a*v+b,v] P =
    ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1), c i j * s^i * v^j

/-- 从零阶展开导出对所有非负整数 k 同时成立的偏导展开。 -/
theorem RawShift.derivatives {c : ℕ → ℕ → ℝ} (h : RawShift P a b d c)
    (k : ℕ) (s v : ℝ) :
    MvPolynomial.aeval ![s+a*v+b,v] ((MvPolynomial.pderiv 0)^[k] P) =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        c i j * (i.descFactorial k : ℝ) * s^(i-k) * v^j := by
  -- 固定 v 后，由逐点取值等式得到一元多项式恒等式。
  have h₁ : rayPoly P a b v=∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      monomial i (c i j*v^j) := by
    apply Polynomial.funext
    intro t
    rw [rayPoly_eval,h]
    simp only [eval_finsetSum,eval_monomial]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- 将求导移入有限和，再按单项式计算。
  rw [←rayPoly_eval,←rayPoly_iterate,h₁]
  simp only [iterate_derivative_sum,eval_finsetSum,repeated_monomial,eval_monomial]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 齐次部分与未平移系数

先只做 u=s+av 的线性变换。沿参数曲线 (xv,v) 根据总次数分组，
以每层的一元 Taylor 系数记录移位后的二维系数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 取总次数为 d 的齐次部分，令第二坐标为一，并将系数嵌入实数。 -/
noncomputable def realLayer (P : Poly) (d : ℕ) : ℝ[X] :=
  asReal (face P 1 1 d 0)

/-- 齐次部分的一元次数不超过原来的总次数。 -/
theorem realLayer_degree (P : Poly) (d : ℕ) : (realLayer P d).natDegree ≤ d := by
  rw [realLayer,asReal,Polynomial.natDegree_map_eq_of_injective (Int.cast_injective)]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨e,he,rfl⟩ := face_of_coeff hn
  have h := (layer_mem.mp he).2
  simp only [weight,one_mul] at h
  omega

/-- 超过最高权层的齐次部分为零。 -/
theorem realLayer_over (h : TopLayer P 1 1 d) {n : ℕ} (hn : d < n) :
    realLayer P n=0 := by
  rw [realLayer,asReal,((top_iff (by decide) (by decide) 0).mp h).2 n hn,Polynomial.map_zero]

/-- 沿 (xv,v) 逐层分组，v 的幂次就是原单项式的总次数。 -/
theorem realLayer_curve (h : TopLayer P 1 1 d) (x v : ℝ) :
    MvPolynomial.aeval ![x*v,v] P =
      ∑ n ∈ Finset.range (d+1), (realLayer P n).eval x*v^n := by
  -- 每个支撑单项式都属于范围内的某一权层。
  have h₁ : ∀ e ∈ P.support, weight 1 1 e ∈ Finset.range (d+1) :=
    fun e he => Finset.mem_range.mpr (Nat.lt_succ_of_le (h.2 e he))
  have he := mixed_sum P 0 0 (x*v) v
  simp only [Function.iterate_zero_apply,Nat.descFactorial_zero,Nat.cast_one,
    mul_one,tsub_zero] at he
  -- 按总次数分组，并把共同的 v 幂次提出。
  rw [he,←Finset.sum_fiberwise_of_maps_to h₁]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [realLayer,asReal,face,Polynomial.map_sum,eval_finsetSum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [map_monomial,eval_monomial,←(layer_mem.mp he).2,weight,one_mul,one_mul,
    pow_add,mul_pow,Int.coe_castRingHom]
  ring

/-- 提取 Hᵢ₊ⱼ(X+a) 的 i 次系数，作为平移前 sⁱvʲ 的系数。 -/
noncomputable def preShift (P : Poly) (a : ℝ) (i j : ℕ) : ℝ :=
  (taylor a (realLayer P (i+j))).coeff i

/-- 线性变换不会产生比 d 更高的总次数。 -/
theorem preShift_zero (h : TopLayer P 1 1 d) (a : ℝ) (i j : ℕ) (hij : d < i+j) :
    preShift P a i j=0 := by
  rw [preShift,realLayer_over h hij,map_zero,coeff_zero]

/-- 第 n 层做平移后仍然没有高于 n 次的项。 -/
theorem preShift_entry (P : Poly) (a : ℝ) (n i : ℕ) (hi : n < i) :
    (taylor a (realLayer P n)).coeff i=0 :=
  coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_taylor]
    exact (realLayer_degree P n).trans_lt hi)


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 未平移系数的精确展开

先在 s=xv 的参数化下展开各层并交换有限求和，随后用连续性补回 v=0。
本模块提供的连续延拓引理还用于最终合成恒等式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

open Filter Topology

/-- 若 f 在 i 以下及 d 以上均为零，则把求和指标整体右移 i 不改变和。 -/
theorem shifted_sum (i d : ℕ) (f : ℕ → ℝ) (hl : ∀ n, n < i → f n=0)
    (hu : ∀ n, d < n → f n=0) :
    ∑ n ∈ Finset.range (d+1), f n=∑ j ∈ Finset.range (d+1), f (i+j) := by
  have h₁ := Finset.sum_range_add f i (d+1)
  have h₂ := Finset.sum_range_add f (d+1) i
  rw [Finset.sum_eq_zero (fun n hn => hl n (Finset.mem_range.mp hn)),zero_add] at h₁
  have hz : ∑ j ∈ Finset.range i, f (d+1+j)=0 :=
    Finset.sum_eq_zero (fun j _ => hu _ (by omega))
  rw [hz,add_zero,Nat.add_comm (d+1) i] at h₂
  exact h₂.symm.trans h₁

/-- 令 s=xv，以未平移系数写出 P((x+a)v,v) 的精确展开。 -/
theorem preShift_scale (h : TopLayer P 1 1 d) (a x v : ℝ) :
    MvPolynomial.aeval ![(x+a)*v,v] P =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
        preShift P a i j * (x*v)^i * v^j := by
  rw [realLayer_curve h]
  -- 各层先在平移后的一元多项式上作有限展开。
  have he (n : ℕ) (hn : n ∈ Finset.range (d+1)) :
      (realLayer P n).eval (x+a)*v^n=∑ i ∈ Finset.range (d+1),
        (taylor a (realLayer P n)).coeff i*x^i*v^n := by
    have h₁ : (taylor a (realLayer P n)).natDegree < d+1 := by
      rw [natDegree_taylor]
      exact (realLayer_degree P n).trans_lt (Finset.mem_range.mp hn)
    rw [←taylor_eval,eval_eq_sum_range' h₁,Finset.sum_mul]
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  -- 把求和下标 n 改为 i+j，首尾省略处的系数都为零。
  let f := fun n => (taylor a (realLayer P n)).coeff i*x^i*v^n
  have hl (n : ℕ) (hn : n < i) : f n=0 := by
    unfold f
    rw [preShift_entry _ _ _ _ hn,zero_mul,zero_mul]
  have hu (n : ℕ) (hn : d < n) : f n=0 := by
    unfold f
    rw [realLayer_over h hn,map_zero,coeff_zero,zero_mul,zero_mul]
  refine (shifted_sum i d f hl hu).trans ?_
  refine Finset.sum_congr rfl ?_
  intro j _
  dsimp only [f,preShift]
  rw [pow_add,mul_pow]
  ring

/-- 两个实连续函数在非零点相等，便在全部实数上相等。 -/
theorem every_vertical {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : ℝ, v ≠ 0 → f v=g v) (v : ℝ) : f v=g v := by
  have he : f=g := Continuous.ext_on (dense_compl_singleton 0) hf hg (fun v hv => h v hv)
  exact congrFun he v

/-- 向二元多项式代入两个连续实函数，仍得到连续函数。 -/
theorem aeval_continuous (P : Poly) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun v : ℝ => MvPolynomial.aeval ![f v,g v] P) := by
  -- 常数、加法和乘以变量生成全部多元多项式。
  induction P using MvPolynomial.induction_on with
  | C i => simp; exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    apply hp.mul
    fin_cases i
    · exact hf
    · exact hg

/-- 由非零纵坐标上的代换及连续性，获得 b=0 的全局零阶展开。 -/
theorem preShift_raw (h : TopLayer P 1 1 d) (a : ℝ) :
    RawShift P a 0 d (preShift P a) := by
  intro s v
  rw [add_zero]
  refine every_vertical (f := fun v => MvPolynomial.aeval ![s+a*v,v] P)
    (g := fun v => ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      preShift P a i j*s^i*v^j)
    (aeval_continuous P (by fun_prop) continuous_id) (by fun_prop) ?_ v
  intro w hw
  -- 在 w 非零时取 x=s/w，然后由连续性覆盖剩余点。
  have h₁ := preShift_scale h a (s/w) w
  rwa [add_mul,div_mul_cancel₀ _ hw] at h₁


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 常数平移及最高两层

固定 v 的幂次 j 后，常数平移只改变该列的一元多项式。
从 Hasse 导数的次数界可精确读出最高层和次高层。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 固定 v 的次数 j，构造关于 s 的第 j 列多项式。 -/
noncomputable def preColumn (P : Poly) (a : ℝ) (d j : ℕ) : ℝ[X] :=
  shiftRowPoly d (fun j i => preShift P a i j) j

/-- 把第 j 列的自变量平移 b 后，取其 i 次系数。 -/
noncomputable def postShift (P : Poly) (a b : ℝ) (d i j : ℕ) : ℝ :=
  (taylor b (preColumn P a d j)).coeff i

/-- 列多项式在全部非负指标处的系数都等于未平移数组的相应元素。 -/
theorem preColumn_coeff (h : TopLayer P 1 1 d) (a : ℝ) (i j : ℕ) :
    (preColumn P a d j).coeff i=preShift P a i j := by
  rcases le_or_gt i d with hi|hi
  · exact shiftRowPoly_coeff _ _ _ _ hi
  rw [preShift_zero h _ _ _ (by omega),preColumn,shiftRowPoly,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  exact coeff_monomial_of_ne _ (by omega)

/-- 总次数受 d 限制时，第 j 列的 s 次数不超过 d−j。 -/
theorem preColumn_degree (h : TopLayer P 1 1 d) (a : ℝ) (j : ℕ) :
    (preColumn P a d j).natDegree ≤ d-j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [preColumn_coeff h]
  exact preShift_zero h _ _ _ (by omega)

/-- 常数平移不会产生总次数高于 d 的非零单项式。 -/
theorem postShift_zero (h : TopLayer P 1 1 d) (a b : ℝ) (i j : ℕ) (hij : d < i+j) :
    postShift P a b d i j=0 := by
  rcases le_or_gt j d with hj|hj
  · apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor]
    exact lt_of_le_of_lt (preColumn_degree h a j) (by omega)
  have hc : preColumn P a d j=0 := by
    ext k
    rw [preColumn_coeff h,coeff_zero]
    exact preShift_zero h _ _ _ (by omega)
  rw [postShift,hc,map_zero,coeff_zero]

/-- 总次数为 d 的系数在常数平移下不变。 -/
theorem postShift_top (h : TopLayer P 1 1 d) (a b : ℝ) (i j : ℕ) (hij : i+j=d) :
    postShift P a b d i j=preShift P a i j := by
  have hd := (natDegree_hasseDeriv_le (preColumn P a d j) i).trans
    (Nat.sub_le_sub_right (preColumn_degree h a j) i)
  have hd' : (hasseDeriv i (preColumn P a d j)).natDegree < 1 := by omega
  rw [postShift,taylor_coeff,eval_eq_sum_range' hd']
  simp [hasseDeriv_coeff,preColumn_coeff h]

/-- 总次数为 d−1 的系数只另受最高层相邻一项的线性影响。 -/
theorem postShift_next (h : TopLayer P 1 1 d) (a b : ℝ) (i j : ℕ) (hij : i+1+j=d) :
    postShift P a b d i j=preShift P a i j+((i+1:ℕ):ℝ)*preShift P a (i+1) j*b := by
  have hd := (natDegree_hasseDeriv_le (preColumn P a d j) i).trans
    (Nat.sub_le_sub_right (preColumn_degree h a j) i)
  have hd' : (hasseDeriv i (preColumn P a d j)).natDegree < 2 := by omega
  rw [postShift,taylor_coeff,eval_eq_sum_range' hd']
  simp [Finset.sum_range_succ,hasseDeriv_coeff,preColumn_coeff h,
    Nat.add_comm 1 i,Nat.choose_succ_self_right]

/-- 将每列的 Taylor 展开重新汇总，得到任意常数平移后的零阶展开。 -/
theorem postShift_raw (h : TopLayer P 1 1 d) (a b : ℝ) :
    RawShift P a b d (postShift P a b d) := by
  intro s v
  have h₁ := preShift_raw h a (s+b) v
  rw [add_zero,show s+b+a*v=s+a*v+b by ring] at h₁
  rw [h₁]
  -- 把两边都改为先按纵向幂次 j 分组。
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hd : (taylor b (preColumn P a d j)).natDegree < d+1 := by
    rw [natDegree_taylor]
    exact lt_of_le_of_lt (preColumn_degree h a j) (by omega)
  rw [←Finset.sum_mul,←Finset.sum_mul]
  apply congrArg (fun z : ℝ => z*v^j)
  -- 按 s 展开该列时，次数界保证截断是精确的。
  have he := eval_eq_sum_range' hd s
  rw [taylor_eval,preColumn,shiftRowPoly_eval,shiftRow] at he
  exact he


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 选取平移常数与奇次入口

最高层在 a 处的根重数为 m，故其首个非零移位系数恰在 i=m。
以该项为除数，选择 b 消去 i=m−1、j=d−m 的系数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- Taylor 多项式的最低非零次数等于原多项式在展开点处的根重数。 -/
theorem taylor_order (Q : ℝ[X]) (a : ℝ) :
    (taylor a Q).natTrailingDegree=Q.rootMultiplicity a := by
  have h := rootMultiplicity_comp_C_mul_X_add_C Q 1 a 0 isUnit_one
  simpa [taylor_apply,rootMultiplicity_eq_natTrailingDegree'] using h

/-- 最高层中 s 的次数等于重数 m 的那一项系数非零。 -/
theorem preShift_head (h : TopLayer P 1 1 d) (hmd : m ≤ d)
    (hr : m=(realLayer P d).rootMultiplicity a) :
    preShift P a m (d-m) ≠ 0 := by
  have hn : realLayer P d ≠ 0 :=
    asReal_ne (((top_iff (by decide) (by decide) 0).mp h).1)
  have hn' : taylor a (realLayer P d) ≠ 0 := (taylor_eq_zero _ _).not.mpr hn
  rw [preShift,Nat.add_sub_of_le hmd,hr,←taylor_order]
  exact coeff_natTrailingDegree_ne_zero.mpr hn'

/-- 最高层中 s 的次数小于 m 的项全部消失。 -/
theorem preShift_vanish (hr : m=(realLayer P d).rootMultiplicity a)
    (i j : ℕ) (hij : i+j=d) (hi : i < m) :
    preShift P a i j=0 := by
  rw [preShift,hij]
  by_contra h
  have h₁ := natTrailingDegree_le_of_ne_zero h
  rw [taylor_order,←hr] at h₁
  omega

/-- 定义使指定次高层系数抵消的常数平移量。 -/
noncomputable def shiftCenter (P : Poly) (a : ℝ) (m d : ℕ) : ℝ :=
  -(preShift P a (m-1) (d-m))/((m:ℝ)*preShift P a m (d-m))

/-- 在 1≤m≤d 下验证平移给出的全部展开性质。 -/
theorem shift_center (h : TopLayer P 1 1 d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hr : m=(realLayer P d).rootMultiplicity a) :
    ShiftExpansion P a (shiftCenter P a m d) m d (postShift P a (shiftCenter P a m d) d) := by
  -- 最高层这一项非零，因此平移公式中的分母可以约去。
  have hn := preShift_head h hmd hr
  refine ⟨(postShift_raw h _ _).derivatives,?_,?_,postShift_zero h _ _,?_⟩
  · rwa [postShift_top h _ _ _ _ (by omega)]
  · rw [postShift_next h _ _ _ _ (by omega),show m-1+1=m by omega,shiftCenter,
      mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)) hn)]
    exact add_neg_cancel _
  · intro i j hij hi
    rw [postShift_top h _ _ _ _ hij]
    exact preShift_vanish hr i j hij hi

/-- 当最高总次数为 2m+1 时，得到后续计数所需的移位展开。 -/
theorem odd_shift (h : TopLayer P 1 1 (2*m+1)) (hm : 1 ≤ m)
    (hroot : m=(asReal (face P 1 1 (2*m+1) 0)).rootMultiplicity a) :
    ∃ b : ℝ, ∃ c : ℕ → ℕ → ℝ, ShiftExpansion P a b m (2*m+1) c :=
  ⟨_,_,shift_center h hm (by omega) hroot⟩


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 二次代数数上的平移常数

每个未平移系数可以写成有理多项式在 a 处的值。
用贝祖等式分解其比值，再对二次最小多项式取余，得到 b=A+B a。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 最小多项式次数为二排除了零多项式，故 a 在有理域上整。 -/
theorem quadratic_integral (hd : (minpoly ℚ a).natDegree=2) : IsIntegral ℚ a := by
  apply minpoly.ne_zero_iff.mp
  intro h
  rw [h,natDegree_zero] at hd
  contradiction

/-- 二次代数点处两个有理多项式的比值可写成有理数与 a 的有理线性组合。 -/
theorem quadratic_ratio (hd : (minpoly ℚ a).natDegree=2)
    (p q : ℚ[X]) (hq : aeval a q ≠ 0) :
    ∃ A B : ℚ, aeval a p/aeval a q=(A:ℝ)+B*a := by
  have hi := quadratic_integral hd
  -- 若分母多项式含最小多项式因子，它在 a 的值就会为零。
  have h₁ : ¬ minpoly ℚ a ∣ q := by
    rintro ⟨z,rfl⟩
    exact hq (by rw [map_mul,minpoly.aeval,zero_mul])
  -- 用贝祖等式取得分母在 a 处的多项式逆。
  obtain ⟨U,V,hv⟩ := (minpoly.irreducible hi).coprime_iff_not_dvd.mpr h₁
  have h₂ := congrArg (aeval a) hv
  simp only [map_add,map_mul,minpoly.aeval,mul_zero,zero_add,map_one] at h₂
  have h₃ : aeval a p/aeval a q = aeval a (p*V) := by
    rw [div_eq_iff hq,map_mul,mul_assoc,h₂,mul_one]
  have hn : minpoly ℚ a ≠ 1 := by
    intro e
    rw [e,natDegree_one] at hd
    contradiction
  -- 对最小多项式取余，只保留常数项和一次项。
  let r := (p*V) %ₘ minpoly ℚ a
  have hr : r.natDegree < 2 := (natDegree_modByMonic_lt _ (minpoly.monic hi) hn).trans_le hd.le
  refine ⟨r.coeff 0,r.coeff 1,?_⟩
  rw [h₃,←minpoly.aeval_modByMonic_minpoly (p*V) a,aeval_eq_sum_range' hr]
  simp [Finset.sum_range_succ,Algebra.smul_def,r]

/-- 用有理系数齐次部分的 Hasse 导数表示未平移系数。 -/
theorem preShift_rational (P : Poly) (a : ℝ) (i j : ℕ) :
    ∃ q : ℚ[X], preShift P a i j=aeval a q := by
  let p := (face P 1 1 (i+j) 0).map (Int.castRingHom ℚ)
  have h : p.map (algebraMap ℚ ℝ)=realLayer P (i+j) := by
    unfold p
    rw [realLayer,asReal,map_map]
    congr 1
  refine ⟨hasseDeriv i p,?_⟩
  rw [preShift,taylor_coeff,←h,hasseDeriv_map,eval_map_algebraMap]

/-- 最高层的二次无理方向给出的平移量具有形式 A+B a，其中 A、B 有理。 -/
theorem shiftCenter_rational (h : TopLayer P 1 1 d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (hd : (minpoly ℚ a).natDegree=2) (hr : m=(realLayer P d).rootMultiplicity a) :
    ∃ A B : ℚ, shiftCenter P a m d=(A:ℝ)+B*a := by
  obtain ⟨p,hp⟩ := preShift_rational P a (m-1) (d-m)
  obtain ⟨q,hq⟩ := preShift_rational P a m (d-m)
  -- 分母是正整数 m 与最高层非零系数的乘积。
  have hn : aeval a ((m:ℚ[X])*q) ≠ 0 := by
    rw [map_mul,map_natCast,←hq]
    exact mul_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)) (preShift_head h hmd hr)
  obtain ⟨A,B,he⟩ := quadratic_ratio hd (-p) _ hn
  rw [map_neg,map_mul,map_natCast,←hq,←hp] at he
  exact ⟨A,B,he⟩


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 根重数和有理因子

特征零下最小多项式可分。逐个提出最小多项式因子时，实根处的重数至多下降一。
在预算次数恰好用尽时，剩下的因子只能是常数。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 有理多项式在实数 a 处至少消失 m 阶，则 a 的最小多项式的 m 次幂整除它。 -/
theorem rational_power (a : ℝ) (m : ℕ) (q : ℚ[X])
    (h : (X-C a)^m ∣ q.map (algebraMap ℚ ℝ)) : (minpoly ℚ a)^m ∣ q := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    by_cases hq : q = 0
    · rw [hq]; exact dvd_zero _
    have hn : q.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hq
    -- 先从实根条件取出一份有理最小多项式因子。
    have h₁ : (q.map (algebraMap ℚ ℝ)).IsRoot a := by
      apply dvd_iff_isRoot.mp
      exact (dvd_pow_self _ (Nat.succ_ne_zero m)).trans h
    have hz : aeval a q = 0 := by
      rw [←eval_map_algebraMap]
      exact h₁
    have ha : IsAlgebraic ℚ a := ⟨q,hq,hz⟩
    obtain ⟨r,hr⟩ := minpoly.dvd ℚ a hz
    -- 特征零下该因子可分，剥离后余因子的重数至少为 m。
    have hs : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible ha.isIntegral).separable.map
    have hb := rootMultiplicity_le_one_of_separable hs a
    rw [hr,Polynomial.map_mul] at hn h
    have hm := (le_rootMultiplicity_iff hn).mpr h
    rw [rootMultiplicity_mul hn] at hm
    have h' : m ≤ rootMultiplicity a (r.map (algebraMap ℚ ℝ)) := by omega
    have hc := ih r ((le_rootMultiplicity_iff (right_ne_zero_of_mul hn)).mp h')
    rw [hr,pow_succ']
    exact mul_dvd_mul_left _ hc

/-- 若次数不超过 n 且二次代数根的重数至少为 ⌈n/2⌉，非零层必为二次因子的纯幂。 -/
theorem rational_diagonal (hd : (minpoly ℚ a).natDegree=2)
    (n : ℕ) (q : ℚ[X]) (hq : q ≠ 0) (hdeg : q.natDegree ≤ n)
    (h : (X-C a)^((n+1)/2) ∣ q.map (algebraMap ℚ ℝ)) :
    ∃ k : ℕ, ∃ r : ℚ, n=2*k ∧ q=C r*(minpoly ℚ a)^k := by
  obtain ⟨R,hR⟩ := rational_power _ _ _ h
  have hn := hq
  rw [hR] at hn hdeg
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_pow,hd] at hdeg
  -- 次数界把余因子的次数压到零，并强迫 n 为偶数。
  have he : R.natDegree=0 := by omega
  refine ⟨(n+1)/2,R.coeff 0,by omega,?_⟩
  rw [hR,←eq_C_of_natDegree_eq_zero he,mul_comm]


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 有理平移后的分层多项式

使用 b=A+B a，置 u=xT+A、v=T−B，则 s=(x−a)T。
在双层一元多项式环内比较 T 的系数，避免使用未经验证的共轭恒等式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 代入 (xT+A,T−B)，以 T 为外层变量、x 为内层变量，得到有理多项式。 -/
noncomputable def rayTower (P : Poly) (A B : ℚ) : Polynomial (Polynomial ℚ) :=
  MvPolynomial.aeval ![C X*X+C (C A), X-C (C B)] P

/-- 给内层变量 x 赋实值，保留 T 为唯一形式变量。 -/
noncomputable def towerAt (P : Poly) (A B : ℚ) (x : ℝ) : ℝ[X] :=
  (rayTower P A B).map (aeval x).toRingHom

/-- 两次代入等于在原二元多项式上直接代入变换后的实坐标。 -/
theorem towerAt_eval (P : Poly) (A B : ℚ) (x v : ℝ) :
    (towerAt P A B x).eval v=MvPolynomial.aeval ![x*v+A,v-B] P := by
  unfold towerAt rayTower
  induction P using MvPolynomial.induction_on with
  | C i => simp
  | add p q hp hq => rw [map_add,Polynomial.map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.map_mul,eval_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i <;> simp

/-- 先取外层系数再代入 x，等于先代入 x 再取外层系数。 -/
theorem towerAt_coeff (P : Poly) (A B : ℚ) (x : ℝ) (n : ℕ) :
    (towerAt P A B x).coeff n=aeval x ((rayTower P A B).coeff n) := by
  rw [towerAt,coeff_map]
  rfl

variable {c : ℕ → ℕ → ℝ}

/-- 把移位展开写为关于 T 的形式多项式恒等式。 -/
theorem ShiftExpansion.tower (h : ShiftExpansion P a b m d c)
    {A B : ℚ} (hb : b=(A:ℝ)+B*a) (x : ℝ) :
    towerAt P A B x=∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1),
      C (c i j*(x-a)^i)*(X^i*(X-C (B:ℝ))^j) := by
  apply Polynomial.funext
  intro v
  -- 将零阶展开中的两坐标改为 (x−a)v 和 v−B。
  have he := h.eval 0 ((x-a)*v) (v-B)
  simp only [Function.iterate_zero_apply,Nat.descFactorial_zero,Nat.cast_one,mul_one,
    tsub_zero] at he
  rw [show (x-a)*v+a*(v-B)+b=x*v+A by rw [hb];ring] at he
  rw [towerAt_eval,he]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_sub]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_pow]
  ring

/-- 单项式 cᵢⱼsⁱvʲ 在替换坐标后的第 n 层贡献，视为 x 的多项式。 -/
noncomputable def coneTerm (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ) (n i j : ℕ) : ℝ[X] :=
  C (c i j*(X^i*(X-C (B:ℝ))^j).coeff n)*(X-C a)^i

/-- 在实数域逐项比较第 n 层系数，左侧保留有理域来源。 -/
theorem ShiftExpansion.cone (h : ShiftExpansion P a b m d c)
    {A B : ℚ} (hb : b=(A:ℝ)+B*a) (n : ℕ) :
    ((rayTower P A B).coeff n).map (algebraMap ℚ ℝ) =
      ∑ i ∈ Finset.range (d+1), ∑ j ∈ Finset.range (d+1), coneTerm a B c n i j := by
  apply Polynomial.funext
  intro x
  -- 先代入任意实数 x，再逐项提取外层的 n 次系数。
  rw [eval_map_algebraMap,←towerAt_coeff,h.tower hb]
  simp only [finsetSum_coeff,coeff_C_mul,eval_finsetSum,coneTerm,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 无越界项时的二次因子分解

若 i<j 的位置没有非零项，则每个有贡献的指标满足 i≤n≤i+j≤2i。
因此第 n 层的次数至多为 n，在 a 处的重数至少是 ⌈n/2⌉。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

variable {c : ℕ → ℕ → ℝ} {A B : ℚ}

/-- T 的最低幂次为 i，因此 n<i 时该项没有贡献。 -/
theorem cone_early (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ)
    (n i j : ℕ) (hi : n < i) : coneTerm a B c n i j=0 := by
  rw [coneTerm,coeff_X_pow_mul',ite_eq_right (not_le.mpr hi),mul_zero,C_0,zero_mul]

/-- T 的最高幂次不超过 i+j，因此 i+j<n 时该项没有贡献。 -/
theorem cone_late (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ)
    (n i j : ℕ) (hi : i+j < n) : coneTerm a B c n i j=0 := by
  have hd : (X^i*(X-C (B:ℝ))^j).natDegree < n := by
    exact lt_of_le_of_lt natDegree_mul_le (by
      rw [natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,mul_one];exact hi)
  rw [coneTerm,coeff_eq_zero_of_natDegree_lt hd,mul_zero,C_0,zero_mul]

/-- 移位数组中的零系数不影响任何一层。 -/
theorem cone_absent (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ)
    (n i j : ℕ) (hc : c i j=0) : coneTerm a B c n i j=0 := by
  rw [coneTerm,hc,zero_mul,C_0,zero_mul]

/-- 第 n 层关于 x 的次数上界为 n。 -/
theorem ShiftExpansion.tower_degree (h : ShiftExpansion P a b m d c)
    (hb : b=(A:ℝ)+B*a) (n : ℕ) : ((rayTower P A B).coeff n).natDegree ≤ n := by
  rw [←natDegree_map (f := algebraMap ℚ ℝ),h.cone hb n]
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  rcases le_or_gt i n with hi|hi
  · refine (natDegree_C_mul_le _ _).trans ?_
    rwa [natDegree_pow,natDegree_X_sub_C,mul_one]
  · rw [cone_early _ _ _ _ _ _ hi,natDegree_zero]
    omega

/-- 超过总次数上界的层恒为零。 -/
theorem ShiftExpansion.tower_high (h : ShiftExpansion P a b m d c)
    (hb : b=(A:ℝ)+B*a) (n : ℕ) (hn : d < n) : (rayTower P A B).coeff n=0 := by
  apply (Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective)
  rw [h.cone hb,Polynomial.map_zero]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rcases lt_or_ge (i+j) n with hij|hij
  · exact cone_late _ _ _ _ _ _ hij
  · exact cone_absent _ _ _ _ _ _ (h.degree i j (by omega))

/-- 若所有 i<j 的项都消失，则每个实系数层都被 (X−a)^⌈n/2⌉ 整除。 -/
theorem ShiftExpansion.tower_factor (h : ShiftExpansion P a b m d c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0) (n : ℕ) :
    (X-C a)^((n+1)/2) ∣ ((rayTower P A B).coeff n).map (algebraMap ℚ ℝ) := by
  rw [h.cone hb]
  refine Finset.dvd_sum (fun i _ => ?_)
  refine Finset.dvd_sum (fun j _ => ?_)
  -- i 足够大时直接提出所需幂次。
  rcases le_or_gt ((n+1)/2) i with hi|hi
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
  -- 其余项或被假设消去，或达不到第 n 层。
  rcases lt_or_ge i j with hij|hij
  · rw [cone_absent _ _ _ _ _ _ (hl i j hij)]
    exact dvd_zero _
  · rw [cone_late _ _ _ _ _ _ (by omega)]
    exact dvd_zero _

/-- 在有理域中，每个非零层的下标必为偶数 2k，且该层为最小多项式的 k 次幂乘常数。 -/
theorem ShiftExpansion.tower_diagonal (h : ShiftExpansion P a b m d c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) (n : ℕ) (hn : (rayTower P A B).coeff n ≠ 0) :
    ∃ k : ℕ, ∃ r : ℚ, n=2*k ∧ (rayTower P A B).coeff n=C r*(minpoly ℚ a)^k :=
  rational_diagonal hd n _ hn (h.tower_degree hb n) (h.tower_factor hb hl n)


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 最高层不消失

在 a 处对第 2m 层再作 Taylor 展开。第 m 次系数只剩 cₘₘ，
从而确保最终合成式的外层多项式至少有 m 次。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

variable {c : ℕ → ℕ → ℝ} {A B : ℚ}

/-- 对移位后单个贡献项在 a 处重新展开，只留下 s 的原幂次 i。 -/
theorem cone_taylor (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ) (n i j k : ℕ) :
    (taylor a (coneTerm a B c n i j)).coeff k =
      (c i j*(X^i*(X-C (B:ℝ))^j).coeff n)*(if k=i then 1 else 0) := by
  rw [coneTerm,taylor_mul,taylor_C,taylor_pow,taylor_X_sub_C,coeff_C_mul,coeff_X_pow]

/-- 当 n=2m、i=j=m 时，第 m 次 Taylor 系数正是 cₘₘ。 -/
theorem cone_diag (a : ℝ) (B : ℚ) (c : ℕ → ℕ → ℝ) (m : ℕ) :
    (taylor a (coneTerm a B c (2*m) m m)).coeff m=c m m := by
  have h : ((X-C (B:ℝ))^m).coeff m=1 := by
    have h₁ := ((monic_X_sub_C (B:ℝ)).pow m).coeff_natDegree
    simpa [natDegree_pow] using h₁
  rw [cone_taylor,ite_eq_left rfl,mul_one,coeff_X_pow_mul',
    ite_eq_left (by omega),show 2*m-m=m by omega,h,mul_one]

/-- 利用最高层首项非零条件，证明双层多项式的第 2m 层非零。 -/
theorem ShiftExpansion.tower_top (h : ShiftExpansion P a b m (2*m) c)
    (hb : b=(A:ℝ)+B*a) : (rayTower P A B).coeff (2*m) ≠ 0 := by
  have hm : m ∈ Finset.range (2*m+1) := Finset.mem_range.mpr (by omega)
  -- 在 a 处提取 m 次系数，横向次数不同的项全部为零。
  have h₁ : (taylor a (((rayTower P A B).coeff (2*m)).map (algebraMap ℚ ℝ))).coeff m=c m m := by
    rw [h.cone hb,map_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem m hm]
    · rw [map_sum,finsetSum_coeff,Finset.sum_eq_single_of_mem m hm,cone_diag]
      intro j _ hj
      -- 只剩 i=m 时，j<m 的次数不够，j>m 的原系数为零。
      rcases lt_or_gt_of_ne hj with hj|hj
      · rw [cone_late _ _ _ _ _ _ (by omega),map_zero,coeff_zero]
      · rw [cone_absent _ _ _ _ _ _ (h.degree m j (by omega)),map_zero,coeff_zero]
    intro i _ hi
    rw [map_sum,finsetSum_coeff]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [cone_taylor,ite_eq_right (Ne.symm hi),mul_zero]
  intro he
  rw [he,Polynomial.map_zero,map_zero,coeff_zero] at h₁
  have h₂ := h.leader
  rw [show 2*m-m=m by omega] at h₂
  exact h₂ h₁.symm


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 提取外层一元多项式

各层已经分解为有理常数乘同一最小多项式的幂。
逐层取最高可能次数的系数，构造有理一元多项式 R。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

variable {c : ℕ → ℕ → ℝ} {A B : ℚ}

/-- 取第 2k 层关于 x 的 2k 次系数，允许该层恒为零。 -/
noncomputable def scalarCoeff (P : Poly) (A B : ℚ) (k : ℕ) : ℚ :=
  ((rayTower P A B).coeff (2*k)).coeff (2*k)

/-- 以各偶数层的对应系数为系数列，构造外层有理一元多项式。 -/
noncomputable def scalarPoly (P : Poly) (A B : ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m+1), monomial k (scalarCoeff P A B k)

/-- 利用最小多项式首一性，确定每个偶数层的常因子。 -/
theorem ShiftExpansion.scalar_coeff (h : ShiftExpansion P a b m d c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) (k : ℕ) :
    (rayTower P A B).coeff (2*k) = C (scalarCoeff P A B k)*(minpoly ℚ a)^k := by
  by_cases hn : (rayTower P A B).coeff (2*k)=0
  · rw [scalarCoeff,hn,coeff_zero,C_0,zero_mul]
  obtain ⟨l,r,hkl,he⟩ := h.tower_diagonal hb hl hd _ hn
  have hkl' : l=k := by omega
  subst l
  have h₁ := ((minpoly.monic (quadratic_integral hd)).pow k).coeff_natDegree
  rw [natDegree_pow,hd,mul_comm k 2] at h₁
  rw [scalarCoeff,he,coeff_C_mul,h₁,mul_one]

/-- 最高层非零意味着 R 的次数至少为 m。 -/
theorem ShiftExpansion.scalar_degree (h : ShiftExpansion P a b m (2*m) c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) : m ≤ (scalarPoly P A B m).natDegree := by
  have hn : scalarCoeff P A B m ≠ 0 := by
    intro hz
    apply h.tower_top hb
    rw [h.scalar_coeff hb hl hd,hz,C_0,zero_mul]
  apply le_natDegree_of_ne_zero
  rw [scalarPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (Nat.lt_succ_self _)),coeff_monomial_same]
  · exact hn
  exact fun i _ hi => coeff_monomial_of_ne _ (Ne.symm hi)

/-- 逐一比较 T 的系数，证明整个双层多项式等于由偶数层构成的有限和。 -/
theorem ShiftExpansion.tower_sum (h : ShiftExpansion P a b m (2*m) c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) :
    rayTower P A B=∑ k ∈ Finset.range (m+1),
      monomial (2*k) (C (scalarCoeff P A B k)*(minpoly ℚ a)^k) := by
  ext n : 2
  rw [finsetSum_coeff]
  -- 若 n 在指定的偶数层中，则有限和恰有一个可能的非零项。
  by_cases hn : ∃ k ∈ Finset.range (m+1), n=2*k
  · obtain ⟨k,hk,rfl⟩ := hn
    rw [Finset.sum_eq_single_of_mem k hk,coeff_monomial_same,h.scalar_coeff hb hl hd]
    intro i _ hi
    exact coeff_monomial_of_ne _ (by omega)
  rw [Finset.sum_eq_zero (fun i hi => coeff_monomial_of_ne _ (fun he => hn ⟨i,hi,he⟩))]
  -- 其他层若有非零项，将违反次数界或偶性。
  by_contra hn'
  obtain ⟨k,_,h₁,_⟩ := h.tower_diagonal hb hl hd n hn'
  have h₂ : n ≤ 2*m := le_of_not_gt (fun hn => hn' (h.tower_high hb n hn))
  exact hn ⟨k,Finset.mem_range.mpr (by omega),h₁⟩


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 有理二次式与完整合成恒等式

把二次最小多项式齐次化并平移，得到 W(u,v)。
先在 v+B≠0 时以 T=v+B、x=(u−A)/T 作代换，再用连续性补齐例外直线。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

variable {c : ℕ → ℕ → ℝ} {A B : ℚ}

/-- 将二次最小多项式在平移坐标 u−A、v+B 上齐次化。 -/
noncomputable def normQuad (a : ℝ) (A B : ℚ) (u v : ℝ) : ℝ :=
  (u-A)^2+((minpoly ℚ a).coeff 1:ℝ)*(u-A)*(v+B)+
    ((minpoly ℚ a).coeff 0:ℝ)*(v+B)^2

/-- 沿坐标 (xT+A,T−B)，二次式 W 正好等于 T² 乘最小多项式在 x 的值。 -/
theorem normQuad_scale (hd : (minpoly ℚ a).natDegree=2)
    (A B : ℚ) (x v : ℝ) :
    normQuad a A B (x*v+A) (v-B)=aeval x (minpoly ℚ a)*v^2 := by
  have h := (minpoly.monic (quadratic_integral hd)).coeff_natDegree
  rw [hd] at h
  rw [normQuad,add_sub_cancel_right,sub_add_cancel,aeval_eq_sum_range'
    (show (minpoly ℚ a).natDegree < 3 by omega)]
  simp [Finset.sum_range_succ,Algebra.smul_def,h]
  ring

/-- 在参数化坐标下合并偶数层，获得 R(W) 的取值等式。 -/
theorem ShiftExpansion.scalar_scale (h : ShiftExpansion P a b m (2*m) c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) (x v : ℝ) :
    MvPolynomial.aeval ![x*v+A,v-B] P =
      aeval (normQuad a A B (x*v+A) (v-B)) (scalarPoly P A B m) := by
  rw [←towerAt_eval,towerAt,h.tower_sum hb hl hd,normQuad_scale hd,scalarPoly,
    Polynomial.map_sum,eval_finsetSum,map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [map_monomial,eval_monomial,aeval_monomial]
  simp [mul_pow,pow_mul]
  ring

/-- 无 i<j 项时，P 在全平面上都等于有理多项式 R 与有理二次式 W 的合成。 -/
theorem ShiftExpansion.compose (h : ShiftExpansion P a b m (2*m) c)
    (hb : b=(A:ℝ)+B*a) (hl : ∀ i j, i < j → c i j=0)
    (hd : (minpoly ℚ a).natDegree=2) (u v : ℝ) :
    MvPolynomial.aeval ![u,v] P =
      ((scalarPoly P A B m).map (algebraMap ℚ ℝ)).eval (normQuad a A B u v) := by
  let f := fun w : ℝ => MvPolynomial.aeval ![u,w-B] P
  let g := fun w : ℝ =>
    ((scalarPoly P A B m).map (algebraMap ℚ ℝ)).eval (normQuad a A B u (w-B))
  -- 两侧关于平移后的纵坐标都连续。
  have hf : Continuous f := aeval_continuous P continuous_const (by fun_prop)
  have hg : Continuous g := by
    have hc : Continuous (fun w : ℝ => normQuad a A B u (w-B)) := by
      unfold normQuad
      fun_prop
    exact ((scalarPoly P A B m).map (algebraMap ℚ ℝ)).continuous.comp hc
  -- 先在非零纵坐标处求出 x，再取连续延拓。
  have he (w : ℝ) (hw : w ≠ 0) : f w=g w := by
    have h₁ := h.scalar_scale hb hl hd ((u-A)/w) w
    rw [div_mul_cancel₀ _ hw,sub_add_cancel] at h₁
    unfold f g
    rw [eval_map_algebraMap]
    exact h₁
  have h₁ := every_vertical hf hg he (v+B)
  unfold f g at h₁
  rwa [add_sub_cancel_right] at h₁


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 整点上的公共分母

有理系数二次式在整点上的值落在固定的有理格点集合中。
逐步验证常数、坐标、加法与乘法对公共分母条件的保持性。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 存在正整数 D，使给定函数在所有整数点上的值乘 D 后均为整数。 -/
def RationalLattice (f : Pt → ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ z : Pt, ∃ t : ℤ, (D:ℝ)*f z=t

namespace RationalLattice

variable {f g : Pt → ℝ}

/-- 有理常函数的正分母可取其标准分母。 -/
theorem const (x : ℚ) : RationalLattice (fun _ => (x:ℝ)) := by
  refine ⟨x.den,x.den_pos,fun _ => ⟨x.num,?_⟩⟩
  rw [mul_comm,Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast x.den_pos.ne')]

/-- 整值坐标函数的公共分母为一。 -/
theorem coord (u : Pt → ℤ) : RationalLattice (fun z => (u z:ℝ)) :=
  ⟨1,by decide,fun z => ⟨u z,by simp⟩⟩

/-- 两个有公共分母的函数相加时，可使用原分母的积。 -/
theorem add (hf : RationalLattice f) (hg : RationalLattice g) :
    RationalLattice (fun z => f z+g z) := by
  obtain ⟨D,hD,h₁⟩ := hf
  obtain ⟨E,hE,h₂⟩ := hg
  refine ⟨D*E,Nat.mul_pos hD hE,?_⟩
  intro z
  obtain ⟨n,hn⟩ := h₁ z
  obtain ⟨m,hm⟩ := h₂ z
  refine ⟨(E:ℤ)*n+(D:ℤ)*m,?_⟩
  push_cast
  rw [←hn,←hm]
  ring

/-- 两个有公共分母的函数相乘时，可使用原分母的积。 -/
theorem mul (hf : RationalLattice f) (hg : RationalLattice g) :
    RationalLattice (fun z => f z*g z) := by
  obtain ⟨D,hD,h₁⟩ := hf
  obtain ⟨E,hE,h₂⟩ := hg
  refine ⟨D*E,Nat.mul_pos hD hE,?_⟩
  intro z
  obtain ⟨n,hn⟩ := h₁ z
  obtain ⟨m,hm⟩ := h₂ z
  refine ⟨n*m,?_⟩
  push_cast
  rw [←hn,←hm]
  ring

/-- 函数平方保持公共分母性质。 -/
theorem sq (hf : RationalLattice f) : RationalLattice (fun z => (f z)^2) := by
  simp only [pow_two]
  exact hf.mul hf

/-- 平移后的有理二次式 W 在全部整点上的取值有一个固定正分母。 -/
theorem quadratic (a : ℝ) (A B : ℚ) :
    RationalLattice (fun z => normQuad a A B z.1 z.2) := by
  have h₁ : RationalLattice (fun z => (z.1:ℝ)-A) := by
    simpa only [Rat.cast_neg,sub_eq_add_neg] using (coord Prod.fst).add (const (-A))
  have h₂ : RationalLattice (fun z => (z.2:ℝ)+B) := (coord Prod.snd).add (const B)
  exact (h₁.sq.add (((const ((minpoly ℚ a).coeff 1)).mul h₁).mul h₂)).add
    ((const ((minpoly ℚ a).coeff 0)).mul h₂.sq)

end RationalLattice

/-- 实数代入和先作整数代入再嵌入实数的结果一致。 -/
theorem value_aeval (P : Poly) (z : Pt) :
    MvPolynomial.aeval ![(z.1:ℝ),(z.2:ℝ)] P=(value P z:ℝ) := by
  unfold value
  induction P using MvPolynomial.induction_on with
  | C i => simp
  | add p q hp hq => rw [map_add,map_add,Int.cast_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Int.cast_mul,hp]
    fin_cases i <;> simp


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 高次一元合成不能覆盖整条等差数列

若 R 次数至少二，且 D xₙ 是整数、R(xₙ)=Kn，则这些整数互不相同，
平方至多按 n 线性增长。有限区间内的格点数立即给出矛盾。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 分别在两个无穷远方向应用首项下界，并控制中间区间，得到全局二次增长估计。 -/
theorem poly_quadratic_growth (Q : ℝ[X]) (hd : 2 ≤ Q.natDegree) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, x^2 ≤ B*(1+|Q.eval x|) := by
  have hq : Q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hd' : 2 ≤ (Q.comp (-X)).natDegree := by
    simpa [natDegree_comp] using hd
  have hq' : Q.comp (-X) ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd'
    omega
  -- 分别在正向及反向射线上应用二次幂下界。
  obtain ⟨A,U,hA,hU,hu⟩ := abs_poly_lower Q 2 hq hd
  obtain ⟨B,V,hB,hV,hv⟩ := abs_poly_lower _ 2 hq' hd'
  let D := A⁻¹+B⁻¹+(U+V)^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro x
  rcases le_or_gt U x with h|h
  · have he : A⁻¹ ≤ D := by
      unfold D
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
    refine le_trans (b := A⁻¹ * |Q.eval x|) ?_
      (mul_le_mul he (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) hD.le)
    exact (le_inv_mul_iff₀ hA).mpr (hu x h)
  rcases le_or_gt V (-x) with h'|h'
  · have he : B⁻¹ ≤ D := by
      unfold D
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (sq_nonneg _))
    have h₁ := hv (-x) h'
    rw [eval_comp,eval_neg,eval_X,neg_neg,neg_sq] at h₁
    exact le_trans ((le_inv_mul_iff₀ hB).mpr h₁)
      (mul_le_mul he (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) hD.le)
  -- 剩余点位于有界区间，可直接估计横坐标的平方。
  have h₁ : x^2 ≤ (U+V)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ U+V-x by linarith) (show 0 ≤ U+V+x by linarith)]
  have h₂ : (U+V)^2 ≤ D := le_add_of_nonneg_left (by positivity)
  linarith [mul_nonneg hD.le (abs_nonneg (Q.eval x))]

/-- 整数单射序列的平方不可能处处受 C(1+n) 控制。 -/
theorem no_quadratic_injection (z : ℕ → ℤ) (hz : Function.Injective z)
    (C : ℝ) (hc : 0 < C) (h : ∀ n : ℕ, (z n:ℝ)^2 ≤ C*(1+n)) : False := by
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have h₀ := hc.trans hM
  have h₁ : 0 < M := by exact_mod_cast h₀
  -- 在前 8M 个下标上，整数值的绝对值小于 3M。
  have hbound (n : ℕ) (hn : n ∈ Finset.range (8*M)) :
      -(3*(M:ℤ)) < z n ∧ z n < 3*(M:ℤ) := by
    have hn' : 1+(n:ℝ) ≤ 8*M := by
      exact_mod_cast (show 1+n ≤ 8*M from by have ht := Finset.mem_range.mp hn; omega)
    have h₂ := (h n).trans (mul_le_mul hM.le hn' (by positivity) h₀.le)
    have h₃ : (z n:ℝ)^2 < (3*(M:ℝ))^2 := by nlinarith [sq_pos_of_pos h₀]
    have h₄ := (sq_lt_sq₀ (abs_nonneg (z n:ℝ)) (show 0 ≤ 3*(M:ℝ) by positivity)).mp
      (by rwa [sq_abs])
    exact_mod_cast abs_lt.mp h₄
  -- 将像平移到自然数区间，以有限集基数比较得到矛盾。
  let f := fun n => (z n+3*M).toNat
  have hmem (n : ℕ) (hn : n ∈ Finset.range (8*M)) : f n ∈ Finset.range (6*M) := by
    obtain ⟨ha,hb⟩ := hbound n hn
    unfold f
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn f (Finset.range (8*M) : Finset ℕ) := by
    intro i hi j hj he
    have hi' := hbound i hi
    have hj' := hbound j hj
    apply hz
    unfold f at he
    omega
  have h₂ := Finset.card_le_card_of_injOn f hmem hinj
  rw [Finset.card_range,Finset.card_range] at h₂
  omega

/-- 次数至少二的一元多项式在固定有理格点上的值不能包含全部非负整数倍 Kn。 -/
theorem no_scalar_cover (Q : ℝ[X]) (hd : 2 ≤ Q.natDegree) (K D : ℝ)
    (hK : 0 < K) (hD : 0 < D)
    (h : ∀ n : ℕ, ∃ x : ℝ, ∃ z : ℤ, D*x=z ∧ Q.eval x=K*n) : False := by
  choose x z hz hx using h
  -- 等值的整数格点会给出等值的 Kn，故下标必须相同。
  have hinj : Function.Injective z := by
    intro i j hij
    have he : x i=x j := mul_left_cancel₀ hD.ne' (by rw [hz,hz,hij])
    have hh := hx i
    rw [he,hx] at hh
    exact Nat.cast_injective (mul_left_cancel₀ hK.ne' hh.symm)
  -- 借助全局二次下界，构造被排除的整数单射。
  obtain ⟨B,hB,hb⟩ := poly_quadratic_growth Q hd
  apply no_quadratic_injection z hinj (D^2*B*(1+K)) (by positivity)
  intro n
  have he := hb (x n)
  rw [hx,abs_of_nonneg (by positivity : 0 ≤ K*n)] at he
  rw [←hz,mul_pow]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg D)).trans ?_
  rw [←mul_assoc]
  have h₁ : 1+K*n ≤ (1+K)*(1+(n:ℝ)) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ D^2*B)) (by rw [←mul_assoc])


end Conjectures.Goldbach.SectorPacking.Newton

/-!
# 二次无理方向的展开入口

若所有 i<j 的系数都为零，前面的分层结论迫使 P 分解为高次一元多项式与有理二次式的合成。
这违背 P 在整格上覆盖全部 Kn 的性质，故后续估计所需的非零项确实存在。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

variable {P : Poly} {a b : ℝ} {m d : ℕ}

/-- 将合成恒等式、固定公分母和一元计数矛盾连接起来。 -/
theorem quadratic_obstruction {A B : ℚ} {c : ℕ → ℕ → ℝ}
    (h : ShiftExpansion P a b m (2*m) c) (hm : 2 ≤ m)
    (hd : (minpoly ℚ a).natDegree=2) (hb : b=(A:ℝ)+B*a)
    (hl : ∀ i j, i < j → c i j=0)
    (honto : ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ z : Pt, value P z=(K:ℤ)*n) : False := by
  obtain ⟨K,hK,hk⟩ := honto
  obtain ⟨D,hD,hq⟩ := RationalLattice.quadratic a A B
  let Q := (scalarPoly P A B m).map (algebraMap ℚ ℝ)
  -- 外层一元多项式次数至少为 m，因此可使用二次增长结论。
  have hdeg : 2 ≤ Q.natDegree := by
    rw [show Q=(scalarPoly P A B m).map (algebraMap ℚ ℝ) by rfl,natDegree_map]
    exact hm.trans (h.scalar_degree hb hl hd)
  apply no_scalar_cover Q hdeg (K:ℝ) (D:ℝ) (by positivity) (by positivity)
  intro n
  -- 任选一个目标值 Kn，将原格点送到二次式确定的一维格点。
  obtain ⟨z,hz⟩ := hk n
  obtain ⟨t,ht⟩ := hq z
  refine ⟨normQuad a A B z.1 z.2,t,ht,?_⟩
  unfold Q
  rw [←h.compose hb hl hd,value_aeval,hz]
  push_cast
  rfl

/-- 当 d=2m、m≥2 且方向 a 为二次无理数时，存在移位展开及 i<j 的非零系数。 -/
theorem quadratic_shift (h : TopLayer P 1 1 (2*m)) (hm : 2 ≤ m)
    (_ha : Irrational a) (hdeg : (minpoly ℚ a).natDegree=2)
    (hroot : m=(asReal (face P 1 1 (2*m) 0)).rootMultiplicity a)
    (honto : ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∃ z : Pt, value P z=(K:ℤ)*n) :
    ∃ b : ℝ, ∃ c : ℕ → ℕ → ℝ, ShiftExpansion P a b m (2*m) c ∧
      ∃ i j : ℕ, i < j ∧ c i j ≠ 0 := by
  have h₁ := shift_center h (show 1 ≤ m by omega) (by omega) hroot
  -- 确定平移量的二次域表示，把不存在越界项的反设交给满射矛盾。
  obtain ⟨A,B,hb⟩ := shiftCenter_rational h (show 1 ≤ m by omega) (by omega) hdeg hroot
  refine ⟨_,_,h₁,?_⟩
  by_contra! hl
  exact quadratic_obstruction h₁ hm hdeg hb hl honto


end Conjectures.Goldbach.SectorPacking.Newton
