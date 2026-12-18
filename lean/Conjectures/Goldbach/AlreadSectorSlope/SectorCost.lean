import Conjectures.Goldbach.AlreadSectorSlope.SectorNear
import Conjectures.Goldbach.AlreadSectorSlope.SectorHyperbola

/-!
# 单项式控制与双曲线计数

在多项式值足以控制每个支撑单项式的区域，大坐标的平方和小坐标的立方都受控制。
分别取三次方与二次方相乘，得到 (uv)^6 ≤ B·|P(u,v)|^5。
已有的双曲线估计随即可用。坐标有界的整数点则由有限条直线覆盖。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 不含系数的单项式在格点处的实数值。 -/
noncomputable def mass (z : Pt) (e : Exponent) : ℝ :=
  (z.1:ℝ)^(e 0)*(z.2:ℝ)^(e 1)

/-- 支撑中的每个单项式都不超过 B 倍函数值绝对值的条件。 -/
def Regular (P : Poly) (B : ℝ) (z : Pt) : Prop :=
  ∀ e ∈ P.support, mass z e ≤ B*|(value P z:ℝ)|

variable {P : Poly} {S : Set Pt} {r R : ℕ} {z : Pt}

/-- 总次数至少为三时，有一项的横纵次数之和至少为三。 -/
theorem total_attained (h : 3 ≤ P.totalDegree) :
    ∃ e ∈ P.support, 3 ≤ e 0+e 1 := by
  by_contra! bad
  have h' : P.totalDegree ≤ 2 := by
    unfold totalDegree
    apply Finset.sup_le
    intro e he
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
    exact Nat.le_of_lt_succ (bad e he)
  omega

/-- 某一轴的次数至少为二时，有一项在该轴上的次数至少为二。 -/
theorem coordinate_attained {i : Fin 2} (h : 2 ≤ P.degreeOf i) :
    ∃ e ∈ P.support, 2 ≤ e i := by
  by_contra! bad
  exact (not_lt_of_ge h) ((degreeOf_lt_iff (by decide)).mpr bad)

/-- 正格点上所有单项式值均为正。 -/
theorem mass_pos (hx : 0 < z.1) (hy : 0 < z.2) (e : Exponent) : 0 < mass z e := by
  unfold mass
  positivity

/-- 正整数坐标嵌入实数后至少为一。 -/
theorem int_one {x : ℤ} (hx : 0 < x) : 1 ≤ (x:ℝ) := by
  exact_mod_cast (show (1:ℤ) ≤ x by omega)

/-- 把大坐标的平方界和小坐标的立方界组合成乘积的六次幂界。 -/
private theorem product_bound {x y C : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hu : max x y ^ 2 ≤ C) (hv : min x y ^ 3 ≤ C) :
    (x*y)^6 ≤ C^5 := by
  have hc : 0 ≤ C := (sq_nonneg _).trans hu
  have hm : 0 ≤ min x y := le_min (by linarith) (by linarith)
  -- 无论两坐标谁大，最大值与最小值之积都等于原乘积。
  calc
    (x*y)^6 = (max x y ^ 2)^3 * (min x y ^ 3)^2 := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,min_eq_left h]
        ring
      · rw [max_eq_left h,min_eq_right h]
        ring
    _ ≤ C^3 * C^2 := by gcongr
    _ = C^5 := by ring

/-- 在扇带内，全部支撑单项式的共同上界 C 推出 (uv)^6 ≤ C^5。 -/
theorem Panel.mass_bound (h : Panel P S r R) (hx : 0 < z.1) (hy : 0 < z.2)
    (hw : z.1 ≤ z.2^r) {C : ℝ} (hs : ∀ e ∈ P.support, mass z e ≤ C) :
    ((z.1:ℝ)*z.2)^6 ≤ C^5 := by
  have hx' := int_one hx
  have hy' := int_one hy
  apply product_bound hx' hy'
  -- 若纵坐标较大，直接用纵向次数下界。
  · rcases le_or_gt (z.1:ℝ) (z.2:ℝ) with hxy|hxy
    · rw [max_eq_right hxy]
      obtain ⟨e,he,hle⟩ := coordinate_attained h.degree_v
      refine (pow_le_pow_right₀ hy' hle).trans (le_trans ?_ (hs e he))
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hx')
    · rw [max_eq_left hxy.le]
      -- 若横坐标更大，扇带指数不可能为一，故也有横向次数下界。
      have hr : 1 < r := by
        by_contra! hr
        have er : r = 1 := by have := h.pos; omega
        rw [er,pow_one] at hw
        exact hxy.not_ge (by exact_mod_cast hw)
      obtain ⟨e,he,hle⟩ := coordinate_attained (h.degree_u hr)
      refine (pow_le_pow_right₀ hx' hle).trans (le_trans ?_ (hs e he))
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy')
  -- 选择总次数至少三的项，用较小坐标的幂从下方控制它。
  · obtain ⟨e,he,hle⟩ := total_attained h.degree
    have lower := le_min hx' hy'
    refine (pow_le_pow_right₀ lower hle).trans (le_trans ?_ (hs e he))
    rw [pow_add,mass]
    have hn := zero_le_one.trans lower
    exact mul_le_mul (pow_le_pow_left₀ hn (min_le_left _ _) _)
      (pow_le_pow_left₀ hn (min_le_right _ _) _) (by positivity) (by positivity)

/-- 将单项式控制转化为双曲线计数所需的幂次不等式。 -/
theorem Panel.regular (h : Panel P S r R) {B : ℝ} (hb : 0 < B) :
    OffSparse P {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≤ z.2^r ∧ Regular P B z} := by
  apply hyper_sparse
  refine ⟨B^5,by positivity,?_⟩
  intro z hz
  obtain ⟨hx,hy,hw,hs⟩ := hz
  refine ⟨hx,hy,?_⟩
  rw [← mul_pow]
  exact h.mass_bound hx hy hw hs

/-- 固定一个坐标的直线是非零一次多项式的零集。 -/
theorem axis_line (P : Poly) (i : Fin 2) (a : ℤ) :
    OffSparse P {z | ![z.1,z.2] i = a} := by
  refine OffSparse.curve (X i - C a) ?_ ?_
  · intro eq
    have e := congrArg (eval (fun _ : Fin 2 => a+1)) eq
    simp at e
  · intro z hz
    rw [map_sub,eval_X,eval_C]
    exact sub_eq_zero.mpr hz

/-- 某一坐标为非负且不超过指定自然数时，由有限条整数直线的并获得上界。 -/
theorem axis_interval (P : Poly) (i : Fin 2) (a : ℕ) :
    OffSparse P {z | 0 ≤ ![z.1,z.2] i ∧ ![z.1,z.2] i ≤ (a:ℤ)} := by
  induction a with
  | zero =>
    apply (axis_line P i 0).mono
    intro z hz
    exact le_antisymm (by simpa using hz.2) hz.1
  -- 增加一个整数上界时，只多出一条坐标直线。
  | succ a ih =>
    apply (ih.union (axis_line P i (a+1))).mono
    intro z hz
    obtain ⟨hn,hle⟩ := hz
    simp only [Set.mem_union,Set.mem_ofPred_eq]
    omega

end Conjectures.Goldbach.SectorPacking.Newton
