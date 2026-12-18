import Conjectures.Goldbach.AlreadSectorSlope.SectorCost

/-!
# 从消去现象提取一对可比单项式

取一个不含系数的最大单项式。若其余项都比它小一个统一倍数，
则系数绝对值之和可控制全部余项。由于首项系数为非零整数，
多项式绝对值至少为该最大单项式的一半。否则就找到两个不同的可比单项式。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open MvPolynomial

/-- 所有非零系数绝对值之和。 -/
noncomputable def coeffSum (P : Poly) : ℝ :=
  ∑ e ∈ P.support, |(P.coeff e : ℝ)|

/-- 取系数绝对值之和的二倍再加一，作为统一的比较倍数。 -/
noncomputable def factor (P : Poly) : ℝ := 2*coeffSum P + 1

/-- 两个单项式各自不超过另一个的 C 倍。 -/
def Comparable (z : Pt) (C : ℝ) (e f : Exponent) : Prop :=
  mass z e ≤ C*mass z f ∧ mass z f ≤ C*mass z e

variable {P : Poly} {z : Pt} {e f : Exponent}

/-- 系数绝对值之和非负。 -/
theorem coeffSum_nn (P : Poly) : 0 ≤ coeffSum P :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- 统一比较倍数至少为一。 -/
theorem factor_ge (P : Poly) : 1 ≤ factor P := by
  unfold factor
  linarith [coeffSum_nn P]

/-- 在整数点先取值再嵌入实数域，等于实系数与对应单项式值的乘积之和。 -/
theorem value_mass (P : Poly) (z : Pt) :
    (value P z:ℝ) = ∑ e ∈ P.support, (P.coeff e:ℝ)*mass z e := by
  obtain ⟨x,y⟩ := z
  rw [value_sum]
  simp [mass,Int.cast_sum]

/-- 非零整系数的绝对值至少为一。 -/
theorem coeff_ge_one (he : e ∈ P.support) : 1 ≤ |(P.coeff e:ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (MvPolynomial.mem_support_iff.mp he)

/-- 若其余各单项式都足够小，用系数绝对值之和控制去掉主项后的总误差。 -/
theorem error_bound (hx : 0 < z.1) (hy : 0 < z.2) (he : e ∈ P.support)
    (h : ∀ f ∈ P.support, e ≠ f → factor P * mass z f ≤ mass z e) :
    factor P * |(value P z:ℝ)-(P.coeff e:ℝ)*mass z e| ≤ coeffSum P * mass z e := by
  let g := fun f => (P.coeff f:ℝ)*mass z f
  have hf := zero_le_one.trans (factor_ge P)
  -- 从支撑求和中去掉选定项，留下的和就是误差。
  rw [value_mass,← Finset.sum_erase_eq_sub (f := g) he]
  calc
    factor P * |∑ f ∈ P.support.erase e, g f| ≤
        factor P * ∑ f ∈ P.support.erase e, |g f| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs g _) hf
    _ ≤ ∑ f ∈ P.support.erase e, |(P.coeff f:ℝ)| * mass z e := by
      -- 逐项应用可比倍数的不等式，并按系数绝对值加权。
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro f hf'
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf'
      unfold g
      rw [abs_mul,abs_of_pos (mass_pos hx hy f),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h f mem ne.symm) (abs_nonneg _)
    _ ≤ coeffSum P * mass z e := by
      -- 最后把去掉主项的非负和放大到完整系数和。
      rw [coeffSum,Finset.sum_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => mul_nonneg (abs_nonneg _) (mass_pos hx hy _).le)

/-- 有唯一显著主项时，所有支撑单项式都不超过多项式值绝对值的二倍。 -/
theorem dominant_regular (hx : 0 < z.1) (hy : 0 < z.2) (he : e ∈ P.support)
    (hmax : ∀ f ∈ P.support, mass z f ≤ mass z e)
    (h : ∀ f ∈ P.support, e ≠ f → factor P * mass z f ≤ mass z e) :
    Regular P 2 z := by
  have er := error_bound hx hy he h
  have hsum := coeffSum_nn P
  have hp := mass_pos hx hy e
  -- 比较倍数大于两倍系数和，所以误差至多为最大单项式的一半。
  have small : 2 * |(value P z:ℝ)-(P.coeff e:ℝ)*mass z e| ≤ mass z e := by
    have hp' := zero_lt_one.trans_le (factor_ge P)
    apply le_of_mul_le_mul_left _ hp'
    unfold factor at er ⊢
    linarith
  -- 用反三角不等式控制主项与总值之差，利用首项系数的整数性。
  have triangle := abs_sub_abs_le_abs_sub ((P.coeff e:ℝ)*mass z e) (value P z:ℝ)
  rw [abs_mul,abs_of_pos hp,abs_sub_comm] at triangle
  have coeff := mul_le_mul_of_nonneg_right (coeff_ge_one he) hp.le
  intro f hf
  exact (hmax f hf).trans (by linarith)

/-- 正格点上，或者所有单项式都受函数值控制，或者存在两个不同的可比单项式。 -/
theorem regular_or_pair (hs : P.support.Nonempty) (hx : 0 < z.1) (hy : 0 < z.2) :
    Regular P 2 z ∨ ∃ e ∈ P.support, ∃ f ∈ P.support, e ≠ f ∧ Comparable z (factor P) e f := by
  -- 先取不含系数的值最大的支撑指数。
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image P.support (mass z) hs
  by_cases h : ∀ f ∈ P.support, e ≠ f → factor P * mass z f ≤ mass z e
  · exact Or.inl (dominant_regular hx hy he hmax h)
  push Not at h
  obtain ⟨f,hf,hne,hle⟩ := h
  exact Or.inr ⟨e,he,f,hf,hne,hle.le,(hmax f hf).trans
    (le_mul_of_one_le_left (mass_pos hx hy e).le (factor_ge P))⟩

end Conjectures.Goldbach.SectorPacking.Newton
