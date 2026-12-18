import Conjectures.Goldbach.AlreadSectorSlope.SectorRanks
import Conjectures.Goldbach.AlreadSectorSlope.SectorAxes
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots

/-!
# 牛顿多边形的面与缩放多项式

按权 ni+kj 将支撑分层。固定正的 n、k 后，同一层中任一坐标指数就唯一决定另一坐标指数。
于是把一轴设为一可无损保留各项的系数。沿 (xt^n,yt^k) 代入所得的一元多项式，
其 t^M 系数正是权 M 层的和。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Polynomial

/-- 支撑中记录两项非负整数次数的指数向量。 -/
abbrev Exponent := Fin 2 →₀ ℕ

/-- 从支撑中取出恰好具有指定权重 M 的项。 -/
def layer (P : Poly) (n k M : ℕ) : Finset Exponent :=
  P.support.filter (fun e => weight n k e = M)

/-- 保留第 i 轴的幂次，将另一坐标取一所得到的一元面多项式。 -/
noncomputable def face (P : Poly) (n k M : ℕ) (i : Fin 2) : ℤ[X] :=
  ∑ e ∈ layer P n k M, monomial (e i) (P.coeff e)

/-- 把各项按权重收进新变量 t 的幂次，得到沿缩放曲线的多项式。 -/
noncomputable def scaled (P : Poly) (n k : ℕ) (x y : ℤ) : ℤ[X] :=
  ∑ e ∈ P.support, monomial (weight n k e) (P.coeff e * (x^(e 0)*y^(e 1)))

variable {P : Poly} {n k M j : ℕ} {i : Fin 2} {a : Exponent}

/-- 属于权重层等价于属于支撑且权重为 M。 -/
theorem layer_mem : a ∈ layer P n k M ↔ a ∈ P.support ∧ weight n k a = M :=
  Finset.mem_filter

/-- 同一层的两个指数若在任一轴上相同，则两个指数向量完全相同。 -/
theorem layer_eq (hn : 0 < n) (hk : 0 < k) {b : Exponent}
    (ha : a ∈ layer P n k M) (hb : b ∈ layer P n k M) (he : a i = b i) : a=b := by
  -- 权重相等给出一个线性等式，已知的那一项可以消去。
  have eq := (layer_mem.mp ha).2.trans (layer_mem.mp hb).2.symm
  unfold weight at eq
  fin_cases i
  -- 固定横指数后，用纵向权重为正消去公因子。
  · change a 0 = b 0 at he
    rw [he] at eq
    have h₁ := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel eq)
    ext t
    fin_cases t
    · exact he
    · exact h₁
  -- 固定纵指数时，交换两坐标的角色。
  · change a 1 = b 1 at he
    rw [he] at eq
    have h₀ := Nat.eq_of_mul_eq_mul_left hn (Nat.add_right_cancel eq)
    ext t
    fin_cases t
    · exact h₀
    · exact he

/-- 面多项式在对应幂次的系数就是原二元多项式的系数。 -/
theorem face_coeff (hn : 0 < n) (hk : 0 < k) (ha : a ∈ layer P n k M) (i : Fin 2) :
    (face P n k M i).coeff (a i) = P.coeff a := by
  rw [face,finsetSum_coeff,Finset.sum_eq_single_of_mem a ha,coeff_monomial_same]
  exact fun b hb ne => coeff_monomial_of_ne _ (fun eq => ne (layer_eq hn hk hb ha eq.symm))

/-- 面多项式的每个非零系数都有一个来自该层的指数。 -/
theorem face_of_coeff (h : (face P n k M i).coeff j ≠ 0) :
    ∃ a ∈ layer P n k M, a i = j := by
  by_contra! bad
  apply h
  rw [face,finsetSum_coeff]
  exact Finset.sum_eq_zero (fun a ha => coeff_monomial_of_ne _ (Ne.symm (bad a ha)))

/-- 正权下，面多项式非零当且仅当对应层非空。 -/
theorem face_nonzero (hn : 0 < n) (hk : 0 < k) (i : Fin 2) :
    face P n k M i ≠ 0 ↔ (layer P n k M).Nonempty := by
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := face_of_coeff (coeff_natTrailingDegree_ne_zero.mpr h)
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩ zero
    have eq := face_coeff hn hk ha i
    rw [zero,coeff_zero] at eq
    exact (MvPolynomial.mem_support_iff.mp (layer_mem.mp ha).1) eq.symm

/-- 面多项式的最低非零次数是该层相应坐标指数的最小值，且可取到。 -/
theorem face_min (hn : 0 < n) (hk : 0 < k) (i : Fin 2) (h : (layer P n k M).Nonempty) :
    ∃ a ∈ layer P n k M, a i = (face P n k M i).natTrailingDegree ∧
      ∀ b ∈ layer P n k M, a i ≤ b i := by
  obtain ⟨a,ha,he⟩ := face_of_coeff
    (coeff_natTrailingDegree_ne_zero.mpr ((face_nonzero hn hk i).mpr h))
  refine ⟨a,ha,he,fun b hb => ?_⟩
  rw [he]
  exact natTrailingDegree_le_of_ne_zero (by
    rw [face_coeff hn hk hb]
    exact MvPolynomial.mem_support_iff.mp (layer_mem.mp hb).1)

/-- 面多项式的次数是该层相应坐标指数的最大值，且可取到。 -/
theorem face_max (hn : 0 < n) (hk : 0 < k) (i : Fin 2) (h : (layer P n k M).Nonempty) :
    ∃ a ∈ layer P n k M, a i = (face P n k M i).natDegree ∧
      ∀ b ∈ layer P n k M, b i ≤ a i := by
  have nz := (face_nonzero hn hk i).mpr h
  have hc : (face P n k M i).coeff (face P n k M i).natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  obtain ⟨a,ha,he⟩ := face_of_coeff hc
  refine ⟨a,ha,he,fun b hb => ?_⟩
  rw [he]
  exact le_natDegree_of_ne_zero (by
    rw [face_coeff hn hk hb]
    exact MvPolynomial.mem_support_iff.mp (layer_mem.mp hb).1)

/-- 代入 t 后，缩放多项式等于原多项式在 (xt^n,yt^k) 处的值。 -/
theorem scaled_eval (P : Poly) (n k : ℕ) (x y t : ℤ) :
    (scaled P n k x y).eval t = value P (x*t^n,y*t^k) := by
  rw [scaled,eval_finsetSum,value_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [eval_monomial,weight,pow_add,pow_mul,pow_mul,mul_pow,mul_pow]
  ring

/-- 缩放多项式的 M 次系数是权重层 M 上各项在 (x,y) 处的和。 -/
theorem scaled_coeff (P : Poly) (n k M : ℕ) (x y : ℤ) :
    (scaled P n k x y).coeff M = ∑ e ∈ layer P n k M,
      P.coeff e * (x^(e 0)*y^(e 1)) := by
  rw [scaled,finsetSum_coeff,layer,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun _ _ => coeff_monomial_apply)

/-- 固定纵坐标参数为一，提取出保留横向指数的面多项式。 -/
theorem face_eval₀ (P : Poly) (n k M : ℕ) (x : ℤ) :
    (face P n k M 0).eval x = (scaled P n k x 1).coeff M := by
  simp [face,eval_finsetSum,eval_monomial,scaled_coeff]

/-- 固定横坐标参数为一，提取出保留纵向指数的面多项式。 -/
theorem face_eval₁ (P : Poly) (n k M : ℕ) (x : ℤ) :
    (face P n k M 1).eval x = (scaled P n k 1 x).coeff M := by
  simp [face,eval_finsetSum,eval_monomial,scaled_coeff]

end Conjectures.Goldbach.SectorPacking.Newton
