import Conjectures.Goldbach.AlreadSectorSlope.SectorEliminate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-!
# 将曲线坐标方程化为一般纤维上可分的方程

在参数的分式域上移除重因子，再两次清除分母。第二次清除产生的因子只依赖于参数，
把它保留在新方程内，保证所有原有整点仍然满足方程，包括分母在该点为零的情形。
-/

namespace Conjectures.Goldbach.SectorPacking

open Polynomial
namespace Elimination

section
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- 无需取首一形式，把分式域系数整体乘上一个非零的环元素即可。 -/
theorem clear (g : K[X]) :
    ∃ (p : R[X]) (a : R), a ≠ 0 ∧ p.map (algebraMap R K) = C (algebraMap R K a) * g := by
  -- 将系数视为非零元局部化中的分数，一次取出能清除全部分母的公共因子。
  obtain ⟨a,ha,hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) g
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors R) g,a,mem_nonZeroDivisors_iff_ne_zero.mp ha,?_⟩
  rw [hg,Algebra.smul_def]
  rfl

/-- 保留旧方程的全部零点，同时让新方程在分式域上可分。 -/
theorem separate [CharZero K] (q : R[X]) (hq : q ≠ 0) :
    ∃ P : R[X], (P.map (algebraMap R K)).Separable ∧
      ∀ φ : R[X] →+* ℤ, φ q = 0 → φ P = 0 := by
  let f := algebraMap R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  have hn : q.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hq
  -- 在分式域上取无重因子部分，使原多项式整除它的某个幂。
  obtain ⟨g,n,hg,_,r,hr⟩ := exists_squarefree_dvd_pow_of_ne_zero hn
  obtain ⟨p,a,ha,hp⟩ := clear (R := R) g
  -- 商多项式也要清分母，才能在原系数环中使用整除关系。
  obtain ⟨t,b,hb,ht⟩ := clear (R := R) r
  -- 若 q 整除 g 的 n 次幂，则清除分母后 q 整除 b p^n。
  have hd : C b * p^n = q * (C a ^ n * t) := by
    apply Polynomial.map_injective f hf
    change p.map f = C (f a) * g at hp
    change t.map f = C (f b) * r at ht
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, hp,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,ht,
      mul_pow,hr]
    ring
  -- 保留第二个分母因子。在分式域上它是单位，特化后却可能为零。
  refine ⟨C b * p,?_,?_⟩
  · have hunit (x : R) (hx : x ≠ 0) : IsUnit (C (f x)) :=
      ((map_ne_zero_iff f hf).mpr hx).isUnit.map C
    rw [Polynomial.map_mul,Polynomial.map_C,hp]
    exact Separable.unit_mul (hunit b hb) (Separable.unit_mul (hunit a ha)
      (PerfectField.separable_iff_squarefree.mpr hg))
  · intro φ he
    -- 将整除等式映到整数环，若分母因子不消失，剩下的幂就必须为零。
    have h := congrArg φ hd
    rw [map_mul,map_pow,map_mul,he,zero_mul] at h
    rw [map_mul]
    rcases mul_eq_zero.mp h with hz|hz
    · rw [hz,zero_mul]
    · rw [eq_zero_of_pow_eq_zero hz,mul_zero]

/-- 清除贝祖等式的分母，得到只含参数的非零右端。 -/
theorem bezout_parameter (p : R[X]) (hs : (p.map (algebraMap R K)).Separable) :
    ∃ (D : R) (U V : R[X]), D ≠ 0 ∧ U*p + V*derivative p = C D := by
  -- 可分性给出多项式及其导数的贝祖等式，两个系数分别清除分母。
  obtain ⟨u,v,he⟩ := hs
  obtain ⟨U,a,ha,hU⟩ := clear (R := R) u
  obtain ⟨V,b,hb,hV⟩ := clear (R := R) v
  refine ⟨a*b,C b*U,C a*V,mul_ne_zero ha hb,?_⟩
  -- 借助嵌入的单射性回到分式域，提出两个分母的乘积后即可套用原等式。
  apply Polynomial.map_injective _ (IsFractionRing.injective R K)
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hU,hV,← derivative_map,
    map_mul]
  calc
    _ = (C (algebraMap R K a) * C (algebraMap R K b)) *
        (u*p.map (algebraMap R K) + v*derivative (p.map (algebraMap R K))) := by ring
    _ = _ := by rw [he,mul_one]

end
end Elimination

/-- 对曲线上的整点，坐标满足以函数值为参数的整系数方程。
在每一个整数根处，对坐标求导的导数值整除固定的非零单变量多项式的对应值。 -/
theorem eliminate_coordinate (F H : MvPolynomial (Fin 2) ℤ) (hH : H ≠ 0) (i : Fin 2) :
    ∃ (P : ℤ[X][X]) (D : ℤ[X]), P ≠ 0 ∧ D ≠ 0 ∧
      (∀ z : Fin 2 → ℤ, MvPolynomial.eval z H = 0 →
        (P.eval (C (z i))).eval (MvPolynomial.eval z F) = 0) ∧
      ∀ T U : ℤ, (P.eval (C U)).eval T = 0 → ((derivative P).eval (C U)).eval T ∣ D.eval T := by
  -- 先把指定坐标作为未知量，再在参数多项式的分式域上去除重因子。
  obtain ⟨q,hq,h⟩ := Elimination.curve_coordinate F H hH i
  have : CharZero (FractionRing (Polynomial ℤ)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial ℤ) _)
  obtain ⟨P,hP,hz⟩ := Elimination.separate (K := FractionRing (Polynomial ℤ)) q hq
  obtain ⟨D,A,B,hD,he⟩ := Elimination.bezout_parameter P hP
  refine ⟨P,D,?_,hD,?_,?_⟩
  · intro e
    exact hP.ne_zero (by rw [e,Polynomial.map_zero])
  · intro z he
    -- 去重时保留了全部整数特化零点，故原曲线上的点仍满足新方程。
    exact hz (evalEvalRingHom (MvPolynomial.eval z F) (z i)) (h z he)
  · intro T U hr
    -- 在整数根处求值，含原方程的项消失，右端就成为导数值的整数倍。
    have h' := congrArg (evalEval T U) he
    change evalEval T U P = 0 at hr
    rw [evalEval_add,evalEval_mul,evalEval_mul,hr,mul_zero,zero_add,evalEval_C] at h'
    exact ⟨evalEval T U B,by rw [← h',mul_comm]⟩

end Conjectures.Goldbach.SectorPacking
