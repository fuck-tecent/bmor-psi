import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# 曲线上坐标与多项式值的代数关系

固定横坐标后，把曲线方程看成另一个坐标的一元方程。在添入该方程一个形式根的
商环内，曲线上任意多项式都对系数环代数。最后交换两个变量，得到以函数值为
参数、以指定坐标为未知量的整系数方程。全程无须假设曲线不可约。
-/

namespace Conjectures.Goldbach.SectorPacking.Elimination

open Polynomial

/-- 把选定坐标写成系数环的变量，将另一坐标写成外层多项式的变量。 -/
noncomputable def coordinates (i : Fin 2) : MvPolynomial (Fin 2) ℤ →+* ℤ[X][X] :=
  MvPolynomial.eval₂Hom (C.comp C) (fun j => if i = j then C X else X)

/-- 这个坐标表示与原多变量多项式在每个整点的取值相同。 -/
theorem coordinates_eval (i : Fin 2) (z : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    evalEval (z i) (z (1-i)) (coordinates i p) = MvPolynomial.eval z p := by
  -- 将两次求值视为环同态的复合，只需在常数和两个坐标变量上核对。
  have h : (evalEvalRingHom (z i) (z (1-i))).comp (coordinates i) = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [coordinates]
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [coordinates]
  exact DFunLike.congr_fun h p

/-- 由于整数环无限，保留所有格点取值也就保留多项式的非零性。 -/
theorem coordinates_ne (i : Fin 2) {p : MvPolynomial (Fin 2) ℤ} (hp : p ≠ 0) :
    coordinates i p ≠ 0 := by
  intro h
  apply hp
  -- 若新表示为零，所有整点的原求值也为零。整数环无限，故原多项式只能为零。
  apply MvPolynomial.funext
  intro z
  rw [← coordinates_eval i z,h,evalEval_zero,map_zero]

/-- 交换内外两个变量时，相应交换两个代入值。 -/
theorem swap_eval (p : ℤ[X][X]) (x y : ℤ) :
    evalEval y x (Bivariate.swap p) = evalEval x y p := by
  -- 对外层多项式按单项式归纳，交换变量会将系数的求值与幂次的求值对调。
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,evalEval_add,evalEval_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,Bivariate.swap_C,Bivariate.swap_Y,
      evalEval_mul,evalEval_pow,evalEval_map_C,evalEval_C,eval_X,
      evalEval_mul,evalEval_pow,evalEval_C,evalEval_X]

/-- 利用曲线的形式根，在整数多项式环中消去外层变量。 -/
theorem curve_relation (f h : ℤ[X][X]) (hn : h ≠ 0) :
    ∃ q : ℤ[X][X], q ≠ 0 ∧ ∀ x y : ℤ, evalEval x y h = 0 →
      evalEval x (evalEval x y f) q = 0 := by
  -- 形式根由 h 消去，生成的整个代数中每个元素都有非平凡方程。
  have ha : IsAlgebraic ℤ[X] (AdjoinRoot.root h) :=
    ⟨h,hn,by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]⟩
  -- 商环由形式根单独生成，因而表示函数值的元素也满足一个非零多项式关系。
  have hb : IsAlgebraic ℤ[X] (AdjoinRoot.mk h f) :=
    Algebra.isAlgebraic_adjoin_singleton_iff.mpr ha _ (by
      rw [AdjoinRoot.adjoinRoot_eq_top]
      trivial)
  obtain ⟨q,hq,he⟩ := hb
  refine ⟨q,hq,fun x y hz => ?_⟩
  -- 实际格点给出商环到整数环的同态，将形式恒等式特化为数值等式。
  have hy : eval₂ (evalRingHom x) y h = 0 := by rw [eval₂_evalRingHom,hz]
  have hv := congrArg (AdjoinRoot.lift (evalRingHom x) y hy) he
  rw [aeval_def,hom_eval₂,AdjoinRoot.algebraMap_eq,AdjoinRoot.lift_comp_of,
    AdjoinRoot.lift_mk,eval₂_evalRingHom,map_zero] at hv
  exact hv

/-- 在曲线 H=0 上，为 F 的值和第 i 个坐标构造一个非零整系数关系。 -/
theorem curve_coordinate (F H : MvPolynomial (Fin 2) ℤ) (hH : H ≠ 0) (i : Fin 2) :
    ∃ P : ℤ[X][X], P ≠ 0 ∧ ∀ z : Fin 2 → ℤ, MvPolynomial.eval z H = 0 →
      evalEval (MvPolynomial.eval z F) (z i) P = 0 := by
  -- 先以选定坐标为参数消去另一坐标，得到约束函数值的方程。
  obtain ⟨q,hq,he⟩ := curve_relation (coordinates i F) (coordinates i H) (coordinates_ne i hH)
  -- 交换两层变量后把函数值作为参数，交换映射的单射性保证新方程仍非零。
  refine ⟨Bivariate.swap q,(map_ne_zero_iff _ Bivariate.swap.injective).mpr hq,?_⟩
  intro z hz
  rw [swap_eval,← coordinates_eval i z F]
  exact he _ _ ((coordinates_eval i z H).trans hz)

end Conjectures.Goldbach.SectorPacking.Elimination
