import Conjectures.Goldbach.AlreadSectorSlope.SectorSeparable
import Conjectures.Goldbach.AlreadSectorSlope.SectorFoundation
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 有理多项式支在格点双射中不能出现无穷次

若多项式支反复取到整数原像，就会给出恒等的右逆。清去系数的分母后，
同余于一次整数取值的所有充分大的输入都产生扇区中的整数原像。
在原像一侧选取同余的两条平行格点行，单射性将迫使右逆的第二坐标同时为两个常数。
-/

namespace Conjectures.Goldbach.SectorPacking.Curve
open Polynomial Filter

/-- 同余输入上的有理多项式值相差一个整数。 -/
theorem branch_modulus (p : ℚ[X]) :
    ∃ d : ℤ, 0 < d ∧ ∀ a b z : ℤ, d ∣ b-a → p.eval (a:ℚ) = z →
      ∃ w : ℤ, p.eval (b:ℚ) = w := by
  -- 先将有理系数多项式整体放大为整系数形式，模数取放大因子的绝对值。
  obtain ⟨g,m,hm,hg⟩ := Elimination.clear (R := ℤ) p
  have rep (a : ℤ) : ((g.eval a:ℤ):ℚ) = (m:ℚ)*p.eval (a:ℚ) := by
    have h := congrArg (fun q : ℚ[X] => q.eval (a:ℚ)) hg
    simpa using h
  refine ⟨|m|,abs_pos.mpr hm,?_⟩
  intro a b z hd ha
  -- 整系数多项式的值差被输入差整除，除回放大因子后仍得到整数。
  have hv : m ∣ g.eval b - g.eval a :=
    ((abs_dvd _ _).mp hd).trans (sub_dvd_eval_sub b a g)
  obtain ⟨n,hn⟩ := hv
  have h' : ((g.eval b:ℤ):ℚ) - ((g.eval a:ℤ):ℚ) = (m:ℚ)*n := by exact_mod_cast hn
  rw [rep,rep,ha] at h'
  refine ⟨n+z, mul_left_cancel₀ (by exact_mod_cast hm : (m:ℚ) ≠ 0) ?_⟩
  rw [Int.cast_add,mul_add]
  exact sub_eq_iff_eq_add.mp h'

/-- 二元整系数多项式保留两个坐标的共同同余式。 -/
theorem grid_congruence (F : MvPolynomial (Fin 2) ℤ) (x y a b d : ℤ)
    (hx : d ∣ x-a) (hy : d ∣ y-b) :
    d ∣ MvPolynomial.eval ![x,y] F - MvPolynomial.eval ![a,b] F := by
  -- 引入中间点，只改动一个坐标，便可对两段差值分别使用一元整除公式。
  let f := Elimination.coordinates 0 F
  let g := Elimination.coordinates 1 F
  have h₁ : d ∣ evalEval x y f - evalEval a y f :=
    hx.trans (sub_dvd_eval_sub x a (f.eval (C y)))
  have h₂ : d ∣ evalEval y a g - evalEval b a g :=
    hy.trans (sub_dvd_eval_sub y b (g.eval (C a)))
  have e (a b : ℤ) : evalEval a b f = MvPolynomial.eval ![a,b] F :=
    Elimination.coordinates_eval 0 ![a,b] F
  have e' (a b : ℤ) : evalEval b a g = MvPolynomial.eval ![a,b] F :=
    Elimination.coordinates_eval 1 ![a,b] F
  -- 将两种坐标表示都还原为原多项式的求值，相加时中间点的贡献消去。
  rw [e,e] at h₁
  rw [e',e'] at h₂
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

/-- 在整点支上代入 F，得到一元有理多项式。 -/
noncomputable def branch_composition (p q : ℚ[X]) :
    MvPolynomial (Fin 2) ℤ →+* ℚ[X] :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ[X]) ![p,q]

/-- 先代入支再求值，与直接在原先的整数点求值一致。 -/
theorem branch_specialize (p q : ℚ[X]) (F : MvPolynomial (Fin 2) ℤ) (t : ℚ)
    (x y : ℤ) (hp : p.eval t = x) (hq : q.eval t = y) :
    (branch_composition p q F).eval t = MvPolynomial.eval ![x,y] F := by
  -- 用二元多项式环的生成元核对两条求值路径，坐标变量处正好使用支的取值条件。
  have h : (evalRingHom t).comp (branch_composition p q) =
      (Int.castRingHom ℚ).comp (MvPolynomial.eval ![x,y]) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [branch_composition]
    · intro j
      fin_cases j <;> simp [branch_composition,hp,hq]
  exact DFunLike.congr_fun h F

/-- 一个实多项式在趋向无穷的序列上反复非负，就在整条尾部非负。 -/
theorem branch_sign (P : ℝ[X]) {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hp : ∃ᶠ n in atTop, 0 ≤ P.eval (x n)) : ∀ᶠ t : ℝ in atTop, 0 ≤ P.eval t := by
  -- 正次数时函数在正无穷处的符号由首项决定，负首项与反复出现的非负值矛盾。
  by_cases hd : 0 < P.degree
  · rcases le_total 0 P.leadingCoeff with h|h
    · exact (P.tendsto_atTop_of_leadingCoeff_nonneg hd h).eventually_ge_atTop 0
    · obtain ⟨n,hn,hn'⟩ := (hp.and_eventually
        ((P.tendsto_atBot_of_leadingCoeff_nonpos hd h).comp hx |>.eventually_lt_atBot 0)).exists
      exact (not_lt_of_ge hn hn').elim
  -- 次数不超过零时只需一个非负样本，也涵盖零多项式。
  · obtain ⟨n,hn⟩ := hp.exists
    have h := eq_C_of_degree_le_zero (le_of_not_gt hd)
    rw [h,eval_C] at hn
    filter_upwards with z
    rwa [h,eval_C]

/-- 两个多项式在无穷多个互异参数上相等，就是同一个多项式。 -/
theorem branch_frequent_eq (p q : ℚ[X]) (x : ℕ → ℚ) (hx : Function.Injective x)
    (he : ∃ᶠ n in atTop, p.eval (x n) = q.eval (x n)) : p = q := by
  refine p.eq_of_infinite_eval_eq q ?_
  -- 参数映射单射，故无穷多个编号确实给出了无穷多个不同的相等点。
  refine ((Nat.frequently_atTop_iff_infinite.mp he).image hx.injOn).mono ?_
  rintro _ ⟨n,hn,rfl⟩
  exact hn

end Conjectures.Goldbach.SectorPacking.Curve
