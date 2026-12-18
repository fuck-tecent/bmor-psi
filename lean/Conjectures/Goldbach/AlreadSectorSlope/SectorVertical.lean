import Conjectures.Goldbach.AlreadSectorSlope.SectorDyadicSparse
import Conjectures.Goldbach.AlreadSectorSlope.SectorSublevel
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-!
# 固定横坐标的多项式与格点计数

把二元整系数多项式的横坐标固定为实数，保留纵坐标作变元。求值与取导数
都与这一步相容。由此可将一元差商估计应用于同一条竖直直线上的格点。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial
open scoped Polynomial

/-- 将整数自变量处的实数评价与整数求值联系起来。 -/
theorem real_value (P : Poly) (x y : ℤ) :
    aeval ![(x:ℝ),(y:ℝ)] P = (value P (x,y):ℝ) := by
  unfold value
  induction P using MvPolynomial.induction_on with
  | C a => simp
  -- 按多项式构造归纳，比较整数代入后嵌入实数与直接实数代入。
  | add p q hp hq => simp only [map_add,hp,hq,Int.cast_add]
  | mul_X p i hp => fin_cases i <;> simp_all [map_mul]

/-- 固定第一变量，得到实系数一元多项式。 -/
noncomputable def vertical (u : ℝ) : Poly →ₐ[ℤ] ℝ[X] :=
  aeval ![Polynomial.C u,Polynomial.X]

/-- 在纵坐标处评价这条限制多项式就得到原多项式值。 -/
theorem vertical_eval (P : Poly) (u v : ℝ) :
    (vertical u P).eval v = aeval ![u,v] P := by
  unfold vertical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  -- 固定横坐标后，纵变量仍按一元多项式变量求值。
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp => fin_cases i <;> simp_all [map_mul]

/-- 限制到竖直线与对第二变量求偏导可交换。 -/
theorem vertical_deriv (P : Poly) (u : ℝ) :
    Polynomial.derivative (vertical u P) = vertical u (pderiv 1 P) := by
  unfold vertical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  -- 乘横变量相当于乘常数，乘纵变量则要用导数乘法法则。
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [Polynomial.derivative_mul,hp,pderiv_X,mul_comm]

/-- 迭代交换律得到任意阶导数的评价公式。 -/
theorem vertical_iterate (P : Poly) (u v : ℝ) (m : ℕ) :
    ((Polynomial.derivative^[m] (vertical u P))).eval v =
      aeval ![u,v] ((pderiv 1)^[m] P) := by
  -- 归纳时允许原多项式变化，便可把一次偏导交换关系反复使用。
  induction m generalizing P with
  | zero => exact vertical_eval P u v
  | succ m ih =>
    rw [Function.iterate_succ_apply,vertical_deriv,Function.iterate_succ_apply (pderiv 1)]
    exact ih _

/-- 上界不超过 B 的正整数至多有 B 个。 -/
theorem positive_card (U : Finset ℤ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ B) : (U.card:ℝ) ≤ B := by
  -- 以实数上界的下取整作为整数区间右端点，左端点零不计入。
  have hu : U ⊆ Finset.Ioc (0:ℤ) ⌊B⌋ := by
    intro u hmem
    exact Finset.mem_Ioc.mpr ⟨(h u hmem).1,Int.le_floor.mpr (h u hmem).2⟩
  have h' := Finset.card_le_card hu
  have hf : 0 ≤ ⌊B⌋ := Int.floor_nonneg.mpr hb
  have hc : (U.card:ℤ) ≤ ⌊B⌋ := by
    rw [Int.card_Ioc,sub_zero] at h'
    omega
  exact le_trans (by exact_mod_cast hc : (U.card:ℝ) ≤ (⌊B⌋:ℝ)) (Int.floor_le B)

/-- 统计同一竖线内出现的纵坐标，使用最小与最大纵坐标来选择差商区间。 -/
theorem vertical_count (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Poly) (T : Finset Pt) (u : ℤ) (L N : ℝ),
      0 < L → 0 ≤ N →
      (∀ z ∈ T, z.1 = u ∧ |(value P z:ℝ)| ≤ N) →
      (∀ z ∈ T, ∀ w ∈ T, ∀ v ∈ Set.Icc (z.2:ℝ) (w.2:ℝ),
        L ≤ |aeval ![(u:ℝ),v] ((pderiv 1)^[m] P)|) →
      (T.card:ℝ) ≤ C*(1 + (N/L)^(1/(m:ℝ))) := by
  obtain ⟨C,hC,h⟩ := sublevel_count m hm
  refine ⟨C,hC,?_⟩
  intro P T u L N hL hN hT hd
  rcases T.eq_empty_or_nonempty with rfl|hpos
  · rw [Finset.card_empty,Nat.cast_zero]
    positivity
  -- 同一竖线上投影到纵坐标是单射，故投影不改变点数。
  let V := T.image Prod.snd
  have hi : Set.InjOn Prod.snd (T:Set Pt) := by
    intro z hz w hw hwz
    exact Prod.ext ((hT z hz).1.trans (hT w hw).1.symm) hwz
  have hc : V.card = T.card := Finset.card_image_of_injOn hi
  have hn : V.Nonempty := hpos.image _
  -- 取实际出现的最小和最大纵坐标，导数下界只需在它们之间成立。
  let a := V.min' hn
  let b := V.max' hn
  have hv (j : ℤ) (hj : j ∈ V) : (u,j) ∈ T := by
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hj
    have ex : x = u := (hT _ hxy).1
    subst x
    exact hxy
  rw [← hc]
  -- 把二元函数及其纵向偏导改写为一元多项式及其迭代导数。
  refine h (vertical u P) a b L N V hL hN ?_ ?_
  · intro j hj
    have h₁ : a ≤ j := Finset.min'_le _ _ hj
    have h₂ : j ≤ b := Finset.le_max' _ _ hj
    refine ⟨⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩,?_⟩
    rw [vertical_eval,real_value]
    exact (hT _ (hv j hj)).2
  · intro v h'
    rw [vertical_iterate]
    exact hd _ (hv a (Finset.min'_mem _ _)) _ (hv b (Finset.max'_mem _ _)) _ h'

/-- 逐条竖线使用上界，并以横坐标的取值范围控制竖线条数。 -/
theorem strip_count (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Poly) (T : Finset Pt) (B L N : ℝ), 0 ≤ B →
      0 < L → 0 ≤ N →
      (∀ z ∈ T, 0 < z.1 ∧ (z.1:ℝ) ≤ B ∧ |(value P z:ℝ)| ≤ N) →
      (∀ z ∈ T, ∀ w ∈ T, z.1 = w.1 → ∀ v ∈ Set.Icc (z.2:ℝ) (w.2:ℝ),
        L ≤ |aeval ![(z.1:ℝ),v] ((pderiv 1)^[m] P)|) →
      (T.card:ℝ) ≤ B*(C*(1 + (N/L)^(1/(m:ℝ)))) := by
  obtain ⟨C,hC,h⟩ := vertical_count m hm
  refine ⟨C,hC,?_⟩
  intro P T B L N hB hL hN hT hd
  -- 先数正的横坐标，得到需要处理的竖线条数。
  let U := T.image Prod.fst
  have hu : (U.card:ℝ) ≤ B := by
    refine positive_card U B hB ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hT z hz).1,(hT z hz).2.1⟩
  -- 每个点只属于一个横坐标分组，逐列相加不会重复计数。
  let V (u : ℤ) := T.filter (fun z => z.1 = u)
  have hsum : T.card = ∑ u ∈ U, (V u).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := U)
      (fun _ hz => Finset.mem_image_of_mem _ hz)
  rw [hsum,Nat.cast_sum]
  refine le_trans (b := ∑ _u ∈ U, C*(1 + (N/L)^(1/(m:ℝ)))) (Finset.sum_le_sum ?_) ?_
  · intro u _
    refine h P (V u) u L N hL hN ?_ ?_
    · intro z hz
      obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
      exact ⟨he,(hT z hz').2.2⟩
    -- 同列两点的横坐标相同，因此可以使用连接两点的整段导数下界。
    · intro z hz w hw v hv
      obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hw',he'⟩ := Finset.mem_filter.mp hw
      rw [← he]
      exact hd z hz' w hw' (he.trans he'.symm) v hv
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

end Conjectures.Goldbach.SectorPacking.Newton
