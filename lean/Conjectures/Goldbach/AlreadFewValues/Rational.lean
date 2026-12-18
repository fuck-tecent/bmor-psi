import Conjectures.Goldbach.AlreadFewValues.Combine

/-!
# 有理系数及下界平移
由常数、加法、乘变量的归纳直接清分母，再将放大后的下界向下取整。
正倍数和固定平移不会合并两个不同的值。
-/
namespace Conjectures.Goldbach.ValueCount
open Conjectures.Goldbach.SectorPacking.Newton
open MvPolynomial Finset

/-- 整格上的有理求值。 -/
noncomputable def rationalValue (p : MvPolynomial (Fin 2) ℚ) (z : Pt) : ℚ :=
  eval ![(z.1:ℚ),(z.2:ℚ)] p

/-- 递归取公分母，同时构造整系数模型。 -/
theorem clear (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (K : ℕ) (F : Poly), 0 < K ∧ ∀ z, (value F z:ℚ) = K*rationalValue p z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den,C a.num,a.den_pos,fun z => ?_⟩
    simp [value,rationalValue,a.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨a,P,ha,ep⟩ := hp
    obtain ⟨b,Q,hb,eq⟩ := hq
    refine ⟨a*b,C (b:ℤ)*P+C (a:ℤ)*Q,Nat.mul_pos ha hb,fun z => ?_⟩
    unfold value rationalValue at *
    rw [map_add,map_mul,map_mul,eval_C,eval_C,Int.cast_add,Int.cast_mul,Int.cast_mul,ep,eq,map_add]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨a,P,ha,ep⟩ := hp
    refine ⟨a,P*X i,ha,fun z => ?_⟩
    unfold value rationalValue at *
    rw [map_mul,Int.cast_mul,ep,map_mul,eval_X,eval_X,mul_assoc]
    fin_cases i <;> rfl

/-- 在整数模型上应用全格计数，按原高度比较两个计数区间。 -/
theorem rational_sparse (p : MvPolynomial (Fin 2) ℚ)
    (h : BddBelow (Set.range (rationalValue p))) :
    ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, r ∈ Set.range (rationalValue p) ∧ |(r:ℝ)| ≤ N) →
      (T.card:ℝ) ≤ C*N / Real.sqrt (Real.log N) := by
  classical
  obtain ⟨b,hb⟩ := h
  obtain ⟨K,F,hK,he⟩ := clear p
  let k := ⌊(K:ℚ)*b⌋
  let G := F - C k
  have eq (z : Pt) : (value G z:ℚ) = (K:ℚ)*rationalValue p z-k := by
    rw [show value G z = value F z-k from by simp [value,G],Int.cast_sub,he]
  have nn (z : Pt) : 0 ≤ value G z := by
    have hl := (Int.floor_le ((K:ℚ)*b)).trans
      (mul_le_mul_of_nonneg_left (hb (Set.mem_range_self z)) (Nat.cast_nonneg K))
    exact_mod_cast (show (0:ℚ) ≤ value G z by rw [eq]; exact sub_nonneg.mpr hl)
  obtain ⟨B,hB,bound⟩ := integral_sparse G nn
  let A := (K:ℝ)+|(k:ℝ)|
  have ha : 1 ≤ A := le_add_of_le_of_nonneg (by exact_mod_cast hK) (abs_nonneg _)
  refine ⟨B*A,fun N hn T ht => ?_⟩
  have hp : 0 < N := by linarith
  have le : N ≤ A*N := le_mul_of_one_le_left hp.le ha
  -- 每个有理值只选取一个原像。
  choose! z hz using fun r hr => (ht r hr).1
  let f := fun r => value G (z r)
  have form (r) (hr : r ∈ T) : (f r:ℚ) = (K:ℚ)*r-k := by
    rw [show f r = value G (z r) from rfl,eq,hz r hr]
  have inj : Set.InjOn f T := by
    intro r hr s hs e
    have hh := form r hr
    rw [e,form s hs] at hh
    exact (mul_left_cancel₀ (by positivity : (K:ℚ) ≠ 0) (sub_left_inj.mp hh)).symm
  have hcount := bound (A*N) (hn.trans le) (T.image f) (by
    intro t ht'
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht'
    refine ⟨⟨z r,rfl⟩,?_⟩
    have er : (f r:ℝ) = K*(r:ℝ)-k := by exact_mod_cast form r hr
    rw [er]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    unfold A
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ht r hr).2 (Nat.cast_nonneg K))
      (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))
  rw [card_image_of_injOn inj,← mul_assoc] at hcount
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (Real.log_pos (by linarith : 1 < N)))).mpr
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.log_le_log hp le))
    (Nat.cast_nonneg T.card)).trans hcount

end Conjectures.Goldbach.ValueCount
