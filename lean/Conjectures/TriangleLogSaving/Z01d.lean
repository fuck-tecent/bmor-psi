import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open MeasureTheory Set Complex
open scoped Interval

noncomputable section
namespace BlockEstimate

private def den (t : ℝ) : ℂ := 1/2 + I * t
private def ker (t : ℝ) : ℂ := -I / den t ^ 2

private theorem den_ne (t : ℝ) : den t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [den, Complex.div_re] at e

private theorem den_bound (t : ℝ) : t ≤ ‖den t‖ := by
  have h := Complex.abs_im_le_norm (den t)
  have e : (den t).im = t := by norm_num [den, Complex.div_im]
  rw [e] at h
  exact (le_abs_self t).trans h

private theorem cont : Continuous ker := by
  have hd : Continuous den := by unfold den; fun_prop
  exact (continuous_const : Continuous (fun _ : ℝ => -I)).div (hd.pow 2) (fun t => pow_ne_zero 2 (den_ne t))

private theorem primitive (t : ℝ) : HasDerivAt (fun x => (den x)⁻¹) (ker t) t := by
  have hr : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
    have h := ofRealCLM.hasDerivAt (x := t)
    rw [show ofRealCLM 1 = 1 by simp] at h
    exact h
  have hd : HasDerivAt den I t := by
    have h := (hr.const_mul I).const_add (1/2 : ℂ)
    rw [mul_one] at h
    exact h
  exact hd.inv (den_ne t)

private def term (a : ℝ) (c : ℂ) := (Ici a).indicator (fun t => c * ker t)

private theorem term_int (T U a : ℝ) (c : ℂ) : IntervalIntegrable (term a c) volume T U := by
  have h := (continuous_const.mul cont : Continuous (fun t => c * ker t)).intervalIntegrable T U (μ := volume)
  exact ⟨h.1.indicator measurableSet_Ici,h.2.indicator measurableSet_Ici⟩

private theorem term_eq {T U a : ℝ} (ha : T < a) (hb : a ≤ U) (c : ℂ) :
    (∫ t in T..U, term a c t) = c / den U - c / den a := by
  have e : Ioc T U ∩ Ici a = Icc a U := by
    ext x
    simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨ha.trans_le h.1,h.2⟩,h.1⟩
  unfold term
  rw [intervalIntegral.integral_of_le (ha.le.trans hb),setIntegral_indicator measurableSet_Ici,
    e,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive t) (cont.intervalIntegrable _ _)]
  simp only [mul_sub,div_eq_mul_inv]

variable {n : ℕ}
private def partialSum (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ) (t : ℝ) :=
  ∑ j ∈ s, (Ici (g j)).indicator (fun _ => c j) t

private theorem expand (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ) (t : ℝ) :
    partialSum s g c t * ker t = ∑ j ∈ s, term (g j) (c j) t := by
  unfold partialSum term
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : g j ≤ t <;> simp [Set.indicator, hj]

private theorem integral_eq {T U : ℝ} (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ)
    (h : ∀ j ∈ s, T < g j ∧ g j ≤ U) :
    (∑ j ∈ s, c j / den (g j)) = (∑ j ∈ s, c j) / den U -
      ∫ t in T..U, partialSum s g c t * ker t := by
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun j _ => term_int T U (g j) (c j)),
    Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [term_eq (h j hj).1 (h j hj).2,sub_sub_cancel]

private theorem int_prod (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ) (T U : ℝ) :
    IntervalIntegrable (fun t => partialSum s g c t * ker t) volume T U := by
  simp_rw [expand]
  have h := IntervalIntegrable.sum s (fun j _ => term_int T U (g j) (c j))
  rw [show (∑ j ∈ s, term (g j) (c j)) = (fun t => ∑ j ∈ s, term (g j) (c j) t) by funext t; simp] at h
  exact h

private theorem int_sq (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ)
    {T U : ℝ} (ht : 0 < T) (hu : T < U) :
    IntervalIntegrable (fun t => ‖partialSum s g c t‖^2 / t^2) volume T U := by
  have hm : Measurable (partialSum s g c) := by
    unfold partialSum
    exact Finset.measurable_sum s (fun j _ => measurable_const.indicator measurableSet_Ici)
  have h : IntervalIntegrable (fun t => ‖partialSum s g c t‖^2) volume T U := by
    apply (intervalIntegrable_const (c := (∑ j ∈ s, ‖c j‖)^2)).mono_fun'
      (hm.norm.pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold partialSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    by_cases hj : g j ≤ t <;> simp [Set.indicator,hj]
  simp_rw [div_eq_mul_inv]
  apply h.mul_continuousOn
  rw [uIcc_of_le hu.le]
  exact (continuousOn_id.pow 2).inv₀ (fun t h => pow_ne_zero 2 (ht.trans_le h.1).ne')

private theorem point {T t : ℝ} (ht : 0 < T) (hx : T ≤ t) (z : ℂ) (b : ℝ) (hb : 0 ≤ b) :
    2*T*b * ‖z * ker t‖ ≤ ‖z‖^2 / t^2 + b^2 := by
  have hp := ht.trans_le hx
  have le : T * ‖z * ker t‖ ≤ ‖z‖ / t := by
    rw [ker,norm_mul,norm_div,norm_neg,norm_I,norm_pow,← mul_div_assoc,mul_one,← mul_div_assoc]
    have h := den_bound t
    apply (div_le_div_iff₀ (pow_pos (hp.trans_le h) 2) hp).mpr
    have hm : T*t ≤ ‖den t‖^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm (norm_nonneg z)]
  rw [← div_pow]
  nlinarith [sq_nonneg (‖z‖ / t - b),mul_le_mul_of_nonneg_right le hb]

private theorem integral_bound (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ)
    {T U : ℝ} (ht : 0 < T) (hu : T < U) (hU : U ≤ 2*T) :
    T * ‖∫ t in T..U, partialSum s g c t * ker t‖^2 ≤
      ∫ t in T..U, ‖partialSum s g c t‖^2 / t^2 := by
  let F := fun t => partialSum s g c t * ker t
  let b := ‖∫ t in T..U, F t‖
  have hb : 0 ≤ b := norm_nonneg _
  have hf : IntervalIntegrable F volume T U := int_prod s g c T U
  have hq := int_sq s g c ht hu
  have h := intervalIntegral.integral_mono_on hu.le (hf.norm.const_mul (2*T*b))
    (hq.add (intervalIntegrable_const (c := b^2))) (fun t hx => point ht hx.1 _ b hb)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hq intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at h
  have hl : b ≤ ∫ t in T..U, ‖F t‖ := intervalIntegral.norm_integral_le_integral_norm hu.le
  change T*b^2 ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*T*b by positivity),
    mul_le_mul_of_nonneg_right hU (sq_nonneg b)]

private theorem bound (s : Finset (Fin n)) (g : Fin n → ℝ) (c : Fin n → ℂ)
    {T U : ℝ} (ht : 0 < T) (hu : T < U) (hU : U ≤ 2*T)
    (h : ∀ j ∈ s, T < g j ∧ g j ≤ U) :
    ‖∑ j ∈ s, c j / den (g j)‖^2 ≤ (2/T) * (‖∑ j ∈ s, c j‖^2/T +
      ∫ t in T..U, ‖partialSum s g c t‖^2 / t^2) := by
  rw [integral_eq s g c h]
  let a := ∑ j ∈ s, c j
  let z := ∫ t in T..U, partialSum s g c t * ker t
  have hz := integral_bound s g c ht hu hU
  have ha : ‖a / den U‖ ≤ ‖a‖ / T := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ht (hu.le.trans (den_bound U))
  have hw := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (a / den U) z).trans
    (add_le_add_left ha ‖z‖)) 2
  calc
    _ ≤ 2*((‖a‖ / T)^2 + ‖z‖^2) := by nlinarith only [hw, sq_nonneg (‖a‖ / T - ‖z‖)]
    _ = (2/T)*(‖a‖^2/T + T*‖z‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact add_le_add_right hz _) (by positivity)

end BlockEstimate
open BlockEstimate
theorem Conjectures.TriangleLogSaving.Z01d : (∀ (n : ℕ) (γ : Fin n → ℝ) (u T U : ℝ), 0 < u → 0 < T → T < U → U ≤ 2*T →
 let I := fun t : ℝ => Finset.univ.filter (fun j : Fin n => T < γ j ∧ γ j ≤ t)
 let P := fun t : ℝ => ∑ j ∈ I t, Complex.exp (Complex.I * γ j * Real.log u)
 ‖∑ j ∈ I U, Complex.exp (Complex.I * γ j * Real.log u) / (1/2 + Complex.I * γ j)‖^2 ≤
   (2/T) * (‖P U‖^2/T + ∫ t in T..U, ‖P t‖^2 / t^2)) := by
  intro n γ u T U _ ht hu hU S P
  let c := fun j => Complex.exp (Complex.I * γ j * Real.log u)
  have hs (j) (hj : j ∈ S U) : T < γ j ∧ γ j ≤ U := (Finset.mem_filter.mp hj).2
  have hp (t : ℝ) (ht' : t ≤ U) : partialSum (S U) γ c t = P t := by
    have he : S t = (S U).filter (fun j => γ j ≤ t) := by
      ext j
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => ⟨⟨h.1,h.2.trans ht'⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    change _ = ∑ j ∈ S t, c j
    rw [he,Finset.sum_filter]
    simp [partialSum,Set.indicator]
  have hi : (∫ t in T..U, ‖P t‖^2 / t^2) =
      (∫ t in T..U, ‖partialSum (S U) γ c t‖^2 / t^2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.le]
    intro t h
    dsimp only
    rw [hp t h.2]
  rw [hi]
  exact bound (S U) γ c ht hu hU hs

end
