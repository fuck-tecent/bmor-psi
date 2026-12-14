import Mathlib

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

def recipPoly (a e t : ℝ) := a-a^2*t+a^3*t^2-a^4*t^3+e*t^4

def momentPoly (a e s t : ℝ) := a*t+(s*a-a^2)*t^2/2+(a^3-s*a^2)*t^3/3+
  (s*a^3-a^4)*t^4/4+(e-s*a^4)*t^5/5+s*e*t^6/6

theorem recip_poly_upper {d t : ℝ} (hd : 1 < d) (ht : -1 ≤ t) :
    1/(d+t) ≤ recipPoly d⁻¹ (1/(d^4*(d-1))) t := by
  have h₁ : 0 < d+t := by linarith
  have h₂ : 0 < d-1 := by linarith
  have h₃ : 0 < d^4 := pow_pos (lt_trans zero_lt_one hd) _
  have he : 1/(d+t) = d⁻¹-(d⁻¹)^2*t+(d⁻¹)^3*t^2-(d⁻¹)^4*t^3+t^4/(d^4*(d+t)) := by
    field_simp
    ring
  rw [he,recipPoly]
  apply add_le_add le_rfl
  rw [one_div_mul_eq_div]
  have ht₄ : 0 ≤ t^4 := by positivity
  exact div_le_div_of_nonneg_left ht₄ (mul_pos h₃ h₂)
    (mul_le_mul_of_nonneg_left (by linarith) h₃.le)

theorem moment_deriv (a e s t : ℝ) : HasDerivAt (momentPoly a e s) ((1+s*t)*recipPoly a e t) t := by
  let h := hasDerivAt_id t
  have h₁ := h.const_mul a
  have h₂ := ((h.pow 2).const_mul (s*a-a^2)).div_const 2
  have h₃ := ((h.pow 3).const_mul (a^3-s*a^2)).div_const 3
  have h₄ := ((h.pow 4).const_mul (s*a^3-a^4)).div_const 4
  have h₅ := ((h.pow 5).const_mul (e-s*a^4)).div_const 5
  have h₆ := ((h.pow 6).const_mul (s*e)).div_const 6
  convert ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆ using 1
  · rfl
  · simp only [recipPoly,id_eq]; ring

theorem moment_unit (a e s : ℝ) :
    (∫ u in (0:ℝ)..1, (1+s*(2*u-1))*recipPoly a e (2*u-1)) =
      a-s*a^2/3+a^3/3-s*a^4/5+e/5 := by
  let f := fun t ↦ (1+s*t)*recipPoly a e t
  have hi : Continuous f := by unfold f recipPoly; fun_prop
  have hv : (∫ t in (-1:ℝ)..1, f t) = momentPoly a e s 1-momentPoly a e s (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ moment_deriv a e s t) (hi.intervalIntegrable _ _)
  have he := intervalIntegral.smul_integral_comp_mul_sub (a := (0:ℝ)) (b := 1) f 2 1
  norm_num only [smul_eq_mul,mul_zero,mul_one,zero_sub,show (2:ℝ)-1=1 by norm_num] at he
  rw [hv] at he
  have hm : (momentPoly a e s 1-momentPoly a e s (-1))/2 =
      a-s*a^2/3+a^3/3-s*a^4/5+e/5 := by dsimp only [momentPoly]; ring
  change (∫ u in (0:ℝ)..1, f (2*u-1)) = _
  linarith only [he,hm]

def midU (j : ℝ) :=
  let d := 2*j+1
  1/d+1/(3*d^3)+1/(10*j*d^4)

def midV (j : ℝ) :=
  let d := 2*j+1
  1/(3*d^2)+1/(5*d^4)

def hatLeft (j : ℝ) := midU j + midV j

def hatRight (j : ℝ) := midU j - midV j

theorem moment_hat {j s : ℝ} (hj : 0 < j) (hs : s = -1 ∨ s = 1) :
    (∫ v in (0:ℝ)..1, (1+s*(2*v-1))/(2*j+1+(2*v-1))) ≤ midU j-s*midV j := by
  let d := 2*j+1
  let e := 1/(d^4*(d-1))
  have hd : 1 < d := by dsimp [d]; linarith
  have hP : Continuous (fun u : ℝ ↦ (1+s*(2*u-1))*recipPoly d⁻¹ e (2*u-1)) := by unfold recipPoly; fun_prop
  have hD (u : ℝ) (hu : u ∈ Set.uIcc (0:ℝ) 1) : 0 < 2*j+1+(2*u-1) := by
    have hu₀ : 0 ≤ u := (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hu).1
    linarith
  have hI : IntervalIntegrable (fun u : ℝ ↦ (1+s*(2*u-1))/(2*j+1+(2*u-1))) volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u hu ↦ (hD u hu).ne')).intervalIntegrable
  calc
    _ ≤ ∫ u in (0:ℝ)..1, (1+s*(2*u-1))*recipPoly d⁻¹ e (2*u-1) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hI (hP.intervalIntegrable _ _)
      intro u hu
      have hp : 0 ≤ 1+s*(2*u-1) := by rcases hs with rfl|rfl <;> linarith [hu.1,hu.2]
      rw [show (1+s*(2*u-1))/(2*j+1+(2*u-1)) = (1+s*(2*u-1))*(1/(d+(2*u-1))) by dsimp [d]; ring]
      exact mul_le_mul_of_nonneg_left (recip_poly_upper hd (by linarith [hu.1])) hp
    _ = _ := by
      rw [moment_unit]
      unfold midU midV
      dsimp only [e,d]
      field_simp
      ring

theorem left_unit {j : ℝ} (hj : 0 < j) :
    (∫ v in (0:ℝ)..1, (1-v)/(j+v)) ≤ hatLeft j := by
  have h := moment_hat (s := -1) hj (Or.inl rfl)
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro v hv
    have hv₀ : 0 ≤ v := (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hv).1
    dsimp only
    rw [show 2*j+1+(2*v-1) = 2*(j+v) by ring]
    field_simp [show j+v ≠ 0 by linarith]
    ring
  · unfold hatLeft; ring

theorem right_unit {j : ℝ} (hj : 0 < j) :
    (∫ v in (0:ℝ)..1, v/(j+v)) ≤ hatRight j := by
  have h := moment_hat (s := 1) hj (Or.inr rfl)
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro v hv
    have hv₀ : 0 ≤ v := (Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1) ▸ hv).1
    dsimp only
    rw [show 2*j+1+(2*v-1) = 2*(j+v) by ring]
    field_simp [show j+v ≠ 0 by linarith]
    ring
  · unfold hatRight; ring

end Mesh
end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Mesh

theorem unit_cross : (∫ x in (0:ℝ)..1, x*(1-x)) = 1/6 := by
  simp_rw [show ∀ x : ℝ, x*(1-x)=x-x^2 by intro x; ring]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),integral_id,integral_pow]
  norm_num

theorem unit_left : (∫ x in (0:ℝ)..1, 1-x) = 1/2 := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,integral_id]
  norm_num

theorem cell_dilate (F : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (j : ℝ) :
    (∫ x in d*j..d*(j+1), F x/x) = ∫ v in (0:ℝ)..1, F (d*(j+v))/(j+v) := by
  let H := fun x ↦ F x/x
  have hh := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) H d (d*j)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at hh
  rw [show d*(j+1) = d+d*j by ring,← hh,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  change d*(F (d*v+d*j)/(d*v+d*j)) = _
  rw [show d*v+d*j=d*(j+v) by ring,mul_div_assoc',mul_div_mul_left _ _ hd.ne']

theorem cell_first {F : ℝ → ℝ} {d K B : ℝ} (hd : 0 < d) (hF : ∀ x, 0 ≤ F x)
    (h : ∀ v ∈ Icc (0:ℝ) 1, F (d*v) ≤ v*B + K*d^2*v*(1-v)/2) :
    (∫ x in (0:ℝ)..d, F x/x) ≤ B+K*d^2/4 := by
  let C := K*d^2/2
  have hi : IntervalIntegrable (fun v : ℝ ↦ B+C*(1-v)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₁ : (∫ v in (0:ℝ)..1, F (d*v)/v) ≤ ∫ v in (0:ℝ)..1, B+C*(1-v) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    refine integral_mono_of_nonneg ?_ hi.1 ?_
    · exact (ae_restrict_mem measurableSet_Ioc).mono (fun v hv ↦ div_nonneg (hF _) hv.1.le)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
      apply (div_le_iff₀ hv.1).mpr
      apply (h v ⟨hv.1.le,hv.2⟩).trans_eq
      dsimp only [C]
      ring
  have he := cell_dilate F hd 0
  simp only [mul_zero,zero_add,mul_one] at he
  rw [he]
  apply h₁.trans_eq
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun v : ℝ ↦ C*(1-v)) volume 0 1)),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,unit_left]
  dsimp only [C,smul_eq_mul]
  ring

theorem cell_positive {F : ℝ → ℝ} {d j K A B : ℝ} (hd : 0 < d) (hj : 0 < j)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : ∀ x, 0 ≤ F x)
    (h : ∀ v ∈ Icc (0:ℝ) 1, F (d*(j+v)) ≤ (1-v)*A+v*B+K*d^2*v*(1-v)/2) :
    (∫ x in d*j..d*(j+1), F x/x) ≤ hatLeft j*A+hatRight j*B+K*d^2/(12*j) := by
  let L := fun v : ℝ ↦ (1-v)/(j+v)
  let U := fun v : ℝ ↦ v/(j+v)
  let C := K*d^2/(2*j)
  let P := fun v : ℝ ↦ v*(1-v)
  have hn (v : ℝ) (hv : v ∈ uIcc (0:ℝ) 1) : j+v ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hv
    linarith [hv.1]
  have hL : IntervalIntegrable L volume 0 1 := (ContinuousOn.div (by fun_prop) (by fun_prop) hn).intervalIntegrable
  have hU : IntervalIntegrable U volume 0 1 := (ContinuousOn.div (by fun_prop) (by fun_prop) hn).intervalIntegrable
  have hP : IntervalIntegrable P volume 0 1 := by apply Continuous.intervalIntegrable; unfold P; fun_prop
  have hM := ((hL.mul_const A).add (hU.mul_const B)).add (hP.const_mul C)
  rw [cell_dilate F hd]
  calc
    _ ≤ ∫ v in (0:ℝ)..1, L v*A + U v*B + C*P v := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      refine integral_mono_of_nonneg ?_ hM.1 ?_
      · exact (ae_restrict_mem measurableSet_Ioc).mono (fun v hv ↦ div_nonneg (hF _) (by linarith [hv.1]))
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
        have hv₀ : 0 ≤ v := hv.1.le
        have hv₁ : 0 ≤ 1-v := sub_nonneg.mpr hv.2
        have hp : 0 < j+v := by linarith
        have he := div_le_div_of_nonneg_right (h v ⟨hv₀,hv.2⟩) hp.le
        apply he.trans
        change _ ≤ ((1-v)/(j+v))*A + (v/(j+v))*B + C*(v*(1-v))
        rw [add_div,add_div]
        have hk := div_le_div_of_nonneg_left (show 0 ≤ K*d^2*v*(1-v)/2 by positivity) hj (by linarith : j ≤ j+v)
        dsimp only [C]
        have hh : K*d^2/(2*j)*(v*(1-v)) = K*d^2*v*(1-v)/2/j := by field_simp
        rw [hh]
        convert add_le_add (le_refl ((1-v)*A/(j+v) + v*B/(j+v))) hk using 1 <;> ring
    _ ≤ _ := by
      rw [intervalIntegral.integral_add ((hL.mul_const A).add (hU.mul_const B)) (hP.const_mul C),
        intervalIntegral.integral_add (hL.mul_const A) (hU.mul_const B),intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_right (left_unit hj) hA
      have h2 := mul_le_mul_of_nonneg_right (right_unit hj) hB
      change (∫ v in (0:ℝ)..1, L v)*A + (∫ v in (0:ℝ)..1, U v)*B + C*(∫ v in (0:ℝ)..1, v*(1-v)) ≤ _
      rw [unit_cross]
      dsimp only [L,U,C]
      rw [show K*d^2/(2*j)*(1/6) = K*d^2/(12*j) by field_simp; ring]
      exact add_le_add (add_le_add h1 h2) le_rfl

end Mesh
end AquilaSpline

end
end
