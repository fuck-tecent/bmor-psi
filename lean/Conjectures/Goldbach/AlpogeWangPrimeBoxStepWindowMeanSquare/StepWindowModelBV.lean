import Mathlib

open MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
namespace StepWindowModelBV

def cellMass (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  ∫ x in ((n : ℝ)-1)..(n : ℝ), f x

theorem cellMass_bound (f : ℝ → ℝ) (n : ℤ) (C : ℝ)
    (h : ∀ x ∈ Ioc ((n : ℝ)-1) (n : ℝ), |f x| ≤ C) :
    |cellMass f n| ≤ C := by
  unfold cellMass
  have hb : (n : ℝ)-1 ≤ (n : ℝ) := by linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := ((n : ℝ)-1)) (b := (n : ℝ)) (f := f) (C := C) (fun x hx => by
      rw [uIoc_of_le hb] at hx
      simpa only [Real.norm_eq_abs] using h x hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)] at hh
  convert hh using 1 <;> ring

theorem cellMass_step (f : ℝ → ℝ) (n : ℤ) (D : ℝ)
    (h₁ : IntervalIntegrable f volume ((n : ℝ)-1) (n : ℝ))
    (h₂ : IntervalIntegrable f volume (n : ℝ) ((n : ℝ)+1))
    (h : ∀ x ∈ Ioc ((n : ℝ)-1) (n : ℝ), |f (x+1)-f x| ≤ D) :
    |cellMass f (n+1)-cellMass f n| ≤ D := by
  have he : (∫ y in ((n : ℝ)-1)..(n : ℝ), f (y+1)) = cellMass f (n+1) := by
    rw [intervalIntegral.integral_comp_add_right, cellMass]
    push_cast
    rw [sub_add_cancel,add_sub_cancel_right]
  have hi : IntervalIntegrable (fun y => f (y+1)) volume ((n : ℝ)-1) (n : ℝ) := by
    have hh := h₂.comp_add_right (1 : ℝ)
    simpa only [add_sub_cancel_right] using hh
  rw [← he, cellMass, ← intervalIntegral.integral_sub hi h₁]
  have hb : (n : ℝ)-1 ≤ (n : ℝ) := by linarith
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := ((n : ℝ)-1)) (b := (n : ℝ)) (f := fun y => f (y+1)-f y) (C := D) (fun x hx => by
      rw [uIoc_of_le hb] at hx
      simpa only [Real.norm_eq_abs] using h x hx)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)] at hh
  convert hh using 1 <;> ring

theorem weighted_tv (ρ : ℤ →₀ ℝ) (w v : ℤ → ℝ) (T Bad : Finset ℤ) (M W C D E : ℝ)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hρ : ∀ n, ρ n = w n*v n)
    (hT : ∀ n, n ∉ T → ρ (n+1) = ρ n)
    (hm : ∀ n ∈ T, |w (n+1)| ≤ M)
    (hw : ∀ n ∈ T, |w (n+1)-w n| ≤ W)
    (hc : ∀ n ∈ T, |v n| ≤ C)
    (hd : ∀ n ∈ T, n ∉ Bad → |v (n+1)-v n| ≤ D)
    (he : ∀ n ∈ T, n ∈ Bad → |v (n+1)-v n| ≤ E) :
    (∑' n : ℤ, |ρ (n+1)-ρ n|) ≤ (T.card : ℝ)*(M*D+W*C)+(Bad.card : ℝ)*M*E := by
  classical
  have hts : (∑' n : ℤ, |ρ (n+1)-ρ n|) = ∑ n ∈ T, |ρ (n+1)-ρ n| := by
    refine tsum_eq_sum fun n hn => ?_
    rw [hT n hn, sub_self, abs_zero]
  rw [hts]
  have hone (n : ℤ) (hn : n ∈ T) :
      |ρ (n+1)-ρ n| ≤ (M*D+W*C) + if n ∈ Bad then M*E else 0 := by
    rw [hρ, hρ, show w (n+1)*v (n+1)-w n*v n =
      w (n+1)*(v (n+1)-v n)+(w (n+1)-w n)*v n by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hb := mul_le_mul (hw n hn) (hc n hn) (abs_nonneg _) hW
    split_ifs with hbad
    · have ha := mul_le_mul (hm n hn) (he n hn hbad) (abs_nonneg _) hM
      nlinarith only [ha,hb,mul_nonneg hM hD]
    · have ha := mul_le_mul (hm n hn) (hd n hn hbad) (abs_nonneg _) hM
      linarith only [ha,hb]
  calc
    _ ≤ ∑ n ∈ T, ((M*D+W*C)+if n ∈ Bad then M*E else 0) := Finset.sum_le_sum hone
    _ = (T.card : ℝ)*(M*D+W*C) + ((T.filter (fun n => n ∈ Bad)).card : ℝ)*(M*E) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hc : ((T.filter (fun n => n ∈ Bad)).card : ℝ) ≤ Bad.card := by
        exact_mod_cast Finset.card_le_card
          (fun n hn => (Finset.mem_filter.mp hn).2 : T.filter (fun n => n ∈ Bad) ⊆ Bad)
      have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hM hE)
      simpa only [mul_assoc] using add_le_add_right hh _

end StepWindowModelBV
end
