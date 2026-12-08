import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
-- Ported from AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LocalPoleIntegrals in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex MeasureTheory Finset Set

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem integral_im_horizontal_pole (ρ : ℂ) (a b t : ℝ) :
    (∫ x in a..b, ((1 : ℂ) / ((x : ℂ) + (t : ℂ)*I - ρ)).im) =
      Real.arctan ((a-ρ.re)/(t-ρ.im)) - Real.arctan ((b-ρ.re)/(t-ρ.im)) := by
  let f (x : ℝ) := (t-ρ.im)/((t-ρ.im)^2 + x^2)
  have he (x : ℝ) : ((1 : ℂ) / ((x : ℂ) + (t : ℂ)*I - ρ)).im = -f (x-ρ.re) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    simp [f]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_right]
  unfold f
  rw [integral_div_sq_add_sq]
  ring

theorem abs_integral_im_horizontal_pole_le (ρ : ℂ) (a b t : ℝ) :
    |∫ x in a..b, ((1 : ℂ) / ((x : ℂ) + (t : ℂ)*I - ρ)).im| ≤ Real.pi := by
  rw [integral_im_horizontal_pole]
  exact (abs_sub ..).trans ((add_le_add
    (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
    (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)).trans_eq (by ring))

theorem continuous_horizontal_pole (ρ : ℂ) (t : ℝ) (h : t ≠ ρ.im) :
    Continuous (fun x : ℝ => (1 : ℂ)/((x : ℂ)+(t : ℂ)*I-ρ)) := by
  have hd : Continuous (fun x : ℝ => (x : ℂ)+(t : ℂ)*I-ρ) :=
    (Complex.continuous_ofReal.add continuous_const).sub continuous_const
  apply continuous_const.div hd
  intro x hx
  apply h
  exact sub_eq_zero.mp (by simpa using congrArg Complex.im hx)

theorem abs_integral_im_horizontal_poles_le {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    (a b t : ℝ) (h : ∀ n ∈ S, t ≠ (ρ n).im) :
    |∫ x in a..b, (∑ n ∈ S, 1/((x : ℂ) + (t : ℂ)*I - ρ n)).im| ≤ Real.pi * S.card := by
  have hi (n : ι) (hn : n ∈ S) : Continuous (fun x : ℝ => ((1 : ℂ) / ((x : ℂ)+(t : ℂ)*I-ρ n)).im) :=
    Complex.continuous_im.comp (continuous_horizontal_pole (ρ n) t (h n hn))
  simp_rw [Complex.im_sum]
  rw [intervalIntegral.integral_finsetSum (fun n hn => (hi n hn).intervalIntegrable a b)]
  calc
    _ ≤ ∑ n ∈ S, |∫ x in a..b, ((1 : ℂ) / ((x : ℂ)+(t : ℂ)*I-ρ n)).im| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _n ∈ S, Real.pi := sum_le_sum (fun n _ => abs_integral_im_horizontal_pole_le (ρ n) a b t)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem abs_displacement_mul_re_horizontal_pole_le (ρ : ℂ) (x t : ℝ) :
    |(x-ρ.re) * ((1 : ℂ) / ((x : ℂ) + (t : ℂ)*I - ρ)).re| ≤ 1 := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  have hr : ((x : ℂ)+(t : ℂ)*I-ρ).re = x-ρ.re := by simp
  have hi : ((x : ℂ)+(t : ℂ)*I-ρ).im = t-ρ.im := by simp
  rw [hr, hi, ← mul_div_assoc, ← sq, ← sq]
  have ha : 0 ≤ (x-ρ.re)^2 + (t-ρ.im)^2 := by positivity
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) ha)]
  rcases ha.eq_or_lt with he | he
  · rw [← he, div_zero]; norm_num
  · exact (div_le_one he).mpr (by linarith [sq_nonneg (t-ρ.im)])

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

end

end

section


noncomputable section

open Complex Finset Set MeasureTheory
open scoped Interval

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

theorem local_pole_integral_bounds {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {c b t M : ℝ} (hcb : c ≤ b) (hc : ∀ n ∈ S, (ρ n).re = c) (ht : ∀ n ∈ S, t ≠ (ρ n).im)
    (f : ℝ → ℂ) (hf : ContinuousOn f (Icc c b))
    (hM : ∀ x ∈ Icc c b, ‖f x - ∑ n ∈ S, 1/((x : ℂ)+(t : ℂ)*I-ρ n)‖ ≤ M) :
    |∫ x in c..b, (f x).im| ≤ M*(b-c) + Real.pi*S.card ∧
      |∫ x in c..b, (x-c)*(f x).re| ≤ ((b-c)*M+S.card)*(b-c) := by
  let P (x : ℝ) := ∑ n ∈ S, 1/((x : ℂ)+(t : ℂ)*I-ρ n)
  have hp : Continuous P := continuous_finsetSum _ (fun n hn => continuous_horizontal_pole (ρ n) t (ht n hn))
  have hδ := sub_nonneg.mpr hcb
  have hi : |∫ x in c..b, (f x).im - (P x).im| ≤ M*(b-c) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := b)
      (C := M) (f := fun x => (f x).im - (P x).im) (fun x hx => by
        rw [uIoc_of_le hcb] at hx
        change |(f x-P x).im| ≤ M
        exact (Complex.abs_im_le_norm _).trans (hM x (Ioc_subset_Icc_self hx)))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hδ] using h
  have hfi : IntervalIntegrable (fun x => (f x).im) volume c b :=
    (Complex.continuous_im.comp_continuousOn hf).intervalIntegrable_of_Icc hcb
  have hpi : IntervalIntegrable (fun x => (P x).im) volume c b :=
    (Complex.continuous_im.comp hp).intervalIntegrable c b
  rw [intervalIntegral.integral_sub hfi hpi] at hi
  constructor
  · have hP := abs_integral_im_horizontal_poles_le S ρ c b t ht
    change |∫ x in c..b, (P x).im| ≤ _ at hP
    have htri := abs_add_le ((∫ x in c..b, (f x).im) - ∫ x in c..b, (P x).im) (∫ x in c..b, (P x).im)
    rw [sub_add_cancel] at htri
    linarith
  · have hbound (x : ℝ) (hx : x ∈ Icc c b) : |(x-c)*(f x).re| ≤ (b-c)*M+S.card := by
      have hx₀ := sub_nonneg.mpr hx.1
      have hres : |(x-c)*(f x-P x).re| ≤ (b-c)*M := by
        rw [abs_mul, abs_of_nonneg hx₀]
        exact mul_le_mul (sub_le_sub_right hx.2 _) ((Complex.abs_re_le_norm _).trans (hM x hx))
          (abs_nonneg _) hδ
      have hpol : |(x-c)*(P x).re| ≤ S.card := by
        dsimp only [P]
        rw [Complex.re_sum, mul_sum]
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        calc
          _ ≤ ∑ _n ∈ S, (1 : ℝ) := sum_le_sum (fun n hn => by
            simpa only [hc n hn] using abs_displacement_mul_re_horizontal_pole_le (ρ n) x t)
          _ = _ := by simp
      rw [show (x-c)*(f x).re = (x-c)*(f x-P x).re + (x-c)*(P x).re by rw [Complex.sub_re]; ring]
      exact (abs_add_le ..).trans (add_le_add hres hpol)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := b)
      (C := (b-c)*M+S.card) (f := fun x => (x-c)*(f x).re) (fun x hx => by
        rw [uIoc_of_le hcb] at hx
        exact hbound x (Ioc_subset_Icc_self hx))
    simpa only [Real.norm_eq_abs, abs_of_nonneg hδ] using h

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

end

end
