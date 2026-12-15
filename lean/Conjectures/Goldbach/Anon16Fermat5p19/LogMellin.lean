import Conjectures.Goldbach.Anon16Fermat5p19.ClassTheta
import Conjectures.Goldbach.Anon16Fermat5p19.PlaceGamma
import Mathlib.NumberTheory.NumberField.ClassNumber

namespace Fermat519.Mixed
noncomputable section
open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical Real ComplexOrder
variable {K : Type*} [Field K] [NumberField K]

lemma archTerm_nonneg (t : InfinitePlace K → ℝ) (z : K) : 0 ≤ archTerm t z := by
  rw [archTerm, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  exact Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩

lemma idealTheta_one_le (I : Frac K) {t : InfinitePlace K → ℝ} (ht : ∀ v, 0 < t v) :
    1 ≤ idealTheta I t := by
  have h := (idealTheta_sum I ht).le_tsum 0 (fun z _ => archTerm_nonneg t z)
  have h0 : archTerm t (0:K) = 1 := by simp [archTerm]
  rw [← h0]
  exact h

lemma coneTheta_sub_nonneg (I : Frac K) (y : ℝ) (x : logSpace K) :
    0 ≤ coneTheta I y x - 1 :=
  sub_nonneg.mpr (idealTheta_one_le I (scal_pos _ _))

lemma avg_nonneg (f : logSpace K → ℂ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ Angle.avg f := by
  rw [Angle.avg, ← Complex.ofReal_inv, ← Complex.real_smul]
  exact smul_nonneg (inv_nonneg.mpr (Angle.vol_pos K).le) (integral_nonneg hf)

lemma classTheta_sub_nonneg (c : ClassGroup (𝓞 K)) (y : ℝ) :
    0 ≤ classTheta c y - 1 := by
  have h := avg_nonneg _ (coneTheta_sub_nonneg (rep c) y)
  rw [Angle.avg_sub (coneTheta_continuous (rep c) y) continuous_const, Angle.avg_const] at h
  exact h

lemma coe_norm_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (‖z‖ : ℂ) = z := by
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hz
  have e : (z.re : ℂ) = z := Complex.ext rfl hi
  conv_lhs => arg 1; arg 1; rw [← e]
  rw [Complex.norm_of_nonneg hr, e]

lemma exp_kernel_subst (s : ℂ) (f : ℝ → ℂ) :
    (fun r : ℝ => Real.exp r • ((Real.exp r : ℂ)^(s-1) • f (Real.exp r))) =
      fun r : ℝ => Complex.exp (↑r*s) * f (Real.exp r) := by
  funext r
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc, cpow_bump]

theorem mellin_classTheta (c : ClassGroup (𝓞 K)) (s : ℂ) :
    mellin (fun y => classTheta c y - 1) s =
    ∫ r : ℝ, Complex.exp (↑r*s) * (classTheta c (Real.exp r) - 1) := by
  rw [mellin, ← integral_comp_exp, exp_kernel_subst s (fun y => classTheta c y - 1)]

theorem integrable_thetaData {ι : Type*} [Fintype ι]
    (t : Fermat519.Hecke.ThetaData ι) (i : ι) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun r : ℝ => Complex.exp (↑r*s) * (t.θ i (Real.exp r) - 1)) := by
  have hI : MellinConvergent (fun y => t.θ i y - 1) s :=
    ((t.partialPair i).hasMellin hs).1
  rw [← exp_kernel_subst s (fun y => t.θ i y - 1)]
  exact (integrable_comp_exp (fun y : ℝ => (y:ℂ) ^ (s-1) • (t.θ i y - 1))).mpr hI

theorem integrable_classTheta (c : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun r : ℝ => Complex.exp (↑r*s) * (classTheta c (Real.exp r) - 1)) := by
  exact integrable_thetaData (classData K) c hs

theorem coe_norm_classTheta (c : ClassGroup (𝓞 K)) (s : ℂ) (r : ℝ) :
    (‖Complex.exp (↑r*s) * (classTheta c (Real.exp r) - 1)‖:ℂ) =
      Complex.exp (↑r*(s.re:ℂ)) * (classTheta c (Real.exp r) - 1) := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    coe_norm_of_nonneg (classTheta_sub_nonneg c _)]

end
end Fermat519.Mixed
