import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedSaffariVaughanWindowTransfer

open MeasureTheory Set
open scoped BigOperators
noncomputable section
namespace StepWindowAdditiveTransfer

theorem log_change {g : ℝ → ℝ} (hg : Integrable g) (hp : ∀ x, 0 ≤ g x)
    {Y : ℝ} (hY : 0 < Y) :
    (∫ x in Icc Y (3*Y), g (Real.log x)) ≤ (3*Y)*(∫ u : ℝ, g u) := by
  let J := Icc (Real.log Y) (Real.log (3*Y))
  have h3 : 0 < 3*Y := by positivity
  have im : Real.exp '' J = Icc Y (3*Y) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have h1 := Real.exp_le_exp.mpr hy.1
      have h2 := Real.exp_le_exp.mpr hy.2
      rw [Real.exp_log hY] at h1
      rw [Real.exp_log h3] at h2
      exact ⟨h1,h2⟩
    · intro hx
      have hx' := hY.trans_le hx.1
      exact ⟨Real.log x, ⟨Real.log_le_log hY hx.1,Real.log_le_log hx' hx.2⟩, Real.exp_log hx'⟩
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  have expupper (u : ℝ) (hu : u ∈ J) : Real.exp u ≤ 3*Y := by
    have hh := Real.exp_le_exp.mpr hu.2
    rwa [Real.exp_log h3] at hh
  have pt (u : ℝ) (hu : u ∈ J) :
      |Real.exp u| • g (Real.log (Real.exp u)) ≤ (3*Y)*g u := by
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos _), Real.log_exp]
    exact mul_le_mul_of_nonneg_right (expupper u hu) (hp u)
  have hi : IntegrableOn (fun u => |Real.exp u| • g (Real.log (Real.exp u))) J := by
    apply ((hg.const_mul (3*Y)).integrableOn).mono'
    · have hm : AEStronglyMeasurable (fun u : ℝ => |Real.exp u|) (volume.restrict J) :=
        Real.continuous_exp.abs.measurable.aestronglyMeasurable
      have hn : AEStronglyMeasurable g (volume.restrict J) :=
        hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      simp only [smul_eq_mul, Real.log_exp]
      exact hm.mul hn
    · apply (ae_restrict_iff' (s := J) measurableSet_Icc).mpr
      refine Filter.Eventually.of_forall fun u hu => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        rw [smul_eq_mul, Real.log_exp]; exact mul_nonneg (abs_nonneg _) (hp _))]
      exact pt u hu
  have hbound := setIntegral_mono_on hi ((hg.const_mul (3*Y)).integrableOn) measurableSet_Icc pt
  refine hbound.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (Filter.Eventually.of_forall hp)) h3.le

theorem log_to_additive (f : ℝ → ℂ) (Y h K A B T : ℝ)
    (mf : Measurable f) (hY : 0 < Y) (hh : 0 < h) (hsmall : h ≤ Y)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf : ∀ u, ‖f u‖ ≤ K)
    (hlog : ∀ b ∈ Icc (0 : ℝ) (2*h/Y),
      Integrable (fun u => ‖f (u+b)-f u‖^2) ∧
        (∫ u : ℝ, ‖f (u+b)-f u‖^2) ≤ A*b+B*b^2+T) :
    (∫ x in Icc Y (2*Y), ‖f (Real.log (x+h))-f (Real.log x)‖^2) ≤
      30*Y*(A*(2*h/Y)+B*(2*h/Y)^2+T) := by
  let F := f ∘ Real.log
  let E := 3*Y*(A*(2*h/Y)+B*(2*h/Y)^2+T)
  have hEn : 0 ≤ E := by dsimp [E]; positivity
  have hrel (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (2*h/Y)) :
      (∫ x in Icc Y (3*Y), ‖F (x*(1+v))-F x‖^2) ≤ E := by
    let b := Real.log (1+v)
    have hv0 : 0 ≤ v := hv.1
    have hv1 : 0 < 1+v := by linarith
    have hb0 : 0 ≤ b := Real.log_nonneg (by linarith)
    have hbv : b ≤ v := by
      have h := Real.log_le_sub_one_of_pos hv1
      linarith
    have hbi : b ∈ Icc (0 : ℝ) (2*h/Y) := ⟨hb0,hbv.trans hv.2⟩
    have h₀ := log_change (hlog b hbi).1 (fun _ => sq_nonneg _) hY
    calc
      _ = ∫ x in Icc Y (3*Y), ‖f (Real.log x+b)-f (Real.log x)‖^2 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change ‖f (Real.log (x*(1+v)))-f (Real.log x)‖^2 = _
        rw [Real.log_mul (hY.trans_le hx.1).ne' hv1.ne']
      _ ≤ (3*Y)*(∫ u : ℝ, ‖f (u+b)-f u‖^2) := h₀
      _ ≤ E := by
        refine mul_le_mul_of_nonneg_left ((hlog b hbi).2.trans ?_) (by positivity)
        exact add_le_add_left (add_le_add
          (mul_le_mul_of_nonneg_left hbi.2 hA)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbi.2 2) hB)) _
  have hh' := Conjectures.Goldbach.StepWindowOwnedSaffariVaughanWindowTransfer
    F Y h E K (mf.comp Real.measurable_log) hY hh hsmall hEn hK (fun x => hf _) hrel
  change (∫ x in Icc Y (2*Y), ‖f (Real.log (x+h))-f (Real.log x)‖^2) ≤ 10*E at hh'
  exact hh'.trans_eq (by dsimp [E]; ring)

end StepWindowAdditiveTransfer
end
