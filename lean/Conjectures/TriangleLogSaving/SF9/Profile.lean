import Conjectures.TriangleLogSaving.SF9.Mellin
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedWeightedMomentPlancherel.Fourier

/- The Fourier isometry on integrable square-integrable functions
   is WeightedMoment84.plancherel. See its credits to cb71e952 and
   the Apache-2.0 ShortProgressionsMeanTheta proof. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
namespace SquareWindow

def line (t : ℝ) : ℂ := 1/2 + (t:ℂ) * Complex.I

lemma line_re (t : ℝ) : (line t).re = 1/2 := by simp [line]

lemma line_im (t : ℝ) : (line t).im = t := by simp [line]

def logSide (f : ℝ → ℂ) (w : ℝ) := Real.exp ((1/2)*w) • f (Real.exp (-w))

def Regular (f : ℝ → ℂ) : Prop := Measurable f ∧ ∃ B : ℝ, 0 ≤ B ∧
  ∀ x : ℝ, 0 < x → ‖f x‖ ≤ B ∧ ‖f x‖ ≤ B*x

lemma logSide_bounds {f : ℝ → ℂ} {B : ℝ}
    (hb : ∀ x : ℝ, 0 < x → ‖f x‖ ≤ B ∧ ‖f x‖ ≤ B*x) (w : ℝ) :
    ‖logSide f w‖ ≤ B * Real.exp ((1/2)*w) ∧
      ‖logSide f w‖ ≤ B * Real.exp ((-(1/2))*w) := by
  obtain ⟨h₀,h₁⟩ := hb _ (Real.exp_pos (-w))
  unfold logSide
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm]
  refine ⟨mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le,?_⟩
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq
  rw [mul_assoc, ← Real.exp_add,show -w+1/2*w = -(1/2)*w by ring]

lemma logSide_mem {f : ℝ → ℂ} (h : Regular f) :
    Integrable (logSide f) ∧ MemLp (logSide f) 2 := by
  obtain ⟨hm,B,hB,hb⟩ := h
  have hmes : Measurable (logSide f) := by unfold logSide; fun_prop
  have hi : Integrable (logSide f) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a:=(0:ℝ))]
    apply IntegrableOn.union
    · exact ((integrableOn_exp_mul_Iic (show (0:ℝ) < 1/2 by norm_num) 0).const_mul B).mono'
        hmes.aestronglyMeasurable (Eventually.of_forall fun w => (logSide_bounds hb w).1)
    · exact ((integrableOn_exp_mul_Ioi (show (-(1/2):ℝ) < 0 by norm_num) 0).const_mul B).mono'
        hmes.aestronglyMeasurable (Eventually.of_forall fun w => (logSide_bounds hb w).2)
  have he (w : ℝ) : ‖logSide f w‖ ≤ B := by
    rcases le_total w 0 with hw | hw
    · exact (logSide_bounds hb w).1.trans (mul_le_of_le_one_right hB
        (Real.exp_le_one_iff.mpr (by linarith)))
    · exact (logSide_bounds hb w).2.trans (mul_le_of_le_one_right hB
        (Real.exp_le_one_iff.mpr (by linarith)))
  refine ⟨hi,(memLp_two_iff_integrable_sq_norm hmes.aestronglyMeasurable).mpr ?_⟩
  simp only [sq]
  exact hi.norm.bdd_mul hmes.norm.aestronglyMeasurable (Eventually.of_forall fun w =>
    by rw [norm_norm]; exact he w)

def spec (f : ℝ → ℂ) (t : ℝ) := mellin f (-(line t))

lemma spec_eq (f : ℝ → ℂ) (t : ℝ) :
    spec f t = 𝓕 (logSide f) (t / (-(2 * Real.pi))) := by
  rw [spec,mellin_eq_fourier,Complex.neg_re,line_re,neg_neg,Complex.neg_im,
    line_im,div_neg_eq_neg_div,neg_div]
  rfl

lemma plancherel {f : ℝ → ℂ} (h : Regular f) :
    Integrable (fun t => ‖spec f t‖^2) ∧
      (∫ w, ‖logSide f w‖^2) ≤ ∫ t, ‖spec f t‖^2 := by
  obtain ⟨hi,hm⟩ := logSide_mem h
  obtain ⟨hs,he⟩ := WeightedMoment84.plancherel hi hm
  simp_rw [spec_eq]
  have hpi := Real.pi_gt_three
  refine ⟨hs.comp_div (by linarith : -(2*Real.pi) ≠ 0),?_⟩
  rw [Measure.integral_comp_div (fun t => ‖𝓕 (logSide f) t‖^2),
    smul_eq_mul,abs_neg,abs_of_pos (by linarith : 0 < 2*Real.pi),he]
  exact le_mul_of_one_le_left (integral_nonneg (fun _ => sq_nonneg _)) (by linarith)


lemma profile_sq (f : ℝ → ℂ) (x : ℝ) (hx : 0 < x) :
    x⁻¹ • ‖logSide f (-Real.log x)‖^2 = ‖f x‖^2 / x^2 := by
  unfold logSide
  rw [neg_neg, Real.exp_log hx,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_pow,← Real.exp_nat_mul]
  rw [show ((2:ℕ):ℝ)*(1/2 * -Real.log x) = -Real.log x by push_cast;ring,
    Real.exp_neg,Real.exp_log hx,smul_eq_mul]
  ring

lemma regular_on {f : ℝ → ℂ} (h : Regular f) (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x => ‖f x‖^2) (Icc a b) := by
  obtain ⟨hm,B,_,hb⟩ := h
  apply IntegrableOn.of_bound (by simp) (hm.norm.pow_const 2).aestronglyMeasurable (B^2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb x (ha.trans_le hx.1)).1 2

lemma profile_window {f : ℝ → ℂ} (h : Regular f) {X : ℝ} (hx : 0 < X) :
    (∫ x in Icc X (3*X), ‖f x‖^2) ≤ (3*X)^2 * ∫ t, ‖spec f t‖^2 := by
  let g := fun w => ‖logSide f (-w)‖^2
  let r := fun x : ℝ => x⁻¹ • g (Real.log x)
  have hi : Integrable g := (logSide_mem h).2.norm.integrable_sq.comp_neg
  have hr : IntegrableOn r (Ioi 0) := (integrableOn_comp_log_Ioi_zero g).mpr hi
  have hn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ r x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
    change 0 ≤ x⁻¹ • ‖logSide f (-Real.log x)‖^2
    rw [profile_sq _ _ hx']
    positivity
  have hs : Icc X (3*X) ⊆ Ioi 0 := fun _ hy => hx.trans_le hy.1
  have hb : (∫ x in Icc X (3*X), r x) ≤ ∫ t, ‖spec f t‖^2 := by
    apply (setIntegral_mono_set hr hn (Eventually.of_forall hs)).trans
    unfold r
    rw [integral_comp_log_Ioi_zero]
    unfold g
    rw [integral_neg_eq_self (fun w => ‖logSide f w‖^2)]
    exact (plancherel h).2
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (regular_on h _ _ hx) ((hr.mono_set hs).const_mul _) measurableSet_Icc
  intro x hx'
  have hx0 := hx.trans_le hx'.1
  unfold r g
  rw [profile_sq _ _ hx0,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  gcongr
  exact hx'.2

end SquareWindow
end
