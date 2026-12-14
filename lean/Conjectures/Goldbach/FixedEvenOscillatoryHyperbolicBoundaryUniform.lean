import Mathlib
open MeasureTheory Set
namespace SesameBoundary

set_option maxHeartbeats 1500000 in
private theorem oscill (Y A : ℝ) (φ : ℝ → ℂ) (hY : 0 < Y) (hA : 0 ≤ A)
    (hf : ContDiff ℝ 1 φ) (hs : ∀ y : ℝ, (y < Y/2 ∨ 2*Y < y) → φ y = 0)
    (hb : ∀ y : ℝ, ‖φ y‖ ≤ A ∧ Y*‖deriv φ y‖ ≤ A) (w : ℝ) :
    let L := ∫ y : ℝ, Complex.exp (Complex.I*(w : ℂ)*(y : ℂ))*φ y/(y : ℂ)
    ‖L‖ ≤ 12*A ∧ |w| *‖L‖ ≤ 60*A/Y := by
  intro L
  let a := Y/4
  let b := 3*Y
  let c := Complex.I*(w:ℂ)
  let f := fun t : ℝ => Complex.exp (c*(t:ℂ))
  let g := fun t : ℝ => φ t / (t:ℂ)
  let g' := fun t : ℝ => (deriv φ t * (t:ℂ) - φ t) / (t:ℂ)^2
  have h : a ≤ b := by unfold a b; linarith
  have ht (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le h] at ht
    exact lt_of_lt_of_le (by unfold a; positivity) ht.1
  have hne (t : ℝ) (hm : t ∈ uIcc a b) : (t:ℂ) ≠ 0 := by exact_mod_cast (ht t hm).ne'
  have hL : L = ∫ y in a..b, f y * g y := by
    rw [intervalIntegral.integral_of_le h, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp [L, f, g, c, mul_div_assoc]
    · intro x hx
      have : x < Y/2 ∨ 2*Y < x := by
        simp only [mem_Ioc, a, b] at hx
        by_contra! h'
        exact hx ⟨by linarith, by linarith⟩
      simp [g,hs x this]
  have nf (t : ℝ) : ‖f t‖ = 1 := by simp [f,c,Complex.norm_exp,Complex.mul_re]
  have u (t : ℝ) (_ : t ∈ uIcc a b) : HasDerivAt f (c*f t) t := by
    simpa [f,mul_comm c] using (((hasDerivAt_id' t).ofReal_comp.const_mul c).cexp)
  have v (t : ℝ) (hm : t ∈ uIcc a b) : HasDerivAt g (g' t) t := by
    simpa [g,g', Pi.div_def] using! ((hf.differentiable one_ne_zero t).hasDerivAt.div
      (hasDerivAt_id' t).ofReal_comp (hne t hm))
  have ic : IntervalIntegrable (fun t => c*f t) volume a b := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have id' : IntervalIntegrable g' volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (((hf.continuous_deriv le_rfl).continuousOn.mul Complex.continuous_ofReal.continuousOn).sub
      hf.continuous.continuousOn).div (Complex.continuous_ofReal.continuousOn.pow 2)
        (fun t hm => pow_ne_zero 2 (hne t hm))
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul v u id' ic
  have ga : g a = 0 := by simp [g,hs a (Or.inl (by unfold a; linarith))]
  have gb : g b = 0 := by simp [g,hs b (Or.inr (by unfold b; linarith))]
  have he : c*L = -(∫ y in a..b, g' y*f y) := by
    rw [hL, ← intervalIntegral.integral_const_mul]
    simp only [ga,gb,zero_mul,sub_zero,zero_sub] at ibp
    rw [← ibp]
    apply intervalIntegral.integral_congr
    intro t _; ring
  have small (t : ℝ) (hm : t ∈ uIoc a b) : 0 < t ∧ Y ≤ 4*t := by
    rw [uIoc_of_le h] at hm
    have k : Y/4 < t := hm.1
    constructor <;> linarith
  constructor
  · rw [hL]
    apply le_trans (b := 4*A/Y*|b-a|)
    · apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hm
      obtain ⟨ht',hl⟩ := small t hm
      rw [norm_mul, nf, one_mul]
      simp only [g,norm_div,Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
      rw [div_le_div_iff₀ ht' hY]
      nlinarith [mul_le_mul_of_nonneg_right (hb t).1 hY.le, mul_le_mul_of_nonneg_left hl hA]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      unfold a b; field_simp; linarith
  · have hn := congrArg norm he
    rw [norm_mul, norm_neg, show ‖c‖ = |w| by simp [c]] at hn
    rw [hn]
    apply le_trans (b := 20*A/Y^2*|b-a|)
    · apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t hm
      obtain ⟨ht',hl⟩ := small t hm
      rw [norm_mul, nf, mul_one]
      simp only [g',norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht']
      apply le_trans (div_le_div_of_nonneg_right (norm_sub_le _ _) (sq_nonneg t))
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',div_le_div_iff₀ (by positivity) (by positivity)]
      have hd := (hb t).2
      nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ Y*t by positivity),
        mul_le_mul_of_nonneg_left hl (show 0 ≤ A*t by positivity),
        mul_le_mul_of_nonneg_right (hb t).1 (sq_nonneg Y),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY.le hl 2) hA]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      unfold a b; field_simp; linarith

private theorem tails (A R : ℝ) (hA : 0 ≤ A) (hR : 1 ≤ R) (G : ℝ → ℂ)
    (hg : Measurable G) (hu : ∀ v, ‖G v‖ ≤ 12*A)
    (ht : ∀ v, R ≤ |v| → ‖G v‖ ≤ 240*A*Real.exp R*Real.exp (-|v|)) :
    Integrable G ∧ (∫ v : ℝ, ‖G v‖) ≤ 504*A*R := by
  let B := 240*A*Real.exp R
  let l := (Iic (-R)).indicator (fun v => B*Real.exp v)
  let r := (Ioi R).indicator (fun v => B*Real.exp (-v))
  let m := (Icc (-R) R).indicator (fun _ => 12*A)
  have il : Integrable l := (integrable_indicator_iff measurableSet_Iic).mpr ((integrableOn_exp_Iic (-R)).const_mul B)
  have ir : Integrable r := (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi R).const_mul B)
  have im : Integrable m :=
    (show IntegrableOn (fun _ : ℝ => 12*A) (Icc (-R) R) volume from integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have h : ∀ᵐ v ∂volume, ‖G v‖ ≤ l v + r v + m v := by
    filter_upwards with v
    have hl : 0 ≤ l v := by unfold l B; simp only [indicator]; split <;> positivity
    have hr : 0 ≤ r v := by unfold r B; simp only [indicator]; split <;> positivity
    have hm : 0 ≤ m v := by unfold m; simp only [indicator]; split <;> positivity
    rcases le_or_gt v (-R) with h₁|h₁
    · have hz : ‖G v‖ ≤ l v := by
        simp only [l, indicator_of_mem (show v ∈ Iic (-R) from h₁)]
        have hv := ht v (by rw [abs_of_nonpos (by linarith : v ≤ 0)]; linarith)
        rw [abs_of_nonpos (by linarith : v ≤ 0),neg_neg] at hv
        exact hv
      linarith
    rcases le_or_gt v R with h₂|h₂
    · have hz : ‖G v‖ ≤ m v := by rw [show m v = 12*A from indicator_of_mem (show v ∈ Icc (-R) R from ⟨h₁.le,h₂⟩) _]; exact hu v
      linarith
    · have hz : ‖G v‖ ≤ r v := by
        simp only [r,indicator_of_mem (show v ∈ Ioi R from h₂)]
        have hv := ht v (by rw [abs_of_nonneg (by linarith : 0 ≤ v)]; linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ v)] at hv
        exact hv
      linarith
  have ii := (il.add ir).add im
  have gi : Integrable G := ii.mono' hg.aestronglyMeasurable h
  refine ⟨gi, (integral_mono_ae gi.norm ii h).trans ?_⟩
  rw [integral_add' (il.add ir) im,integral_add' il ir]
  unfold l r m
  rw [integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Icc,
    integral_const_mul,integral_const_mul,integral_exp_Iic,integral_exp_neg_Ioi,setIntegral_const,
    Real.volume_real_Icc, max_eq_left (by linarith),smul_eq_mul]
  unfold B
  rw [mul_assoc (240*A), ← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith

private theorem lower (v : ℝ) (hv : 1 ≤ |v|) (c : Bool) :
    Real.exp |v| ≤ 4 * |if c then Real.cosh v else Real.sinh v| := by
  have h : 2 ≤ Real.exp |v| := by linarith [Real.exp_one_gt_d9,Real.exp_le_exp.mpr hv]
  have h' : Real.exp (-|v|) ≤ 1 := by simp
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Real.sinh_eq]
    cases le_total 0 v with
    | inl hw =>
      rw [abs_of_nonneg hw] at h h' ⊢
      linarith [le_abs_self ((Real.exp v - Real.exp (-v))/2)]
    | inr hw =>
      rw [abs_of_nonpos hw] at h h' ⊢
      rw [neg_neg] at h'
      linarith [neg_le_abs ((Real.exp v - Real.exp (-v))/2)]
  · simp only [↓reduceIte, ← Real.cosh_abs v, Real.cosh_eq]
    linarith [le_abs_self ((Real.exp |v| + Real.exp (-|v|))/2),Real.exp_pos (-|v|)]
end SesameBoundary

open SesameBoundary


theorem Conjectures.Goldbach.FixedEvenOscillatoryHyperbolicBoundaryUniform : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧
    ∀ (Y A : ℝ) (φ : ℝ → ℂ), 0 < Y → 0 ≤ A → ContDiff ℝ 1 φ →
      (∀ y : ℝ, (y < Y/2 ∨ 2*Y < y) → φ y = 0) →
      (∀ y : ℝ, ‖φ y‖ ≤ A ∧ Y*‖deriv φ y‖ ≤ A) →
      let L := fun w : ℝ => ∫ y : ℝ,
        Complex.exp (Complex.I*(w : ℂ)*(y : ℂ))*φ y/(y : ℂ)
      ∀ (τ ε : ℝ) (c : Bool), |ε| = 1 →
        let G := fun v : ℝ => Complex.exp (2*Complex.I*(τ : ℂ)*(v : ℂ)) *
          L (ε*(if c then Real.cosh v else Real.sinh v))
        MeasureTheory.Integrable G ∧
          (∫ v : ℝ, ‖G v‖) ≤ C*A*(1+|Real.log Y|)) := by
  refine ⟨504, by norm_num, ?_⟩
  intro Y A φ hY hA hf hs hb L τ ε c hε G
  let R := 1+|Real.log Y|
  have hR : 1 ≤ R := by unfold R; simp
  let w := fun v : ℝ => ε*(if c then Real.cosh v else Real.sinh v)
  have hw : Continuous w := by unfold w; cases c <;> simp <;> fun_prop
  have ml : Measurable L := by
    let F (z : ℝ × ℝ) := Complex.exp (Complex.I*(z.1:ℂ)*(z.2:ℂ))*φ z.2/(z.2:ℂ)
    have hφ := hf.continuous
    have hm : Measurable F := by unfold F; fun_prop
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have mg : Measurable G :=
    (show Continuous (fun v : ℝ => Complex.exp (2*Complex.I*(τ:ℂ)*(v:ℂ))) by fun_prop).measurable.mul
      (ml.comp hw.measurable)
  have e (v : ℝ) : ‖G v‖ = ‖L (w v)‖ := by simp [G, w, Complex.norm_exp,Complex.mul_re]
  apply tails A R hA hR G mg
  · intro v; rw [e]; exact (oscill Y A φ hY hA hf hs hb (w v)).1
  intro v hv
  rw [e]
  have h₁ := lower v (hR.trans hv) c
  have h₂ : |w v| * ‖L (w v)‖ ≤ 60*A/Y := (oscill Y A φ hY hA hf hs hb (w v)).2
  have h₃ : Y⁻¹ ≤ Real.exp R := by
    rw [← Real.exp_log hY, ← Real.exp_neg, Real.exp_le_exp]
    unfold R
    linarith [neg_le_abs (Real.log Y)]
  have hu : Real.exp |v| ≤ 4 * |w v| := by simpa only [w,abs_mul,hε,one_mul] using h₁
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [div_eq_mul_inv] at h₂
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (L (w v))),mul_le_mul_of_nonneg_left h₃ hA]
