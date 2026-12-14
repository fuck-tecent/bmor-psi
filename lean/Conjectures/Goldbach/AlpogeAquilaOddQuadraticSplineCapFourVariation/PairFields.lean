import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FarMeasure
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Diagonal

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

structure pairField (H : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (fun p : ℝ × ℝ ↦ H p.1 p.2)
  bound : ∃ C : ℝ, ∀ b d, |H b d| ≤ C

theorem pairField.add {H P : ℝ → ℝ → ℝ} (h : pairField H) (p : pairField P) :
    pairField (fun b d ↦ H b d + P b d) := by
  obtain ⟨A,hA⟩ := h.bound
  obtain ⟨B,hB⟩ := p.bound
  exact ⟨h.meas.add p.meas,A+B,fun b d ↦ (abs_add_le _ _).trans (add_le_add (hA b d) (hB b d))⟩

theorem pairField.scale {H : ℝ → ℝ → ℝ} (h : pairField H) (c : ℝ) : pairField (fun b d ↦ c*H b d) := by
  obtain ⟨A,hA⟩ := h.bound
  refine ⟨measurable_const.mul h.meas,|c| * A,fun b d ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA b d) (abs_nonneg _)

theorem pairField.integrable {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {H : ℝ → ℝ → ℝ}
    (h : pairField H) : Integrable (fun p : ℝ × ℝ ↦ H p.1 p.2) μ := by
  obtain ⟨C,hC⟩ := h.bound
  exact (integrable_const C).mono' h.meas.aestronglyMeasurable (ae_of_all _ (fun p ↦ hC p.1 p.2))

theorem pairField.polarity {H : ℝ → ℝ → ℝ} (h : pairField H) :
    pairField (fun b d ↦ polarity b*polarity d*H b d) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨((polarity_bound.1.comp measurable_fst).mul (polarity_bound.1.comp measurable_snd)).mul h.meas,
    C,fun b d ↦ ?_⟩
  simp only [abs_mul,polarity_abs,one_mul]
  exact hC b d

theorem paired_field {u f : ℝ → ℝ} (hu : boundedField u) (hf : boundedField f) (hL : MemLp f 2) (R : ℝ) :
    pairField (paired R u f) := by
  obtain ⟨C,hC⟩ := hu.2
  constructor
  · have hm : Measurable (fun v : (ℝ × ℝ) × ℝ ↦
        u v.2*u (R-v.2-v.1.1-v.1.2)*(f (v.2+v.1.1)*f (v.2+v.1.2))) := by
      have h₁ := hu.1
      have h₂ := hf.1
      fun_prop (disch := assumption)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · refine ⟨C^2*fullSq f,fun b d ↦ ?_⟩
    have he := paired_near_error hu hL R b d 0 (C^2) (sq_nonneg _) (by
      intro x _ _
      simp only [sub_zero,abs_mul,sq]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))
    simpa only [zero_mul,sub_zero] using he

theorem withAtoms_field {u f : ℝ → ℝ} (hu : boundedField u) (hf : boundedField f) (hL : MemLp f 2) (R : ℝ) :
    pairField (withAtoms R u f) := by
  obtain ⟨C,hC⟩ := hu.2
  obtain ⟨B,hB⟩ := hf.2
  have hP (x y z : ℝ) : |u x*f y*f z| ≤ C*B*B := by
    simp only [abs_mul]
    exact mul_le_mul (mul_le_mul (hC _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))
      (hB _) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hC x)) ((abs_nonneg _).trans (hB y)))
  have hLeft : pairField (leftAtom R u f) := by
    exact ⟨((hu.1.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
      (hf.1.comp measurable_fst)).mul (hf.1.comp measurable_snd),C*B*B,fun _ _ ↦ hP _ _ _⟩
  apply ((paired_field hu hf hL R).add hLeft).add
  exact ⟨((hu.1.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
      (hf.1.comp (measurable_const.sub measurable_snd))).mul (hf.1.comp (measurable_const.sub measurable_fst)),
      C*B*B,fun _ _ ↦ hP _ _ _⟩

theorem plain_field {f : ℝ → ℝ} (hm : Measurable f) (hl : MemLp f 2) : pairField (plainPair f) :=
  ⟨plainPair_measurable hm,_,plainPair_bound hl⟩

theorem signed_error_amp {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    {H P : ℝ → ℝ → ℝ} (hH : pairField H) (hP : pairField P) (K : ℝ) :
    amp (signedDouble (qDensity c a) H-K*signedDouble (qDensity c a) P) ≤
      ∫⁻ p, amp (H p.1 p.2-K*P p.1 p.2) ∂(absLaw c a).prod (absLaw c a) := by
  let μ := absLaw c a
  let : IsFiniteMeasure μ := absLaw_finite hc ha hb
  let φ := fun p : ℝ × ℝ ↦ polarity p.1*polarity p.2
  let F := fun p : ℝ × ℝ ↦ φ p*H p.1 p.2
  let G := fun p : ℝ × ℝ ↦ φ p*P p.1 p.2
  have hi : Integrable F (μ.prod μ) := hH.polarity.integrable
  have hj : Integrable G (μ.prod μ) := hP.polarity.integrable
  rw [← eval_prod_polarity hc ha hb hH.meas hH.bound,← eval_prod_polarity hc ha hb hP.meas hP.bound]
  change amp ((∫ p, F p ∂μ.prod μ)-K*(∫ p, G p ∂μ.prod μ)) ≤ _
  rw [← integral_const_mul,← integral_sub hi (hj.const_mul K)]
  apply (amp_int (hi.sub (hj.const_mul K))).trans_eq
  apply lintegral_congr
  intro p
  change amp (φ p*H p.1 p.2-K*(φ p*P p.1 p.2)) = _
  rw [show φ p*H p.1 p.2-K*(φ p*P p.1 p.2) = φ p*(H p.1 p.2-K*P p.1 p.2) by ring, amp_mul]
  have hh : amp (φ p) = 1 := by simp [amp,φ,abs_mul,polarity_abs]
  rw [hh,one_mul]

theorem doubleAtom_le {q f : ℝ → ℝ} {z ω t Q : ℝ} (hf : intervalTest f (z-ω) (z+ω))
    (ht : t < z-ω) (hQ : 0 ≤ Q) (hq : ∀ x, t < x → |q x| ≤ Q) :
    (∫ x in Ioo 0 (2*z), q x*q (2*z-x)*(f x*f (2*z-x))) ≤ Q^2*fullSq f := by
  let J := fun x ↦ Q^2*|f x*f (2*z-x)|
  have hL := hf.lp
  have hR : MemLp (fun x ↦ f (2*z-x)) 2 := hL.comp_measurePreserving (volume.measurePreserving_sub_left (2*z))
  have hJ : Integrable J := (hL.integrable_mul hR).abs.const_mul _
  have hnn (x : ℝ) : 0 ≤ J x := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  calc
    _ ≤ ∫ x in Ioo 0 (2*z), |q x*q (2*z-x)*(f x*f (2*z-x))| :=
      (le_abs_self _).trans abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioo 0 (2*z), J x := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ abs_nonneg _)) hJ.integrableOn
      filter_upwards with x
      by_cases h : f x*f (2*z-x) = 0
      · change |q x*q (2*z-x)*(f x*f (2*z-x))| ≤ Q^2*|f x*f (2*z-x)|
        rw [h,mul_zero,abs_zero,mul_zero]
      obtain ⟨h1,h2⟩ := And.intro (hf.support (left_ne_zero_of_mul h)) (hf.support (right_ne_zero_of_mul h))
      change |q x*q (2*z-x)*(f x*f (2*z-x))| ≤ Q^2*|f x*f (2*z-x)|
      rw [abs_mul,abs_mul (q x)]
      have hp := mul_le_mul (hq x (ht.trans_le h1.1)) (hq _ (ht.trans_le h2.1)) (abs_nonneg _) hQ
      exact mul_le_mul_of_nonneg_right (by simpa [sq] using hp) (abs_nonneg _)
    _ ≤ ∫ x, J x := setIntegral_le_integral hJ (ae_of_all _ hnn)
    _ ≤ _ := by
      rw [show (∫ x, J x) = Q^2*(∫ x, |f x*f (2*z-x)|) from integral_const_mul _ _]
      exact mul_le_mul_of_nonneg_left (abs_reflect_bound hL _) (sq_nonneg _)

end AquilaSpline
