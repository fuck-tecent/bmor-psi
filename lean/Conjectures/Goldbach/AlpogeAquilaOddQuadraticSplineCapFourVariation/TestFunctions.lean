import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.KernelBounds
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ShiftGram

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def coreConstant (a c z : ℝ) := (normalizer a * principal a c z)^2

theorem principal_pos {a c x : ℝ} (hc : 0 < c) (hx : 0 < x) : 0 < principal a c x :=
  mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hx _)

theorem coreConstant_pos {a c z : ℝ} (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) : 0 < coreConstant a c z :=
  sq_pos_of_pos (mul_pos (normalizer_pos ha) (principal_pos hc hz))

theorem principal_product (a c : ℝ) {z A D : ℝ} (hz : 0 < z) (hA : 0 < A) (hD : 0 < D) :
    (normalizer a*principal a c A)*(normalizer a*principal a c D) =
      coreConstant a c z*(z^2/(A*D))^(1-a) := by
  have hza : 0 < z^(1-a) := Real.rpow_pos_of_pos hz _
  have ha : 0 < A^(1-a) := Real.rpow_pos_of_pos hA _
  have hd : 0 < D^(1-a) := Real.rpow_pos_of_pos hD _
  rw [Real.div_rpow (sq_nonneg _) (mul_nonneg hA.le hD.le), sq z, Real.mul_rpow hz.le hz.le,
    Real.mul_rpow hA.le hD.le]
  simp only [coreConstant,principal,show a-1 = -(1-a) by ring, Real.rpow_neg hA.le,
    Real.rpow_neg hD.le, Real.rpow_neg hz.le]
  field_simp

theorem overlap_geometry {z ω b d A : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hf : A+b ∈ Icc (z-ω) (z+ω)) (hg : A+d ∈ Icc (z-ω) (z+ω))
    (hz : 0 ≤ z-max b d) :
    let D := 2*z-A-b-d
    let m := max b d
    z-m-ω ≤ A ∧ z-m-ω ≤ D ∧ (z-m)^2-ω^2 ≤ A*D ∧ A*D ≤ z^2 := by
  dsimp only
  have hl : 0 ≤ ω := by linarith [hf.1,hf.2]
  have hlb := le_max_left b d
  have hld := le_max_right b d
  have hm : 0 ≤ z-(b+d)/2 := by linarith
  have hv : |A+(b+d)/2-z| ≤ ω := abs_le.mpr ⟨by linarith [hf.1,hg.1],by linarith [hf.2,hg.2]⟩
  have hsq := sq_le_sq₀ (abs_nonneg (A+(b+d)/2-z)) hl |>.mpr hv
  rw [sq_abs] at hsq
  have hpos := sq_le_sq₀ hz hm |>.mpr (show z-max b d ≤ z-(b+d)/2 by linarith)
  have hneg := sq_le_sq₀ hm (show 0 ≤ z by linarith) |>.mpr (show z-(b+d)/2 ≤ z by linarith)
  refine ⟨by linarith [hf.1],by linarith [hf.2,hg.2],?_,?_⟩
  · nlinarith only [hsq,hpos]
  · nlinarith only [hneg,sq_nonneg (A+(b+d)/2-z)]

theorem clip_factor {a c L x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hL : c ≤ L) (hx : L ≤ x) :
    (1-c/L)^a ≤ (1-c/x)^a ∧ (1-c/x)^a ≤ 1 := by
  have pL := hc.trans_le hL
  have px := pL.trans_le hx
  have hl : c/x ≤ c/L := div_le_div_of_nonneg_left hc.le pL hx
  have hv : 0 ≤ 1-c/L := sub_nonneg.mpr ((div_le_one pL).mpr hL)
  have hn : 0 ≤ 1-c/x := by linarith
  exact ⟨Real.rpow_le_rpow hv (by linarith) ha,Real.rpow_le_one hn
    (by linarith [div_nonneg hc.le px.le]) ha⟩

theorem hard_product_lower {a c z A D L : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c)
    (hz : 0 < z) (hL : 3*c ≤ L) (hA : L ≤ A) (hD : L ≤ D) (hAD : A*D ≤ z^2) :
    coreConstant a c z * ((1-c/L)^a)^2 ≤ hardDensity c a A * hardDensity c a D := by
  have pl : 0 < L := by linarith
  have pa := pl.trans_le hA
  have pd := pl.trans_le hD
  let e := (1-c/L)^a
  let P := fun t ↦ normalizer a * principal a c t
  have hE : 0 ≤ e := Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one pl).mpr (by linarith))) _
  have hP {t : ℝ} (ht : 0 < t) : 0 ≤ P t := (mul_pos (normalizer_pos ha) (principal_pos hc ht)).le
  have hu (t : ℝ) (ht : L ≤ t) : P t*e ≤ hardDensity c a t :=
    (mul_le_mul_of_nonneg_left (clip_factor ha.le hc (by linarith) ht).1
      (hP (pl.trans_le ht))).trans (hardDensity_local ha.le hc (hL.trans ht)).1
  have hf : 1 ≤ (z^2/(A*D))^(1-a) := Real.one_le_rpow
    ((one_le_div (mul_pos pa pd)).mpr hAD) (sub_nonneg.mpr ha')
  have he := principal_product a c hz pa pd
  change P A*P D = _ at he
  have hcmp : coreConstant a c z ≤ P A*P D := by
    rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) hf
  calc
    _ ≤ (P A*P D)*e^2 := mul_le_mul_of_nonneg_right hcmp (sq_nonneg _)
    _ = (P A*e)*(P D*e) := by ring
    _ ≤ _ := mul_le_mul (hu A hA) (hu D hD) (mul_nonneg (hP pd) hE) (hardDensity_nonneg hc ha.le _)

theorem hard_product_upper {a c z A D L B : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 < c)
    (hz : 0 < z) (hL : 3*c ≤ L) (hA : L ≤ A) (hD : L ≤ D) (hB : 0 < B) (hAD : B ≤ A*D) :
    hardDensity c a A * hardDensity c a D ≤ coreConstant a c z * (z^2/B)^(1-a) *
      Real.exp (2*rate a*c/(L-c)) := by
  have pl : 0 < L := by linarith
  have pa := pl.trans_le hA
  have pd := pl.trans_le hD
  let P := fun t ↦ normalizer a*principal a c t
  let E := Real.exp (rate a*c/(L-c))
  have hP {t : ℝ} (ht : 0 < t) : 0 ≤ P t := (mul_pos (normalizer_pos ha) (principal_pos hc ht)).le
  have hRate : 0 ≤ rate a := mul_nonneg ha.le (le_trans zero_le_one (le_max_right _ _))
  have pL : 0 < L-c := by linarith
  have hu (t : ℝ) (ht : L ≤ t) : hardDensity c a t ≤ P t*E := by
    have h := (hardDensity_local ha.le hc (hL.trans ht)).2
    have hf := (clip_factor ha.le hc (by linarith) ht).2
    have he : rate a*c/(t-c) ≤ rate a*c/(L-c) :=
      div_le_div_of_nonneg_left (mul_nonneg hRate hc.le) pL (by linarith)
    apply h.trans
    apply mul_le_mul (mul_le_of_le_one_right (hP (pl.trans_le ht)) hf) (Real.exp_le_exp.mpr he)
      (Real.exp_pos _).le (hP (pl.trans_le ht))
  have hr : (z^2/(A*D))^(1-a) ≤ (z^2/B)^(1-a) := Real.rpow_le_rpow
    (div_nonneg (sq_nonneg _) (mul_pos pa pd).le)
    (div_le_div_of_nonneg_left (sq_nonneg _) hB hAD) (sub_nonneg.mpr ha')
  have he := principal_product a c hz pa pd
  change P A*P D = _ at he
  have he2 : E*E = Real.exp (2*rate a*c/(L-c)) := by
    rw [show E*E = Real.exp (rate a*c/(L-c)+rate a*c/(L-c)) from (Real.exp_add _ _).symm]
    congr 1
    ring
  calc
    _ ≤ (P A*E)*(P D*E) := mul_le_mul (hu A hA) (hu D hD) (hardDensity_nonneg hc ha.le _)
        (mul_nonneg (hP pa) (Real.exp_pos _).le)
    _ = (P A*P D)*(E*E) := by ring
    _ ≤ _ := by
      rw [he,he2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (sq_nonneg _)) (Real.exp_pos _).le

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline

def fullSq (f : ℝ → ℝ) := ∫ x, (f x)^2

structure intervalTest (f : ℝ → ℝ) (l r : ℝ) : Prop where
  field : boundedField f
  support : Function.support f ⊆ Icc l r

theorem fullSq_nonneg (f : ℝ → ℝ) : 0 ≤ fullSq f := integral_nonneg fun _ ↦ sq_nonneg _

theorem intervalTest.of_continuous {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : Continuous f) (hs : Function.support f ⊆ Icc l r) : intervalTest f l r := by
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hf.abs.continuousOn
  refine ⟨⟨hf.measurable,|f y|,fun x ↦ ?_⟩,hs⟩
  by_cases hx : x ∈ Icc l r
  · exact (isMaxOn_iff.mp hy) x hx
  · have h : f x = 0 := by by_contra! hh; exact hx (hs hh)
    rw [h,abs_zero]
    exact abs_nonneg _

theorem intervalTest.integrable {f : ℝ → ℝ} {l r : ℝ} (hf : intervalTest f l r) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset hf.support).mp (hf.field.integrable _)

theorem intervalTest.square {f : ℝ → ℝ} {l r : ℝ} (hf : intervalTest f l r) :
    intervalTest (fun x ↦ (f x)^2) l r := by
  refine ⟨hf.field.squared, fun x hx ↦ hf.support ?_⟩
  change f x ≠ 0
  intro hz
  exact hx (by simp [hz])

theorem intervalTest.lp {f : ℝ → ℝ} {l r : ℝ} (hf : intervalTest f l r) : MemLp f 2 :=
  (memLp_two_iff_integrable_sq hf.field.1.aestronglyMeasurable).mpr hf.square.integrable

theorem intervalTest.lone_square {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r) (hf : intervalTest f l r) :
    (∫ x, |f x|)^2 ≤ (r-l)*fullSq f := by
  let μ := volume.restrict (Icc l r)
  have hs : Integrable (fun _ : ℝ ↦ (1:ℝ)^2) μ := integrable_const _
  have ht : Integrable (fun x : ℝ ↦ |f x|^2) μ := hf.field.absField.squared.integrable _
  have h := cauchy_sqrt (f := fun _ : ℝ ↦ (1:ℝ)) (g := fun x ↦ |f x|) measurable_const hf.field.1.abs
    (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun x ↦ abs_nonneg _) hs ht
  have h0 (x : ℝ) (hx : x ∉ Icc l r) : f x = 0 := by by_contra! hh; exact hx (hf.support hh)
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Icc l r)
    (f := fun x ↦ |f x|) (fun x hx ↦ by rw [h0 x hx,abs_zero])
  have he' := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Icc l r)
    (f := fun x ↦ (f x)^2) (fun x hx ↦ by simp [h0 x hx])
  have hb : (∫ x, |f x|) ≤ Real.sqrt (r-l)*Real.sqrt (fullSq f) := by
    simpa [μ,he,he',Measure.real,Real.volume_Icc,sub_nonneg.mpr hlr,fullSq] using h
  have hp := (sq_le_sq₀ (integral_nonneg (fun x ↦ abs_nonneg (f x)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hb
  simpa only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hlr),Real.sq_sqrt (fullSq_nonneg _)] using hp

theorem square_cauchy_real (x y : ℝ) : |x*y| ≤ (x^2+y^2)/2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]

theorem abs_pair_integral {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ x, |f x*g x|) ≤ (fullSq f + fullSq g)/2 := by
  have hsf := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hsg := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hb := integral_mono (hf.integrable_mul hg).abs ((hsf.add hsg).div_const 2)
    (fun x ↦ square_cauchy_real (f x) (g x))
  simpa only [integral_div, Pi.add_apply, Pi.mul_apply, integral_add hsf hsg, fullSq] using hb

theorem abs_corr_bound {f : ℝ → ℝ} (hf : MemLp f 2) (b c : ℝ) :
    (∫ x, |f (x+b)*f (x+c)|) ≤ fullSq f := by
  have h := abs_pair_integral (memLp_translate hf b) (memLp_translate hf c)
  have he (t : ℝ) : fullSq (fun x ↦ f (x+t)) = fullSq f :=
    integral_add_right_eq_self (fun x ↦ (f x)^2) t
  rw [he,he] at h
  linarith

theorem abs_reflect_bound {f : ℝ → ℝ} (hf : MemLp f 2) (R : ℝ) :
    (∫ x, |f x*f (R-x)|) ≤ fullSq f := by
  have hg : MemLp (fun x ↦ f (R-x)) 2 := hf.comp_measurePreserving (volume.measurePreserving_sub_left R)
  have h := abs_pair_integral hf hg
  have he : fullSq (fun x ↦ f (R-x)) = fullSq f :=
    integral_sub_left_eq_self (fun x ↦ (f x)^2) volume R
  rw [he] at h
  linarith

def paired (R : ℝ) (u f : ℝ → ℝ) (b c : ℝ) :=
  ∫ A, u A*u (R-A-b-c)*(f (A+b)*f (A+c))

def plainPair (f : ℝ → ℝ) (b c : ℝ) := ∫ A, f (A+b)*f (A+c)

theorem paired_integrable {u f : ℝ → ℝ} (hu : boundedField u) (hf : MemLp f 2) (R b c : ℝ) :
    Integrable (fun A ↦ u A*u (R-A-b-c)*(f (A+b)*f (A+c))) := by
  obtain ⟨hm,B,hB⟩ := hu
  have hp := integrable_pair_translate hf b c
  apply (hp.norm.const_mul (B^2)).mono'
  · exact (hm.mul (hm.comp (((measurable_const.sub measurable_id).sub measurable_const).sub
      measurable_const))).aestronglyMeasurable.mul hp.aestronglyMeasurable
  · filter_upwards with x
    simp only [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    simpa [sq] using mul_le_mul (hB x) (hB (R-x-b-c)) (abs_nonneg _) ((abs_nonneg (u x)).trans (hB x))

theorem paired_near_error {u f : ℝ → ℝ} (hu : boundedField u) (hf : MemLp f 2)
    (R b c K E : ℝ) (hE : 0 ≤ E)
    (h : ∀ x, f (x+b) ≠ 0 → f (x+c) ≠ 0 → |u x*u (R-x-b-c)-K| ≤ E) :
    |paired R u f b c-K*plainPair f b c| ≤ E*fullSq f := by
  rw [paired,plainPair,← integral_const_mul,← integral_sub (paired_integrable hu hf _ _ _)
    ((integrable_pair_translate hf b c).const_mul K)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, E*|f (x+b)*f (x+c)| := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_pair_translate hf b c).abs.const_mul E)
      filter_upwards with x
      rw [← sub_mul,abs_mul]
      by_cases h₁ : f (x+b) = 0
      · simp [h₁]
      by_cases h₂ : f (x+c) = 0
      · simp [h₂]
      exact mul_le_mul_of_nonneg_right (h x h₁ h₂) (abs_nonneg _)
    _ = E * (∫ x, |f (x+b)*f (x+c)|) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_corr_bound hf _ _) hE

end AquilaSpline

end
end
