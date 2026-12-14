import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.TestFunctions
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Near

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def amp (v : ℝ) : ℝ≥0∞ := ENNReal.ofReal |v|

theorem amp_meas : Measurable amp := ENNReal.measurable_ofReal.comp measurable_abs

theorem amp_mul (x y : ℝ) : amp (x*y) = amp x*amp y := by
  simp only [amp,abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]

theorem amp_add (x y : ℝ) : amp (x+y) ≤ amp x+amp y :=
  (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))

theorem amp_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    amp (∫ x, f x ∂μ) ≤ ∫⁻ x, amp (f x) ∂μ := by
  exact (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ ↦ abs_nonneg _))

theorem amp_mass {f : ℝ → ℝ} (hf : Integrable f) :
    (∫⁻ x, amp (f x)) = ENNReal.ofReal (∫ x, |f x|) :=
  (ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _ ↦ abs_nonneg _)).symm

theorem amp_corr {u : ℝ → ℝ} (hu : MemLp u 2) (t : ℝ) :
    (∫⁻ x, amp (u x)*amp (u (x+t))) ≤ ENNReal.ofReal (fullSq u) := by
  have hi := integrable_pair_translate hu 0 t
  simp only [add_zero] at hi
  have hv := abs_corr_bound hu 0 t
  simp only [add_zero] at hv
  simp_rw [← amp_mul]
  rw [amp_mass hi]
  exact ENNReal.ofReal_le_ofReal hv

theorem shear_core (R : ℝ) {u f : ℝ → ℝ} (hu : Measurable u) (hL : MemLp u 2)
    (hf : Measurable f) (hi : Integrable f) :
    (∫⁻ p : ℝ × ℝ, ∫⁻ A, amp (u A)*amp (u (R-A-p.1-p.2))*(amp (f (A+p.1))*amp (f (A+p.2)))) ≤
      ENNReal.ofReal (fullSq u)*(ENNReal.ofReal (∫ x, |f x|))^2 := by
  let U := amp ∘ u
  let F := amp ∘ f
  have hU : Measurable U := amp_meas.comp hu
  have hF : Measurable F := amp_meas.comp hf
  let P := fun (p : ℝ × ℝ) (A : ℝ) ↦ U A*U (R-A-p.1-p.2)*(F (A+p.1)*F (A+p.2))
  let J := fun (p : ℝ × ℝ) (A : ℝ) ↦ U A*U (A+(R-p.1-p.2))*(F p.1*F p.2)
  have hP : Measurable (Function.uncurry P) := by
    unfold Function.uncurry P
    fun_prop (disch := assumption)
  have hJ : Measurable (Function.uncurry J) := by
    unfold Function.uncurry J
    fun_prop (disch := assumption)
  have htranslate (A : ℝ) : (∫⁻ p, P p A) = ∫⁻ p, J p A := by
    have he (p : ℝ × ℝ) : P p A = J ((A,A)+p) A := by
      dsimp only [P,J,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add]
      rw [show A+(R-(A+p.1)-(A+p.2)) = R-A-p.1-p.2 by ring]
    simp_rw [he]
    exact lintegral_add_left_eq_self (fun p ↦ J p A) (A,A)
  change (∫⁻ p, ∫⁻ A, P p A) ≤ _
  rw [lintegral_lintegral_swap hP.aemeasurable]
  simp_rw [htranslate]
  rw [← lintegral_lintegral_swap hJ.aemeasurable]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (fullSq u)*(F p.1*F p.2) := by
      apply lintegral_mono
      intro p
      have hv := amp_corr hL (R-p.1-p.2)
      change (∫⁻ A, U A*U (A+(R-p.1-p.2))*(F p.1*F p.2)) ≤ _
      rw [lintegral_mul_const _ (by exact hU.mul (hU.comp (measurable_id.add measurable_const)))]
      exact mul_le_mul_left hv _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change _*(∫⁻ p : ℝ × ℝ, F p.1*F p.2 ∂volume.prod volume) = _
      rw [lintegral_prod_mul hF.aemeasurable hF.aemeasurable]
      simp only [F,Function.comp_apply,amp_mass hi,sq]

theorem paired_amp_integral (R : ℝ) {u f : ℝ → ℝ} (hu : boundedField u) (hL : MemLp u 2)
    {l r : ℝ} (hf : intervalTest f l r) :
    (∫⁻ p : ℝ × ℝ, amp (paired R u f p.1 p.2)) ≤
      ENNReal.ofReal (fullSq u)*(ENNReal.ofReal (∫ x, |f x|))^2 := by
  apply le_trans _ (shear_core R hu.1 hL hf.field.1 hf.integrable)
  apply lintegral_mono
  intro p
  simpa only [paired,amp_mul] using (amp_int (paired_integrable hu hf.lp R p.1 p.2))

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def clipHard (R c a : ℝ) := (Icc 0 R).indicator (hardDensity c a)

theorem clipHard_test {R c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : a ≤ 1) :
    intervalTest (clipHard R c a) 0 R := by
  refine ⟨⟨(hardDensity_measurable _ _).indicator measurableSet_Icc,a/c,fun x ↦ ?_⟩,support_indicator_subset ..⟩
  by_cases hx : x ∈ Icc 0 R
  · simp [clipHard, hx, abs_of_nonneg (hardDensity_nonneg hc ha _),hardDensity_uniform hc ha hb]
  · simpa [clipHard,hx] using div_nonneg ha hc.le

theorem clipHard_at {R c a x : ℝ} (hc : 0 < c) (hx : x ≤ R) :
    clipHard R c a x = hardDensity c a x := by
  by_cases hx' : 0 ≤ x
  · simp [clipHard,Set.mem_Icc.mpr ⟨hx',hx⟩]
  · simp [clipHard,Set.notMem_Icc_of_lt (lt_of_not_ge hx'),hardDensity,show ¬c ≤ x by linarith]

theorem clipHard_pair {R c a b d : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d) (f : ℝ → ℝ) :
    paired R (clipHard R c a) f b d = paired R (hardDensity c a) f b d := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ≤ R
  · rw [clipHard_at hc hx]
    by_cases hy : R-x-b-d ≤ R
    · rw [clipHard_at hc hy]
    · have hx₀ : x < c := by linarith
      simp [hardDensity,not_le.mpr hx₀]
  · have hy : R-x-b-d < 0 := by linarith
    have hx' : x ∉ Icc 0 R := fun h ↦ hx h.2
    simp [clipHard,hx',hardDensity,show ¬c ≤ R-x-b-d by linarith]

theorem clipHard_atoms {R c a b d : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d) (f : ℝ → ℝ) :
    withAtoms R (clipHard R c a) f b d = withAtoms R (hardDensity c a) f b d := by
  simp only [withAtoms,clipHard_pair hc hb hd,leftAtom,rightAtom,clipHard_at hc (show R-b-d ≤ R by linarith)]

theorem absLaw_restrict {a c t Q : ℝ} (ht : 0 ≤ t)
    (hQ : ∀ x, t < x → qDensity c a x ≤ Q) :
    (absLaw c a).restrict (Ioi t) ≤ ENNReal.ofReal Q • volume := by
  have hd : (Measure.dirac (0:ℝ)).restrict (Ioi t) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp [Measure.dirac_apply',Set.indicator_of_notMem (show (0:ℝ) ∉ Ioi t from not_lt.mpr ht)]
  rw [absLaw,Measure.restrict_add,hd,zero_add,qLaw,restrict_withDensity measurableSet_Ioi]
  apply le_trans _ (show ENNReal.ofReal Q • volume.restrict (Ioi t) ≤ ENNReal.ofReal Q • volume from
    by intro s; exact mul_le_mul_right (Measure.restrict_le_self (s := Ioi t) s) _)
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact ENNReal.ofReal_le_ofReal (hQ x hx)

theorem farLaw_bound {a c t Q : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (ht : 0 ≤ t)
    (hQ : ∀ x, t < x → qDensity c a x ≤ Q) (H : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in Ioi t ×ˢ Ioi t, H p ∂(absLaw c a).prod (absLaw c a)) ≤
      (ENNReal.ofReal Q)^2*(∫⁻ p, H p) := by
  let : IsFiniteMeasure (absLaw c a) := absLaw_finite hc ha hb
  have he := absLaw_restrict (a := a) (c := c) ht hQ
  rw [← Measure.prod_restrict]
  apply (lintegral_mono' (Measure.prod_mono he he) (fun _ ↦ le_rfl)).trans_eq
  rw [Measure.prod_smul_left,Measure.prod_smul_right,lintegral_smul_measure,lintegral_smul_measure,sq,mul_assoc]
  rfl

theorem farLaw_mass {a c t : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (ht : c ≤ t) :
    (absLaw c a).prod (absLaw c a) (Ioi t ×ˢ Ioi t) =
      ENNReal.ofReal (cumulative (-a) (t/c))^2 := by
  let : IsFiniteMeasure (absLaw c a) := absLaw_finite hc ha hb
  rw [Measure.prod_prod,absLaw_tail (hc.le.trans ht),qLaw_apply hc ha hb measurableSet_Ioi,
    qDensity_tail hc ha hb ht,sq]

theorem farAtoms_volume {R : ℝ} {u f : ℝ → ℝ} {l r M : ℝ} (hu : boundedField u) (hU : MemLp u 2)
    (hM : ∀ x, |u x| ≤ M) (hf : intervalTest f l r) :
    (∫⁻ p : ℝ × ℝ, amp (withAtoms R u f p.1 p.2)) ≤
      (ENNReal.ofReal (fullSq u)+2*ENNReal.ofReal M)*(ENNReal.ofReal (∫ x, |f x|))^2 := by
  let B := ENNReal.ofReal (∫ x, |f x|)
  let C := ENNReal.ofReal M
  let F := fun x ↦ amp (f x)
  have hF : Measurable F := amp_meas.comp hf.field.1
  let G := fun x ↦ F (R-x)
  have hG : Measurable G := hF.comp (measurable_const.sub measurable_id)
  have hGF : (∫⁻ x, G x) = B := (lintegral_sub_left_eq_self (μ := volume) F R).trans (amp_mass hf.integrable)
  have lp : (∫⁻ p : ℝ × ℝ, C*(F p.1*F p.2)) = C*B^2 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change C*(∫⁻ p, F p.1*F p.2 ∂volume.prod volume) = _
    rw [lintegral_prod_mul hF.aemeasurable hF.aemeasurable,sq]
    exact congrArg (C*·) (congrArg₂ (·*·) (amp_mass hf.integrable) (amp_mass hf.integrable))
  have rp : (∫⁻ p : ℝ × ℝ, C*(G p.1*G p.2)) = C*B^2 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change C*(∫⁻ p, G p.1*G p.2 ∂volume.prod volume) = _
    rw [lintegral_prod_mul hG.aemeasurable hG.aemeasurable,hGF,sq]
  let H := fun p : ℝ × ℝ ↦ amp (paired R u f p.1 p.2)
  have hLp : Measurable (fun p : ℝ × ℝ ↦ C*(F p.1*F p.2)) :=
    measurable_const.mul ((hF.comp measurable_fst).mul (hF.comp measurable_snd))
  have hRp : Measurable (fun p : ℝ × ℝ ↦ C*(G p.1*G p.2)) :=
    measurable_const.mul ((hG.comp measurable_fst).mul (hG.comp measurable_snd))
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, H p + C*(F p.1*F p.2) + C*(G p.1*G p.2) := by
      apply lintegral_mono
      intro p
      have hm := ENNReal.ofReal_le_ofReal (hM (R-p.1-p.2))
      change amp (u (R-p.1-p.2)) ≤ C at hm
      apply (amp_add _ _).trans
      apply add_le_add ((amp_add _ _).trans (add_le_add le_rfl ?_)) ?_
      · simp only [leftAtom,amp_mul,mul_assoc]
        exact mul_le_mul_left hm _
      · simp only [rightAtom,amp_mul,mul_assoc]
        rw [mul_comm (G p.1) (G p.2)]
        exact mul_le_mul_left hm _
    _ = (∫⁻ p, H p)+C*B^2+C*B^2 := by rw [lintegral_add_right _ hRp,lintegral_add_right _ hLp,lp,rp]
    _ ≤ _ := by
      have he := paired_amp_integral R hu hU hf
      change (∫⁻ p, H p) ≤ _ at he
      apply (add_le_add (add_le_add he (le_refl (C*B^2))) (le_refl (C*B^2))).trans_eq
      change _ = (ENNReal.ofReal (fullSq u)+2*C)*B^2
      ring

end AquilaSpline

end
end
