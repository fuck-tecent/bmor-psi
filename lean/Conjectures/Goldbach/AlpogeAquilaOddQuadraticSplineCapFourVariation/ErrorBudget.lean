import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.PairFields
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NearConstants
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NearMoment
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FarConstants

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def nearBox (T : ℝ) : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 T

def farBox (t : ℝ) : Set (ℝ × ℝ) := Ioi t ×ˢ Ioi t

theorem nearBox_meas (T : ℝ) : MeasurableSet (nearBox T) := measurableSet_Icc.prod measurableSet_Icc

theorem farBox_meas (t : ℝ) : MeasurableSet (farBox t) := measurableSet_Ioi.prod measurableSet_Ioi

def nearCost (c a T A B : ℝ) : ℝ :=
  ∫ p in nearBox T, A+B*max p.1 p.2 ∂(absLaw c a).prod (absLaw c a)

theorem nearCost_nonneg {c a T A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ nearCost c a T A B :=
  integral_nonneg_of_ae ((ae_restrict_mem (μ := (absLaw c a).prod (absLaw c a)) (nearBox_meas T)).mono
    (fun p hp ↦ add_nonneg hA (mul_nonneg hB ((hp.1.1).trans (le_max_left p.1 p.2)))))

theorem nearCost_eq {c a T A B : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (K : ℝ) (hK : 0 ≤ K) :
    (∫⁻ p in nearBox T, ENNReal.ofReal (K*(A+B*max p.1 p.2)) ∂(absLaw c a).prod (absLaw c a)) =
      ENNReal.ofReal (K*nearCost c a T A B) := by
  let μ := absLaw c a
  let : IsFiniteMeasure μ := absLaw_finite hc ha hb
  let ν := (μ.prod μ).restrict (nearBox T)
  let L := fun p : ℝ × ℝ ↦ A+B*max p.1 p.2
  have hm : Measurable L := measurable_const.add (measurable_const.mul (measurable_fst.max measurable_snd))
  have hnn : ∀ᵐ p ∂ν, 0 ≤ L p := (ae_restrict_mem (μ := μ.prod μ) (nearBox_meas T)).mono
    (fun p hp ↦ add_nonneg hA (mul_nonneg hB (hp.1.1.trans (le_max_left p.1 p.2))))
  have hi : Integrable L ν := by
    apply (integrable_const (A+B*T)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := μ.prod μ) (nearBox_meas T),hnn] with p hp h
    rw [Real.norm_eq_abs,abs_of_nonneg h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le hp.1.2 hp.2.2) hB)
  change (∫⁻ p, ENNReal.ofReal (K*L p) ∂ν) = ENNReal.ofReal (K*(∫ p, L p ∂ν))
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (hi.const_mul K)
    (hnn.mono (fun _ h ↦ mul_nonneg hK h))]

theorem absLaw_product_nonneg {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) :
    ∀ᵐ p ∂(absLaw c a).prod (absLaw c a), 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  let : IsFiniteMeasure (absLaw c a) := absLaw_finite hc ha hb
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd))).mpr
  filter_upwards [absLaw_nonneg hc ha hb] with x hx
  exact (absLaw_nonneg hc ha hb).mono (fun _ h ↦ ⟨hx,h⟩)

theorem amp_sub (x y : ℝ) : amp (x-y) ≤ amp x + amp y := by
  simpa only [sub_eq_add_neg,amp,abs_neg] using amp_add x (-y)

theorem cut_majorant {c a z ω T A B : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1)
    (hz : 0 < z) (hω : 0 ≤ ω) (hT : 3*c ≤ z-T-ω)
    (hf : intervalTest f (z-ω) (z+ω)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hErr : ∀ m, 0 ≤ m → m ≤ T → coreError a c z ω T m ≤ A+B*m) :
    let K := coreConstant a c z
    let X := fullSq f
    let μ := (absLaw c a).prod (absLaw c a)
    let H := withAtoms (2*z) (hardDensity c a) f
    amp (signedDouble (qDensity c a) H-K*signedDouble (qDensity c a) (plainPair f)) ≤
      ENNReal.ofReal (K*X*nearCost c a T A B) +
      (∫⁻ p in farBox (T-2*ω), amp (H p.1 p.2) ∂μ) + ENNReal.ofReal (K*X)*μ (farBox (T-2*ω)) := by
  dsimp only
  let μ := (absLaw c a).prod (absLaw c a)
  let H := withAtoms (2*z) (hardDensity c a) f
  let K := coreConstant a c z
  let X := fullSq f
  let N := nearBox T
  let S := farBox (T-2*ω)
  let L := fun p : ℝ × ℝ ↦ ENNReal.ofReal (K*X*(A+B*max p.1 p.2))
  let G := fun p : ℝ × ℝ ↦ amp (H p.1 p.2)
  let Z := ENNReal.ofReal (K*X)
  have hK := (coreConstant_pos ha hc hz).le
  have hX := fullSq_nonneg f
  have hL : Measurable L := ENNReal.measurable_ofReal.comp (measurable_const.mul
    (measurable_const.add (measurable_const.mul (measurable_fst.max measurable_snd))))
  have hH := withAtoms_field (hard_field hc ha.le hb) hf.field hf.lp (2*z)
  have hG : Measurable G := amp_meas.comp hH.meas
  apply (signed_error_amp hc ha hb hH (plain_field hf.field.1 hf.lp) K).trans
  calc
    _ ≤ ∫⁻ p, N.indicator L p + S.indicator G p + S.indicator (fun _ ↦ Z) p ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [absLaw_product_nonneg hc ha hb] with p hp
      by_cases hn : p ∈ N
      · rw [Set.indicator_of_mem hn]
        apply le_trans _ (le_add_right (le_add_right (le_refl (L p))))
        have hm : max p.1 p.2 ≤ T := max_le hn.1.2 hn.2.2
        have hm0 := hp.1.trans (le_max_left p.1 p.2)
        have hnear := paired_core hc ha hb hz hω hT hp.1 hp.2 hm hf
          (add_nonneg hA (mul_nonneg hB hm0)) (hErr _ hm0 hm)
        rw [← withAtoms_near (u := hardDensity c a) hf (by linarith : T < z-ω) hm] at hnear
        apply ENNReal.ofReal_le_ofReal
        change |H p.1 p.2-K*plainPair f p.1 p.2| ≤ K*X*(A+B*max p.1 p.2)
        convert hnear using 1 <;> ring
      · have hm : T < max p.1 p.2 := lt_of_not_ge (fun ht ↦ hn ⟨⟨hp.1,(le_max_left _ _).trans ht⟩,
            ⟨hp.2,(le_max_right _ _).trans ht⟩⟩)
        rw [Set.indicator_of_notMem hn,zero_add]
        by_cases hs : p ∈ S
        · rw [Set.indicator_of_mem hs,Set.indicator_of_mem hs]
          apply (amp_sub _ _).trans
          apply add_le_add le_rfl
          rw [amp_mul]
          change amp K*amp (plainPair f p.1 p.2) ≤ ENNReal.ofReal (K*X)
          rw [ENNReal.ofReal_mul hK]
          have he : amp K = ENNReal.ofReal K := by rw [amp,abs_of_nonneg hK]
          rw [he]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (plainPair_bound hf.lp _ _)) _
        · have h1 := withAtoms_far_off (u := hardDensity c a) hf hm hs
          have h2 := (paired_far_off (u := hardDensity c a) hf hm hs).2
          simp only [Set.indicator_of_notMem hs,h1,h2,mul_zero,sub_zero,amp,abs_zero,ENNReal.ofReal_zero,add_zero,le_refl]
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator (farBox_meas _)),lintegral_add_left (hL.indicator (nearBox_meas _)),
        lintegral_indicator (nearBox_meas _),lintegral_indicator (farBox_meas _),lintegral_indicator (farBox_meas _),setLIntegral_const]
      rw [nearCost_eq hc ha hb hA hB (K*X) (mul_nonneg hK hX)]

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem nearCost_q_bound {c T A B : ℝ} (hc : 0 < c) (hT : c ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    nearCost c (3/4) T A B ≤ 4*A+B*(12*T^(1/4:ℝ)*c^(3/4:ℝ)) := by
  let μ := absLaw c (3/4)
  let ν := μ.prod μ
  let : IsFiniteMeasure μ := absLaw_finite hc (by norm_num) (by norm_num)
  let H := fun p : ℝ × ℝ ↦ max p.1 p.2
  let N := nearBox T
  have hi : Integrable H (ν.restrict N) := by
    apply (integrable_const T).mono' (measurable_fst.max measurable_snd).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := ν) (nearBox_meas T)] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (hp.1.1.trans (le_max_left p.1 p.2))]
    exact max_le hp.1.2 hp.2.2
  have hv : (∫ p in N, H p ∂ν) ≤ 12*T^(1/4:ℝ)*c^(3/4:ℝ) := by
    apply le_trans _ (max_cut_q hc hT)
    rw [← integral_indicator (nearBox_meas T)]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [absLaw_product_nonneg hc (by norm_num : 0 < (3/4:ℝ)) (by norm_num)] with p hp
    change N.indicator H p = if max p.1 p.2 ≤ T then max p.1 p.2 else 0
    by_cases h : max p.1 p.2 ≤ T
    · rw [Set.indicator_of_mem (show p ∈ N from ⟨⟨hp.1,(le_max_left _ _).trans h⟩,
        ⟨hp.2,(le_max_right _ _).trans h⟩⟩),if_pos h]
    · rw [Set.indicator_of_notMem (show p ∉ N from fun hh ↦ h (max_le hh.1.2 hh.2.2)),if_neg h]
  have hm : ν.real univ = 4 := by
    change ((μ.prod μ) univ).toReal = _
    rw [← Set.univ_prod_univ,Measure.prod_prod]
    change ((absLaw c (3/4)) univ*(absLaw c (3/4)) univ).toReal = _
    rw [absLaw_univ hc (by norm_num) (by norm_num)]
    norm_num
  have hm' := measureReal_mono (μ := ν) (subset_univ N)
  change (∫ p in N, A+B*H p ∂ν) ≤ _
  rw [integral_add (integrable_const _) (hi.const_mul B),integral_const_mul,setIntegral_const,smul_eq_mul]
  exact add_le_add (by rw [← hm]; exact mul_le_mul_of_nonneg_right hm' hA) (mul_le_mul_of_nonneg_left hv hB)

theorem far_term_bound {z ω t a c Q : ℝ} {f : ℝ → ℝ}
    (hc : 0 < c) (ha : 0 < a) (hb : a ≤ 1) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (hq : ∀ x, t < x → qDensity c a x ≤ Q) (hf : intervalTest f (z-ω) (z+ω)) :
    (∫⁻ p in farBox t, amp (withAtoms (2*z) (hardDensity c a) f p.1 p.2) ∂(absLaw c a).prod (absLaw c a)) ≤
      ENNReal.ofReal (Q^2*(fullSq (clipHard (2*z) c a)+2*(a/c))*(2*ω)*fullSq f) := by
  let u := clipHard (2*z) c a
  have hu := clipHard_test (R := 2*z) hc ha.le hb
  have hM (x : ℝ) : |u x| ≤ a/c := by
    by_cases hx : x ∈ Icc 0 (2*z)
    · simp only [u,clipHard,Set.indicator_of_mem hx,abs_of_nonneg (hardDensity_nonneg hc ha.le _)]
      exact hardDensity_uniform hc ha.le hb _
    · simpa only [u,clipHard,Set.indicator_of_notMem hx,abs_zero] using div_nonneg ha.le hc.le
  have he : (∫⁻ p in farBox t, amp (withAtoms (2*z) (hardDensity c a) f p.1 p.2) ∂
        (absLaw c a).prod (absLaw c a)) = ∫⁻ p in farBox t, amp (withAtoms (2*z) u f p.1 p.2) ∂
        (absLaw c a).prod (absLaw c a) := by
    apply setLIntegral_congr_fun (farBox_meas t)
    intro p hp
    exact congrArg amp (clipHard_atoms (R := 2*z) (a := a) hc (ht.trans (le_of_lt hp.1)) (ht.trans (le_of_lt hp.2)) f).symm
  have h₁ := farLaw_bound hc ha hb ht hq (fun p ↦ amp (withAtoms (2*z) u f p.1 p.2))
  have h₂ := farAtoms_volume (R := 2*z) hu.field hu.lp hM hf
  have h₃ := hf.lone_square (by linarith)
  have h₄ : (∫ x, |f x|)^2 ≤ 2*ω*fullSq f := by linarith only [h₃]
  have hr : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hU := fullSq_nonneg u
  have hF := fullSq_nonneg f
  have hW : 0 ≤ 2*ω := by positivity
  have hM₀ := div_nonneg ha.le hc.le
  rw [he]
  apply h₁.trans
  apply (mul_le_mul_right h₂ _).trans
  have h₅ : ENNReal.ofReal (∫ x, |f x|)^2 ≤ ENNReal.ofReal (2*ω*fullSq f) := by
    rw [← ENNReal.ofReal_pow hr]
    exact ENNReal.ofReal_le_ofReal h₄
  apply (mul_le_mul_right (mul_le_mul_right h₅ _) _).trans_eq
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) := by norm_num
  rw [← ENNReal.ofReal_pow hQ,h2,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),
    ← ENNReal.ofReal_add hU (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

def remainder (a c z ω T A B Q : ℝ) := coreConstant a c z*nearCost c a T A B +
  coreConstant a c z*cumulative (-a) ((T-2*ω)/c)^2 +
  Q^2*(1+2*ω*(2*(a/c)+fullSq (clipHard (2*z) c a)))

theorem energy_localized {c z ω T A B Q : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (hz : 0 < z) (hω : 0 ≤ ω)
    (hT : 3*c ≤ z-T-ω) (ht : c ≤ T-2*ω) (hQ : 0 ≤ Q)
    (hq : ∀ x, T-2*ω < x → qDensity c (3/4) x ≤ Q) (hf : intervalTest f (z-ω) (z+ω))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hErr : ∀ m, 0 ≤ m → m ≤ T → coreError (3/4) c z ω T m ≤ A+B*m) :
    signedDouble (qDensity c (3/4)) (withAtoms (2*z) (hardDensity c (3/4)) f) +
      (∫ x in Ioo 0 (2*z), qDensity c (3/4) x*qDensity c (3/4) (2*z-x)*(f x*f (2*z-x))) ≤
      coreConstant (3/4) c z*fullSq (spectralValue c f) + remainder (3/4) c z ω T A B Q*fullSq f := by
  let a := (3/4 : ℝ)
  let K := coreConstant a c z
  let X := fullSq f
  let H := withAtoms (2*z) (hardDensity c a) f
  let q := qDensity c a
  let I := signedDouble q H-K*signedDouble q (plainPair f)
  let Y := Q^2*(fullSq (clipHard (2*z) c a)+2*(a/c))*(2*ω)*X
  let G := cumulative (-a) ((T-2*ω)/c)
  let N := nearCost c a T A B
  have ha : 0 < a := by norm_num [a]
  have hb : a ≤ 1 := by norm_num [a]
  have hK : 0 ≤ K := (coreConstant_pos ha hc hz).le
  have hX : 0 ≤ X := fullSq_nonneg f
  have hN : 0 ≤ N := nearCost_nonneg hA hB
  have hG : 0 ≤ G := negative_cumulative_nonneg ha hb _
  have hY : 0 ≤ Y := by
    have hu := fullSq_nonneg (clipHard (2*z) c a)
    dsimp only [Y]
    positivity
  have h := cut_majorant hc ha hb hz hω hT hf hA hB hErr
  dsimp only at h
  have hF := far_term_bound hc ha hb hω (hc.le.trans ht) hQ hq hf
  have h' := h.trans (add_le_add (add_le_add le_rfl hF) le_rfl)
  rw [farBox,farLaw_mass hc ha hb ht] at h'
  change amp I ≤ ENNReal.ofReal (K*X*N)+ENNReal.ofReal Y+ENNReal.ofReal (K*X)*ENNReal.ofReal G^2 at h'
  rw [← ENNReal.ofReal_pow hG,← ENNReal.ofReal_mul (mul_nonneg hK hX),← ENNReal.ofReal_add
    (mul_nonneg (mul_nonneg hK hX) hN) hY,← ENNReal.ofReal_add (by positivity) (by positivity)] at h'
  have hi := (le_abs_self I).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h')
  have he : signedDouble q (plainPair f) = fullSq (spectralValue c f) := by
    rw [signed_diagonal hc ha hb hf.field hf.lp]
    congr 1
    exact funext (signedEval_spectral hc f)
  have hAtom := doubleAtom_le (q := q) hf (by linarith : T-2*ω < z-ω) hQ
    (fun x hx ↦ by rw [abs_of_nonneg (qDensity_nonneg hc ha hb x)]; exact hq x hx)
  dsimp only [I] at hi
  rw [he] at hi
  change signedDouble q H+_ ≤ K*fullSq (spectralValue c f)+_*X
  change signedDouble q H+_ ≤ K*fullSq (spectralValue c f)+
    (K*N + K*G^2 + Q^2*(1+2*ω*(2*(a/c)+fullSq (clipHard (2*z) c a))))*X
  dsimp only [Y] at hi
  linarith only [hi,hAtom]

end AquilaSpline

end
end

section

noncomputable section

namespace AquilaSpline

theorem three_quarters_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^3 ≤ y^4) :
    x^(3/4:ℝ) ≤ y := by
  have hp := quarter_power_le (pow_nonneg hx 3) hy h
  rw [← Real.rpow_natCast x 3,← Real.rpow_mul hx] at hp
  convert hp using 1
  norm_num

theorem neg_three_quarters_bound {x : ℝ} (hx : 1/5 ≤ x) :
    x^(-(3/4):ℝ) ≤ 17/5 := by
  apply (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/5) hx (by norm_num : -(3/4:ℝ) ≤ 0)).trans
  rw [Real.rpow_neg_eq_inv_rpow]
  norm_num
  exact three_quarters_le (by norm_num) (by norm_num) (by norm_num)

theorem far_q_bound {c x w : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hw : w ≤ 21/5000)
    (hx : 11/50-2*w ≤ x) : qDensity c (3/4) x ≤ 13*c^(3/4:ℝ) := by
  have hx' : 0 < x := by linarith
  have hd : (1/5:ℝ) ≤ x-c := by linarith
  have hxg : c < x := by linarith
  have hp := q_first_moment_pt hc hxg
  have hpow := Real.rpow_nonneg hc.le (3/4:ℝ)
  have hb := mul_le_mul_of_nonneg_left (neg_three_quarters_bound hd) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) hpow)
  have h₀ := hp.trans hb
  apply le_of_mul_le_mul_left (a := x) _ hx'
  nlinarith only [h₀,mul_le_mul_of_nonneg_right (show (1/5:ℝ) ≤ x by linarith) hpow,hpow]

theorem far_cumulative_bound {c w : ℝ} (hc : 0 < c) (hw : w ≤ 21/5000) :
    cumulative (-(3/4)) ((11/50-2*w)/c)^2 ≤ 12*(c^(3/4:ℝ))^2 := by
  let d := 11/50-2*w
  have hd : (1/5:ℝ) ≤ d := by dsimp [d]; linarith
  have hdpos : 0 < d := by linarith
  have h := negative_power_bound (by norm_num : (0:ℝ)<3/4) (by norm_num) (div_pos hdpos hc)
  rw [Real.div_rpow hdpos.le hc.le,Real.rpow_neg hc.le,div_inv_eq_mul] at h
  have hu := h.trans (mul_le_mul_of_nonneg_right (neg_three_quarters_bound hd)
    (Real.rpow_nonneg hc.le (3/4)))
  have hsq := (sq_le_sq₀ (negative_cumulative_nonneg (by norm_num : (0:ℝ)<3/4) (by norm_num) _)
    (by positivity)).mpr hu
  change cumulative (-(3/4)) (d/c)^2 ≤ _
  nlinarith only [hsq,sq_nonneg (c^(3/4:ℝ))]

theorem core_scale_floor {c z : ℝ} (hc : 0 < c) (hz : 0 < z) (hz' : z ≤ 1) :
    (1/4:ℝ) ≤ coreConstant (3/4) c z*(c^(3/4:ℝ))^2 := by
  have hr : 1 ≤ z^((3/4:ℝ)-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz hz' (by norm_num)
  have hM : (1/2:ℝ) ≤ normalizer (3/4) := (by norm_num : (1/2:ℝ) ≤ 52/100).trans KernelCert.lower_normalizer_a
  have ha : (1/2:ℝ) ≤ normalizer (3/4)*z^((3/4:ℝ)-1) :=
    hM.trans (le_mul_of_one_le_right (normalizer_pos (by norm_num)).le hr)
  have hh := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) ((by norm_num : (0:ℝ)≤1/2).trans ha)).mpr ha
  rw [coreConstant,principal,Real.rpow_neg hc.le]
  have hne := (Real.rpow_pos_of_pos hc (3/4:ℝ)).ne'
  calc
    _ = (1/2:ℝ)^2 := by norm_num
    _ ≤ _ := hh
    _ = _ := by field_simp

theorem local_scalar_budget {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) :
    4*(1/2500+(17/2)*c)+(8/5)*(12*(11/50:ℝ)^(1/4:ℝ)*c^(3/4:ℝ))+
       19*(c^(3/4:ℝ))^2 ≤ Fit.localError c := by
  let v := c^(3/4:ℝ)
  have hv : 0 ≤ v := Real.rpow_nonneg hc.le _
  have h1 : c^(1/4:ℝ) ≤ 9/50 :=
    quarter_power_le hc.le (by norm_num) (hc'.trans (by norm_num))
  have h2 : v ≤ 6/1000 := three_quarters_le hc.le (by norm_num)
    ((pow_le_pow_left₀ hc.le hc' 3).trans (by norm_num))
  have hm : (11/50:ℝ)^(1/4:ℝ) ≤ 69/100 := quarter_power_le (by norm_num) (by norm_num) (by norm_num)
  have he : v*c^(1/4:ℝ) = c := by
    dsimp [v]
    rw [← Real.rpow_add hc]
    norm_num
  have hh := mul_le_mul_of_nonneg_left h1 hv
  rw [he] at hh
  have hs := mul_le_mul_of_nonneg_left h2 hv
  have ht := mul_le_mul_of_nonneg_right hm hv
  change 4*(1/2500+(17/2)*c)+(8/5)*(12*(11/50:ℝ)^(1/4:ℝ)*v)+19*v^2 ≤ 1/500+20*v
  nlinarith only [hh,hs,ht,hv]

end AquilaSpline

end
end

section

noncomputable section

namespace AquilaSpline

theorem far_bracket_bound {c z w : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hz : 0 < z)
    (hz' : z ≤ 1/2) (hw : 0 ≤ w) (hw' : w ≤ 21/5000) :
    1+2*w*(2*((3/4)/c)+fullSq (clipHard (2*z) c (3/4))) ≤ coreConstant (3/4) c z/25 := by
  let v := c^(3/4:ℝ)
  let U := fullSq (clipHard (2*z) c (3/4))
  let M := normalizer (3/4)
  let K := coreConstant (3/4) c z
  have hv : 0 < v := Real.rpow_pos_of_pos hc _
  have hU : 0 ≤ U := fullSq_nonneg _
  have hM : 0 ≤ M := (normalizer_pos (by norm_num)).le
  have hM' : M ≤ 5332/10000 := KernelCert.upper_normalizer_a
  have hMs := (sq_le_sq₀ hM (by norm_num : (0:ℝ) ≤ 5332/10000)).mpr hM'
  have hvpow : v^2 = c^(3/2:ℝ) := by rw [pos_square_power hc.le]; norm_num
  have hcroot : v^2/c = c^(1/2:ℝ) := by
    rw [hvpow,show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add hc,Real.rpow_one,
      mul_div_cancel_right₀ _ hc.ne']
  have hrec : c^(-(3/2):ℝ)*v^2 = 1 := by
    rw [hvpow,Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']
  have hroot : c^(1/2:ℝ) ≤ 1/25 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,hc'.trans (by norm_num)⟩
  have hvmax : v ≤ 6/1000 := three_quarters_le hc.le (by norm_num)
    ((pow_le_pow_left₀ hc.le hc' 3).trans (by norm_num))
  have hvsq := (sq_le_sq₀ hv.le (by norm_num : (0:ℝ) ≤ 6/1000)).mpr hvmax
  have hL := mul_le_mul_of_nonneg_right (clip_square_bound hc hc' (by linarith : 2*z ≤ 1)) (sq_nonneg v)
  change U*v^2 ≤ ((27/8)/c+3*M^2*c^(-(3/2):ℝ))*v^2 at hL
  have hsum : U*v^2 ≤ (27/8)*c^(1/2:ℝ)+3*M^2 := by
    calc
      _ ≤ _ := hL
      _ = (27/8)*(v^2/c)+3*M^2*(c^(-(3/2):ℝ)*v^2) := by ring
      _ = _ := by rw [hcroot,hrec,mul_one]
  have hZ : (2*((3/4)/c)+U)*v^2 ≤ 11/10 := by
    rw [show (2*((3/4)/c)+U)*v^2=(3/2)*(v^2/c)+U*v^2 by ring,hcroot]
    nlinarith only [hsum,hroot,hMs]
  have hZ' : (1+2*w*(2*((3/4)/c)+U))*v^2 ≤ 1/100 := by
    calc
      _ = v^2+2*w*((2*((3/4)/c)+U)*v^2) := by ring
      _ ≤ v^2+2*w*(11/10) := by gcongr
      _ ≤ _ := by nlinarith only [hvsq,hw']
  have hK := core_scale_floor hc hz (show z ≤ 1 by linarith)
  change (1/4:ℝ) ≤ K*v^2 at hK
  apply le_of_mul_le_mul_right (a := v^2) _ (sq_pos_of_pos hv)
  linarith only [hZ',hK]

theorem remainder_budget {c z w : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hz : 0 < z)
    (hz' : z ≤ 1/2) (hw : 0 ≤ w) (hw' : w ≤ 21/5000) :
    remainder (3/4) c z w (11/50) (1/2500+(17/2)*c) (8/5) (13*c^(3/4:ℝ)) ≤
      coreConstant (3/4) c z * Fit.localError c := by
  let K := coreConstant (3/4) c z
  let v := c^(3/4:ℝ)
  let A := 1/2500+(17/2)*c
  let J := 12*(11/50:ℝ)^(1/4:ℝ)*v
  have hK : 0 ≤ K := (coreConstant_pos (by norm_num) hc hz).le
  have h₁ := nearCost_q_bound hc (by linarith : c ≤ 11/50) (show 0 ≤ A by dsimp [A]; positivity)
    (by norm_num : (0:ℝ) ≤ 8/5)
  have h₂ := far_cumulative_bound hc hw'
  have h₃ := far_bracket_bound hc hc' hz hz' hw hw'
  have h₄ := local_scalar_budget hc hc'
  change 4*A+(8/5)*J+19*v^2 ≤ Fit.localError c at h₄
  calc
    _ ≤ K*(4*A+(8/5)*J)+K*(12*v^2)+(13*v)^2*(K/25) := by
      unfold remainder
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left h₁ hK) (mul_le_mul_of_nonneg_left h₂ hK)
      · exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ ≤ K*(4*A+(8/5)*J+19*v^2) := by nlinarith only [mul_nonneg hK (sq_nonneg v)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hK

end AquilaSpline

end
end
