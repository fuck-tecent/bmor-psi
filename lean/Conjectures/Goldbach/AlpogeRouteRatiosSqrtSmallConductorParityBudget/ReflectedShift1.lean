import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget.ReflectedEuler

namespace SmallCondParityReflected

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

/-! ### Section 2: Beta-integral Gamma ratio bound and holomorphicity -/

noncomputable def betaConst : ℝ :=
  ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ *
    ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖

lemma betaConst_nonneg : 0 ≤ betaConst := by
  unfold betaConst
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _)

lemma norm_Gamma_add_half_div_le {w : ℂ} (hw0 : 1 / 2 ≤ w.re) (hw1 : w.re ≤ 1) :
    ‖Complex.Gamma (w + 1 / 2) / Complex.Gamma w‖ ≤ betaConst * (1 + |w.im|) := by
  have hw_pos : 0 < w.re := by linarith
  have hw_ne : w ≠ 0 := Complex.ne_zero_of_re_pos hw_pos
  have hGh_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := w + 1 / 2) (t := (1 / 2 : ℂ))
    (by simp; linarith) (by norm_num)
  have hw1_eq : w + 1 / 2 + (1 / 2 : ℂ) = w + 1 := by ring
  rw [hw1_eq, Complex.Gamma_add_one w hw_ne] at hbeta
  have hratio : Complex.Gamma (w + 1 / 2) / Complex.Gamma w =
      w * (Complex.Gamma (1 / 2 : ℂ))⁻¹ * Complex.betaIntegral (w + 1 / 2) (1 / 2) := by
    rw [div_eq_iff hGw_ne]
    apply mul_right_cancel₀ hGh_ne
    calc Complex.Gamma (w + 1 / 2) * Complex.Gamma (1 / 2 : ℂ)
        = w * Complex.Gamma w * Complex.betaIntegral (w + 1 / 2) (1 / 2) := hbeta
      _ = w * (Complex.Gamma (1 / 2 : ℂ))⁻¹ * Complex.betaIntegral (w + 1 / 2) (1 / 2) *
            Complex.Gamma w * Complex.Gamma (1 / 2 : ℂ) := by
          field_simp [hGh_ne]
  have hbeta_le : ‖Complex.betaIntegral (w + 1 / 2) (1 / 2)‖ ≤
      ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    have hg0 : IntegrableOn
        (fun u : ℝ => ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖)
        (Ioo (0 : ℝ) 1) :=
      ((Complex.betaIntegral_convergent (u := (1 : ℂ)) (v := (1 / 2 : ℂ))
        (by norm_num) (by norm_num)).1.mono_set Ioo_subset_Ioc_self).norm
    refine norm_integral_le_of_norm_le hg0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
      Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have hre1 : (w + 1 / 2 - 1).re = w.re - 1 / 2 := by simp; ring
    have hre2 : ((1 : ℂ) - 1).re = 0 := by simp
    rw [hre1, hre2, Real.rpow_zero]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_one hu.1.le hu.2.le (by linarith)) (norm_nonneg _)
  have hwnorm : ‖w‖ ≤ 1 + |w.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw_pos] at h1
    linarith
  rw [hratio, norm_mul, norm_mul, norm_inv]
  calc ‖w‖ * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ * ‖Complex.betaIntegral (w + 1 / 2) (1 / 2)‖
      ≤ (1 + |w.im|) * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ *
          ∫ u in Ioo (0 : ℝ) 1,
            ‖(u : ℂ) ^ ((1 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ := by
        have h1 : ‖w‖ * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ ≤
            (1 + |w.im|) * ‖Complex.Gamma (1 / 2 : ℂ)‖⁻¹ :=
          mul_le_mul_of_nonneg_right hwnorm (inv_nonneg.mpr (norm_nonneg _))
        exact mul_le_mul h1 hbeta_le (norm_nonneg _) (by positivity)
    _ = betaConst * (1 + |w.im|) := by unfold betaConst; ring

noncomputable def Rfn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    (Complex.Gamma s * Complex.Gamma t * (s + t))

lemma norm_Rfn_le {s t : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (ht0 : 1 / 2 ≤ t.re) (ht1 : t.re ≤ 1) :
    ‖Rfn s t‖ ≤ betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) := by
  have hR_eq : Rfn s t =
      (Complex.Gamma (s + 1 / 2) / Complex.Gamma s) *
        (Complex.Gamma (t + 1 / 2) / Complex.Gamma t) * (s + t)⁻¹ := by
    unfold Rfn
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hst_ge : (1 : ℝ) ≤ ‖s + t‖ := by
    have hre : (s + t).re = s.re + t.re := by simp
    have habs := Complex.abs_re_le_norm (s + t)
    rw [hre, abs_of_pos (by linarith)] at habs
    linarith
  have hst_inv : ‖(s + t)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hst_ge
  have hs_bd := norm_Gamma_add_half_div_le hs0 hs1
  have ht_bd := norm_Gamma_add_half_div_le ht0 ht1
  have hbc := betaConst_nonneg
  rw [hR_eq, norm_mul, norm_mul]
  calc ‖Complex.Gamma (s + 1 / 2) / Complex.Gamma s‖ *
        ‖Complex.Gamma (t + 1 / 2) / Complex.Gamma t‖ * ‖(s + t)⁻¹‖
      ≤ (betaConst * (1 + |s.im|)) * (betaConst * (1 + |t.im|)) * 1 := by
        have h1 := mul_le_mul hs_bd ht_bd (norm_nonneg _) (by positivity)
        exact mul_le_mul h1 hst_inv (norm_nonneg _) (by positivity)
    _ = betaConst ^ 2 * (1 + |s.im|) * (1 + |t.im|) := by ring

lemma differentiableAt_Gamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.Gamma w := by
  refine Complex.differentiableAt_Gamma w fun m hm => ?_
  have hre := congrArg Complex.re hm
  simp at hre
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

/-! ### Section 3: Euler-Maclaurin Level 1 and uniform Riemann zeta bounds -/

noncomputable def B1 (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma measurable_B1 : Measurable B1 :=
  measurable_fract.sub measurable_const

lemma abs_B1_le (t : ℝ) : |B1 t| ≤ 1 / 2 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  rw [B1, abs_le]
  constructor <;> linarith

lemma natFloor_cast_eq_sub_fract {t : ℝ} (ht : 0 ≤ t) :
    (⌊t⌋₊ : ℝ) = t - Int.fract t := by
  have hfl : ⌊t⌋ = (⌊t⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le ht, by exact_mod_cast Nat.lt_floor_add_one t⟩
  rw [Int.fract, hfl]
  push_cast
  ring

noncomputable def tailB1 (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))

lemma integrableOn_tailB1 {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  have hp : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp zero_lt_one).const_mul (1 / 2 : ℝ)
  have hm := (integrableOn_Ioi_cpow_of_lt hp zero_lt_one).aestronglyMeasurable
  refine hi.mono
    ((Complex.continuous_ofReal.measurable.comp measurable_B1).aestronglyMeasurable.restrict.mul hm)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_B1_le t) (norm_nonneg _)

lemma norm_tailB1_le {s : ℂ} (hs : 0 < s.re) :
    ‖tailB1 s‖ ≤ 1 / (2 * s.re) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul
    (1 / 2 : ℝ)
  calc
    ‖tailB1 s‖ ≤ ∫ t in Ioi (1 : ℝ), (1 / 2 : ℝ) * t ^ (-s.re - 1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
      have he : (-(s + 1)).re = -s.re - 1 := by simp; ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (abs_B1_le t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
    _ = 1 / (2 * s.re) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one]
      simp only [Real.one_rpow]
      have hs0 : s.re ≠ 0 := hs.ne'
      field_simp [hs0]
      ring

lemma tailB1_eq_mellin (s : ℂ) :
    tailB1 s = mellin ((Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi (1 : ℝ) ∩ Ioi (0 : ℝ) = Ioi (1 : ℝ) :=
    Set.inter_eq_left.mpr (fun _ ht => Set.mem_Ioi.mpr (zero_lt_one.trans ht))
  rw [he]
  unfold tailB1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma tailB1_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ tailB1 s := by
  let B : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun t : ℝ => (B1 t : ℂ))
  have hm : Measurable B :=
    (Complex.continuous_ofReal.measurable.comp measurable_B1).indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ (1 / 2 : ℝ) := by
    intro t
    by_cases ht : 1 < t
    · simpa [B, ht, Complex.norm_real] using abs_B1_le t
    · simp [B, ht]
  have hloc : LocallyIntegrableOn B (Ioi (0 : ℝ)) :=
    ((locallyIntegrable_const (1 / 2 : ℝ)).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self (1 / 2 : ℝ))))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨1 / 2, Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    simp [B, not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re - 1 < (-s).re)
  have he : tailB1 = fun z => mellin B (-z) := funext tailB1_eq_mellin
  rw [he]
  exact hd.comp s differentiableAt_id.neg

lemma riemannZeta_eq_em1_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall fun n => ?_⟩
    simp [Nat.card_Icc]
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hiB1 := integrableOn_tailB1 hs0
  have hiS := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have hiS1 := integrableOn_Ioi_cpow_of_lt
    (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one
  have hpw : ∀ t ∈ Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1)) - (B1 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have hsum : (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) = (⌊t⌋₊ : ℂ) := by
      simp [Nat.card_Icc]
    have hfl : (⌊t⌋₊ : ℂ) = (t : ℂ) - (1 / 2 : ℂ) - (B1 t : ℂ) := by
      have hr : (⌊t⌋₊ : ℝ) = t - 1 / 2 - B1 t := by
        rw [natFloor_cast_eq_sub_fract (zero_lt_one.trans ht).le, B1]
        ring
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
      simpa using hc
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      nth_rw 1 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0]
      congr 1
      ring
    rw [hsum, hfl, sub_mul, sub_mul, hpow]
  have hiS1' : IntegrableOn (fun t : ℝ => (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS1.const_mul (1 / 2 : ℂ)
  have hi12 : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (-s) - (1 / 2 : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) :=
    hiS.sub hiS1'
  have hint : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
      (1 / 2 : ℂ) * (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) - tailB1 s := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpw,
      integral_sub hi12 hiB1,
      integral_sub hiS hiS1', integral_const_mul]
    rfl
  have hv1 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s + 1 = -(s - 1) := by ring
    rw [he, neg_div_neg_eq]
  have hv2 : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1))) = 1 / s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [neg_re, add_re, one_re]; linarith : (-(s + 1)).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -(s + 1) + 1 = -s := by ring
    rw [he, neg_div_neg_eq]
  have hsne0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have hsne1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [Pi.one_apply]
  rw [hint, hv1, hv2]
  field_simp [hsne0, hsne1]
  ring

lemma riemannZeta_eq_em1 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 - s * tailB1 s := by
  let G : ℂ → ℂ := fun z => 1 + (z - 1) * (1 / 2 - z * tailB1 z)
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {z : ℂ | 0 < z.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd ?_
      (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    have hd : DifferentiableAt ℂ G z :=
      (differentiableAt_const (1 : ℂ)).add
        ((differentiableAt_id.sub_const 1).mul
          ((differentiableAt_const (1 / 2 : ℂ)).sub
            (differentiableAt_id.mul (tailB1_differentiableAt hz))))
    exact hd.differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(Complex.continuous_re.tendsto (2 : ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
      riemannZeta_eq_em1_of_one_lt_re hz]
    dsimp [G]
    field_simp [hz1']
    ring
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) he hs
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at heq
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply mul_left_cancel₀ hn
  dsimp [G] at heq
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hn]
  linear_combination heq

lemma norm_riemannZeta_div_le {δ₀ : ℝ} {z : ℂ}
    (hδ0 : 0 < δ₀) (hz0 : δ₀ ≤ z.re) (hz1 : z.re ≤ 1 / 8) :
    ‖riemannZeta z / z‖ ≤ 8 / 7 + δ₀⁻¹ := by
  have hs : 0 < z.re := lt_of_lt_of_le hδ0 hz0
  have hz_ne0 : z ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hz_ne1 : z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
  have hformula : riemannZeta z / z = 1 / (z - 1) - 1 / (2 * z) - tailB1 z := by
    rw [riemannZeta_eq_em1 hs hz_ne1]
    field_simp [hz_ne0, hz1']
    ring
  rw [hformula]
  have hzm1 : (7 / 8 : ℝ) ≤ ‖z - 1‖ := by
    have hre : (z - 1).re = z.re - 1 := by simp
    have habs : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    rw [hre, abs_of_neg (by linarith)] at habs
    linarith
  have hinv1 : ‖(1 : ℂ) / (z - 1)‖ ≤ 8 / 7 := by
    rw [norm_div, norm_one]
    have : 1 / ‖z - 1‖ ≤ 1 / (7 / 8 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hzm1
    linarith
  have hz_ge : δ₀ ≤ ‖z‖ := by
    have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [abs_of_pos hs] at habs
    linarith
  have hinv2 : ‖(1 : ℂ) / (2 * z)‖ ≤ 1 / (2 * δ₀) := by
    rw [norm_div, norm_one, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [h2]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htail : ‖tailB1 z‖ ≤ 1 / (2 * δ₀) :=
    (norm_tailB1_le hs).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc
    ‖1 / (z - 1) - 1 / (2 * z) - tailB1 z‖
        ≤ ‖1 / (z - 1) - 1 / (2 * z)‖ + ‖tailB1 z‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ) / (z - 1)‖ + ‖(1 : ℂ) / (2 * z)‖) + ‖tailB1 z‖ := by
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (8 / 7 + 1 / (2 * δ₀)) + 1 / (2 * δ₀) := by linarith
    _ = 8 / 7 + δ₀⁻¹ := by
        have hδne : δ₀ ≠ 0 := hδ0.ne'
        field_simp [hδne]
        ring

lemma norm_riemannZeta_one_add_le {δ₀ : ℝ} {z : ℂ}
    (hδ0 : 0 < δ₀) (hz0 : δ₀ ≤ z.re) :
    ‖riemannZeta (1 + z)‖ ≤ 1 + δ₀⁻¹ := by
  set δ : ℝ := z.re
  have hδ : 0 < δ := lt_of_lt_of_le hδ0 hz0
  set s : ℂ := 1 + z
  have hsre : s.re = 1 + δ := by simp [s, δ]
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  let a : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = a n := by
    intro n
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, hsre,
      one_div, ← Real.rpow_neg hpos.le]
  have hsumm_base : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsumm_a : Summable a := by
    have h1 := hsumm_base.comp_injective Nat.succ_injective
    refine h1.congr fun n => ?_
    dsimp [a]
    rw [Real.rpow_neg (by positivity)]
  have hsumm_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simpa only [hnorm_term] using hsumm_a
  have htsum_le : ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ ∑' n : ℕ, a n := by
    simpa only [hnorm_term] using norm_tsum_le_tsum_norm hsumm_norm
  refine htsum_le.trans ?_
  rw [hsumm_a.tsum_eq_zero_add]
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0]
  have hinv_le : δ⁻¹ ≤ δ₀⁻¹ := inv_anti₀ hδ0 hz0
  suffices htail : (∑' n : ℕ, a (n + 1)) ≤ δ⁻¹ by linarith
  let b : ℕ → ℝ := fun n => a (n + 1)
  have hsumm_b : Summable b := hsumm_a.comp_injective Nat.succ_injective
  let p : ℝ := -(1 + δ)
  have hp_lt : p < -1 := by dsimp [p]; linarith
  have hp_le : p ≤ 0 := by dsimp [p]; linarith
  have hi : IntegrableOn (fun t : ℝ => t ^ p) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one
  have hint_val : (∫ t in Ioi (1 : ℝ), t ^ p) = δ⁻¹ := by
    rw [integral_Ioi_rpow_of_lt hp_lt zero_lt_one]
    simp only [Real.one_rpow]
    have hp1 : p + 1 = -δ := by dsimp [p]; ring
    have hδne : δ ≠ 0 := hδ.ne'
    rw [hp1]
    field_simp [hδne]
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, b k) ≤ δ⁻¹ := by
    intro N
    let x : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)
    have hx_le : ∀ k : ℕ, x k ≤ x (k + 1) := by intro k; dsimp [x]; push_cast; linarith
    have hx_sub : ∀ k : ℕ, Ioc (x k) (x (k + 1)) ⊆ Ioi (1 : ℝ) := by
      intro k t ht
      have h1 : (1 : ℝ) ≤ x k := by dsimp [x]; exact_mod_cast Nat.succ_pos k
      exact lt_of_le_of_lt h1 ht.1
    have hterm : ∀ k : ℕ, b k ≤ ∫ t in (x k)..(x (k + 1)), t ^ p := by
      intro k
      have hconst : (∫ _t in (x k)..(x (k + 1)), b k) = b k := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdiff : x (k + 1) - x k = 1 := by dsimp [x]; push_cast; ring
        rw [hdiff, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (hx_le k) intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le k)).mpr (hi.mono_set (hx_sub k))) ?_
      intro t ht
      have h1 : (1 : ℝ) ≤ x k := by dsimp [x]; exact_mod_cast Nat.succ_pos k
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (h1.trans ht.1)
      have hb_eq : b k = (x (k + 1)) ^ p := rfl
      rw [hb_eq]
      exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hp_le
    calc
      ∑ k ∈ Finset.range N, b k
          ≤ ∑ k ∈ Finset.range N, ∫ t in (x k)..(x (k + 1)), t ^ p :=
            Finset.sum_le_sum fun k _ => hterm k
      _ = ∫ t in (x 0)..(x N), t ^ p := by
            apply intervalIntegral.sum_integral_adjacent_intervals
            intro k _
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hx_le k)).mpr
              (hi.mono_set (hx_sub k))
      _ = ∫ t in Ioc (1 : ℝ) (x N), t ^ p := by
            have h0N : (1 : ℝ) ≤ x N := by dsimp [x]; exact_mod_cast Nat.succ_pos N
            have hx0 : x 0 = 1 := by simp [x]
            rw [hx0, intervalIntegral.integral_of_le h0N]
      _ ≤ ∫ t in Ioi (1 : ℝ), t ^ p := by
            refine setIntegral_mono_set hi
              (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
                Real.rpow_nonneg (zero_lt_one.trans ht).le p)
              (Eventually.of_forall fun t ht => ht.1)
      _ = δ⁻¹ := hint_val
  exact le_of_tendsto hsumm_b.hasSum.tendsto_sum_nat (Eventually.of_forall hfin)

/-! ### Section 4: Sine non-vanishing and exponential decay on vertical strips -/

lemma sin_pi_mul_ne_zero {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hw : w = (k : ℂ) := mul_left_cancel₀ hpi (by simpa [mul_comm] using hk)
  have hre : w.re = (k : ℝ) := by rw [hw]; simp
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

lemma norm_sin_strip_ge {w : ℂ} (hw0 : 1 / 2 < w.re) (hw1 : w.re ≤ 9 / 16) :
    Real.exp (Real.pi * |w.im|) / 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set δ : ℝ := 2 * w.re - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 / 8 := by dsimp [δ]; linarith
  set a : ℝ := Real.pi * w.re
  set b : ℝ := Real.pi * w.im
  have harg : (Real.pi : ℂ) * w = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [a, b, Complex.mul_re, Complex.mul_im]
  rw [harg]
  have hsin_decomp : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rfl
  have hsq : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sin a ^ 2 + Real.sinh b ^ 2 := by
    rw [hsin_decomp, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add]
    have h1 := Real.cosh_sq_sub_sinh_sq b
    have h2 := Real.sin_sq_add_cos_sq a
    linear_combination Real.sin a ^ 2 * h1 + Real.sinh b ^ 2 * h2
  have hsin_a : 1 / 2 ≤ Real.sin a ^ 2 := by
    have ha : a = Real.pi * δ / 2 + Real.pi / 2 := by dsimp [a, δ]; ring
    rw [ha, Real.sin_add_pi_div_two]
    have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * δ / 2) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · linarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rw [Real.cos_pi_div_four] at hcos_le
    have hsq_le : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos (Real.pi * δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos_le 2
    have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hsinh_id : 1 / 2 + Real.sinh b ^ 2 = (Real.exp (2 * b) + Real.exp (-2 * b)) / 4 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp b ^ 2 = Real.exp (2 * b) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-b) ^ 2 = Real.exp (-2 * b) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (h1 - 2 * h3 + h2) / 4
  have hexp_abs : Real.exp (2 * |b|) ≤ Real.exp (2 * b) + Real.exp (-2 * b) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]; linarith [Real.exp_pos (-2 * b)]
    · rw [abs_of_nonpos hb, show 2 * -b = -2 * b by ring]; linarith [Real.exp_pos (2 * b)]
  have hb_abs : |b| = Real.pi * |w.im| := by
    dsimp [b]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hsq_bound : (Real.exp (Real.pi * |w.im|) / 2) ^ 2 ≤
      ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    have hlhs : (Real.exp (Real.pi * |w.im|) / 2) ^ 2 = Real.exp (2 * |b|) / 4 := by
      rw [← hb_abs, div_pow, ← Real.exp_nat_mul]
      norm_num
    rw [hlhs, hsq]
    linarith
  have hpos : 0 < Real.exp (Real.pi * |w.im|) / 2 := by positivity
  have hnn : 0 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := norm_nonneg _
  nlinarith

lemma norm_inv_sin_strip_le {w : ℂ} (hw0 : 1 / 2 < w.re) (hw1 : w.re ≤ 9 / 16) :
    ‖(Complex.sin ((Real.pi : ℂ) * w))⁻¹‖ ≤ 2 * Real.exp (-Real.pi * |w.im|) := by
  have hge := norm_sin_strip_ge hw0 hw1
  rw [norm_inv]
  have hpos : 0 < Real.exp (Real.pi * |w.im|) / 2 := by positivity
  calc
    ‖Complex.sin ((Real.pi : ℂ) * w)‖⁻¹ ≤ (Real.exp (Real.pi * |w.im|) / 2)⁻¹ :=
      inv_anti₀ hpos hge
    _ = 2 * Real.exp (-Real.pi * |w.im|) := by
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring

/-! ### Section 5: Selector Mellin holomorphicity and uniform exponential decay -/

lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (w * Complex.I).re = -w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    have hre : (-w * Complex.I).re = w.im := by simp
    rw [hre]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  calc
    ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / ‖(2 : ℂ)‖ := norm_div _ _
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        rw [Complex.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by linarith
    _ = Real.exp |w.im| := by ring

lemma norm_sin_le_norm_mul_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp |w.im| := by
  let f : ℝ → ℂ := fun t => Complex.sin ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t => Complex.cos ((t : ℂ) * w) * w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t _
    have h3 : HasDerivAt f (f' t) t := by
      have hc := (((hasDerivAt_id (t : ℂ)).mul_const w).csin).comp_ofReal
      simpa [f, f'] using hc
    exact h3.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ * Real.exp |w.im| := by
    intro t ht
    have hcos : ‖Complex.cos ((t : ℂ) * w)‖ ≤ Real.exp |w.im| := by
      refine (norm_cos_le_exp_abs_im ((t : ℂ) * w)).trans ?_
      apply Real.exp_le_exp.mpr
      have him : ((t : ℂ) * w).im = t * w.im := by simp
      rw [him, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg w.im) ht.2
    calc
      ‖f' t‖ = ‖Complex.cos ((t : ℂ) * w)‖ * ‖w‖ := norm_mul _ _
      _ ≤ Real.exp |w.im| * ‖w‖ := by gcongr
      _ = ‖w‖ * Real.exp |w.im| := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := (1 : ℝ))
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f] using hmvt

noncomputable def csinc (z : ℂ) : ℂ :=
  if z = 1 then 1 else Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))

noncomputable def sincR (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

noncomputable def wR (x : ℝ) : ℝ :=
  Real.exp (20 * (1 - x)) * (sincR x) ^ 2

noncomputable def wFn (x : ℝ) : ℂ :=
  ((wR x : ℝ) : ℂ)

lemma csinc_ofReal (x : ℝ) : csinc (x : ℂ) = (sincR x : ℂ) := by
  unfold csinc sincR
  by_cases hx : x = 1
  · subst hx
    simp
  · have hxc : (x : ℂ) ≠ 1 := fun h => hx (Complex.ofReal_injective (by simpa using h))
    simp [hx, hxc, Complex.ofReal_sin]

lemma differentiable_csinc : Differentiable ℂ csinc := by
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (z - 1)) / (Real.pi : ℂ)
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_sin.comp
      ((differentiable_id.sub (differentiable_const (1 : ℂ))).const_mul (Real.pi : ℂ))).div_const
      (Real.pi : ℂ)
  have hg1 : g 1 = 0 := by simp [g]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_deriv : HasDerivAt g 1 1 := by
    have hlin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * (z - 1)) (Real.pi : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).const_mul (Real.pi : ℂ)
    have hsin : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * (z - 1))) (Real.pi : ℂ) 1 := by
      simpa using hlin.csin
    simpa [g, div_self hpi] using hsin.div_const (Real.pi : ℂ)
  have heq : csinc = dslope g 1 := by
    funext z
    by_cases hz : z = 1
    · subst hz
      rw [dslope_same, hg_deriv.deriv]
      simp [csinc]
    · rw [dslope_of_ne g hz, slope_def_field, hg1, sub_zero]
      simp only [csinc, hz, ↓reduceIte, g]
      rw [div_div]
  rw [heq, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hg_diff.differentiableOn

lemma sincR_continuous : Continuous sincR := by
  rw [show sincR = fun u : ℝ => (csinc (u : ℂ)).re from
    funext fun u => by rw [csinc_ofReal, Complex.ofReal_re]]
  exact Complex.continuous_re.comp (differentiable_csinc.continuous.comp Complex.continuous_ofReal)

lemma abs_sincR_le_one (u : ℝ) : |sincR u| ≤ 1 := by
  unfold sincR
  by_cases hu : u = 1
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    rw [abs_div, div_le_one (abs_pos.mpr (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)))]
    exact Real.abs_sin_le_abs

lemma wR_nonneg (u : ℝ) : 0 ≤ wR u :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

lemma wR_le_exp (u : ℝ) : wR u ≤ Real.exp 20 * Real.exp (-20 * u) := by
  unfold wR
  rw [show Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) by
    rw [← Real.exp_add]; congr 1; ring]
  exact mul_le_of_le_one_right (by positivity)
    (by nlinarith [abs_sincR_le_one u, abs_nonneg (sincR u), sq_abs (sincR u)])

lemma wR_continuous : Continuous wR :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
    (sincR_continuous.pow 2)

lemma mellin_wFn_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin wFn) s := by
  have hloc : LocallyIntegrableOn wFn (Ioi (0 : ℝ)) :=
    (Complex.continuous_ofReal.comp wR_continuous).locallyIntegrable.locallyIntegrableOn _
  have htop : wFn =O[atTop] (fun u : ℝ => Real.exp (-20 * u)) :=
    isBigO_iff.mpr ⟨Real.exp 20, Eventually.of_forall fun u => by
      dsimp [wFn]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u),
        abs_of_pos (Real.exp_pos _)]
      exact wR_le_exp u⟩
  have hbot : wFn =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ (-(0 : ℝ))) := by
    refine isBigO_iff.mpr ⟨Real.exp 20, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    dsimp [wFn]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u)]
    simpa using (wR_le_exp u).trans
      (mul_le_of_le_one_right (Real.exp_pos 20).le
        (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hu])))
  exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num : (0 : ℝ) < 20) hloc htop hbot hs

lemma norm_csinc_le (z : ℂ) :
    ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
  by_cases hsmall : ‖z - 1‖ < 1 / 2
  · have hnorm_z : 1 / 2 ≤ ‖z‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖z - 1‖ := by
        calc
          ‖(1 : ℂ)‖ = ‖z - (z - 1)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le _ _
      simp only [norm_one] at htri
      linarith
    have hcs : ‖csinc z‖ ≤ Real.exp (Real.pi * |z.im|) := by
      unfold csinc
      by_cases hz : z = 1
      · subst hz
        simp
      · simp only [hz, ↓reduceIte]
        set w : ℂ := (Real.pi : ℂ) * (z - 1)
        have hw0 : w ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (sub_ne_zero.mpr hz)
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hwim : |w.im| = Real.pi * |z.im| := by
          have him : w.im = Real.pi * z.im := by simp [w]
          rw [him, abs_mul, abs_of_pos Real.pi_pos]
        calc
          ‖Complex.sin w / w‖ = ‖Complex.sin w‖ / ‖w‖ := norm_div _ _
          _ ≤ (‖w‖ * Real.exp |w.im|) / ‖w‖ := by
              gcongr
              exact norm_sin_le_norm_mul_exp_abs_im w
          _ = Real.exp |w.im| := mul_div_cancel_left₀ _ hwn.ne'
          _ = Real.exp (Real.pi * |z.im|) := by rw [hwim]
    calc
      ‖csinc z‖ ≤ 1 * Real.exp (Real.pi * |z.im|) := by linarith
      _ ≤ (2 * ‖z‖) * Real.exp (Real.pi * |z.im|) := by gcongr; linarith
  · have hsmall' : 1 / 2 ≤ ‖z - 1‖ := not_lt.mp hsmall
    have hz : z ≠ 1 := by
      intro h
      subst h
      simp at hsmall'
      linarith
    unfold csinc
    simp only [hz, ↓reduceIte]
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * (z - 1)) = -Complex.sin ((Real.pi : ℂ) * z) := by
      have harg : (Real.pi : ℂ) * (z - 1) = (Real.pi : ℂ) * z - (Real.pi : ℂ) := by ring
      rw [harg, Complex.sin_sub_pi]
    have hnum : ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ ≤
        Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
      rw [hsin_eq, norm_neg]
      have hb := norm_sin_le_norm_mul_exp_abs_im ((Real.pi : ℂ) * z)
      have hnorm_piz : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have him_piz : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
        have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
        rw [him, abs_mul, abs_of_pos Real.pi_pos]
      rwa [hnorm_piz, him_piz] at hb
    have hden : Real.pi / 2 ≤ ‖(Real.pi : ℂ) * (z - 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hsmall']
    have hden_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    calc
      ‖Complex.sin ((Real.pi : ℂ) * (z - 1)) / ((Real.pi : ℂ) * (z - 1))‖
        = ‖Complex.sin ((Real.pi : ℂ) * (z - 1))‖ / ‖(Real.pi : ℂ) * (z - 1)‖ := norm_div _ _
      _ ≤ (Real.pi * ‖z‖ * Real.exp (Real.pi * |z.im|)) / (Real.pi / 2) := by gcongr
      _ = 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]

noncomputable def entireIntegrand (s : ℂ) (ζ : ℂ) : ℂ :=
  Complex.exp (s * ζ) * (Complex.exp ((20 : ℂ) * (1 - Complex.exp ζ)) * (csinc (Complex.exp ζ)) ^ 2)

lemma differentiable_entireIntegrand (s : ℂ) :
    Differentiable ℂ (entireIntegrand s) := by
  intro ζ
  unfold entireIntegrand
  have h1 : DifferentiableAt ℂ (fun z => Complex.exp (s * z)) ζ :=
    Complex.differentiableAt_exp.comp ζ (differentiableAt_id.const_mul s)
  have h2 : DifferentiableAt ℂ (fun z => Complex.exp ((20 : ℂ) * (1 - Complex.exp z))) ζ :=
    Complex.differentiableAt_exp.comp ζ
      (((differentiableAt_const (1 : ℂ)).sub Complex.differentiableAt_exp).const_mul (20 : ℂ))
  have h3 : DifferentiableAt ℂ (fun z => (csinc (Complex.exp z)) ^ 2) ζ :=
    ((differentiable_csinc (Complex.exp ζ)).comp ζ Complex.differentiableAt_exp).pow 2
  exact h1.mul (h2.mul h3)

noncomputable def kHalf : ℝ := 20 * Real.cos (1 / 2) - 2 * Real.pi * Real.sin (1 / 2)

lemma one_le_kHalf : 1 ≤ kHalf := by
  have hsin_nn : 0 ≤ Real.sin (1 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hpyth : Real.sin (1 / 2) ^ 2 + Real.cos (1 / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (1 / 2)
  have hcos_ge : 1 / 2 ≤ Real.cos (1 / 2) := by nlinarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  unfold kHalf
  nlinarith

lemma norm_entireIntegrand_le {σ y : ℝ} (u α : ℝ) (hα : |α| ≤ 1 / 2) :
    ‖entireIntegrand ((σ : ℂ) + (y : ℂ) * Complex.I) ((u : ℂ) + (α : ℂ) * Complex.I)‖ ≤
      4 * Real.exp 20 * Real.exp (-y * α) *
        Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcos_le : Real.cos (1 / 2) ≤ Real.cos α := by
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith) hα
  have hsin_le : |Real.sin α| ≤ Real.sin (1 / 2) := by
    rw [abs_le]
    have hα_bounds := abs_le.mp hα
    constructor
    · rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα_bounds.2
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set ζ : ℂ := (u : ℂ) + (α : ℂ) * Complex.I
  set z : ℂ := Complex.exp ζ
  have hζ_re : ζ.re = u := by simp [ζ]
  have hζ_im : ζ.im = α := by simp [ζ]
  have hz_norm : ‖z‖ = Real.exp u := by rw [Complex.norm_exp, hζ_re]
  have hz_re : z.re = Real.exp u * Real.cos α := by rw [Complex.exp_re, hζ_re, hζ_im]
  have hz_im : z.im = Real.exp u * Real.sin α := by rw [Complex.exp_im, hζ_re, hζ_im]
  have hb1 : ‖Complex.exp (s * ζ)‖ = Real.exp (σ * u - y * α) := by
    rw [Complex.norm_exp]
    have hre : (s * ζ).re = σ * u - y * α := by simp [s, ζ, Complex.mul_re]
    rw [hre]
  have hb2 : ‖Complex.exp ((20 : ℂ) * (1 - z))‖ ≤
      Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((20 : ℂ) * (1 - z)).re = 20 * (1 - z.re) := by simp
    rw [hre, hz_re]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    nlinarith
  have hb3 : ‖(csinc z) ^ 2‖ ≤
      4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u) := by
    rw [norm_pow]
    have hcs := norm_csinc_le z
    have hzim : |z.im| ≤ Real.exp u * Real.sin (1 / 2) := by
      rw [hz_im, abs_mul, abs_of_pos (Real.exp_pos u)]
      gcongr
    have hcs' : ‖csinc z‖ ≤ 2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u) := by
      calc
        ‖csinc z‖ ≤ 2 * ‖z‖ * Real.exp (Real.pi * |z.im|) := hcs
        _ = 2 * Real.exp u * Real.exp (Real.pi * |z.im|) := by rw [hz_norm]
        _ ≤ 2 * Real.exp u * Real.exp (Real.pi * (Real.exp u * Real.sin (1 / 2))) := by gcongr
        _ = 2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u) := by ring_nf
    calc
      ‖csinc z‖ ^ 2 ≤ (2 * Real.exp u * Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs' 2
      _ = 4 * (Real.exp u) ^ 2 * (Real.exp (Real.pi * Real.sin (1 / 2) * Real.exp u)) ^ 2 := by ring
      _ = 4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
          ring_nf
  unfold entireIntegrand
  rw [norm_mul, norm_mul, hb1]
  calc
    Real.exp (σ * u - y * α) * (‖Complex.exp ((20 : ℂ) * (1 - z))‖ * ‖(csinc z) ^ 2‖)
      ≤ Real.exp (σ * u - y * α) *
          (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
            (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u))) := by
        gcongr
    _ = 4 * Real.exp 20 * Real.exp (-y * α) * Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by
        have hexp_eq :
            σ * u - y * α + (20 - 20 * Real.cos (1 / 2) * Real.exp u +
              (2 * u + 2 * Real.pi * Real.sin (1 / 2) * Real.exp u)) =
            20 + -y * α + ((σ + 2) * u - kHalf * Real.exp u) := by
          unfold kHalf
          ring
        calc
          Real.exp (σ * u - y * α) *
              (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
                (4 * Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u)))
            = 4 * (Real.exp (σ * u - y * α) *
                (Real.exp (20 - 20 * Real.cos (1 / 2) * Real.exp u) *
                  (Real.exp (2 * u) * Real.exp (2 * Real.pi * Real.sin (1 / 2) * Real.exp u)))) := by
                ring
          _ = 4 * Real.exp (σ * u - y * α + (20 - 20 * Real.cos (1 / 2) * Real.exp u +
                (2 * u + 2 * Real.pi * Real.sin (1 / 2) * Real.exp u))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          _ = 4 * Real.exp (20 + -y * α + ((σ + 2) * u - kHalf * Real.exp u)) := by rw [hexp_eq]
          _ = 4 * (Real.exp 20 * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - kHalf * Real.exp u)) := by
              rw [Real.exp_add, Real.exp_add]
          _ = 4 * Real.exp 20 * Real.exp (-y * α) *
                Real.exp ((σ + 2) * u - kHalf * Real.exp u) := by ring

lemma integrable_and_integral_exp_gamma {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) ∧
      (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) = Real.Gamma (σ + 2) / k ^ (σ + 2) := by
  have hσ2 : 0 < σ + 2 := by linarith
  let f : ℝ → ℝ := fun u => k * Real.exp u
  let f' : ℝ → ℝ := fun u => k * Real.exp u
  let g : ℝ → ℝ := fun t => Real.exp (-t) * t ^ ((σ + 2) - 1)
  have hf_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f' u) Set.univ u :=
    fun u _ => ((Real.hasDerivAt_exp u).const_mul k).hasDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := fun _ _ _ _ huv =>
    Real.exp_injective (mul_left_cancel₀ hk.ne' huv)
  have hf_image : f '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, f]
    constructor
    · rintro ⟨u, rfl⟩
      exact mul_pos hk (Real.exp_pos u)
    · intro hx
      refine ⟨Real.log (x / k), ?_⟩
      rw [Real.exp_log (div_pos hx hk)]
      exact mul_div_cancel₀ x hk.ne'
  have hpoint : ∀ u : ℝ,
      |f' u| • g (f u) = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
    intro u
    have hfu_pos : 0 < k * Real.exp u := mul_pos hk (Real.exp_pos u)
    simp only [smul_eq_mul, f, f', g]
    rw [abs_of_pos hfu_pos]
    calc
      (k * Real.exp u) * (Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ ((σ + 2) - 1))
        = Real.exp (-(k * Real.exp u)) *
            ((k * Real.exp u) ^ (1 : ℝ) * (k * Real.exp u) ^ ((σ + 2) - 1)) := by
          rw [Real.rpow_one]
          ring
      _ = Real.exp (-(k * Real.exp u)) * (k * Real.exp u) ^ (σ + 2) := by
          rw [← Real.rpow_add hfu_pos]
          ring_nf
      _ = Real.exp (-(k * Real.exp u)) * (k ^ (σ + 2) * (Real.exp u) ^ (σ + 2)) := by
          rw [Real.mul_rpow hk.le (Real.exp_pos u).le]
      _ = k ^ (σ + 2) * (Real.exp (u * (σ + 2)) * Real.exp (-(k * Real.exp u))) := by
          rw [← Real.exp_mul]
          ring
      _ = k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hg_int : IntegrableOn g (f '' Set.univ) volume := by
    rw [hf_image]
    exact Real.GammaIntegral_convergent hσ2
  have hmul_int : Integrable (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h1 := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g).mp hg_int
    rw [integrableOn_univ] at h1
    have hfun : (fun u : ℝ => |f' u| • g (f u)) =
        (fun u : ℝ => k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u)) := funext hpoint
    rwa [hfun] at h1
  have hk_pow_pos : 0 < k ^ (σ + 2) := Real.rpow_pos_of_pos hk (σ + 2)
  have hint : Integrable (fun u : ℝ => Real.exp ((σ + 2) * u - k * Real.exp u)) := by
    have h2 := hmul_int.const_mul (k ^ (σ + 2))⁻¹
    simpa [inv_mul_cancel_left₀ hk_pow_pos.ne'] using h2
  have heval : (∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u)) =
      Real.Gamma (σ + 2) / k ^ (σ + 2) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ hf_deriv hf_inj g
    rw [hf_image, ← Real.Gamma_eq_integral hσ2, MeasureTheory.setIntegral_univ] at hchg
    have hchg2 : Real.Gamma (σ + 2) =
        k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) := by
      calc
        Real.Gamma (σ + 2) = ∫ u : ℝ, |f' u| • g (f u) := hchg
        _ = ∫ u : ℝ, k ^ (σ + 2) * Real.exp ((σ + 2) * u - k * Real.exp u) := by
            congr 1; funext u; exact hpoint u
        _ = k ^ (σ + 2) * ∫ u : ℝ, Real.exp ((σ + 2) * u - k * Real.exp u) :=
            MeasureTheory.integral_const_mul _ _
    exact eq_div_of_mul_eq hk_pow_pos.ne' (by linarith)
  exact ⟨hint, heval⟩

lemma tendsto_exp_left {σ k : ℝ} (hσ : -2 < σ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ)) - k * Real.exp (-(n : ℝ))))
      atTop (nhds 0) := by
  have hσ2 : 0 < σ + 2 := by linarith
  refine squeeze_zero (g := fun n : ℕ => Real.exp ((σ + 2) * (-(n : ℝ))))
    (fun n => (Real.exp_pos _).le) ?_ ?_
  · intro n
    apply Real.exp_le_exp.mpr
    have hkn : 0 ≤ k * Real.exp (-(n : ℝ)) := (mul_pos hk (Real.exp_pos _)).le
    linarith
  · have hlin : Tendsto (fun n : ℕ => (σ + 2) * (-(n : ℝ))) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).const_mul_atBot hσ2
    exact Real.tendsto_exp_atBot.comp hlin

lemma tendsto_exp_right (σ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => Real.exp ((σ + 2) * (n : ℝ) - k * Real.exp (n : ℝ)))
      atTop (nhds 0) := by
  refine squeeze_zero' (g := fun n : ℕ => Real.exp (-(n : ℝ)))
    (Eventually.of_forall (fun n => (Real.exp_pos _).le)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 * (σ + 3) / k))] with n hn
    have hn_ge : 4 * (σ + 3) / k ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hhalf : (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by
      have := Real.add_one_le_exp ((n : ℝ) / 2)
      linarith
    have hsq : ((n : ℝ) / 2) ^ 2 ≤ Real.exp (n : ℝ) := by
      calc
        ((n : ℝ) / 2) ^ 2 ≤ (Real.exp ((n : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hhalf 2
        _ = Real.exp (2 * ((n : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (n : ℝ) := by ring_nf
    apply Real.exp_le_exp.mpr
    have hk_n : 4 * (σ + 3) ≤ (n : ℝ) * k := (div_le_iff₀ hk).mp hn_ge
    nlinarith
  · exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

lemma mellin_eq_integral_entireIntegrand (s : ℂ) :
    mellin wFn s = ∫ u : ℝ, entireIntegrand s (u : ℂ) := by
  change ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • wFn x = ∫ u : ℝ, entireIntegrand s (u : ℂ)
  have hexp_deriv : ∀ u ∈ (Set.univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp u) Set.univ u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hexp_inj : Set.InjOn Real.exp Set.univ := Real.exp_injective.injOn
  have hexp_image : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← hexp_image,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hexp_deriv hexp_inj,
    MeasureTheory.setIntegral_univ]
  congr 1
  funext u
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, Complex.ofReal_exp]
  have hcpow : (Complex.exp (u : ℂ)) ^ (s - 1) = Complex.exp ((u : ℂ) * (s - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
    have hlog : Complex.log (Complex.exp (u : ℂ)) = (u : ℂ) :=
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
    rw [hlog]
  have hw : wFn (Real.exp u) =
      Complex.exp ((20 : ℂ) * (1 - Complex.exp (u : ℂ))) * (csinc (Complex.exp (u : ℂ))) ^ 2 := by
    unfold wFn wR
    rw [← Complex.ofReal_exp, csinc_ofReal]
    push_cast
    rfl
  rw [hcpow, hw]
  unfold entireIntegrand
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

noncomputable def mellinConst : ℝ :=
  4 * Real.exp 20 * (Real.Gamma 4 + Real.Gamma 5)

lemma mellinConst_nonneg : 0 ≤ mellinConst := by
  unfold mellinConst
  have h4 : 0 < Real.Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have h5 : 0 < Real.Gamma 5 := Real.Gamma_pos_of_pos (by norm_num)
  positivity

lemma norm_mellin_wFn_le {ζ : ℂ} (hζ0 : 2 ≤ ζ.re) (hζ1 : ζ.re ≤ 3) :
    ‖mellin wFn ζ‖ ≤ mellinConst * Real.exp (-(1 / 2) * |ζ.im|) := by
  set σ : ℝ := ζ.re
  set y : ℝ := ζ.im
  have hζ_eq : ζ = (σ : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  rw [hζ_eq]
  have hk_ge1 : 1 ≤ kHalf := one_le_kHalf
  have hk : 0 < kHalf := lt_of_lt_of_le zero_lt_one hk_ge1
  have hσ : -2 < σ := by linarith
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set φ : ℝ := if 0 ≤ y then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  have hφ_abs : |φ| = 1 / 2 := by
    by_cases hy : 0 ≤ y <;> simp [φ, hy]
  have hyφ : -y * φ = -(1 / 2) * |y| := by
    by_cases hy : 0 ≤ y
    · simp [φ, hy, abs_of_nonneg hy]; ring
    · have hy' : y < 0 := not_le.mp hy
      simp [φ, hy, abs_of_neg hy']; ring
  have hγ := integrable_and_integral_exp_gamma hσ hk
  set h : ℝ → ℝ := fun u => Real.exp ((σ + 2) * u - kHalf * Real.exp u)
  have hh_int : Integrable h := hγ.1
  have hh_eval : (∫ u : ℝ, h u) = Real.Gamma (σ + 2) / kHalf ^ (σ + 2) := hγ.2
  have hG_diff : Differentiable ℂ (entireIntegrand s) := differentiable_entireIntegrand s
  have hG_cont : Continuous (entireIntegrand s) := hG_diff.continuous
  have hint_bot : Integrable (fun u : ℝ => entireIntegrand s (u : ℂ)) := by
    refine (hh_int.const_mul (4 * Real.exp 20)).mono' ?_ ?_
    · exact (hG_cont.comp Complex.continuous_ofReal).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) u 0 (by norm_num)
      simpa [s, h] using hb
  have hint_top : Integrable (fun u : ℝ => entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)) := by
    refine (hh_int.const_mul (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|))).mono' ?_ ?_
    · exact (hG_cont.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun u => ?_
      have hb := norm_entireIntegrand_le (σ := σ) (y := y) u φ hφ_abs.le
      simpa [s, h, hyφ, mul_assoc] using hb
  have hshift :
      (∫ u : ℝ, entireIntegrand s (u : ℂ)) =
        ∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I) := by
    let B : ℕ → ℂ := fun n => ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand s (u : ℂ)
    let T : ℕ → ℂ := fun n =>
      ∫ u in (-(n : ℝ))..(n : ℝ), entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)
    let R : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)
    let L : ℕ → ℂ := fun n =>
      ∫ α in (0 : ℝ)..φ, entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)
    have hrect : ∀ n : ℕ, (B n - T n) + Complex.I • R n - Complex.I • L n = 0 := by
      intro n
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (entireIntegrand s) (-(n : ℝ) : ℂ) ((n : ℝ) + (φ : ℂ) * Complex.I)
        hG_diff.differentiableOn
      have hzre : ((-(n : ℝ) : ℂ)).re = -(n : ℝ) := by simp
      have hzim : ((-(n : ℝ) : ℂ)).im = 0 := by simp
      have hwre : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).re = (n : ℝ) := by simp
      have hwim : (((n : ℝ) : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
      simpa [B, T, R, L, hzre, hzim, hwre, hwim] using h0
    have hB : Tendsto B atTop (nhds (∫ u : ℝ, entireIntegrand s (u : ℂ))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_bot
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hT : Tendsto T atTop
        (nhds (∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_top
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop
    have hα_bound : ∀ α ∈ Set.uIoc (0 : ℝ) φ, |α| ≤ 1 / 2 := by
      intro α hα
      have hmem := Set.uIoc_subset_uIcc hα
      rcases Set.mem_uIcc.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]
        have hφle : φ ≤ 1 / 2 := (le_abs_self φ).trans hφ_abs.le
        linarith
      · rw [abs_of_nonpos h2]
        have hφge : -(1 / 2 : ℝ) ≤ φ := by linarith [neg_abs_le φ, hφ_abs]
        linarith
    have hR : Tendsto R atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|) *
            Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp 20 * Real.exp (|y| * (1 / 2))) *
                Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by
          intro α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) (n : ℝ) α (hα_bound α hα)
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * (1 / 2)) := by
            apply Real.exp_le_exp.mpr
            calc -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * (1 / 2) := by gcongr; exact hα_bound α hα
          calc ‖entireIntegrand s ((n : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp 20 * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by
                simpa [s] using hstep
            _ ≤ 4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) *
                  Real.exp ((σ + 2) * (n : ℝ) - kHalf * Real.exp (n : ℝ)) := by gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [R, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_right σ hk).const_mul
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|)
    have hL : Tendsto L atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ =>
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|) *
            Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ)))) ?_ ?_
      · intro n
        have hb : ∀ α ∈ Set.uIoc (0 : ℝ) φ,
            ‖entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖ ≤
              (4 * Real.exp 20 * Real.exp (|y| * (1 / 2))) *
                Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by
          intro α hα
          have hstep := norm_entireIntegrand_le (σ := σ) (y := y) (-(n : ℝ)) α (hα_bound α hα)
          have hyα : Real.exp (-y * α) ≤ Real.exp (|y| * (1 / 2)) := by
            apply Real.exp_le_exp.mpr
            calc -y * α ≤ |-y * α| := le_abs_self _
              _ = |y| * |α| := by rw [abs_mul, abs_neg]
              _ ≤ |y| * (1 / 2) := by gcongr; exact hα_bound α hα
          calc ‖entireIntegrand s ((-(n : ℝ) : ℂ) + (α : ℂ) * Complex.I)‖
              ≤ 4 * Real.exp 20 * Real.exp (-y * α) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by
                simpa [s] using hstep
            _ ≤ 4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) *
                  Real.exp ((σ + 2) * (-(n : ℝ)) - kHalf * Real.exp (-(n : ℝ))) := by gcongr
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
        simpa [L, mul_assoc, mul_left_comm, mul_comm] using hi
      · simpa using (tendsto_exp_left hσ hk).const_mul
          (4 * Real.exp 20 * Real.exp (|y| * (1 / 2)) * |φ - 0|)
    have hcomb :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop
          (nhds ((∫ u : ℝ, entireIntegrand s (u : ℂ)) -
            (∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)))) := by
      have h1 := ((hB.sub hT).add (hR.const_smul Complex.I)).sub (hL.const_smul Complex.I)
      simpa using h1
    have hzero :
        Tendsto (fun n : ℕ => (B n - T n) + Complex.I • R n - Complex.I • L n) atTop (nhds 0) := by
      simp only [hrect]
      exact tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hcomb hzero)
  have hGamma_le : Real.Gamma (σ + 2) ≤ Real.Gamma 4 + Real.Gamma 5 := by
    let u : ℝ := 5 - (σ + 2)
    let v : ℝ := (σ + 2) - 4
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have huv : u + v = 1 := by dsimp [u, v]; ring
    have hcomb : u • (4 : ℝ) + v • (5 : ℝ) = σ + 2 := by
      simp only [smul_eq_mul, u, v]; ring
    have hconv := Real.convexOn_Gamma.2 (show (4 : ℝ) ∈ Ioi 0 by norm_num)
      (show (5 : ℝ) ∈ Ioi 0 by norm_num) hu hv huv
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
    have h4 : 0 ≤ Real.Gamma 4 := (Real.Gamma_pos_of_pos (by norm_num)).le
    have h5 : 0 ≤ Real.Gamma 5 := (Real.Gamma_pos_of_pos (by norm_num)).le
    nlinarith
  have hk_pow_ge1 : 1 ≤ kHalf ^ (σ + 2) := Real.one_le_rpow hk_ge1 (by linarith)
  have hdiv_le : Real.Gamma (σ + 2) / kHalf ^ (σ + 2) ≤ Real.Gamma 4 + Real.Gamma 5 := by
    calc Real.Gamma (σ + 2) / kHalf ^ (σ + 2)
        ≤ Real.Gamma (σ + 2) / 1 :=
          div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos (by linarith)).le zero_lt_one hk_pow_ge1
      _ = Real.Gamma (σ + 2) := div_one _
      _ ≤ Real.Gamma 4 + Real.Gamma 5 := hGamma_le
  rw [mellin_eq_integral_entireIntegrand s, hshift]
  calc
    ‖∫ u : ℝ, entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)‖
      ≤ ∫ u : ℝ, ‖entireIntegrand s ((u : ℂ) + (φ : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|)) * h u := by
        refine MeasureTheory.integral_mono hint_top.norm (hh_int.const_mul _) ?_
        intro u
        have hb := norm_entireIntegrand_le (σ := σ) (y := y) u φ hφ_abs.le
        simpa [s, h, hyφ, mul_assoc] using hb
    _ = (4 * Real.exp 20 * Real.exp (-(1 / 2) * |y|)) * ∫ u : ℝ, h u :=
        MeasureTheory.integral_const_mul _ _
    _ = (4 * Real.exp 20 * (Real.Gamma (σ + 2) / kHalf ^ (σ + 2))) *
          Real.exp (-(1 / 2) * |y|) := by rw [hh_eval]; ring
    _ ≤ (4 * Real.exp 20 * (Real.Gamma 4 + Real.Gamma 5)) * Real.exp (-(1 / 2) * |y|) := by
        gcongr
    _ = mellinConst * Real.exp (-(1 / 2) * |y|) := rfl


end SmallCondParityReflected
