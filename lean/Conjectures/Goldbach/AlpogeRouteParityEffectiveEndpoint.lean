import Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.DirichletCoeffs
import Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1
import Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.SignedTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open scoped Topology Real Complex
open Set Filter MeasureTheory Complex

noncomputable section

namespace AlpogeRouteParityEffectiveEndpointAux

private def sinc (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

private def wR (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sinc u) ^ 2

private def WR (v : ℝ) : ℝ := ∫ u in Ioi v, wR u

private lemma sinc_eq_real_sinc (u : ℝ) : sinc u = Real.sinc (Real.pi * (u - 1)) := by
  unfold sinc
  by_cases hu : u = 1
  · subst hu; simp
  · rw [ite_eq_right hu, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu))]

private lemma continuous_wR : Continuous wR := by
  have hs : Continuous sinc := by
    rw [show sinc = fun u => Real.sinc (Real.pi * (u - 1)) from funext sinc_eq_real_sinc]
    exact Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const))
  unfold wR
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul (hs.pow 2)

private lemma wR_nonneg (u : ℝ) : 0 ≤ wR u :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma abs_sinc_le_one (u : ℝ) : |sinc u| ≤ 1 := by
  unfold sinc
  by_cases hu : u = 1
  · subst hu; simp
  · rw [ite_eq_right hu, abs_div]
    have hne : |Real.pi * (u - 1)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu))
    exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) hne.symm)).mpr Real.abs_sin_le_abs

private lemma abs_sinc_le_two_mul {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) : |sinc u| ≤ 2 * u := by
  unfold sinc
  have hne : u ≠ 1 := by linarith
  rw [ite_eq_right hne, abs_div]
  have hsin_eq : Real.sin (Real.pi * (u - 1)) = -Real.sin (Real.pi * u) := by
    rw [show Real.pi * (u - 1) = Real.pi * u - Real.pi by ring, Real.sin_sub_pi]
  rw [hsin_eq, abs_neg]
  have hnum : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
    have h := Real.abs_sin_le_abs (x := Real.pi * u)
    rwa [abs_of_pos (mul_pos Real.pi_pos hu0)] at h
  have hden_pos : 0 < Real.pi * (1 - u) := mul_pos Real.pi_pos (by linarith)
  have hden : |Real.pi * (u - 1)| = Real.pi * (1 - u) := by
    rw [show Real.pi * (u - 1) = -(Real.pi * (1 - u)) by ring, abs_neg, abs_of_pos hden_pos]
  rw [hden, div_le_iff₀ hden_pos]
  have hpu : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0.le
  nlinarith

private lemma wR_le_exp (u : ℝ) : wR u ≤ Real.exp 20 * Real.exp (-20 * u) := by
  unfold wR
  have hexp : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hsq : (sinc u) ^ 2 ≤ 1 := by
    have := abs_sinc_le_one u
    nlinarith [abs_nonneg (sinc u), sq_abs (sinc u)]
  have hpos : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma wR_le_four_sq_exp {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    wR u ≤ 4 * Real.exp 20 * (u ^ 2 * Real.exp (-20 * u)) := by
  unfold wR
  have hexp : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hsq : (sinc u) ^ 2 ≤ 4 * u ^ 2 := by
    have h := abs_sinc_le_two_mul hu0 hu1
    nlinarith [abs_nonneg (sinc u), sq_abs (sinc u)]
  have hpos : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma integrableOn_wR_Ioi (v : ℝ) : IntegrableOn wR (Ioi v) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  refine hint.mono' continuous_wR.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wR_nonneg u)]
  exact wR_le_exp u

private lemma WR_nonneg (v : ℝ) : 0 ≤ WR v :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => wR_nonneg u

private lemma WR_le_exp (v : ℝ) : WR v ≤ (Real.exp 20 / 20) * Real.exp (-20 * v) := by
  unfold WR
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  calc
    (∫ u in Ioi v, wR u) ≤ ∫ u in Ioi v, Real.exp 20 * Real.exp (-20 * u) :=
      setIntegral_mono_on (integrableOn_wR_Ioi v) hint measurableSet_Ioi fun u _ => wR_le_exp u
    _ = Real.exp 20 * ∫ u in Ioi v, Real.exp (-20 * u) := integral_const_mul _ _
    _ = Real.exp 20 * (-Real.exp (-20 * v) / (-20)) := by
      rw [integral_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v]
    _ = (Real.exp 20 / 20) * Real.exp (-20 * v) := by ring

private lemma integrableOn_pow_exp_Ioi (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-20 * u)) (Ioi a) := by
  have h1 : IntegrableOn (fun u : ℝ => (Nat.factorial k : ℝ) / 10 ^ k * Real.exp (-10 * u)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-10 : ℝ) < 0) a).const_mul _
  refine h1.mono' ((continuous_id.pow k).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_trans ha (le_of_lt hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (Real.exp_pos _).le)]
  have hpow : (10 * u) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (10 * u) :=
    Real.pow_div_factorial_le_exp (10 * u) (by linarith) k
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have huk : u ^ k ≤ ((Nat.factorial k : ℝ) / 10 ^ k) * Real.exp (10 * u) := by
    rw [mul_pow] at hpow
    have hmul : (10 : ℝ) ^ k * u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (10 * u) := by
      rwa [div_le_iff₀ hfac_pos, mul_comm (Real.exp (10 * u))] at hpow
    rw [div_mul_eq_mul_div, le_div_iff₀ h10_pos, mul_comm (u ^ k)]
    exact hmul
  calc
    u ^ k * Real.exp (-20 * u)
        ≤ ((Nat.factorial k : ℝ) / 10 ^ k * Real.exp (10 * u)) * Real.exp (-20 * u) :=
      mul_le_mul_of_nonneg_right huk (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) / 10 ^ k * Real.exp (-10 * u) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_pow_mul_exp_atTop (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * Real.exp (-20 * R)) atTop (𝓝 0) := by
  have hlo := isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 20) (-(k : ℝ))
  refine hlo.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.rpow_neg hR.le, Real.rpow_natCast, div_inv_eq_mul, mul_comm]

private lemma integral_sq_exp_Ioi_zero :
    (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-20 * u)) = 1 / 4000 := by
  let F : ℝ → ℝ := fun u => -(u ^ 2 / 20 + u / 200 + 1 / 4000) * Real.exp (-20 * u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (u ^ 2 * Real.exp (-20 * u)) u := by
    intro u
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 / 20 + x / 200 + 1 / 4000)) (-(2 * u / 20 + 1 / 200)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 20) (2 * u / 20) u := by
        simpa using (hasDerivAt_pow 2 u).div_const 20
      have h2 : HasDerivAt (fun x : ℝ => x / 200) (1 / 200) u := by
        simpa using (hasDerivAt_id u).div_const 200
      have h3 := ((h1.add h2).add (hasDerivAt_const u (1 / 4000 : ℝ))).neg
      refine h3.congr_deriv ?_; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-20 * x)) (Real.exp (-20 * u) * (-20)) u := by
      have hl : HasDerivAt (fun x : ℝ => -20 * x) (-20) u := by
        simpa using (hasDerivAt_id u).const_mul (-20 : ℝ)
      exact hl.exp
    refine (hp.mul he).congr_deriv ?_; ring
  have hftc : ∀ R : ℝ, (∫ u in (0 : ℝ)..R, u ^ 2 * Real.exp (-20 * u)) = F R - F 0 := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (((continuous_id.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 R)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (integrableOn_pow_exp_Ioi 2 0 le_rfl) tendsto_id
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_atTop 0
    have h1 := tendsto_pow_mul_exp_atTop 1
    have h2 := tendsto_pow_mul_exp_atTop 2
    have hsum := (((h2.const_mul (-(1 / 20 : ℝ))).add (h1.const_mul (-(1 / 200 : ℝ)))).add
      (h0.const_mul (-(1 / 4000 : ℝ))))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun R => by dsimp only [F]; ring
  have hF0 : F 0 = -(1 / 4000 : ℝ) := by dsimp only [F]; norm_num
  have hlim2 : Tendsto (fun R : ℝ => F R - F 0) atTop (𝓝 (1 / 4000 : ℝ)) := by
    rw [hF0]
    have h := hF_lim.sub (tendsto_const_nhds (x := -(1 / 4000 : ℝ)))
    simpa using h
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun R => (hftc R).symm)

private lemma integral_cube_exp_Ioi_zero :
    (∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-20 * u)) = 3 / 80000 := by
  let F : ℝ → ℝ := fun u => -(u ^ 3 / 20 + 3 * u ^ 2 / 400 + 3 * u / 4000 + 3 / 80000) * Real.exp (-20 * u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (u ^ 3 * Real.exp (-20 * u)) u := by
    intro u
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 3 / 20 + 3 * x ^ 2 / 400 + 3 * x / 4000 + 3 / 80000))
        (-(3 * u ^ 2 / 20 + 6 * u / 400 + 3 / 4000)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 20) (3 * u ^ 2 / 20) u := by
        simpa using (hasDerivAt_pow 3 u).div_const 20
      have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2 / 400) (6 * u / 400) u := by
        have := ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).div_const 400
        refine this.congr_deriv ?_; ring
      have h3 : HasDerivAt (fun x : ℝ => 3 * x / 4000) (3 / 4000) u := by
        have := ((hasDerivAt_id u).const_mul (3 : ℝ)).div_const 4000
        refine this.congr_deriv ?_; ring
      have h4 := (((h1.add h2).add h3).add (hasDerivAt_const u (3 / 80000 : ℝ))).neg
      refine h4.congr_deriv ?_; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-20 * x)) (Real.exp (-20 * u) * (-20)) u := by
      have hl : HasDerivAt (fun x : ℝ => -20 * x) (-20) u := by
        simpa using (hasDerivAt_id u).const_mul (-20 : ℝ)
      exact hl.exp
    refine (hp.mul he).congr_deriv ?_; ring
  have hftc : ∀ R : ℝ, (∫ u in (0 : ℝ)..R, u ^ 3 * Real.exp (-20 * u)) = F R - F 0 := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (((continuous_id.pow 3).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 R)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (integrableOn_pow_exp_Ioi 3 0 le_rfl) tendsto_id
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_atTop 0
    have h1 := tendsto_pow_mul_exp_atTop 1
    have h2 := tendsto_pow_mul_exp_atTop 2
    have h3 := tendsto_pow_mul_exp_atTop 3
    have hsum := ((((h3.const_mul (-(1 / 20 : ℝ))).add (h2.const_mul (-(3 / 400 : ℝ)))).add
      (h1.const_mul (-(3 / 4000 : ℝ)))).add (h0.const_mul (-(3 / 80000 : ℝ))))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun R => by dsimp only [F]; ring
  have hF0 : F 0 = -(3 / 80000 : ℝ) := by dsimp only [F]; norm_num
  have hlim2 : Tendsto (fun R : ℝ => F R - F 0) atTop (𝓝 (3 / 80000 : ℝ)) := by
    rw [hF0]
    have h := hF_lim.sub (tendsto_const_nhds (x := -(3 / 80000 : ℝ)))
    simpa using h
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun R => (hftc R).symm)

private lemma integral_lin_exp_Ioi_half :
    (∫ u in Ioi (1 / 2 : ℝ), u * Real.exp (-20 * u)) = (11 / 400) * Real.exp (-10) := by
  let F : ℝ → ℝ := fun u => -(u / 20 + 1 / 400) * Real.exp (-20 * u)
  have hderiv : ∀ u : ℝ, HasDerivAt F (u * Real.exp (-20 * u)) u := by
    intro u
    have hp : HasDerivAt (fun x : ℝ => -(x / 20 + 1 / 400)) (-(1 / 20)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x / 20) (1 / 20) u := by
        simpa using (hasDerivAt_id u).div_const 20
      have h2 := (h1.add (hasDerivAt_const u (1 / 400 : ℝ))).neg
      refine h2.congr_deriv ?_; ring
    have he : HasDerivAt (fun x : ℝ => Real.exp (-20 * x)) (Real.exp (-20 * u) * (-20)) u := by
      have hl : HasDerivAt (fun x : ℝ => -20 * x) (-20) u := by
        simpa using (hasDerivAt_id u).const_mul (-20 : ℝ)
      exact hl.exp
    refine (hp.mul he).congr_deriv ?_; ring
  have hftc : ∀ R : ℝ, (∫ u in (1 / 2 : ℝ)..R, u * Real.exp (-20 * u)) = F R - F (1 / 2) := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      ((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  have hint : IntegrableOn (fun u : ℝ => u * Real.exp (-20 * u)) (Ioi (1 / 2 : ℝ)) := by
    simpa using integrableOn_pow_exp_Ioi 1 (1 / 2) (by norm_num)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 / 2 : ℝ) hint tendsto_id
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_atTop 0
    have h1 := tendsto_pow_mul_exp_atTop 1
    have hsum := (h1.const_mul (-(1 / 20 : ℝ))).add (h0.const_mul (-(1 / 400 : ℝ)))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun R => by dsimp only [F]; ring
  have hFhalf : F (1 / 2) = -((11 / 400) * Real.exp (-10)) := by
    dsimp only [F]; norm_num
  have hlim2 : Tendsto (fun R : ℝ => F R - F (1 / 2)) atTop (𝓝 ((11 / 400) * Real.exp (-10))) := by
    rw [hFhalf]
    have h := hF_lim.sub (tendsto_const_nhds (x := -((11 / 400 : ℝ) * Real.exp (-10))))
    simpa using h
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun R => (hftc R).symm)

private lemma exp_20_lt : Real.exp 20 < 485166000 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ 20 < (2.7182818286 : ℝ) ^ 20 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma exp_10_lt : Real.exp 10 < 22027 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma WR_zero_le : WR 0 ≤ 487000 := by
  unfold WR
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (1 / 2) ∪ Ioi (1 / 2 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    ((integrableOn_wR_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_wR_Ioi (1 / 2))]
  have hpart1 : (∫ u in Ioc (0 : ℝ) (1 / 2), wR u) ≤ Real.exp 20 / 1000 := by
    have hdom1 : IntegrableOn (fun u : ℝ => 4 * Real.exp 20 * (u ^ 2 * Real.exp (-20 * u)))
        (Ioi (0 : ℝ)) := (integrableOn_pow_exp_Ioi 2 0 le_rfl).const_mul _
    calc
      (∫ u in Ioc (0 : ℝ) (1 / 2), wR u)
          ≤ ∫ u in Ioc (0 : ℝ) (1 / 2), 4 * Real.exp 20 * (u ^ 2 * Real.exp (-20 * u)) :=
        setIntegral_mono_on ((integrableOn_wR_Ioi 0).mono_set Ioc_subset_Ioi_self)
          (hdom1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
          fun u hu => wR_le_four_sq_exp hu.1 hu.2
      _ ≤ ∫ u in Ioi (0 : ℝ), 4 * Real.exp 20 * (u ^ 2 * Real.exp (-20 * u)) :=
        setIntegral_mono_set hdom1
          (Filter.Eventually.of_forall fun u => by positivity)
          (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Ioc_subset_Ioi_self, measure_empty]))
      _ = 4 * Real.exp 20 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-20 * u) :=
        integral_const_mul _ _
      _ = 4 * Real.exp 20 * (1 / 4000) := by rw [integral_sq_exp_Ioi_zero]
      _ = Real.exp 20 / 1000 := by ring
  have hpart2 : (∫ u in Ioi (1 / 2 : ℝ), wR u) ≤ Real.exp 10 / 20 := by
    have hdom2 : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi (1 / 2 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) (1 / 2)).const_mul _
    calc
      (∫ u in Ioi (1 / 2 : ℝ), wR u) ≤ ∫ u in Ioi (1 / 2 : ℝ), Real.exp 20 * Real.exp (-20 * u) :=
        setIntegral_mono_on (integrableOn_wR_Ioi (1 / 2)) hdom2 measurableSet_Ioi fun u _ => wR_le_exp u
      _ = Real.exp 20 * ∫ u in Ioi (1 / 2 : ℝ), Real.exp (-20 * u) := integral_const_mul _ _
      _ = Real.exp 20 * (-Real.exp (-20 * (1 / 2 : ℝ)) / (-20)) := by
        rw [integral_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) (1 / 2)]
      _ = (Real.exp 20 * Real.exp (-10)) / 20 := by ring
      _ = Real.exp 10 / 20 := by rw [← Real.exp_add]; norm_num
  linarith [exp_20_lt, exp_10_lt]

private lemma WR_eq_sub_integral {v : ℝ} (hv : 0 ≤ v) :
    WR v = WR 0 - ∫ u in (0 : ℝ)..v, wR u := by
  unfold WR
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi hv).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) v) (Ioi v) := Set.disjoint_left.mpr fun x hx1 hx2 =>
    not_lt_of_ge hx1.2 hx2
  have hsum : (∫ u in Ioi (0 : ℝ), wR u) =
      (∫ u in Ioc (0 : ℝ) v, wR u) + ∫ u in Ioi v, wR u := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      ((integrableOn_wR_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_wR_Ioi v)]
  rw [intervalIntegral.integral_of_le hv]
  linarith

private lemma integral_WR_Ioi_eq :
    (∫ y in Ioi (0 : ℝ), WR y) = ∫ u in Ioi (0 : ℝ), u * wR u := by
  have hcont_WR : ContinuousOn WR (Ici (0 : ℝ)) := by
    have hc : Continuous (fun v : ℝ => WR 0 - ∫ u in (0 : ℝ)..v, wR u) :=
      continuous_const.sub
        (intervalIntegral.continuous_primitive (fun a b => continuous_wR.intervalIntegrable a b) 0)
    exact hc.continuousOn.congr fun v hv => WR_eq_sub_integral hv
  have hderiv_WR : ∀ {v : ℝ}, 0 < v → HasDerivAt WR (-wR v) v := by
    intro v hv
    have h0 : HasDerivAt (fun x : ℝ => WR 0 - ∫ u in (0 : ℝ)..x, wR u) (0 - wR v) v :=
      (hasDerivAt_const v (WR 0)).sub
        (intervalIntegral.integral_hasDerivAt_right (continuous_wR.intervalIntegrable 0 v)
          (continuous_wR.stronglyMeasurableAtFilter volume (𝓝 v)) continuous_wR.continuousAt)
    rw [zero_sub] at h0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact WR_eq_sub_integral (le_of_lt hx)
  have hint_WR : IntegrableOn WR (Ioi (0 : ℝ)) := by
    have hint : IntegrableOn (fun v : ℝ => (Real.exp 20 / 20) * Real.exp (-20 * v)) (Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) 0).const_mul _
    refine hint.mono' ((hcont_WR.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (WR_nonneg v)]; exact WR_le_exp v)
  have hint_uw : IntegrableOn (fun u : ℝ => u * wR u) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp 20 * (u ^ 1 * Real.exp (-20 * u))) (Ioi (0 : ℝ)) :=
      (integrableOn_pow_exp_Ioi 1 0 le_rfl).const_mul _
    refine hdom.mono' (continuous_id.mul continuous_wR).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0.le (wR_nonneg u)), pow_one]
    calc
      u * wR u ≤ u * (Real.exp 20 * Real.exp (-20 * u)) :=
        mul_le_mul_of_nonneg_left (wR_le_exp u) hu0.le
      _ = Real.exp 20 * (u * Real.exp (-20 * u)) := by ring
  have hR_eq : ∀ R : ℝ, 0 ≤ R →
      (∫ v in (0 : ℝ)..R, WR v) = R * WR R + ∫ u in (0 : ℝ)..R, u * wR u := by
    intro R hR
    let Φ : ℝ → ℝ := fun v => v * WR v + ∫ u in (0 : ℝ)..v, u * wR u
    have hcont : ContinuousOn Φ (Icc 0 R) := by
      refine (continuousOn_id.mul (hcont_WR.mono fun x (hx : x ∈ Icc (0 : ℝ) R) => hx.1)).add ?_
      exact (intervalIntegral.continuous_primitive
        (fun a b => (continuous_id.mul continuous_wR).intervalIntegrable a b) 0).continuousOn
    have hderiv : ∀ v ∈ Ioo (0 : ℝ) R, HasDerivAt Φ (WR v) v := by
      intro v hv
      have hd1 : HasDerivAt (fun x : ℝ => x * WR x) (1 * WR v + v * (-wR v)) v :=
        (hasDerivAt_id v).mul (hderiv_WR hv.1)
      have hd2 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, u * wR u) (v * wR v) v :=
        intervalIntegral.integral_hasDerivAt_right
          ((continuous_id.mul continuous_wR).intervalIntegrable 0 v)
          ((continuous_id.mul continuous_wR).stronglyMeasurableAtFilter volume (𝓝 v))
          (continuous_id.mul continuous_wR).continuousAt
      refine (hd1.add hd2).congr_deriv ?_; ring
    have hint : IntervalIntegrable WR volume 0 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      exact hcont_WR.mono fun x hx => hx.1
    simpa [Φ] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hderiv hint
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_WR tendsto_id
  have hlim2 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_uw tendsto_id
  have hlim0 : Tendsto (fun R : ℝ => R * WR R) atTop (𝓝 0) := by
    have htop : Tendsto (fun R : ℝ => (Real.exp 20 / 20) * (R ^ 1 * Real.exp (-20 * R))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_atTop 1).const_mul (Real.exp 20 / 20)
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact mul_nonneg hR (WR_nonneg R)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [pow_one]
      calc
        R * WR R ≤ R * ((Real.exp 20 / 20) * Real.exp (-20 * R)) :=
          mul_le_mul_of_nonneg_left (WR_le_exp R) hR
        _ = (Real.exp 20 / 20) * (R * Real.exp (-20 * R)) := by ring
  have hsum := hlim0.add hlim2
  rw [zero_add] at hsum
  exact tendsto_nhds_unique hlim1 (hsum.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hR_eq R hR).symm))

private lemma integral_WR_Ioi_le : (∫ y in Ioi (0 : ℝ), WR y) ≤ 74000 := by
  rw [integral_WR_Ioi_eq]
  have hint_uw : IntegrableOn (fun u : ℝ => u * wR u) (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp 20 * (u ^ 1 * Real.exp (-20 * u))) (Ioi (0 : ℝ)) :=
      (integrableOn_pow_exp_Ioi 1 0 le_rfl).const_mul _
    refine hdom.mono' (continuous_id.mul continuous_wR).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu0.le (wR_nonneg u)), pow_one]
    calc
      u * wR u ≤ u * (Real.exp 20 * Real.exp (-20 * u)) :=
        mul_le_mul_of_nonneg_left (wR_le_exp u) hu0.le
      _ = Real.exp 20 * (u * Real.exp (-20 * u)) := by ring
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) (1 / 2) ∪ Ioi (1 / 2 : ℝ) :=
    (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioi (1 / 2 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint_uw.mono_set Ioc_subset_Ioi_self) (hint_uw.mono_set (Ioi_subset_Ioi (by norm_num)))]
  have hpart1 : (∫ u in Ioc (0 : ℝ) (1 / 2), u * wR u) ≤ 3 * Real.exp 20 / 20000 := by
    have hdom1 : IntegrableOn (fun u : ℝ => 4 * Real.exp 20 * (u ^ 3 * Real.exp (-20 * u)))
        (Ioi (0 : ℝ)) := (integrableOn_pow_exp_Ioi 3 0 le_rfl).const_mul _
    calc
      (∫ u in Ioc (0 : ℝ) (1 / 2), u * wR u)
          ≤ ∫ u in Ioc (0 : ℝ) (1 / 2), 4 * Real.exp 20 * (u ^ 3 * Real.exp (-20 * u)) := by
        refine setIntegral_mono_on (hint_uw.mono_set Ioc_subset_Ioi_self)
          (hdom1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
        have h := mul_le_mul_of_nonneg_left (wR_le_four_sq_exp hu.1 hu.2) hu.1.le
        linarith [show u * (4 * Real.exp 20 * (u ^ 2 * Real.exp (-20 * u))) =
          4 * Real.exp 20 * (u ^ 3 * Real.exp (-20 * u)) by ring]
      _ ≤ ∫ u in Ioi (0 : ℝ), 4 * Real.exp 20 * (u ^ 3 * Real.exp (-20 * u)) :=
        setIntegral_mono_set hdom1
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
            have hu0 : (0 : ℝ) < u := hu
            positivity)
          (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Ioc_subset_Ioi_self, measure_empty]))
      _ = 4 * Real.exp 20 * ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-20 * u) := integral_const_mul _ _
      _ = 4 * Real.exp 20 * (3 / 80000) := by rw [integral_cube_exp_Ioi_zero]
      _ = 3 * Real.exp 20 / 20000 := by ring
  have hpart2 : (∫ u in Ioi (1 / 2 : ℝ), u * wR u) ≤ (11 / 400) * Real.exp 10 := by
    have hdom2 : IntegrableOn (fun u : ℝ => Real.exp 20 * (u * Real.exp (-20 * u))) (Ioi (1 / 2 : ℝ)) := by
      have h : IntegrableOn (fun u : ℝ => Real.exp 20 * (u ^ 1 * Real.exp (-20 * u))) (Ioi (1 / 2 : ℝ)) :=
        (integrableOn_pow_exp_Ioi 1 (1 / 2) (by norm_num)).const_mul (Real.exp 20)
      exact h.congr_fun (fun u _ => by simp only [pow_one]) measurableSet_Ioi
    calc
      (∫ u in Ioi (1 / 2 : ℝ), u * wR u)
          ≤ ∫ u in Ioi (1 / 2 : ℝ), Real.exp 20 * (u * Real.exp (-20 * u)) := by
        refine setIntegral_mono_on (hint_uw.mono_set (Ioi_subset_Ioi (by norm_num)))
          hdom2 measurableSet_Ioi fun u hu => ?_
        have hu0 : 0 < u := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu
        have h := mul_le_mul_of_nonneg_left (wR_le_exp u) hu0.le
        linarith [show u * (Real.exp 20 * Real.exp (-20 * u)) = Real.exp 20 * (u * Real.exp (-20 * u)) by ring]
      _ = Real.exp 20 * ∫ u in Ioi (1 / 2 : ℝ), u * Real.exp (-20 * u) := integral_const_mul _ _
      _ = Real.exp 20 * ((11 / 400) * Real.exp (-10)) := by rw [integral_lin_exp_Ioi_half]
      _ = (11 / 400) * (Real.exp 20 * Real.exp (-10)) := by ring
      _ = (11 / 400) * Real.exp 10 := by rw [← Real.exp_add]; norm_num
  linarith [exp_20_lt, exp_10_lt]

private lemma harmonic_le_one_add_log : ∀ N : ℕ, 1 ≤ N →
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsum : (∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ)⁻¹) =
          (∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), add_comm]
      rw [hsum]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hratio : (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio
        rw [Real.log_div hk_pos.ne' (by positivity)] at hlog
        have halg : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        linarith
      linarith [ih hk1]

private lemma one_add_log_le_rpow {N : ℕ} (hN : 4000000000000000000 ≤ N) :
    1 + Real.log (N : ℝ) ≤ 44 * ((N : ℝ) / (4000000000000000000 : ℝ)) ^ (3 / 4 : ℝ) := by
  set N0 : ℝ := 4000000000000000000
  have hN0_pos : 0 < N0 := by norm_num [N0]
  have hN_ge : N0 ≤ (N : ℝ) := by dsimp only [N0]; exact_mod_cast hN
  have hN_pos : 0 < (N : ℝ) := lt_of_lt_of_le hN0_pos hN_ge
  have hlogN0 : Real.log N0 < 43 := by
    rw [Real.log_lt_iff_lt_exp hN0_pos]
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ 43 < (Real.exp 1) ^ 43 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num [N0] at hpow ⊢
    linarith
  set t : ℝ := ((N : ℝ) / N0) ^ (3 / 4 : ℝ)
  have ht_ge : 1 ≤ t := Real.one_le_rpow ((one_le_div hN0_pos).mpr hN_ge) (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge
  have hlog_ratio : Real.log ((N : ℝ) / N0) = (4 / 3 : ℝ) * Real.log t := by
    dsimp only [t]
    rw [Real.log_rpow (div_pos hN_pos hN0_pos)]
    ring
  have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlogN : Real.log (N : ℝ) = Real.log N0 + Real.log ((N : ℝ) / N0) := by
    rw [Real.log_div hN_pos.ne' hN0_pos.ne']; ring
  nlinarith

end AlpogeRouteParityEffectiveEndpointAux

theorem Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ)^(-z))/((p : ℂ)-1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1-(p : ℂ)^(-1+z))*(1-(p : ℂ)^(-1-z))/(1-1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℂ := fun u => ((Real.exp (20*(1-u))*(sinc u)^2 : ℝ) : ℂ)
    ∀ (N : ℕ), 4000000000000000000 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 →
      let z : ℝ → ℂ := fun y => (δ : ℂ)+(y : ℂ)*Complex.I
      let H : ℂ → ℂ := fun s =>
        ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ)^(-s) * E q s
      ‖((N : ℂ)/(N.totient : ℂ))*((2*Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y : ℝ, (N : ℂ)^(z y)*H (z y)*
          (riemannZeta (z y)*riemannZeta (1+z y)/(z y))*mellin w (1+z y))‖ ≤
        (N : ℝ)/400) := by
  dsimp only
  intro N hN δ hδ hδ8
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨a, ha0, ha_abs, ha_zero, ha_l1, ha_H⟩ :=
    Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.DirichletCoeffs.main N hN2
  dsimp only at ha_H
  have hnorm_l1 := Conjectures.Goldbach.AlpogeRouteParityDirichletNormalizedL1 N hN2
  have htr := Conjectures.Goldbach.AlpogeRouteParityEffectiveEndpoint.SignedTransfer.main a ha0 ha_abs ha_zero
    (N : ℝ) δ N hN_pos hδ hδ8 hN1
  have hJ_bound := htr.2.2
  have hint_eq :
      (∫ y : ℝ, (N : ℂ) ^ ((δ : ℂ) + (y : ℂ) * Complex.I) *
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          ((ArithmeticFunction.moebius q : ℂ) +
            if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0) *
          (q : ℂ) ^ (-((δ : ℂ) + (y : ℂ) * Complex.I)) *
          ((∏ p ∈ q.primeFactors,
              (1 - (p : ℂ) ^ (-1 + ((δ : ℂ) + (y : ℂ) * Complex.I))) *
                (1 - (p : ℂ) ^ (-1 - ((δ : ℂ) + (y : ℂ) * Complex.I))) / (1 - 1 / (p : ℂ)) ^ 2) *
            ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then
              1 - ((1 - (p : ℂ) ^ (-((δ : ℂ) + (y : ℂ) * Complex.I))) / ((p : ℂ) - 1)) ^ 2
            else 1)) *
        (riemannZeta ((δ : ℂ) + (y : ℂ) * Complex.I) *
          riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) *
        mellin (fun u => ((Real.exp (20 * (1 - u)) *
          (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2 : ℝ) : ℂ))
          (1 + ((δ : ℂ) + (y : ℂ) * Complex.I))) =
      (∫ y : ℝ, (N : ℂ) ^ ((δ : ℂ) + (y : ℂ) * Complex.I) *
        (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((δ : ℂ) + (y : ℂ) * Complex.I))) *
        (riemannZeta ((δ : ℂ) + (y : ℂ) * Complex.I) *
          riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) *
        mellin (fun u => ((Real.exp (20 * (1 - u)) *
          (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2 : ℝ) : ℂ))
          (1 + ((δ : ℂ) + (y : ℂ) * Complex.I))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : 0 ≤ ((δ : ℂ) + (y : ℂ) * Complex.I).re := by simp [hδ.le]
    rw [← ha_H ((δ : ℂ) + (y : ℂ) * Complex.I) hre]
  rw [mul_assoc, norm_mul, hint_eq]
  have hratio_norm : ‖(N : ℂ) / (N.totient : ℂ)‖ = (N : ℝ) / (N.totient : ℝ) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [hratio_norm]
  have hratio_nn : 0 ≤ (N : ℝ) / (N.totient : ℝ) := by positivity
  have hL1_tot : ((N : ℝ) / (N.totient : ℝ)) * (∑' n : ℕ, |a n|) ≤ 9000 * (N : ℝ) ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left ha_l1 hratio_nn).trans hnorm_l1
  set W0 : ℝ := AlpogeRouteParityEffectiveEndpointAux.WR 0
  set B : ℝ := ∫ y in Ioi (0 : ℝ), AlpogeRouteParityEffectiveEndpointAux.WR y
  set HN : ℝ := ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹
  have hW0_le : W0 ≤ 487000 := AlpogeRouteParityEffectiveEndpointAux.WR_zero_le
  have hB_le : B ≤ 74000 := AlpogeRouteParityEffectiveEndpointAux.integral_WR_Ioi_le
  have hHN_le : HN ≤ 1 + Real.log (N : ℝ) := AlpogeRouteParityEffectiveEndpointAux.harmonic_le_one_add_log N hN1
  have hlog_le : 1 + Real.log (N : ℝ) ≤ 44 * ((N : ℝ) / (4000000000000000000 : ℝ)) ^ (3 / 4 : ℝ) :=
    AlpogeRouteParityEffectiveEndpointAux.one_add_log_le_rpow hN
  have hW0_nn : 0 ≤ W0 := AlpogeRouteParityEffectiveEndpointAux.WR_nonneg 0
  have hHN_nn : 0 ≤ HN := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun y _ =>
    AlpogeRouteParityEffectiveEndpointAux.WR_nonneg y
  set N0 : ℝ := 4000000000000000000
  have hN0_pos : 0 < N0 := by norm_num [N0]
  have hr_ge : 1 ≤ ((N : ℝ) / N0) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow ((one_le_div hN0_pos).mpr (by dsimp only [N0]; exact_mod_cast hN)) (by norm_num)
  have hfac_le : W0 * HN + (N : ℝ) / (N : ℝ) * B ≤
      21502000 * ((N : ℝ) / N0) ^ (3 / 4 : ℝ) := by
    rw [div_self hN_pos.ne', one_mul]
    have h1 : W0 * HN ≤ 487000 * (44 * ((N : ℝ) / N0) ^ (3 / 4 : ℝ)) :=
      mul_le_mul hW0_le (hHN_le.trans hlog_le) hHN_nn (by norm_num)
    have h2 : B ≤ 74000 * ((N : ℝ) / N0) ^ (3 / 4 : ℝ) := by nlinarith
    linarith
  have hfac_nn : 0 ≤ W0 * HN + (N : ℝ) / (N : ℝ) * B := by
    rw [div_self hN_pos.ne', one_mul]; exact add_nonneg (mul_nonneg hW0_nn hHN_nn) hB_nn
  have hJ_bound' : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y : ℝ, (N : ℂ) ^ ((δ : ℂ) + (y : ℂ) * Complex.I) *
        (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((δ : ℂ) + (y : ℂ) * Complex.I))) *
        (riemannZeta ((δ : ℂ) + (y : ℂ) * Complex.I) *
          riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) *
        mellin (fun u => ((Real.exp (20 * (1 - u)) *
          (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2 : ℝ) : ℂ))
          (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      (∑' n : ℕ, |a n|) * (W0 * HN + (N : ℝ) / (N : ℝ) * B) := hJ_bound
  have hconst : (9000 * 21502000 : ℝ) / N0 ^ (3 / 4 : ℝ) ≤ 1 / 400 := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hN0_pos _) (by norm_num : (0 : ℝ) < 400)]
    have hpow4 : ((9000 * 21502000 * 400 : ℝ)) ^ (4 : ℕ) ≤ (N0 ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast (N0 ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hN0_pos.le]
      norm_num [N0]
    have hle : (9000 * 21502000 * 400 : ℝ) ≤ N0 ^ (3 / 4 : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hgt4 : (N0 ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < ((9000 * 21502000 * 400 : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hgt (Real.rpow_nonneg hN0_pos.le _) (by norm_num)
      linarith
    linarith
  have hrpow_mul : (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) / N0) ^ (3 / 4 : ℝ) = (N : ℝ) / N0 ^ (3 / 4 : ℝ) := by
    rw [Real.div_rpow hN_pos.le hN0_pos.le, mul_div_assoc', ← Real.rpow_add hN_pos]
    norm_num
  calc
    (N : ℝ) / (N.totient : ℝ) *
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ y : ℝ, (N : ℂ) ^ ((δ : ℂ) + (y : ℂ) * Complex.I) *
            (∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-((δ : ℂ) + (y : ℂ) * Complex.I))) *
            (riemannZeta ((δ : ℂ) + (y : ℂ) * Complex.I) *
              riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)) / ((δ : ℂ) + (y : ℂ) * Complex.I)) *
            mellin (fun u => ((Real.exp (20 * (1 - u)) *
              (if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))) ^ 2 : ℝ) : ℂ))
              (1 + ((δ : ℂ) + (y : ℂ) * Complex.I)))‖
        ≤ (N : ℝ) / (N.totient : ℝ) * ((∑' n : ℕ, |a n|) * (W0 * HN + (N : ℝ) / (N : ℝ) * B)) :=
      mul_le_mul_of_nonneg_left hJ_bound' hratio_nn
    _ = ((N : ℝ) / (N.totient : ℝ) * (∑' n : ℕ, |a n|)) * (W0 * HN + (N : ℝ) / (N : ℝ) * B) := by
      ring
    _ ≤ (9000 * (N : ℝ) ^ (1 / 4 : ℝ)) * (21502000 * ((N : ℝ) / N0) ^ (3 / 4 : ℝ)) :=
      mul_le_mul hL1_tot hfac_le hfac_nn (by positivity)
    _ = (9000 * 21502000 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) / N0) ^ (3 / 4 : ℝ)) := by ring
    _ = ((9000 * 21502000 : ℝ) / N0 ^ (3 / 4 : ℝ)) * (N : ℝ) := by rw [hrpow_mul]; ring
    _ ≤ (1 / 400 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hconst hN_pos.le
    _ = (N : ℝ) / 400 := by ring
