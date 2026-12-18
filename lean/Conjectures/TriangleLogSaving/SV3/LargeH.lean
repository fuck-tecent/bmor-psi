import Conjectures.TriangleLogSaving.SV3.Shift

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.AnalyticTools
open LixiangAnalyticNumberTheory.DirichletSeries

namespace Conjectures.TriangleLogSaving.SV3Aux

noncomputable section

private lemma svF_vertical_continuous (hRH : RiemannHypothesisProp) {σ : ℝ}
    (hσ1 : σ < 1) (h2σ : 1 / 2 < 2 * σ) :
    Continuous (fun t : ℝ => svF ((σ : ℂ) + (t : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]; intro t
  have hs1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2s : 1 / 2 < (2 * ((σ : ℂ) + (t : ℂ) * I)).re := by simp; linarith
  have hc1 : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) := by fun_prop
  have hc2 : Continuous (fun u : ℝ => 2 * ((σ : ℂ) + (u : ℂ) * I)) := by fun_prop
  have h1 : ContinuousAt (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * I)) t :=
    ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (σ : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hs1).continuousAt hc1.continuousAt
  have h2 : ContinuousAt (fun u : ℝ => riemannZetaInv (2 * ((σ : ℂ) + (u : ℂ) * I))) t :=
    ContinuousAt.comp (g := riemannZetaInv) (f := fun u : ℝ => 2 * ((σ : ℂ) + (u : ℂ) * I))
      ((riemannHypothesisProp_iff_analyticOnNhd_riemannZetaInv.mp hRH) _ h2s).continuousAt hc2.continuousAt
  exact h1.mul h2

private lemma sv_large_h_hi_single (Fv : ℝ → ℂ) (hFv_cont : Continuous Fv)
    {η κ δ C_v Y h : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (_hκ0 : 0 < κ) (_hδ : 0 < δ)
    (hCv : 0 < C_v) (hY0 : 0 < Y) (_hh1 : 1 ≤ h) (hhY : h ≤ Y)
    (hh_exp_le : Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) ≤ h ^ ((1 / 2 : ℝ) + δ)) :
    let σ : ℝ := 1 / 4 + η
    let T0 : ℝ := Y / h
    ∀ (a b : ℝ), a ≤ b →
      (∫ t in a..b, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) →
      ContinuousOn (fun u : ℝ =>
        ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2)
        (Set.Icc Y (3 * Y)) ∧
      (∫ u in Set.Icc Y (3 * Y),
        ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2) ≤
        (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) := by
  intro σ T0
  have hh0 : 0 < h := by linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 / 2 := by dsimp only [σ]; linarith
  have hT0_ge1 : 1 ≤ T0 := (one_le_div hh0).mpr hhY
  intro a b hab hbd_ab
  by_cases hab_eq : a = b
  · subst hab_eq
    simp only [intervalIntegral.integral_same, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      MeasureTheory.integral_zero]
    exact ⟨continuousOn_const, by positivity⟩
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    let mid : ℝ := (a + b) / 2
    let L : ℝ := (b - a) / 2
    have hL_pos : 0 < L := by dsimp only [L]; linarith
    let g : ℝ → ℂ := fun t => Fv (t + mid) / ((σ : ℂ) + ((t + mid : ℝ) : ℂ) * I)
    have hg_cont : ContinuousOn g (Set.Icc (-L) L) :=
      ((hFv_cont.comp (continuous_id.add continuous_const)).div (by fun_prop) fun t h => by
        have := congrArg Complex.re h; simp [σ] at this; linarith).continuousOn
    have hnorm_eq : ∀ u : ℝ, 0 < u →
        ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2 =
        u ^ (2 * σ) * ‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 := by
      intro u hu
      have hsh := intervalIntegral.integral_comp_add_right
        (fun t => Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) mid
        (a := -L) (b := L)
      have ha' : -L + mid = a := by dsimp only [L, mid]; ring
      have hb' : L + mid = b := by dsimp only [L, mid]; ring
      rw [ha', hb'] at hsh
      rw [← hsh]
      have hfact : ∀ t : ℝ, Fv (t + mid) * ((u : ℂ) ^ ((σ : ℂ) + ((t + mid : ℝ) : ℂ) * I) /
          ((σ : ℂ) + ((t + mid : ℝ) : ℂ) * I)) =
          (((u ^ σ : ℝ) : ℂ) * Complex.exp (((mid * Real.log u : ℝ) : ℂ) * I)) *
          (g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)) := by
        intro t
        dsimp only [g]
        have hcp : (u : ℂ) ^ ((σ : ℂ) + ((t + mid : ℝ) : ℂ) * I) =
            ((u ^ σ : ℝ) : ℂ) * Complex.exp (((mid * Real.log u : ℝ) : ℂ) * I) *
            Complex.exp (((t * Real.log u : ℝ) : ℂ) * I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
            ← Complex.ofReal_log hu.le, Real.rpow_def_of_pos hu, Complex.ofReal_exp,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [hcp]; ring
      simp_rw [hfact, intervalIntegral.integral_const_mul]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _),
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hu.le]
      congr 2; push_cast; ring
    have hfp := fejer_plancherel_L2 hL_pos hY0 hg_cont
    have hg_int_eq : (∫ t in (-L)..L, ‖g t‖ ^ 2) = ∫ t in a..b, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
      have hsh := intervalIntegral.integral_comp_add_right
        (fun t => ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) mid (a := -L) (b := L)
      have ha' : -L + mid = a := by dsimp only [L, mid]; ring
      have hb' : L + mid = b := by dsimp only [L, mid]; ring
      rw [ha', hb'] at hsh
      exact hsh
    rw [hg_int_eq] at hfp
    have hu_pow_le : ∀ u ∈ Set.Icc Y (3 * Y), u ^ (2 * σ + 1) ≤ 9 * Y ^ (2 * σ + 1) := by
      intro u hu
      have h1 : u ^ (2 * σ + 1) ≤ (3 * Y) ^ (2 * σ + 1) :=
        Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by positivity)
      rw [Real.mul_rpow (by norm_num) hY0.le] at h1
      have h3 : (3 : ℝ) ^ (2 * σ + 1) ≤ 9 := by
        calc (3 : ℝ) ^ (2 * σ + 1) ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 9 := by rw [Real.rpow_two]; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    have hpt_u : ∀ u ∈ Set.Icc Y (3 * Y),
        ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2 ≤
        (9 * Y ^ (2 * σ + 1)) * (‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hY0 hu.1
      rw [hnorm_eq u hu0]
      have hmul : u ^ (2 * σ) = u ^ (2 * σ + 1) / u := by
        rw [Real.rpow_add hu0, Real.rpow_one, mul_div_cancel_right₀ _ hu0.ne']
      rw [hmul, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hu_pow_le u hu) (div_nonneg (sq_nonneg _) hu0.le)
    -- Integrability on [Y, 3*Y]
    have hcont_P : ContinuousOn (fun u : ℝ => ‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u)
        (Set.Icc Y (3 * Y)) := by
      have hc_int : Continuous (fun v : ℝ => ∫ t in (-L)..L, g t * Complex.exp (((t * v : ℝ) : ℂ) * I)) := by
        rw [continuous_iff_continuousAt]; intro v₀
        obtain ⟨t_m, _, ht_m⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hg_cont.norm
        have heq : (fun v : ℝ => ∫ t in (-L)..L, g t * Complex.exp (((t * v : ℝ) : ℂ) * I)) =
            fun v : ℝ => ∫ t in Set.Ioc (-L) L, g t * Complex.exp (((t * v : ℝ) : ℂ) * I) := by
          funext v; exact intervalIntegral.integral_of_le (by linarith)
        rw [heq]
        refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖g t_m‖)
          (Eventually.of_forall fun v => ((hg_cont.mul (by fun_prop)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          (Eventually.of_forall fun v => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (Eventually.of_forall fun t => continuousAt_const.mul (by fun_prop))
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact isMaxOn_iff.mp ht_m t (Set.Ioc_subset_Icc_self ht)
      have hlog_c : ContinuousOn Real.log (Set.Icc Y (3 * Y)) :=
        Real.continuousOn_log.mono fun u hu => (lt_of_lt_of_le hY0 hu.1).ne'
      exact ((hc_int.comp_continuousOn hlog_c).norm.pow 2).div
        continuousOn_id fun u hu => (lt_of_lt_of_le hY0 hu.1).ne'
    have hcont_lhs : ContinuousOn
        (fun u : ℝ => ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2)
        (Set.Icc Y (3 * Y)) := by
      have hpow_c : ContinuousOn (fun u : ℝ => u ^ (2 * σ + 1)) (Set.Icc Y (3 * Y)) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (lt_of_lt_of_le hY0 hu.1).ne'
      have hmul_c : ContinuousOn (fun u : ℝ => u ^ (2 * σ + 1) *
          (‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u))
          (Set.Icc Y (3 * Y)) := hpow_c.mul hcont_P
      refine ContinuousOn.congr hmul_c fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le hY0 hu.1
      rw [hnorm_eq u hu0, Real.rpow_add hu0, Real.rpow_one]
      set cI : ℝ := ‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2
      field_simp [hu0.ne']
    have halg_exp : Y ^ (2 * σ + 1) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) =
        Y * (Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)) := by
      dsimp only [T0]
      rw [Real.div_rpow hY0.le hh0.le]
      have h1 : Y ^ (2 * σ + 1) * Y ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) = Y * Y ^ (4 * κ) := by
        rw [← Real.rpow_add hY0]
        conv_rhs => lhs; rw [← Real.rpow_one Y]
        rw [← Real.rpow_add hY0]
        congr 1; dsimp only [σ]; ring
      have h2 : (h ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ))⁻¹ = h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) := by
        rw [← Real.rpow_neg hh0.le]; congr 1; ring
      rw [div_eq_mul_inv, h2, ← mul_assoc, h1]; ring
    have hpi4 : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
    refine ⟨hcont_lhs, ?_⟩
    calc (∫ u in Set.Icc Y (3 * Y),
            ‖∫ t in a..b, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ^ 2)
        ≤ ∫ u in Set.Icc Y (3 * Y), (9 * Y ^ (2 * σ + 1)) *
            (‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u) :=
          MeasureTheory.setIntegral_mono_on (hcont_lhs.integrableOn_compact isCompact_Icc)
            ((hcont_P.integrableOn_compact isCompact_Icc).const_mul _) measurableSet_Icc hpt_u
      _ = (9 * Y ^ (2 * σ + 1)) * ∫ u in Set.Icc Y (3 * Y),
            ‖∫ t in (-L)..L, g t * Complex.exp (((t * Real.log u : ℝ) : ℂ) * I)‖ ^ 2 / u :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (9 * Y ^ (2 * σ + 1)) * (8 * Real.pi * ∫ t in a..b, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hfp (by positivity)
      _ ≤ (9 * Y ^ (2 * σ + 1)) * (26 * ((16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hpi4 hbd_ab (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by norm_num)
      _ = (3744 * C_v ^ 2 / η) * (Y ^ (2 * σ + 1) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) := by ring
      _ = (3744 * C_v ^ 2 / η) * Y * (Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)) := by rw [halg_exp]; ring
      _ ≤ (3744 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
          mul_le_mul_of_nonneg_left hh_exp_le (by positivity)
      _ ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) := by
          have h0 : 0 ≤ (C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) := by positivity
          have h1 : (3744 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) =
              3744 * ((C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ)) := by ring
          have h2 : (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) =
              4000 * ((C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ)) := by ring
          linarith

private lemma sv_large_h_low_L2 (Fv : ℝ → ℂ) (hFv_cont : Continuous Fv)
    {η κ δ C_v Y h : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 8) (_hκ0 : 0 < κ) (_hδ : 0 < δ)
    (hCv : 0 < C_v) (hY0 : 0 < Y) (_hh1 : 1 ≤ h) (hhY : h ≤ Y)
    (hpow_low : (∫ t in (-(Y / h))..(Y / h), ‖Fv t‖ ^ 2) ≤ (8 * C_v ^ 2) * (Y / h) ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ))
    (hh_exp_le : Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) ≤ h ^ ((1 / 2 : ℝ) + δ)) :
    let σ : ℝ := 1 / 4 + η
    let T0 : ℝ := Y / h
    let ILow : ℝ → ℂ := fun u =>
      ∫ t in (-T0)..T0, Fv t * ((((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) - (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I))
    IntegrableOn (fun u => ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)) ∧
    (∫ u in Set.Icc Y (2 * Y), ‖ILow u‖ ^ 2) ≤ (2000 * C_v ^ 2) * Y * h ^ ((1 / 2 : ℝ) + δ) := by
  intro σ T0 ILow
  have hh0 : 0 < h := by linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 / 2 := by dsimp only [σ]; linarith
  have hT0_ge1 : 1 ≤ T0 := (one_le_div hh0).mpr hhY
  let P_lo : ℝ → ℂ := fun x => ∫ t in (-T0)..T0, Fv t * Complex.exp (((t * Real.log x : ℝ) : ℂ) * I)
  have hP_lo_cont : ContinuousOn P_lo (Set.Ioi 0) := by
    have hc_v : Continuous (fun v : ℝ => ∫ t in (-T0)..T0, Fv t * Complex.exp (((t * v : ℝ) : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]; intro v₀
      obtain ⟨t_m, _, ht_m⟩ := (isCompact_Icc : IsCompact (Set.Icc (-T0) T0)).exists_isMaxOn
        ⟨0, by linarith, by linarith⟩ hFv_cont.continuousOn.norm
      have heq : (fun v : ℝ => ∫ t in (-T0)..T0, Fv t * Complex.exp (((t * v : ℝ) : ℂ) * I)) =
          fun v : ℝ => ∫ t in Set.Ioc (-T0) T0, Fv t * Complex.exp (((t * v : ℝ) : ℂ) * I) := by
        funext v; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => ‖Fv t_m‖)
        (Eventually.of_forall fun v => (by fun_prop : Continuous fun t : ℝ => Fv t * Complex.exp (((t * v : ℝ) : ℂ) * I)).aestronglyMeasurable)
        (Eventually.of_forall fun v => ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (Eventually.of_forall fun t => continuousAt_const.mul (by fun_prop))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact isMaxOn_iff.mp ht_m t (Set.Ioc_subset_Icc_self ht)
    exact hc_v.comp_continuousOn (Real.continuousOn_log.mono fun x hx => (Set.mem_Ioi.mp hx).ne')
  have hILow_ftc : ∀ u ∈ Set.Icc Y (2 * Y),
      ILow u = ∫ w in (0 : ℝ)..h, ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w)) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hY0 hu.1
    have hftc_t : ∀ t : ℝ,
        (((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) - (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I) =
        ∫ w in (0 : ℝ)..h, (((u + w) ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (((t * Real.log (u + w) : ℝ) : ℂ) * I) := by
      intro t
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      have hs0 : s ≠ 0 := fun h' => by have := congrArg Complex.re h'; simp [s, σ] at this; linarith
      have hd : ∀ w ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun x : ℝ => ((u + x : ℝ) : ℂ) ^ s / s) (((u + w : ℝ) : ℂ) ^ (s - 1)) w := by
        intro w hw
        rw [Set.uIcc_of_le hh0.le] at hw
        have huw : 0 < u + w := by linarith [hw.1]
        have huw_c : ((u + w : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huw.ne'
        have hlog : HasDerivAt (fun x : ℝ => Real.log (u + x)) ((u + w)⁻¹ * 1) w :=
          (Real.hasDerivAt_log huw.ne').comp w ((hasDerivAt_id w).const_add u)
        have hlogc : HasDerivAt (fun x : ℝ => ((Real.log (u + x) : ℝ) : ℂ)) (((u + w)⁻¹ : ℝ) : ℂ) w := by
          simpa using hlog.ofReal_comp
        have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log (u + x) : ℝ) : ℂ) * s))
            (Complex.exp (((Real.log (u + w) : ℝ) : ℂ) * s) * ((((u + w)⁻¹ : ℝ) : ℂ) * s)) w :=
          (hlogc.mul_const s).cexp
        have hdiv := hexp.div_const s
        have hval : Complex.exp (((Real.log (u + w) : ℝ) : ℂ) * s) * ((((u + w)⁻¹ : ℝ) : ℂ) * s) / s =
            ((u + w : ℝ) : ℂ) ^ (s - 1) := by
          rw [Complex.cpow_sub _ _ huw_c, Complex.cpow_one,
            Complex.cpow_def_of_ne_zero huw_c, ← Complex.ofReal_log huw.le, Complex.ofReal_inv]
          field_simp [hs0, huw_c]
        rw [hval] at hdiv
        refine hdiv.congr_of_eventuallyEq ?_
        have hopen : IsOpen {x : ℝ | 0 < u + x} :=
          isOpen_lt continuous_const (continuous_const.add continuous_id)
        refine Filter.Eventually.mono (hopen.mem_nhds huw) fun x hx => ?_
        have hx_pos : 0 < u + x := hx
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
          ← Complex.ofReal_log hx_pos.le]
      have hcp_eq : ∀ w : ℝ, 0 < u + w → ((u + w : ℝ) : ℂ) ^ (s - 1) =
          (((u + w) ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (((t * Real.log (u + w) : ℝ) : ℂ) * I) := by
        intro w huw
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr huw.ne'),
          ← Complex.ofReal_log huw.le, Real.rpow_def_of_pos huw, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; dsimp only [s]; push_cast; ring
      have hc : ContinuousOn (fun w : ℝ => ((u + w : ℝ) : ℂ) ^ (s - 1)) (Set.uIcc 0 h) := by
        refine ContinuousOn.congr
          (f := fun w : ℝ => (((u + w) ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (((t * Real.log (u + w) : ℝ) : ℂ) * I))
          ?_ (fun w hw => hcp_eq w (by rw [Set.uIcc_of_le hh0.le] at hw; linarith [hw.1]))
        have hpos : ∀ w ∈ Set.uIcc (0 : ℝ) h, 0 < u + w := fun w hw => by rw [Set.uIcc_of_le hh0.le] at hw; linarith [hw.1]
        refine (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun w hw => Or.inl (hpos w hw).ne')).mul ?_
        refine Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun w hw => (hpos w hw).ne'))).mul continuousOn_const)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      simp only [add_zero, ← sub_div] at hftc
      rw [← hftc]
      refine intervalIntegral.integral_congr fun w hw => hcp_eq w (by rw [Set.uIcc_of_le hh0.le] at hw; linarith [hw.1])
    unfold ILow
    simp_rw [hftc_t, ← intervalIntegral.integral_const_mul]
    -- Swap ∫_t and ∫_w on compact [-T0, T0] × [0, h]
    let μt := volume.restrict (Set.Icc (-T0) T0)
    let μw := volume.restrict (Set.Icc (0 : ℝ) h)
    let Gtw : ℝ → ℝ → ℂ := fun t w =>
      Fv t * ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * Complex.exp (((t * Real.log (u + w) : ℝ) : ℂ) * I))
    have hGtw_int : Integrable (Function.uncurry Gtw) (μt.prod μw) := by
      rw [MeasureTheory.Measure.prod_restrict]
      have hpos : ∀ p ∈ Set.Icc (-T0) T0 ×ˢ Set.Icc (0 : ℝ) h, 0 < u + p.2 := fun p hp => by linarith [hp.2.1]
      have hc : ContinuousOn (Function.uncurry Gtw) (Set.Icc (-T0) T0 ×ˢ Set.Icc 0 h) := by
        refine (hFv_cont.comp continuous_fst).continuousOn.mul ?_
        refine (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_snd) fun p hp => Or.inl (hpos p hp).ne')).mul ?_
        refine Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_fst.mul (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_snd) fun p hp => (hpos p hp).ne'))).mul continuousOn_const)
      exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsw := MeasureTheory.integral_integral_swap hGtw_int
    have hL : (∫ t in (-T0)..T0, ∫ w in (0 : ℝ)..h, Gtw t w) = ∫ t, ∫ w, Gtw t w ∂μw ∂μt := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [intervalIntegral.integral_of_le hh0.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hL, hsw]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh0.le]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp only [Gtw, P_lo, μt]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  -- Cauchy-Schwarz in w ∈ [0, h] + Fubini in (u, w) + Fejér-Plancherel
  let M_lo : ℝ → ℝ → ℝ := fun u w => (u + w) ^ (2 * σ - 1) * (‖P_lo (u + w)‖ ^ 2 / (u + w))
  have hpt_low : ∀ u ∈ Set.Icc Y (2 * Y),
      ‖ILow u‖ ^ 2 ≤ h * (Y ^ (2 * σ - 1)) * ∫ w in Set.Icc (0 : ℝ) h, ‖P_lo (u + w)‖ ^ 2 / (u + w) := by
    intro u hu
    rw [hILow_ftc u hu]
    have hg_cont : ContinuousOn (fun w : ℝ => ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))) (Set.Icc 0 h) := by
      have hpos : ∀ w ∈ Set.Icc (0 : ℝ) h, 0 < u + w := fun w hw => by linarith [hu.1, hw.1]
      exact (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun w hw => Or.inl (hpos w hw).ne')).mul
        (hP_lo_cont.comp (continuousOn_const.add continuousOn_id) hpos)
    have h1 : ‖∫ w in (0 : ℝ)..h, ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))‖ ≤
        ∫ w in (0 : ℝ)..h, ‖((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hh0.le
    have hcs : (∫ w in (0 : ℝ)..h, ‖((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))‖) ^ 2 ≤
        h * ∫ w in (0 : ℝ)..h, ‖((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))‖ ^ 2 := by
      let g := fun w : ℝ => ‖((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))‖
      let c := (∫ w in (0 : ℝ)..h, g w) / h
      have hi1 : IntervalIntegrable g volume 0 h := by rw [← Set.uIcc_of_le hh0.le] at hg_cont; exact hg_cont.norm.intervalIntegrable
      have hi2 : IntervalIntegrable (fun w => g w ^ 2) volume 0 h := by rw [← Set.uIcc_of_le hh0.le] at hg_cont; exact (hg_cont.norm.pow 2).intervalIntegrable
      have hq : 0 ≤ ∫ w in (0 : ℝ)..h, (g w - c) ^ 2 :=
        intervalIntegral.integral_nonneg hh0.le fun _ _ => sq_nonneg _
      have hexp : (∫ w in (0 : ℝ)..h, (g w - c) ^ 2) =
          (∫ w in (0 : ℝ)..h, g w ^ 2) - 2 * c * (∫ w in (0 : ℝ)..h, g w) + c ^ 2 * h := by
        have hf : (fun w => (g w - c) ^ 2) = fun w => (g w ^ 2 - 2 * c * g w) + c ^ 2 := funext fun _ => by ring
        rw [hf, intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      rw [hexp] at hq
      have hcH : c * h = ∫ w in (0 : ℝ)..h, g w := div_mul_cancel₀ _ hh0.ne'
      nlinarith [mul_nonneg hh0.le hq]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    refine hsq.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh0.le
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh0.le,
      ← intervalIntegral.integral_const_mul]
    have hi_l : IntervalIntegrable (fun w : ℝ => ‖(((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w)‖ ^ 2) volume 0 h := by
      rw [← Set.uIcc_of_le hh0.le] at hg_cont
      exact (hg_cont.norm.pow 2).intervalIntegrable
    have hi_r : IntervalIntegrable (fun w : ℝ => Y ^ (2 * σ - 1) * (‖P_lo (u + w)‖ ^ 2 / (u + w))) volume 0 h := by
      have hc_add : ContinuousOn (fun w : ℝ => u + w) (Set.uIcc 0 h) :=
        continuousOn_const.add continuousOn_id
      have hc_p : ContinuousOn (fun w : ℝ => P_lo (u + w)) (Set.uIcc 0 h) :=
        hP_lo_cont.comp hc_add fun w hw => by
          rw [Set.uIcc_of_le hh0.le] at hw; change 0 < u + w; linarith [hu.1, hw.1]
      have hc_div : ContinuousOn (fun w : ℝ => ‖P_lo (u + w)‖ ^ 2 / (u + w)) (Set.uIcc 0 h) :=
        (hc_p.norm.pow 2).div hc_add fun w hw => by
          rw [Set.uIcc_of_le hh0.le] at hw; linarith [hu.1, hw.1]
      exact (hc_div.intervalIntegrable).const_mul (Y ^ (2 * σ - 1))
    refine intervalIntegral.integral_mono_on hh0.le hi_l hi_r fun w hw => ?_
    have huw : 0 < u + w := by linarith [hu.1, hw.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg huw.le _), mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul huw.le]
    have hpow_eq : (u + w) ^ ((σ - 1) * (2 : ℕ)) = (u + w) ^ (2 * σ - 1) / (u + w) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add huw]; congr 1; push_cast; ring
    rw [hpow_eq, div_mul_eq_mul_div, mul_div_assoc]
    have hmono : (u + w) ^ (2 * σ - 1) ≤ Y ^ (2 * σ - 1) := by
      have hneg : 2 * σ - 1 ≤ 0 := by linarith
      rw [show (2 * σ - 1) = -(1 - 2 * σ) by ring, Real.rpow_neg huw.le, Real.rpow_neg hY0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hY0 _) (Real.rpow_le_rpow hY0.le (by linarith [hu.1, hw.1]) (by linarith))
    exact mul_le_mul_of_nonneg_right hmono (div_nonneg (sq_nonneg _) huw.le)
  -- Fubini in (u, w) + fejer_plancherel_L2
  have hprod_int : Integrable (fun p : ℝ × ℝ => ‖P_lo (p.1 + p.2)‖ ^ 2 / (p.1 + p.2))
      ((volume.restrict (Set.Icc Y (2 * Y))).prod (volume.restrict (Set.Icc (0 : ℝ) h))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    have hc : ContinuousOn (fun p : ℝ × ℝ => ‖P_lo (p.1 + p.2)‖ ^ 2 / (p.1 + p.2))
        (Set.Icc Y (2 * Y) ×ˢ Set.Icc (0 : ℝ) h) :=
      ((hP_lo_cont.comp (continuousOn_fst.add continuousOn_snd) fun p hp => by
        change 0 < p.1 + p.2; linarith [hp.1.1, hp.2.1]).norm.pow 2).div
        (continuousOn_fst.add continuousOn_snd) fun p hp => by linarith [hp.1.1, hp.2.1]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfp_lo := fejer_plancherel_L2 (by linarith : 0 < T0) hY0 hFv_cont.continuousOn
  have hw_slice : ∀ w ∈ Set.Icc (0 : ℝ) h,
      (∫ u in Set.Icc Y (2 * Y), ‖P_lo (u + w)‖ ^ 2 / (u + w)) ≤ 8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2 := by
    intro w hw
    have hsh : (∫ u in Set.Icc Y (2 * Y), ‖P_lo (u + w)‖ ^ 2 / (u + w)) =
        ∫ x in Set.Icc (Y + w) (2 * Y + w), ‖P_lo x‖ ^ 2 / x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : Y ≤ 2 * Y),
        ← intervalIntegral.integral_of_le (by linarith : Y + w ≤ 2 * Y + w)]
      exact intervalIntegral.integral_comp_add_right (fun x => ‖P_lo x‖ ^ 2 / x) w
    rw [hsh]
    have hint3 : IntegrableOn (fun x => ‖P_lo x‖ ^ 2 / x) (Set.Icc Y (3 * Y)) := by
      have hc1 : ContinuousOn P_lo (Set.Icc Y (3 * Y)) :=
        hP_lo_cont.mono fun x hx => lt_of_lt_of_le hY0 hx.1
      have hc2 : ContinuousOn (fun x : ℝ => ‖P_lo x‖ ^ 2 / x) (Set.Icc Y (3 * Y)) :=
        (hc1.norm.pow 2).div continuousOn_id fun x hx => (lt_of_lt_of_le hY0 hx.1).ne'
      exact hc2.integrableOn_compact isCompact_Icc
    have hsub_int : (∫ x in Set.Icc (Y + w) (2 * Y + w), ‖P_lo x‖ ^ 2 / x) ≤
        ∫ x in Set.Icc Y (3 * Y), ‖P_lo x‖ ^ 2 / x :=
      MeasureTheory.setIntegral_mono_set hint3
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx => div_nonneg (sq_nonneg _) (by linarith [hx.1]))
        (Eventually.of_forall (Set.Icc_subset_Icc (by linarith [hw.1]) (by linarith [hw.2])))
    exact hsub_int.trans hfp_lo
  have hILow_int : IntegrableOn (fun u => ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)) := by
    have hc : ContinuousOn (fun u => ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)) := by
      have hc1 : ContinuousOn ILow (Set.Icc Y (2 * Y)) := by
        refine ContinuousOn.congr (f := fun u => ∫ w in (0 : ℝ)..h, ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))) ?_
          (fun u hu => hILow_ftc u hu)
        -- Jointly continuous on [Y, 2*Y] × [0, h]
        intro u₀ hu₀
        have hjoint : ContinuousOn (fun p : ℝ × ℝ => ((((p.1 + p.2) ^ (σ - 1) : ℝ) : ℂ) * P_lo (p.1 + p.2)))
            (Set.Icc Y (2 * Y) ×ˢ Set.Icc 0 h) := by
          have hpos : ∀ p ∈ Set.Icc Y (2 * Y) ×ˢ Set.Icc (0 : ℝ) h, 0 < p.1 + p.2 := fun p hp => by linarith [hp.1.1, hp.2.1]
          exact (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const (continuousOn_fst.add continuousOn_snd) fun p hp => Or.inl (hpos p hp).ne')).mul
            (hP_lo_cont.comp (continuousOn_fst.add continuousOn_snd) hpos)
        obtain ⟨p_m, _, hp_m⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
          ⟨(Y, 0), ⟨le_rfl, by linarith⟩, le_rfl, hh0.le⟩ hjoint.norm
        have heq : (fun u => ∫ w in (0 : ℝ)..h, ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))) =
            fun u => ∫ w in Set.Ioc (0 : ℝ) h, ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w)) := by
          funext u; exact intervalIntegral.integral_of_le hh0.le
        rw [heq]
        refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => ‖((((p_m.1 + p_m.2) ^ (σ - 1) : ℝ) : ℂ) * P_lo (p_m.1 + p_m.2))‖)
          ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have hpos : ∀ w ∈ Set.Icc (0 : ℝ) h, 0 < u + w := fun w hw => by linarith [hu.1, hw.1]
          have hcw : ContinuousOn (fun w : ℝ => ((((u + w) ^ (σ - 1) : ℝ) : ℂ) * P_lo (u + w))) (Set.Icc 0 h) :=
            (Complex.continuous_ofReal.comp_continuousOn
              (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun w hw => Or.inl (hpos w hw).ne')).mul
              (hP_lo_cont.comp (continuousOn_const.add continuousOn_id) hpos)
          exact (hcw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [self_mem_nhdsWithin] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          exact isMaxOn_iff.mp hp_m (u, w) ⟨hu, Set.Ioc_subset_Icc_self hw⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          have hpos : 0 < u₀ + w := by linarith [hu₀.1, hw.1]
          have hca1 : ContinuousAt (fun u : ℝ => (((u + w) ^ (σ - 1) : ℝ) : ℂ)) u₀ :=
            ContinuousAt.comp (g := Complex.ofReal) (f := fun u : ℝ => (u + w) ^ (σ - 1))
              Complex.continuous_ofReal.continuousAt
              ((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hpos.ne'))
          have hca2 : ContinuousAt (fun u : ℝ => P_lo (u + w)) u₀ :=
            ContinuousAt.comp (g := P_lo) (f := fun u : ℝ => u + w)
              ((hP_lo_cont (u₀ + w) hpos).continuousAt (isOpen_Ioi.mem_nhds hpos))
              (continuousAt_id.add continuousAt_const)
          exact (hca1.mul hca2).continuousWithinAt
      exact (hc1.norm).pow 2
    exact hc.integrableOn_compact isCompact_Icc
  have halg_lo : h ^ 2 * Y ^ (2 * σ - 1) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) =
      Y * (Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)) := by
    dsimp only [T0]
    rw [Real.div_rpow hY0.le hh0.le]
    have h1 : Y ^ (2 * σ - 1) * Y ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) = Y * Y ^ (4 * κ) := by
      rw [← Real.rpow_add hY0]
      conv_rhs => lhs; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY0]
      congr 1; dsimp only [σ]; ring
    have h2 : h ^ 2 / h ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) = h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) := by
      rw [← Real.rpow_two h, ← Real.rpow_sub hh0]; congr 1; ring
    calc h ^ 2 * Y ^ (2 * σ - 1) * (Y ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) / h ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ))
        = (Y ^ (2 * σ - 1) * Y ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ)) * (h ^ 2 / h ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ)) := by ring
      _ = Y * (Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)) := by rw [h1, h2]; ring
  have hpi4 : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
  refine ⟨hILow_int, ?_⟩
  calc (∫ u in Set.Icc Y (2 * Y), ‖ILow u‖ ^ 2)
      ≤ ∫ u in Set.Icc Y (2 * Y), (h * Y ^ (2 * σ - 1)) * ∫ w in Set.Icc (0 : ℝ) h, ‖P_lo (u + w)‖ ^ 2 / (u + w) :=
        MeasureTheory.setIntegral_mono_on hILow_int (hprod_int.integral_prod_left.const_mul _) measurableSet_Icc hpt_low
    _ = (h * Y ^ (2 * σ - 1)) * ∫ u in Set.Icc Y (2 * Y), ∫ w in Set.Icc (0 : ℝ) h, ‖P_lo (u + w)‖ ^ 2 / (u + w) :=
        MeasureTheory.integral_const_mul _ _
    _ = (h * Y ^ (2 * σ - 1)) * ∫ w in Set.Icc (0 : ℝ) h, ∫ u in Set.Icc Y (2 * Y), ‖P_lo (u + w)‖ ^ 2 / (u + w) := by
        rw [MeasureTheory.integral_integral_swap hprod_int]
    _ ≤ (h * Y ^ (2 * σ - 1)) * (h * (8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∫ _w in Set.Icc (0 : ℝ) h, (8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2) :=
              MeasureTheory.setIntegral_mono_on hprod_int.integral_prod_right (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hw_slice
          _ = h * (8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hh0.le, sub_zero]
    _ ≤ (h ^ 2 * Y ^ (2 * σ - 1)) * (26 * (8 * C_v ^ 2 * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ))) := by
        have heq : (h * Y ^ (2 * σ - 1)) * (h * (8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2)) =
            (h ^ 2 * Y ^ (2 * σ - 1)) * (8 * Real.pi * ∫ t in (-T0)..T0, ‖Fv t‖ ^ 2) := by ring
        rw [heq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hpi4 hpow_low (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) (by norm_num)
    _ = (208 * C_v ^ 2) * (h ^ 2 * Y ^ (2 * σ - 1) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ)) := by ring
    _ = (208 * C_v ^ 2) * Y * (Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)) := by rw [halg_lo]; ring
    _ ≤ (208 * C_v ^ 2) * Y * h ^ ((1 / 2 : ℝ) + δ) := mul_le_mul_of_nonneg_left hh_exp_le (by positivity)
    _ ≤ (2000 * C_v ^ 2) * Y * h ^ ((1 / 2 : ℝ) + δ) := by
        have : 0 ≤ C_v ^ 2 * Y * h ^ ((1 / 2 : ℝ) + δ) := by positivity
        nlinarith

private lemma sv_large_h_good_pt {η C_err Y h : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hY_ge4 : 4 ≤ Y) (hh0 : 0 < h) (hhY : h ≤ Y)
    (hFv_cont : Continuous (fun t : ℝ => svF ((((1 / 4 + η : ℝ) : ℂ)) + (t : ℂ) * I)))
    (H_err : ∀ {Y u : ℝ}, 4 ≤ Y → Y ≤ u → u ≤ 3 * Y → (∀ n : ℕ, Y ^ (-3 : ℝ) ≤ |u - (n : ℝ)|) →
      let σ : ℝ := 1 / 4 + η
      let U : ℝ := Y ^ (6 : ℕ)
      ‖((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) -
        (1 / (2 * Real.pi : ℂ)) * ∫ t in (-U)..U,
          svF ((σ : ℂ) + (t : ℂ) * I) * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))‖ ≤ C_err) :
    let σ : ℝ := 1 / 4 + η
    let U : ℝ := Y ^ (6 : ℕ)
    let T0 : ℝ := Y / h
    let eps : ℝ := Y ^ (-3 : ℝ)
    let Nmax : ℕ := ⌊3 * Y⌋₊ + 2
    let Bad : Set ℝ := ⋃ n ∈ Finset.range (Nmax + 1),
      (Set.Ioo ((n : ℝ) - eps) ((n : ℝ) + eps) ∪ Set.Ioo ((n : ℝ) - h - eps) ((n : ℝ) - h + eps))
    let Fv : ℝ → ℂ := fun t => svF ((σ : ℂ) + (t : ℂ) * I)
    let ILow : ℝ → ℂ := fun u =>
      ∫ t in (-T0)..T0, Fv t * ((((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) - (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I))
    let IHiPos : ℝ → ℂ := fun u =>
      ∫ t in T0..U, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    let IHiNeg : ℝ → ℂ := fun u =>
      ∫ t in (-U)..(-T0), Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    ∀ u ∈ Set.Icc Y (2 * Y) \ Bad,
      svDelta u h ^ 2 ≤ 24 * C_err ^ 2 +
        6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2 + 6 * ‖IHiPos u‖ ^ 2 +
        6 * ‖IHiNeg (u + h)‖ ^ 2 + 6 * ‖IHiNeg u‖ ^ 2 := by
  intro σ U T0 eps Nmax Bad Fv ILow IHiPos IHiNeg
  have hY0 : 0 < Y := by linarith
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  intro u hu
  have hnotBad : u ∉ Bad := hu.2
  have hdist_u : ∀ n : ℕ, eps ≤ |u - (n : ℝ)| := by
    intro n
    by_cases hn : n ≤ Nmax
    · by_contra hlt; push Not at hlt
      apply hnotBad
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl ?_⟩⟩
      have habs := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    · have hn_gt : 3 * Y + 1 < (n : ℝ) := by
        have : Nmax < n := not_le.mp hn
        dsimp only [Nmax] at this
        have h1 : 3 * Y < (⌊3 * Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (3 * Y)
        have h2 : (⌊3 * Y⌋₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (show ⌊3 * Y⌋₊ + 3 ≤ n by omega)
        linarith
      have heps1 : eps ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have : 1 ≤ |u - (n : ℝ)| := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hu.1.2])]; linarith [hu.1.2]
      linarith
  have hdist_uh : ∀ n : ℕ, eps ≤ |(u + h) - (n : ℝ)| := by
    intro n
    by_cases hn : n ≤ Nmax
    · by_contra hlt; push Not at hlt
      apply hnotBad
      refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr ?_⟩⟩
      have habs := abs_lt.mp hlt
      exact ⟨by linarith, by linarith⟩
    · have hn_gt : 3 * Y + 1 < (n : ℝ) := by
        have : Nmax < n := not_le.mp hn
        dsimp only [Nmax] at this
        have h1 : 3 * Y < (⌊3 * Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (3 * Y)
        have h2 : (⌊3 * Y⌋₊ : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast (show ⌊3 * Y⌋₊ + 3 ≤ n by omega)
        linarith
      have heps1 : eps ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have : 1 ≤ |(u + h) - (n : ℝ)| := by
        rw [abs_sub_comm, abs_of_pos (by linarith [hu.1.2])]; linarith [hu.1.2]
      linarith
  have hs1 := H_err hY_ge4 hu.1.1 (by linarith [hu.1.2]) hdist_u
  have hs2 := H_err hY_ge4 (by linarith [hu.1.1]) (by linarith [hu.1.2]) hdist_uh
  -- Split integral over [-U, U] into [-U, -T0], [-T0, T0], [T0, U]
  have hsplit_int : ∀ x : ℝ, 0 < x →
      (∫ t in (-U)..U, Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) =
      (∫ t in (-U)..(-T0), Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) +
      (∫ t in (-T0)..T0, Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) +
      (∫ t in T0..U, Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) := by
    intro x hx
    have hc : Continuous (fun t : ℝ => Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) := by
      have hcp : Continuous (fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
        have heq : (fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp ((Real.log x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
          funext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
        rw [heq]; fun_prop
      exact hFv_cont.mul (hcp.div (by fun_prop) fun t h => by have := congrArg Complex.re h; simp [σ] at this; linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hLow_sub : (∫ t in (-T0)..T0, Fv t * (((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) -
      (∫ t in (-T0)..T0, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) = ILow u := by
    have hc : ∀ x : ℝ, 0 < x → Continuous (fun t : ℝ => Fv t * ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))) := by
      intro x hx
      have hcp : Continuous (fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) := by
        have heq : (fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) =
            fun t : ℝ => Complex.exp ((Real.log x : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) := by
          funext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
        rw [heq]; fun_prop
      exact hFv_cont.mul (hcp.div (by fun_prop) fun t h => by have := congrArg Complex.re h; simp [σ] at this; linarith)
    rw [← intervalIntegral.integral_sub ((hc (u + h) (by linarith [hu.1.1])).intervalIntegrable _ _)
      ((hc u (by linarith [hu.1.1])).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hdelta_abs : |svDelta u h| ≤ 2 * C_err +
      ‖ILow u‖ + ‖IHiPos (u + h)‖ + ‖IHiPos u‖ + ‖IHiNeg (u + h)‖ + ‖IHiNeg u‖ := by
    have h1 : ((svDelta u h : ℝ) : ℂ) =
        ((svQ (u + h) - (6 / Real.pi ^ 2) * (u + h) : ℝ) : ℂ) -
        ((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) := by
      unfold svDelta; push_cast; ring
    have hnorm_d : |svDelta u h| = ‖((svDelta u h : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_d, h1]
    let A2 := ((svQ (u + h) - (6 / Real.pi ^ 2) * (u + h) : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ t in (-U)..U, Fv t * (((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    let A1 := ((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ t in (-U)..U, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    have hrew : ((svQ (u + h) - (6 / Real.pi ^ 2) * (u + h) : ℝ) : ℂ) -
        ((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ) =
        (A2 - A1) + (1 / (2 * Real.pi : ℂ)) * (ILow u + (IHiPos (u + h) - IHiPos u) + (IHiNeg (u + h) - IHiNeg u)) := by
      have hsp2 := hsplit_int (u + h) (by linarith [hu.1.1])
      have hsp1 := hsplit_int u (by linarith [hu.1.1])
      dsimp only [A2, A1]
      rw [hsp2, hsp1, ← hLow_sub]
      set q2 : ℂ := ((svQ (u + h) - (6 / Real.pi ^ 2) * (u + h) : ℝ) : ℂ)
      set q1 : ℂ := ((svQ u - (6 / Real.pi ^ 2) * u : ℝ) : ℂ)
      set c2 : ℂ := 1 / (2 * (Real.pi : ℂ))
      set l2 : ℂ := ∫ t in (-T0)..T0, Fv t * (((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
      set l1 : ℂ := ∫ t in (-T0)..T0, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
      change q2 - q1 =
        (q2 - c2 * (IHiNeg (u + h) + l2 + IHiPos (u + h)) - (q1 - c2 * (IHiNeg u + l1 + IHiPos u))) +
        c2 * ((l2 - l1) + (IHiPos (u + h) - IHiPos u) + (IHiNeg (u + h) - IHiNeg u))
      ring
    rw [hrew]
    have htri1 := norm_add_le (A2 - A1) ((1 / (2 * Real.pi : ℂ)) * (ILow u + (IHiPos (u + h) - IHiPos u) + (IHiNeg (u + h) - IHiNeg u)))
    have htri2 := norm_sub_le A2 A1
    have hdiv1 : ‖(1 / (2 * Real.pi : ℂ)) * (ILow u + (IHiPos (u + h) - IHiPos u) + (IHiNeg (u + h) - IHiNeg u))‖ ≤
        ‖ILow u + (IHiPos (u + h) - IHiPos u) + (IHiNeg (u + h) - IHiNeg u)‖ := by
      rw [norm_mul, one_div, norm_inv]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h2pi_ge1)
    have htri3 := norm_add_le (ILow u + (IHiPos (u + h) - IHiPos u)) (IHiNeg (u + h) - IHiNeg u)
    have htri4 := norm_add_le (ILow u) (IHiPos (u + h) - IHiPos u)
    have htri5 := norm_sub_le (IHiPos (u + h)) (IHiPos u)
    have htri6 := norm_sub_le (IHiNeg (u + h)) (IHiNeg u)
    have hA1 : ‖A1‖ ≤ C_err := hs1
    have hA2 : ‖A2‖ ≤ C_err := hs2
    linarith
  -- Apply 6-term Cauchy-Schwarz (Wait: 6 terms => factor 6; let's use 24*C_err^2 and 6*‖...‖^2!)
  have h6 : ∀ a b c d e f : ℝ, (a + b + c + d + e + f) ^ 2 ≤
      6 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) := fun a b c d e f => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e), sq_nonneg (a - f),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (b - f),
      sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (c - f),
      sq_nonneg (d - e), sq_nonneg (d - f), sq_nonneg (e - f)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdelta_abs 2
  rw [sq_abs] at hsq
  -- Note: 6*(2*C_err)^2 = 24*C_err^2, and 6*‖...‖^2; we'll update 20->24 and 5->6 below!
  have h6' := h6 (2 * C_err) ‖ILow u‖ ‖IHiPos (u + h)‖ ‖IHiPos u‖ ‖IHiNeg (u + h)‖ ‖IHiNeg u‖
  linarith

private lemma sv_large_h_pow_bounds {δ C_v T0 U : ℝ} (hδ : 0 < δ) (hCv : 0 < C_v)
    (hT0_ge1 : 1 ≤ T0) (hT0_le_U : T0 ≤ U)
    (hFv_cont : Continuous (fun t : ℝ => svF ((((1 / 4 + min (δ / 8) (1 / 16) : ℝ) : ℂ)) + (t : ℂ) * I)))
    (H_v : ∀ t : ℝ, ‖svF ((((1 / 4 + min (δ / 8) (1 / 16) : ℝ) : ℂ)) + (t : ℂ) * I)‖ ≤
      C_v * (|t| + 2) ^ ((1 / 4 : ℝ) - min (δ / 8) (1 / 16) + 2 * (min (δ / 8) (1 / 16) / 24))) :
    let η : ℝ := min (δ / 8) (1 / 16)
    let κ : ℝ := η / 24
    let σ : ℝ := 1 / 4 + η
    let Fv : ℝ → ℂ := fun t => svF ((σ : ℂ) + (t : ℂ) * I)
    (∫ t in (-T0)..T0, ‖Fv t‖ ^ 2) ≤ (8 * C_v ^ 2) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) ∧
    (∫ t in T0..U, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) ∧
    (∫ t in (-U)..(-T0), ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
  intro η κ σ Fv
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hU_pos : 0 < U := by linarith
  have hpow_low : (∫ t in (-T0)..T0, ‖Fv t‖ ^ 2) ≤ (8 * C_v ^ 2) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) := by
    have hpt : ∀ t ∈ Set.Icc (-T0) T0, ‖Fv t‖ ^ 2 ≤ C_v ^ 2 * (3 * T0) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) := by
      intro t ht
      have h1 := H_v t
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq_rpow : ((|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ)) ^ (2 : ℕ) =
          (|t| + 2) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [mul_pow, hsq_rpow] at h2
      have hle : |t| + 2 ≤ 3 * T0 := by
        have := abs_le.mpr ht; linarith
      exact h2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hle (by dsimp only [η, κ]; linarith [min_le_right (δ / 8) (1 / 16)]))
        (sq_nonneg _))
    calc (∫ t in (-T0)..T0, ‖Fv t‖ ^ 2)
        ≤ ∫ _t in (-T0)..T0, C_v ^ 2 * (3 * T0) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) :=
          intervalIntegral.integral_mono_on (by linarith) ((hFv_cont.norm.pow 2).intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = (2 * T0) * (C_v ^ 2 * (3 * T0) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (8 * C_v ^ 2) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ T0)]
          have h3 : (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ 3 := by
            calc (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η, κ]; linarith)
              _ = 3 := Real.rpow_one 3
          have hmulT : T0 * T0 ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) = T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) := by
            conv_lhs => lhs; rw [← Real.rpow_one T0]
            rw [← Real.rpow_add (by linarith : 0 < T0)]; congr 1; ring
          have heq : (2 * T0) * (C_v ^ 2 * ((3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) * T0 ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ))) =
              (2 * (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) * C_v ^ 2) * T0 ^ ((3 / 2 : ℝ) - 2 * η + 4 * κ) := by
            rw [← hmulT]; ring
          rw [heq]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith [sq_nonneg C_v]
  have hpow_hi_pos : (∫ t in T0..U, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
    have hpt : ∀ t ∈ Set.Icc T0 U, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
      rw [norm_div, div_pow]
      have hnum := pow_le_pow_left₀ (norm_nonneg _) (H_v t) 2
      have hsq_rpow : ((|t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ)) ^ (2 : ℕ) =
          (|t| + 2) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [mul_pow, hsq_rpow, abs_of_pos ht_pos] at hnum
      have ht2 : t + 2 ≤ 3 * t := by linarith [ht.1]
      have h3 : (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ 4 := by
        calc (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η, κ]; linarith)
          _ = 3 := Real.rpow_one 3
          _ ≤ 4 := by norm_num
      have hden : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_of_pos ht_pos] at this
        exact pow_le_pow_left₀ ht_pos.le this 2
      have hpow_div : t ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) / t ^ 2 = t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
        rw [← Real.rpow_two t, ← Real.rpow_sub ht_pos]; congr 1; ring
      calc ‖Fv t‖ ^ 2 / ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2
          ≤ (C_v ^ 2 * (3 * t) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ)) / t ^ 2 := by
            refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos ht_pos) hden
            exact hnum.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) ht2 (by dsimp only [η, κ]; linarith [min_le_right (δ / 8) (1 / 16)]))
              (sq_nonneg _))
        _ = C_v ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) * (t ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) / t ^ 2) := by
            rw [Real.mul_rpow (by norm_num) ht_pos.le]; ring
        _ ≤ (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
            rw [hpow_div]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [sq_nonneg C_v]
    have hc_l : ContinuousOn (fun t => ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) (Set.uIcc T0 U) :=
      ((hFv_cont.continuousOn.div (by fun_prop) fun t _ h => by
        have := congrArg Complex.re h; simp [σ] at this; linarith).norm).pow 2
    have hc_r : ContinuousOn (fun t : ℝ => (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ)) (Set.uIcc T0 U) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => ?_)
      left; rw [Set.uIcc_of_le hT0_le_U] at ht; linarith [ht.1]
    have h0not : (0 : ℝ) ∉ Set.uIcc T0 U := by
      rw [Set.uIcc_of_le hT0_le_U]; intro h; linarith [h.1]
    have hexp_ne : (-(3 / 2 : ℝ) - 2 * η + 4 * κ) ≠ -1 := by dsimp only [κ]; linarith
    have hden_neg : (-(1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ -η := by dsimp only [κ]; linarith
    calc (∫ t in T0..U, ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
        ≤ ∫ t in T0..U, (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) :=
          intervalIntegral.integral_mono_on hT0_le_U hc_l.intervalIntegrable hc_r.intervalIntegrable hpt
      _ = (4 * C_v ^ 2) * ((U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
            (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) := by
          have hexp_add : (-(3 / 2 : ℝ) - 2 * η + 4 * κ) + 1 = -(1 / 2 : ℝ) - 2 * η + 4 * κ := by ring
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hexp_ne, h0not⟩), hexp_add]
      _ ≤ (4 * C_v ^ 2) * (T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / η) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have heq : (U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
              (-(1 / 2 : ℝ) - 2 * η + 4 * κ) =
              (T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
              (1 / 2 + 2 * η - 4 * κ) := by
            rw [show -(1 / 2 : ℝ) - 2 * η + 4 * κ = -((1 / 2 : ℝ) + 2 * η - 4 * κ) by ring,
              div_neg, ← neg_div, neg_sub]
          rw [heq]
          have hpos_den : η ≤ 1 / 2 + 2 * η - 4 * κ := by dsimp only [κ]; linarith
          calc _ ≤ T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / (1 / 2 + 2 * η - 4 * κ) :=
                div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hU_pos.le (-(1 / 2 : ℝ) - 2 * η + 4 * κ)]) (by linarith)
            _ ≤ T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / η :=
                div_le_div_of_nonneg_left (by positivity) hη0 hpos_den
      _ ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
          have : (4 * C_v ^ 2) * (T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / η) =
              (4 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by ring
          rw [this]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C_v]) hη0.le
  have hpow_hi_neg : (∫ t in (-U)..(-T0), ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t => ‖Fv t / ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) (a := T0) (b := U)
    -- By symmetry of H_v and |t|, repeat bound on [-U, -T0]
    have hpt : ∀ t ∈ Set.Icc T0 U, ‖Fv (-t) / ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
      rw [norm_div, div_pow]
      have hnum := pow_le_pow_left₀ (norm_nonneg _) (H_v (-t)) 2
      have hsq_rpow : ((|-t| + 2) ^ ((1 / 4 : ℝ) - η + 2 * κ)) ^ (2 : ℕ) =
          (|-t| + 2) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [mul_pow, hsq_rpow, abs_neg, abs_of_pos ht_pos] at hnum
      have ht2 : t + 2 ≤ 3 * t := by linarith [ht.1]
      have h3 : (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ 4 := by
        calc (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η, κ]; linarith)
          _ = 3 := Real.rpow_one 3
          _ ≤ 4 := by norm_num
      have hden : t ^ 2 ≤ ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * I‖ ^ 2 := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, abs_neg, abs_of_pos ht_pos] at this
        exact pow_le_pow_left₀ ht_pos.le this 2
      have hpow_div : t ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) / t ^ 2 = t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
        rw [← Real.rpow_two t, ← Real.rpow_sub ht_pos]; congr 1; ring
      calc ‖Fv (-t)‖ ^ 2 / ‖(σ : ℂ) + ((-t : ℝ) : ℂ) * I‖ ^ 2
          ≤ (C_v ^ 2 * (3 * t) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ)) / t ^ 2 := by
            refine div_le_div₀ (by positivity) ?_ (sq_pos_of_pos ht_pos) hden
            exact hnum.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) ht2 (by dsimp only [η, κ]; linarith [min_le_right (δ / 8) (1 / 16)]))
              (sq_nonneg _))
        _ = C_v ^ 2 * (3 : ℝ) ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) * (t ^ ((1 / 2 : ℝ) - 2 * η + 4 * κ) / t ^ 2) := by
            rw [Real.mul_rpow (by norm_num) ht_pos.le]; ring
        _ ≤ (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) := by
            rw [hpow_div]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [sq_nonneg C_v]
    rw [← hcomp]
    have hc_l : ContinuousOn (fun t => ‖Fv (-t) / ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2) (Set.uIcc T0 U) :=
      (((hFv_cont.comp continuous_neg).continuousOn.div (by fun_prop) fun t _ h => by
        have := congrArg Complex.re h; simp [σ] at this; linarith).norm).pow 2
    have hc_r : ContinuousOn (fun t : ℝ => (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ)) (Set.uIcc T0 U) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => ?_)
      left; rw [Set.uIcc_of_le hT0_le_U] at ht; linarith [ht.1]
    have h0not : (0 : ℝ) ∉ Set.uIcc T0 U := by rw [Set.uIcc_of_le hT0_le_U]; intro h; linarith [h.1]
    have hexp_ne : (-(3 / 2 : ℝ) - 2 * η + 4 * κ) ≠ -1 := by dsimp only [κ]; linarith
    calc (∫ t in T0..U, ‖Fv (-t) / ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2)
        ≤ ∫ t in T0..U, (4 * C_v ^ 2) * t ^ (-(3 / 2 : ℝ) - 2 * η + 4 * κ) :=
          intervalIntegral.integral_mono_on hT0_le_U hc_l.intervalIntegrable hc_r.intervalIntegrable hpt
      _ = (4 * C_v ^ 2) * ((U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
            (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) := by
          have hexp_add : (-(3 / 2 : ℝ) - 2 * η + 4 * κ) + 1 = -(1 / 2 : ℝ) - 2 * η + 4 * κ := by ring
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hexp_ne, h0not⟩), hexp_add]
      _ ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
          have heq : (U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
              (-(1 / 2 : ℝ) - 2 * η + 4 * κ) =
              (T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) - U ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ)) /
              (1 / 2 + 2 * η - 4 * κ) := by
            rw [show -(1 / 2 : ℝ) - 2 * η + 4 * κ = -((1 / 2 : ℝ) + 2 * η - 4 * κ) by ring,
              div_neg, ← neg_div, neg_sub]
          rw [heq]
          have hpos_den : η ≤ 1 / 2 + 2 * η - 4 * κ := by dsimp only [κ]; linarith
          calc (4 * C_v ^ 2) * _ ≤ (4 * C_v ^ 2) * (T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / η) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc _ ≤ T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / (1 / 2 + 2 * η - 4 * κ) :=
                      div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hU_pos.le (-(1 / 2 : ℝ) - 2 * η + 4 * κ)]) (by linarith)
                  _ ≤ T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) / η :=
                      div_le_div_of_nonneg_left (by positivity) hη0 hpos_den
            _ = (4 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by ring
            _ ≤ (16 * C_v ^ 2 / η) * T0 ^ (-(1 / 2 : ℝ) - 2 * η + 4 * κ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C_v]) hη0.le
  exact ⟨hpow_low, hpow_hi_pos, hpow_hi_neg⟩

private lemma sv_large_h_assemble
    {Y h δ η C_v C_err K_tot : ℝ}
    {Bad : Set ℝ} {ILow IHiPos IHiNeg : ℝ → ℂ}
    (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 8)
    (hY0 : 0 < Y) (hY_ge1 : 1 ≤ Y) (hh0 : 0 < h) (hh1 : 1 ≤ h) (hhY : h ≤ Y)
    (hCv : 0 < C_v) (hCerr : 0 < C_err)
    (hK : K_tot = 2000 + 24 * C_err ^ 2 + 200000 * C_v ^ 2 / η)
    (hBad_meas : MeasurableSet Bad)
    (hdelta_int : IntegrableOn (fun u => svDelta u h ^ 2) (Set.Icc Y (2 * Y)))
    (hbad_int : (∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2) ≤ 576)
    (hgood_pt : ∀ u ∈ Set.Icc Y (2 * Y) \ Bad,
      svDelta u h ^ 2 ≤ 24 * C_err ^ 2 +
        6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2 + 6 * ‖IHiPos u‖ ^ 2 +
        6 * ‖IHiNeg (u + h)‖ ^ 2 + 6 * ‖IHiNeg u‖ ^ 2)
    (hILow_int' : IntegrableOn (fun u => ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)))
    (hLow_L2 : (∫ u in Set.Icc Y (2 * Y), ‖ILow u‖ ^ 2) ≤ (2000 * C_v ^ 2) * Y * h ^ ((1 / 2 : ℝ) + δ))
    (hcont_hp : ContinuousOn (fun u => ‖IHiPos u‖ ^ 2) (Set.Icc Y (3 * Y)))
    (hHiPos_L2 : (∫ u in Set.Icc Y (3 * Y), ‖IHiPos u‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ))
    (hcont_hn : ContinuousOn (fun u => ‖IHiNeg u‖ ^ 2) (Set.Icc Y (3 * Y)))
    (hHiNeg_L2 : (∫ u in Set.Icc Y (3 * Y), ‖IHiNeg u‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ)) :
    (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ K_tot * h ^ ((1 / 2 : ℝ) + δ) := by
  rw [← MeasureTheory.integral_inter_add_sdiff hBad_meas hdelta_int]
  have hshift_Hi : ∀ (f : ℝ → ℝ), (∀ x ∈ Set.Icc Y (3 * Y), 0 ≤ f x) →
      IntegrableOn f (Set.Icc Y (3 * Y)) →
      (∫ u in Set.Icc Y (2 * Y), f (u + h)) ≤ ∫ x in Set.Icc Y (3 * Y), f x := by
    intro f hf_nn hf_int
    have hsh : (∫ u in Set.Icc Y (2 * Y), f (u + h)) = ∫ x in Set.Icc (Y + h) (2 * Y + h), f x := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : Y ≤ 2 * Y),
        ← intervalIntegral.integral_of_le (by linarith : Y + h ≤ 2 * Y + h)]
      exact intervalIntegral.integral_comp_add_right f h
    rw [hsh]
    exact MeasureTheory.setIntegral_mono_set hf_int
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hf_nn x hx)
      (Eventually.of_forall (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have hi_hp3 : IntegrableOn (fun u => ‖IHiPos u‖ ^ 2) (Set.Icc Y (3 * Y)) :=
    hcont_hp.integrableOn_compact isCompact_Icc
  have hi_hn3 : IntegrableOn (fun u => ‖IHiNeg u‖ ^ 2) (Set.Icc Y (3 * Y)) :=
    hcont_hn.integrableOn_compact isCompact_Icc
  have hi_hp1 : IntegrableOn (fun u => ‖IHiPos u‖ ^ 2) (Set.Icc Y (2 * Y)) :=
    hi_hp3.mono_set (Set.Icc_subset_Icc le_rfl (by linarith))
  have hi_hn1 : IntegrableOn (fun u => ‖IHiNeg u‖ ^ 2) (Set.Icc Y (2 * Y)) :=
    hi_hn3.mono_set (Set.Icc_subset_Icc le_rfl (by linarith))
  have hadd : ContinuousOn (fun u : ℝ => u + h) (Set.Icc Y (2 * Y)) :=
    continuousOn_id.add continuousOn_const
  have hi_hp2 : IntegrableOn (fun u => ‖IHiPos (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) :=
    (hcont_hp.comp hadd fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩).integrableOn_compact isCompact_Icc
  have hi_hn2 : IntegrableOn (fun u => ‖IHiNeg (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) :=
    (hcont_hn.comp hadd fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩).integrableOn_compact isCompact_Icc
  let RHS : ℝ → ℝ := fun u => 24 * C_err ^ 2 +
    6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2 + 6 * ‖IHiPos u‖ ^ 2 +
    6 * ‖IHiNeg (u + h)‖ ^ 2 + 6 * ‖IHiNeg u‖ ^ 2
  have hi_const_err : IntegrableOn (fun _u : ℝ => 24 * C_err ^ 2) (Set.Icc Y (2 * Y)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hi_m1 : IntegrableOn (fun u => 6 * ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)) := hILow_int'.const_mul 6
  have hi_m2 : IntegrableOn (fun u => 6 * ‖IHiPos (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_hp2.const_mul 6
  have hi_m3 : IntegrableOn (fun u => 6 * ‖IHiPos u‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_hp1.const_mul 6
  have hi_m4 : IntegrableOn (fun u => 6 * ‖IHiNeg (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_hn2.const_mul 6
  have hi_m5 : IntegrableOn (fun u => 6 * ‖IHiNeg u‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_hn1.const_mul 6
  have hi_s1 : IntegrableOn (fun u => 24 * C_err ^ 2 + 6 * ‖ILow u‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_const_err.add hi_m1
  have hi_s2 : IntegrableOn (fun u => 24 * C_err ^ 2 + 6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_s1.add hi_m2
  have hi_s3 : IntegrableOn (fun u => 24 * C_err ^ 2 + 6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2 + 6 * ‖IHiPos u‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_s2.add hi_m3
  have hi_s4 : IntegrableOn (fun u => 24 * C_err ^ 2 + 6 * ‖ILow u‖ ^ 2 + 6 * ‖IHiPos (u + h)‖ ^ 2 + 6 * ‖IHiPos u‖ ^ 2 + 6 * ‖IHiNeg (u + h)‖ ^ 2) (Set.Icc Y (2 * Y)) := hi_s3.add hi_m4
  have hRHS_int : IntegrableOn RHS (Set.Icc Y (2 * Y)) := hi_s4.add hi_m5
  have hgood_int : (∫ u in Set.Icc Y (2 * Y) \ Bad, svDelta u h ^ 2) ≤ ∫ u in Set.Icc Y (2 * Y), RHS u := by
    calc (∫ u in Set.Icc Y (2 * Y) \ Bad, svDelta u h ^ 2)
        ≤ ∫ u in Set.Icc Y (2 * Y) \ Bad, RHS u :=
          MeasureTheory.setIntegral_mono_on (hdelta_int.mono_set Set.sdiff_subset)
            (hRHS_int.mono_set Set.sdiff_subset) (measurableSet_Icc.diff hBad_meas) hgood_pt
      _ ≤ ∫ u in Set.Icc Y (2 * Y), RHS u :=
          MeasureTheory.setIntegral_mono_set hRHS_int
            ((ae_restrict_mem measurableSet_Icc).mono fun u _ => by dsimp only [RHS]; positivity)
            (Eventually.of_forall Set.sdiff_subset)
  have hRHS_val : (∫ u in Set.Icc Y (2 * Y), RHS u) ≤
      (24 * C_err ^ 2 + 12000 * C_v ^ 2 + 96000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) := by
    have h1 : (∫ u in Set.Icc Y (2 * Y), RHS u) =
        24 * C_err ^ 2 * Y +
        6 * (∫ u in Set.Icc Y (2 * Y), ‖ILow u‖ ^ 2) +
        6 * (∫ u in Set.Icc Y (2 * Y), ‖IHiPos (u + h)‖ ^ 2) +
        6 * (∫ u in Set.Icc Y (2 * Y), ‖IHiPos u‖ ^ 2) +
        6 * (∫ u in Set.Icc Y (2 * Y), ‖IHiNeg (u + h)‖ ^ 2) +
        6 * (∫ u in Set.Icc Y (2 * Y), ‖IHiNeg u‖ ^ 2) := by
      dsimp only [RHS]
      rw [MeasureTheory.integral_add hi_s4 hi_m5,
        MeasureTheory.integral_add hi_s3 hi_m4,
        MeasureTheory.integral_add hi_s2 hi_m3,
        MeasureTheory.integral_add hi_s1 hi_m2,
        MeasureTheory.integral_add hi_const_err hi_m1,
        MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : Y ≤ 2 * Y),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [h1]
    have hp1 : (∫ u in Set.Icc Y (2 * Y), ‖IHiPos u‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
      (MeasureTheory.setIntegral_mono_set hi_hp3 ((ae_restrict_mem measurableSet_Icc).mono fun _ _ => sq_nonneg _)
        (Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by linarith)))).trans hHiPos_L2
    have hp2 : (∫ u in Set.Icc Y (2 * Y), ‖IHiPos (u + h)‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
      (hshift_Hi _ (fun _ _ => sq_nonneg _) hi_hp3).trans hHiPos_L2
    have hn1 : (∫ u in Set.Icc Y (2 * Y), ‖IHiNeg u‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
      (MeasureTheory.setIntegral_mono_set hi_hn3 ((ae_restrict_mem measurableSet_Icc).mono fun _ _ => sq_nonneg _)
        (Eventually.of_forall (Set.Icc_subset_Icc le_rfl (by linarith)))).trans hHiNeg_L2
    have hn2 : (∫ u in Set.Icc Y (2 * Y), ‖IHiNeg (u + h)‖ ^ 2) ≤ (4000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
      (hshift_Hi _ (fun _ _ => sq_nonneg _) hi_hn3).trans hHiNeg_L2
    have hh_ge1 : 1 ≤ h ^ ((1 / 2 : ℝ) + δ) := Real.one_le_rpow hh1 (by positivity)
    have hc_term : 24 * C_err ^ 2 * Y ≤ 24 * C_err ^ 2 * Y * h ^ ((1 / 2 : ℝ) + δ) :=
      le_mul_of_one_le_right (by positivity) hh_ge1
    have h6 : (0 : ℝ) ≤ 6 := by norm_num
    have hsum_le := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hc_term
        (mul_le_mul_of_nonneg_left hLow_L2 h6))
        (mul_le_mul_of_nonneg_left hp2 h6))
        (mul_le_mul_of_nonneg_left hp1 h6))
        (mul_le_mul_of_nonneg_left hn2 h6))
        (mul_le_mul_of_nonneg_left hn1 h6))
    refine hsum_le.trans_eq ?_
    ring
  have hh_ge1 : 1 ≤ h ^ ((1 / 2 : ℝ) + δ) := Real.one_le_rpow hh1 (by positivity)
  have hbad_le : 576 ≤ 576 * Y * h ^ ((1 / 2 : ℝ) + δ) := by
    have h1 : (576 : ℝ) ≤ 576 * Y := le_mul_of_one_le_right (by norm_num) hY_ge1
    exact h1.trans (le_mul_of_one_le_right (by positivity) hh_ge1)
  have hη_le1 : η ≤ 1 := hη1.trans (by norm_num)
  have hCv_le : 12000 * C_v ^ 2 ≤ 12000 * C_v ^ 2 / η := by
    rw [le_div_iff₀ hη0]
    exact mul_le_of_le_one_right (by positivity) hη_le1
  have hsum_final : (∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2) +
      (∫ u in Set.Icc Y (2 * Y) \ Bad, svDelta u h ^ 2) ≤
      K_tot * Y * h ^ ((1 / 2 : ℝ) + δ) := by
    have htot := hbad_int.trans hbad_le
    have hgood := hgood_int.trans hRHS_val
    have hK_ge : 576 + 24 * C_err ^ 2 + 12000 * C_v ^ 2 + 96000 * C_v ^ 2 / η ≤ K_tot := by
      have hdiv : 12000 * C_v ^ 2 / η + 96000 * C_v ^ 2 / η ≤ 200000 * C_v ^ 2 / η := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C_v]) hη0.le
      rw [hK]; linarith [hCv_le, hdiv]
    have hYh : 0 ≤ Y * h ^ ((1 / 2 : ℝ) + δ) := by positivity
    calc (∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2) +
          (∫ u in Set.Icc Y (2 * Y) \ Bad, svDelta u h ^ 2)
        ≤ 576 * Y * h ^ ((1 / 2 : ℝ) + δ) +
          (24 * C_err ^ 2 + 12000 * C_v ^ 2 + 96000 * C_v ^ 2 / η) * Y * h ^ ((1 / 2 : ℝ) + δ) :=
          by exact add_le_add htot hgood
      _ = (576 + 24 * C_err ^ 2 + 12000 * C_v ^ 2 + 96000 * C_v ^ 2 / η) * (Y * h ^ ((1 / 2 : ℝ) + δ)) := by ring
      _ ≤ K_tot * (Y * h ^ ((1 / 2 : ℝ) + δ)) := mul_le_mul_of_nonneg_right hK_ge hYh
      _ = K_tot * Y * h ^ ((1 / 2 : ℝ) + δ) := by ring
  calc _ / Y ≤ (K_tot * Y * h ^ ((1 / 2 : ℝ) + δ)) / Y :=
        div_le_div_of_nonneg_right hsum_final hY0.le
    _ = K_tot * h ^ ((1 / 2 : ℝ) + δ) := by field_simp [hY0.ne']

lemma sv_large_h_variance (hRH : RiemannHypothesisProp) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_lg : ℝ, 0 < C_lg ∧ ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y → Y ^ (1 / 6 : ℝ) ≤ h →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ C_lg * h ^ ((1 / 2 : ℝ) + δ) := by
  let η : ℝ := min (δ / 8) (1 / 16)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 8 := (min_le_right _ _).trans (by norm_num)
  have hη_le : η ≤ δ / 8 := min_le_left _ _
  let κ : ℝ := η / 24
  have hκ0 : 0 < κ := by dsimp only [κ]; positivity
  let σ : ℝ := 1 / 4 + η
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 / 2 := by dsimp only [σ]; linarith [min_le_right (δ / 8) (1 / 16)]
  obtain ⟨C_v, hCv, H_v⟩ := norm_svF_vertical hRH hη0 hη1 hκ0
  obtain ⟨C_err, hCerr, H_err⟩ := perron_sqfree_shift hRH hη0 hη1
  let K_tot : ℝ := 2000 + 24 * C_err ^ 2 + 200000 * C_v ^ 2 / η
  refine ⟨K_tot, by positivity, ?_⟩
  intro Y h hh1 hhY hY16
  have hY0 : 0 < Y := by linarith
  have hh0 : 0 < h := by linarith
  have hdelta_int : IntegrableOn (fun u : ℝ => svDelta u h ^ 2) (Set.Icc Y (2 * Y)) := by
    have hQ_mono : Monotone svQ := fun a b hab =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
        fun _ _ _ => by unfold svSq; split_ifs <;> norm_num
    have hm : Measurable (fun u : ℝ => svDelta u h ^ 2) :=
      (((hQ_mono.measurable.comp (measurable_id.add_const h)).sub hQ_mono.measurable).sub_const _).pow_const 2
    refine (integrableOn_const (C := (h + 2) ^ 2) (hs := measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hfl_le : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
    have hQ_nn : 0 ≤ svQ (u + h) - svQ u := by
      unfold svQ
      have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq)
        fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
    have hQ_ub : svQ (u + h) - svQ u ≤ h + 1 := by
      unfold svQ
      have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
      have hd : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [← Finset.sum_sdiff_eq_sub hsub, hd]
      calc _ ≤ ∑ _k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
        _ = (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by simp [Nat.cast_sub hfl_le]
        _ ≤ h + 1 := by linarith [Nat.floor_le (by linarith [hu.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
    have hmean_ub : (6 / Real.pi ^ 2) * h ≤ h := by
      have : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
      nlinarith
    have habs : |svDelta u h| ≤ h + 2 := by
      unfold svDelta; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
    change ‖svDelta u h ^ 2‖ ≤ (h + 2) ^ 2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hY4 : Y < 4
  · have hh4 : h ≤ 4 := by linarith
    have hpt : ∀ u ∈ Set.Icc Y (2 * Y), svDelta u h ^ 2 ≤ 36 := by
      intro u hu
      have hfl_le : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
      have hQ_nn : 0 ≤ svQ (u + h) - svQ u := by
        unfold svQ
        have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq)
          fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
      have hQ_ub : svQ (u + h) - svQ u ≤ h + 1 := by
        unfold svQ
        have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
        have hd : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [← Finset.sum_sdiff_eq_sub hsub, hd]
        calc _ ≤ ∑ _k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
          _ = (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by simp [Nat.cast_sub hfl_le]
          _ ≤ h + 1 := by linarith [Nat.floor_le (by linarith [hu.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
      have hmean_ub : (6 / Real.pi ^ 2) * h ≤ h := by
        have : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
        nlinarith
      have habs : |svDelta u h| ≤ 6 := by
        unfold svDelta; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq; norm_num at hsq; exact hsq
    have hint : (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) ≤ 36 * Y := by
      calc _ ≤ ∫ _u in Set.Icc Y (2 * Y), (36 : ℝ) :=
            MeasureTheory.setIntegral_mono_on hdelta_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
        _ = 36 * Y := by rw [MeasureTheory.setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith : Y ≤ 2 * Y)]; ring
    have hh_ge : 1 ≤ h ^ ((1 / 2 : ℝ) + δ) := Real.one_le_rpow hh1 (by positivity)
    calc (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ (36 * Y) / Y :=
          div_le_div_of_nonneg_right hint hY0.le
      _ = 36 := by field_simp [hY0.ne']
      _ ≤ K_tot * h ^ ((1 / 2 : ℝ) + δ) := by
          have : (2000 : ℝ) ≤ K_tot := by dsimp only [K_tot]; linarith [show (0 : ℝ) ≤ 24 * C_err ^ 2 + 200000 * C_v ^ 2 / η by positivity]
          nlinarith
  · have hY_ge4 : 4 ≤ Y := not_lt.mp hY4
    have hY_lt_h6 : Y ≤ h ^ (6 : ℕ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hY16 (by norm_num : (0 : ℝ) ≤ 6)
      rw [← Real.rpow_mul hY0.le] at h1
      norm_num at h1
      exact h1
    let U : ℝ := Y ^ (6 : ℕ)
    have hU_pos : 0 < U := by dsimp only [U]; positivity
    let T0 : ℝ := Y / h
    have hT0_ge1 : 1 ≤ T0 := (one_le_div hh0).mpr hhY
    have hT0_le_U : T0 ≤ U := by
      have h1 : T0 ≤ Y := div_le_self hY0.le hh1
      have h2 : Y ≤ Y ^ (6 : ℕ) := by
        simpa using pow_le_pow_right₀ (by linarith : 1 ≤ Y) (by decide : 1 ≤ 6)
      exact h1.trans h2
    -- Bad set B of points within Y^(-3) of an integer at u or u + h
    let eps : ℝ := Y ^ (-3 : ℝ)
    have heps_pos : 0 < eps := Real.rpow_pos_of_pos hY0 _
    let Nmax : ℕ := ⌊3 * Y⌋₊ + 2
    let Bad : Set ℝ := ⋃ n ∈ Finset.range (Nmax + 1),
      (Set.Ioo ((n : ℝ) - eps) ((n : ℝ) + eps) ∪ Set.Ioo ((n : ℝ) - h - eps) ((n : ℝ) - h + eps))
    have hBad_meas : MeasurableSet Bad :=
      Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo.union measurableSet_Ioo
    have hBad_vol : volume.real Bad ≤ 64 / Y ^ 2 := by
      have hsub_le : volume Bad ≤ ∑ n ∈ Finset.range (Nmax + 1),
          (volume (Set.Ioo ((n : ℝ) - eps) ((n : ℝ) + eps)) +
           volume (Set.Ioo ((n : ℝ) - h - eps) ((n : ℝ) - h + eps))) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        exact measure_union_le _ _
      have h1 : ∀ n : ℕ, volume (Set.Ioo ((n : ℝ) - eps) ((n : ℝ) + eps)) = ENNReal.ofReal (2 * eps) := fun n => by
        rw [Real.volume_Ioo]; congr 1; ring
      have h2 : ∀ n : ℕ, volume (Set.Ioo ((n : ℝ) - h - eps) ((n : ℝ) - h + eps)) = ENNReal.ofReal (2 * eps) := fun n => by
        rw [Real.volume_Ioo]; congr 1; ring
      simp_rw [h1, h2] at hsub_le
      have hsum_enn : (∑ _n ∈ Finset.range (Nmax + 1), (ENNReal.ofReal (2 * eps) + ENNReal.ofReal (2 * eps))) =
          ENNReal.ofReal (((Nmax + 1 : ℕ) : ℝ) * (4 * eps)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring
      rw [hsum_enn] at hsub_le
      have hfin : volume Bad < ⊤ := lt_of_le_of_lt hsub_le ENNReal.ofReal_lt_top
      have hreal : volume.real Bad ≤ ((Nmax + 1 : ℕ) : ℝ) * (4 * eps) := by
        unfold Measure.real
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hN_le : ((Nmax + 1 : ℕ) : ℝ) ≤ 4 * Y := by
        dsimp only [Nmax]; push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Y)]
      have heps_eq : eps = 1 / Y ^ 3 := by
        dsimp only [eps]
        rw [Real.rpow_neg hY0.le, ← Real.rpow_natCast Y 3, one_div]; norm_num
      calc volume.real Bad ≤ (4 * Y) * (4 * (1 / Y ^ 3)) := by
            rw [← heps_eq]; exact hreal.trans (mul_le_mul_of_nonneg_right hN_le (by positivity))
        _ = 16 / Y ^ 2 := by field_simp [hY0.ne']; ring
        _ ≤ 64 / Y ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    -- Bound bad piece: ≤ 576
    have hbad_int : (∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2) ≤ 576 := by
      have hpt_b : ∀ u ∈ Set.Icc Y (2 * Y) ∩ Bad, ‖svDelta u h ^ 2‖ ≤ (3 * Y) ^ 2 := by
        intro u hu
        have hfl_le : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
        have hQ_nn : 0 ≤ svQ (u + h) - svQ u := by
          unfold svQ
          have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
          linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq)
            fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
        have hQ_ub : svQ (u + h) - svQ u ≤ h + 1 := by
          unfold svQ
          have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ := Finset.Icc_subset_Icc_right hfl_le
          have hd : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
          rw [← Finset.sum_sdiff_eq_sub hsub, hd]
          calc _ ≤ ∑ _k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
            _ = (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by simp [Nat.cast_sub hfl_le]
            _ ≤ h + 1 := by linarith [Nat.floor_le (by linarith [hu.1.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
        have hmean_ub : (6 / Real.pi ^ 2) * h ≤ h := by
          have : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
          nlinarith
        have habs : |svDelta u h| ≤ 3 * Y := by
          unfold svDelta; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hvol_le : volume.real (Set.Icc Y (2 * Y) ∩ Bad) ≤ 64 / Y ^ 2 := by
        have hfin : volume Bad < ⊤ := by
          -- Already proved above via hBad_vol; simpler: Icc Y (2*Y) has finite measure!
          exact lt_of_le_of_lt (measure_biUnion_finset_le _ _) (by
            refine ENNReal.sum_lt_top.mpr fun n _ => ?_
            exact lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top,
              by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩))
        exact (MeasureTheory.measureReal_mono Set.inter_subset_right hfin.ne).trans hBad_vol
      have hfin_int : volume (Set.Icc Y (2 * Y) ∩ Bad) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top
      calc (∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2)
          ≤ ‖∫ u in Set.Icc Y (2 * Y) ∩ Bad, svDelta u h ^ 2‖ := le_abs_self _
        _ ≤ (3 * Y) ^ 2 * volume.real (Set.Icc Y (2 * Y) ∩ Bad) :=
            MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin_int hpt_b
        _ ≤ (3 * Y) ^ 2 * (64 / Y ^ 2) := mul_le_mul_of_nonneg_left hvol_le (sq_nonneg _)
        _ = 576 := by field_simp [hY0.ne']; ring
    -- Good set: split vertical integral at ±T0 into Low (|t| ≤ T0) and High (T0 < |t| ≤ U)
    let Fv : ℝ → ℂ := fun t => svF ((σ : ℂ) + (t : ℂ) * I)
    have hFv_cont : Continuous Fv :=
      svF_vertical_continuous hRH (by linarith) (by dsimp only [σ]; linarith)
    let ILow : ℝ → ℂ := fun u =>
      ∫ t in (-T0)..T0, Fv t * ((((u + h : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) - (u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I))
    let IHiPos : ℝ → ℂ := fun u =>
      ∫ t in T0..U, Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    let IHiNeg : ℝ → ℂ := fun u =>
      ∫ t in (-U)..(-T0), Fv t * ((u : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) / ((σ : ℂ) + (t : ℂ) * I))
    have hgood_pt := sv_large_h_good_pt hη0 hη1 hY_ge4 hh0 hhY hFv_cont H_err
    obtain ⟨hpow_low, hpow_hi_pos, hpow_hi_neg⟩ := sv_large_h_pow_bounds hδ hCv hT0_ge1 hT0_le_U hFv_cont H_v
    -- Apply Fejér-Plancherel to High-pos, High-neg, and Low (via FTC + Cauchy-Schwarz + Fubini)
    have hY4k : Y ^ (4 * κ) ≤ h ^ η := by
      calc Y ^ (4 * κ) ≤ (h ^ (6 : ℕ)) ^ (4 * κ) :=
            Real.rpow_le_rpow hY0.le hY_lt_h6 (by positivity)
        _ = h ^ ((6 : ℝ) * (4 * κ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_cast
        _ = h ^ η := by congr 1; dsimp only [κ]; ring
    have hh_exp_le : Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) ≤ h ^ ((1 / 2 : ℝ) + δ) := by
      calc Y ^ (4 * κ) * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ)
          ≤ h ^ η * h ^ ((1 / 2 : ℝ) + 2 * η - 4 * κ) :=
            mul_le_mul_of_nonneg_right hY4k (by positivity)
        _ = h ^ ((1 / 2 : ℝ) + 3 * η - 4 * κ) := by rw [← Real.rpow_add hh0]; congr 1; ring
        _ ≤ h ^ ((1 / 2 : ℝ) + δ) := Real.rpow_le_rpow_of_exponent_le hh1 (by dsimp only [κ]; linarith)
    -- Bound High-pos on [Y, 3*Y] via fejer_plancherel_L2 (extending integrand by 0 on [-U, T0))
    -- Even cleaner: shift frequency by (T0 + U)/2 so [T0, U] maps to [-(U-T0)/2, (U-T0)/2]!
    have hHi_single := sv_large_h_hi_single Fv hFv_cont hη0 hη1 hκ0 hδ hCv hY0 hh1 hhY hh_exp_le
    obtain ⟨hILow_int', hLow_L2⟩ := sv_large_h_low_L2 Fv hFv_cont hη0 hη1 hκ0 hδ hCv hY0 hh1 hhY hpow_low hh_exp_le
    -- Assemble good set integral + bad set integral!
    obtain ⟨hcont_hp, hHiPos_L2⟩ := hHi_single T0 U hT0_le_U hpow_hi_pos
    obtain ⟨hcont_hn, hHiNeg_L2⟩ := hHi_single (-U) (-T0) (by linarith) hpow_hi_neg
    exact sv_large_h_assemble (Bad := Bad) (ILow := ILow) (IHiPos := IHiPos) (IHiNeg := IHiNeg)
      hδ hη0 hη1 hY0 (by linarith) hh0 hh1 hhY hCv hCerr rfl hBad_meas hdelta_int
      hbad_int hgood_pt hILow_int' hLow_L2 hcont_hp hHiPos_L2 hcont_hn hHiNeg_L2

end

end Conjectures.TriangleLogSaving.SV3Aux
