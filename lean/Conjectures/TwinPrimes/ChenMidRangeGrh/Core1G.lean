import Conjectures.TwinPrimes.ChenMidRangeGrh.Core1F

namespace SwitchedContourProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology
open BuchstabSwitchingK2.SmoothExplicitFormula BuchstabSwitchingK2.FiniteSlabs
theorem left_edge_bound_smoothH {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine)
    {lo a b hi t T' : ℝ} (hlo_hi : lo ≤ hi) (hT' : 0 ≤ T')
    {E : ℝ → ℝ} {I0 V2 : ℝ} (hI0_nn : 0 ≤ I0) (hV2 : 0 ≤ V2)
    (hEnv : ∀ s : ℂ, ‖smoothH lo a b hi s‖ ≤ E ‖s‖ * max (Real.exp (s.re * lo)) (Real.exp (s.re * hi)))
    (hEnv_V2 : ∀ τ : ℝ, 0 < τ → E τ ≤ V2 / τ ^ 2)
    (hI0_bd : ∀ τ : ℝ, 0 ≤ τ → E τ ≤ I0) :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          smoothH lo a b hi (((-1 / 4 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
      (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo) *
        ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) +
         5 * (2 * (I0 * Real.log 3 + 3 * V2))) := by
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set A0 : ℝ := Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)
  have hA0_nn : 0 ≤ A0 := by
    have hf : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
    have ht : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [A0]; linarith
  have hp1 := integral_piece_const_inv_sq hI0_nn hV2
  have hp2 := integral_piece_log_inv_sq hI0_nn hV2
  let dom : ℝ → ℝ := fun u =>
    Real.exp (-(3 / 4 : ℝ) * lo) *
      (A0 * (if |u| ≤ 1 then I0 else V2 / u ^ 2) +
       5 * (if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2))
  have hdom_int : Integrable dom := ((hp1.1.const_mul A0).add (hp2.1.const_mul 5)).const_mul _
  have hpt_bd : ∀ y : ℝ,
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        smoothH lo a b hi (((-1 / 4 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ dom (y - t) := fun y => by
    have hL := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).2
    set u : ℝ := y - t
    have hsh : ((-1 / 4 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I) =
        ((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I := by dsimp [u]; push_cast; ring
    have hW := hEnv (((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I)
    have hre : (((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I).re = -(3 / 4 : ℝ) := by simp
    rw [hre, max_eq_left (Real.exp_le_exp.mpr (by linarith))] at hW
    have hlog_y : Real.log (5 + |y|) ≤ Real.log (4 + |t|) + Real.log (2 + |u|) := by
      have hy_eq : y = t + u := by dsimp [u]; ring
      rw [hy_eq]; exact log_five_add_abs_le t u
    have hL' : ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ A0 + 5 * Real.log (2 + |u|) := by
      dsimp [A0]; linarith
    have hE_u : E ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ ≤ if |u| ≤ 1 then I0 else V2 / u ^ 2 := by
      split_ifs with hu
      · exact hI0_bd _ (norm_nonneg _)
      · push Not at hu
        have hnorm_ge : |u| ≤ ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm (((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I)
          simpa using this
        have hsq_ge : u ^ 2 ≤ ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ ^ 2 := by
          rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hnorm_ge 2
        exact (hEnv_V2 _ (lt_of_lt_of_le (by linarith) hnorm_ge)).trans
          (div_le_div_of_nonneg_left hV2 (by rw [← sq_abs u]; positivity) hsq_ge)
    have hE_log : E ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ * Real.log (2 + |u|) ≤
        if |u| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |u|) / u ^ 2 := by
      have hlu_nn : 0 ≤ Real.log (2 + |u|) := Real.log_nonneg (by linarith [abs_nonneg u])
      have hmul := mul_le_mul_of_nonneg_right hE_u hlu_nn
      split_ifs at hmul ⊢ with hu
      · exact hmul.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [abs_nonneg u]) (by linarith)) hI0_nn)
      · exact hmul.trans_eq (by ring)
    rw [norm_mul, norm_neg, hsh]
    have h1_mul := mul_le_mul hL' hW (norm_nonneg _) (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + |u| by linarith [abs_nonneg u]); linarith)
    refine h1_mul.trans ?_
    dsimp [dom]
    have hstep : (A0 + 5 * Real.log (2 + |u|)) *
          (E ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ * Real.exp (-(3 / 4 : ℝ) * lo)) =
        Real.exp (-(3 / 4 : ℝ) * lo) *
          (A0 * E ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ +
           5 * (E ‖((-(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * I‖ * Real.log (2 + |u|))) := by ring
    rw [hstep]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hE_u hA0_nn) (mul_le_mul_of_nonneg_left hE_log (by norm_num)))
      (Real.exp_pos _).le
  have hdom_shift : Integrable (fun y : ℝ => dom (y - t)) := hdom_int.comp_sub_right t
  have hnorm_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        smoothH lo a b hi (((-1 / 4 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ ∫ u : ℝ, dom u := by
    have h1' := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T' ≤ T')
      (ae_of_all _ fun y _ => hpt_bd y) hdom_shift.intervalIntegrable
    have h2' : ∫ y : ℝ in -T'..T', dom (y - t) ≤ ∫ y : ℝ, dom (y - t) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hdom_shift (ae_of_all _ fun y => by
        dsimp [dom]
        have h1n : 0 ≤ if |y - t| ≤ 1 then I0 else V2 / (y - t) ^ 2 := by split_ifs <;> positivity
        have h2n : 0 ≤ if |y - t| ≤ 1 then I0 * Real.log 3 else V2 * Real.log (2 + |y - t|) / (y - t) ^ 2 := by
          split_ifs
          · exact mul_nonneg hI0_nn (Real.log_nonneg (by norm_num))
          · exact div_nonneg (mul_nonneg hV2 (Real.log_nonneg (by linarith [abs_nonneg (y - t)]))) (sq_nonneg _)
        positivity)
    have h3' : ∫ y : ℝ, dom (y - t) = ∫ u : ℝ, dom u := integral_sub_right_eq_self dom t
    linarith
  refine hnorm_le.trans ?_
  dsimp [dom]
  rw [integral_const_mul, integral_add (hp1.1.const_mul A0) (hp2.1.const_mul 5),
    integral_const_mul, integral_const_mul, hp1.2]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp2.2 (by norm_num)))
    (Real.exp_pos _).le
theorem horiz_edge_bound_smoothH {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f)
    {lo a b hi t T' : ℝ} (h0 : 0 < lo) (hlo_hi : lo ≤ hi)
    {M : ℕ} (hM : 2 ≤ M)
    (hTM1 : (M : ℝ) ≤ T') (hM_t : 2 * |t| ≤ (M : ℝ))
    {E : ℝ → ℝ} {V2 : ℝ} (hV2 : 0 ≤ V2)
    (hEnv : ∀ s : ℂ, ‖smoothH lo a b hi s‖ ≤ E ‖s‖ * max (Real.exp (s.re * lo)) (Real.exp (s.re * hi)))
    (hEnv_V2 : ∀ τ : ℝ, 0 < τ → E τ ≤ V2 / τ ^ 2)
    (hTM_hor : ∀ (xr yr : ℝ), -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) :
    let FL : ℂ → ℂ := fun s =>
      (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) *
        smoothH lo a b hi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((7 * 3050 * 4 * V2 * Real.exp hi / (4 * Real.pi)) * (Real.log (f : ℝ) + 16) ^ 2) / (M : ℝ) := by
  intro FL
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hsq_le : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
      (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) := by
    have h680 : Real.log 680 ≤ 8 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1' : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h8 := pow_le_pow_left₀ (by norm_num) h1' 8
      rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h8
      have : (680 : ℝ) ≤ (27 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
      linarith
    have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have h1' := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
      rw [Real.log_rpow (by positivity)] at h1'
      have h2' : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]
        exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
      linarith
    have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have hL : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
        (Real.log (f : ℝ) + 16) * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (f : ℝ) ≤ Real.log (f : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
        le_mul_of_one_le_right hlogf_nn hMq1
      nlinarith
    have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) := add_nonneg hlogf_nn (Real.log_nonneg (by linarith))
    have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
    have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact hsq1.trans (mul_le_mul_of_nonneg_left hhalf (sq_nonneg _))
  have hside : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (7 / 4 : ℝ) * (3050 * (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) *
          (4 * V2 / (M : ℝ) ^ 2 * Real.exp hi) := fun yr hyr => by
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hgap : (M : ℝ) / 2 ≤ |yr - t| := by
      have htri : |yr| - |t| ≤ |yr - t| := abs_sub_abs_le_abs_sub yr t
      linarith
    have hbd_pt : ∀ xr ∈ Set.Ioc (-1 / 4 : ℝ) (3 / 2),
        ‖FL ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (3050 * (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) * (4 * V2 / (M : ℝ) ^ 2 * Real.exp hi) := fun xr hxr => by
      have hL := (hTM_hor xr yr hxr.1.le hxr.2 hyr).2
      have hL' : ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) :=
        hL.trans (by calc 3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ 3050 * ((Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = 3050 * (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) := by ring)
      have hsh : ((xr : ℂ) + (yr : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I) =
          ((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I := by push_cast; ring
      have hW : ‖smoothH lo a b hi (((xr : ℂ) + (yr : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
          E ‖((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I‖ *
            max (Real.exp ((xr - 1 / 2) * lo)) (Real.exp ((xr - 1 / 2) * hi)) := by
        rw [hsh]
        have h1' := hEnv (((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I)
        have hre : (((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I).re = xr - 1 / 2 := by simp
        rwa [hre] at h1'
      have hnorm_ge : (M : ℝ) / 2 ≤ ‖((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm (((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
        linarith
      have hnorm_pos : 0 < ‖((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I‖ := by linarith
      have hE : E ‖((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I‖ ≤ 4 * V2 / (M : ℝ) ^ 2 := by
        have hsq : ((M : ℝ) / 2) ^ 2 ≤ ‖((xr - 1 / 2 : ℝ) : ℂ) + ((yr - t : ℝ) : ℂ) * I‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm_ge 2
        refine (hEnv_V2 _ hnorm_pos).trans ((div_le_div_of_nonneg_left hV2 (by positivity) hsq).trans_eq ?_)
        field_simp; ring
      have hexp : max (Real.exp ((xr - 1 / 2) * lo)) (Real.exp ((xr - 1 / 2) * hi)) ≤ Real.exp hi := by
        refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
        · nlinarith [hxr.2]
        · nlinarith [hxr.2]
      have hW' : ‖smoothH lo a b hi (((xr : ℂ) + (yr : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
          4 * V2 / (M : ℝ) ^ 2 * Real.exp hi :=
        hW.trans (mul_le_mul hE hexp (by positivity) (by positivity))
      dsimp [FL]; rw [norm_mul, norm_neg]
      exact mul_le_mul hL' hW' (norm_nonneg _) (by positivity)
    have h1' := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-1 / 4 : ℝ) ≤ 3 / 2)
      (ae_of_all _ hbd_pt) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1'
    refine h1'.trans_eq ?_; ring
  rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have htri := norm_sub_le
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))
  have hbot := hside (-T') (Or.inr rfl)
  have htop := hside T' (Or.inl rfl)
  have hsum_le : ‖(∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))‖ ≤
      2 * ((7 / 4 : ℝ) * (3050 * (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) *
        (4 * V2 / (M : ℝ) ^ 2 * Real.exp hi)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  refine hmul.trans_eq ?_
  have hM0' : (M : ℝ) ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hM0']
theorem residue_sum_bound_smoothH {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) {lo a b hi t : ℝ} {E : ℝ → ℝ}
    (hEnv : ∀ s : ℂ, ‖smoothH lo a b hi s‖ ≤ E ‖s‖ * max (Real.exp (s.re * lo)) (Real.exp (s.re * hi)))
    (S_zeros : Finset ℂ) (h0_notS : (0 : ℂ) ∉ S_zeros)
    (hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    let W : ℂ → ℂ := fun s => smoothH lo a b hi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
    let S_poles : Finset ℂ := if ψ (-1) = 1 then insert 0 S_zeros else S_zeros
    let res : ℂ → ℂ := fun p =>
      if p = 0 then -(W 0)
      else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * W p)
    ‖∑ p ∈ S_poles, res p‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * E |ρ.im - t|) +
      (if ψ (-1) = 1 then ‖smoothH lo a b hi (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ else 0) := by
  intro W S_poles res
  have hsumZ : ‖∑ ρ ∈ S_zeros, res ρ‖ ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * E |ρ.im - t| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    have hne0 : ρ ≠ 0 := fun h0 => h0_notS (h0 ▸ hρ)
    dsimp only [res]; rw [ite_eq_right hne0, norm_neg, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hre : (ρ - ((1 / 2 : ℂ) + (t : ℂ) * I)).re = 0 := by simp [(hS_crit ρ hρ).1]
    have hnorm : ‖ρ - ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = |ρ.im - t| := by
      have heq : ρ - ((1 / 2 : ℂ) + (t : ℂ) * I) = ((ρ.im - t : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [(hS_crit ρ hρ).1]
      rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hbd := hEnv (ρ - ((1 / 2 : ℂ) + (t : ℂ) * I))
    simpa only [W, hre, zero_mul, Real.exp_zero, max_self, mul_one, hnorm] using hbd
  dsimp only [S_poles]
  split_ifs with hev
  · rw [Finset.sum_insert h0_notS]
    have h0_norm : ‖res 0‖ = ‖smoothH lo a b hi (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ := by
      dsimp only [res, W]
      rw [ite_eq_left rfl, norm_neg, zero_sub]
      have harg : -((1 / 2 : ℂ) + (t : ℂ) * I) = -(1 / 2 : ℂ) - (t : ℂ) * I := by ring
      rw [harg]
    calc ‖res 0 + ∑ ρ ∈ S_zeros, res ρ‖
        ≤ ‖res 0‖ + ‖∑ ρ ∈ S_zeros, res ρ‖ := norm_add_le _ _
      _ = ‖∑ ρ ∈ S_zeros, res ρ‖ + ‖smoothH lo a b hi (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ := by
          rw [h0_norm, add_comm]
      _ ≤ _ := add_le_add hsumZ le_rfl
  · exact hsumZ.trans (by rw [add_zero])
end SwitchedContourProto
namespace SwitchedSpectralCoreProto
open Real Complex Finset MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable def trapW (lo a b hi v : ℝ) : ℝ :=
  if v ≤ lo then 0
  else if v ≤ a then (v - lo) / (a - lo)
  else if v ≤ b then 1
  else if v ≤ hi then (hi - v) / (hi - b)
  else 0
theorem trapW_nonneg {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    0 ≤ trapW lo a b hi v := by
  unfold trapW
  split_ifs with c1 c2 c3 c4
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · norm_num
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl
theorem trapW_le_one {lo a b hi : ℝ} (h1 : lo < a) (_h2 : a ≤ b) (h3 : b < hi) (v : ℝ) :
    trapW lo a b hi v ≤ 1 := by
  unfold trapW
  split_ifs with c1 c2 c3 c4
  · norm_num
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · exact le_rfl
  · exact (div_le_one (by linarith)).mpr (by linarith)
  · norm_num
noncomputable def trapI0 (lo a b hi : ℝ) : ℝ :=
  Real.log (b / a) + (hi / (hi - b)) * Real.log (hi / b) - (lo / (a - lo)) * Real.log (a / lo)
noncomputable def trapV2 (lo a b hi : ℝ) : ℝ :=
  2 / ((a - lo) * lo) + 2 / a ^ 2 + 2 * hi / ((hi - b) * b ^ 2)
noncomputable def trapPieceEnv (lo a b hi tau : ℝ) : ℝ :=
  if tau ≤ 0 then trapI0 lo a b hi
  else min (trapI0 lo a b hi)
    ((min (1 / a) (2 / ((a - lo) * lo * tau)) +
      min (1 / a - 1 / b) (2 / (a ^ 2 * tau)) +
      min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * tau))) / tau)
theorem trapI0_nonneg {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    0 ≤ trapI0 lo a b hi := by
  unfold trapI0
  have ha_pos : 0 < a := h0.trans h1
  have hb_pos : 0 < b := ha_pos.trans_le h2
  have h1' : (lo / (a - lo)) * Real.log (a / lo) ≤ 1 := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos h0)
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg h0.le (sub_pos.mpr h1).le)
    refine hmul.trans_eq ?_
    field_simp [h0.ne', (sub_pos.mpr h1).ne']
  have h2' : 1 ≤ (hi / (hi - b)) * Real.log (hi / b) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos (by linarith : 0 < hi))
    rw [Real.log_div hb_pos.ne' (by linarith : hi ≠ 0)] at hlog
    have hlog' : 1 - b / hi ≤ Real.log (hi / b) := by
      rw [Real.log_div (by linarith : hi ≠ 0) hb_pos.ne']; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog' (div_nonneg (by linarith : 0 ≤ hi) (sub_pos.mpr h3).le)
    refine le_trans ?_ hmul
    have : (hi / (hi - b)) * (1 - b / hi) = 1 := by
      field_simp [(by linarith : hi ≠ 0), (sub_pos.mpr h3).ne']
    linarith
  have h3' : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha_pos).mpr h2)
  linarith
theorem trapV2_nonneg {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    0 ≤ trapV2 lo a b hi := by
  unfold trapV2
  have ha_pos : 0 < a := h0.trans h1
  have hb_pos : 0 < b := ha_pos.trans_le h2
  have hhi_pos : 0 < hi := hb_pos.trans h3
  have hd1 : 0 < a - lo := sub_pos.mpr h1
  have hd2 : 0 < hi - b := sub_pos.mpr h3
  positivity
theorem trapPieceEnv_nonneg {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    {tau : ℝ} (_htau : 0 ≤ tau) : 0 ≤ trapPieceEnv lo a b hi tau := by
  unfold trapPieceEnv
  have hI0 := trapI0_nonneg h0 h1 h2 h3
  have ha_pos : 0 < a := h0.trans h1
  have hb_pos : 0 < b := ha_pos.trans_le h2
  have hhi_pos : 0 < hi := hb_pos.trans h3
  have hd1 : 0 < a - lo := sub_pos.mpr h1
  have hd2 : 0 < hi - b := sub_pos.mpr h3
  split_ifs with h
  · exact hI0
  · push Not at h
    refine le_min hI0 (div_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) h.le)
    · exact le_min (by positivity) (by positivity)
    · exact le_min (sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos h2)) (by positivity)
    · exact le_min (by positivity) (by positivity)
theorem trapPieceEnv_le_I0 {lo a b hi : ℝ} (tau : ℝ) :
    trapPieceEnv lo a b hi tau ≤ trapI0 lo a b hi := by
  unfold trapPieceEnv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
theorem trapPieceEnv_le_V2_div_sq {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    {tau : ℝ} (htau : 0 < tau) :
    trapPieceEnv lo a b hi tau ≤ trapV2 lo a b hi / tau ^ 2 := by
  unfold trapPieceEnv trapV2
  rw [ite_eq_right (not_le.mpr htau)]
  refine (min_le_right _ _).trans ?_
  have hsum :
      min (1 / a) (2 / ((a - lo) * lo * tau)) +
      min (1 / a - 1 / b) (2 / (a ^ 2 * tau)) +
      min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * tau)) ≤
      2 / ((a - lo) * lo * tau) + 2 / (a ^ 2 * tau) + 2 * hi / ((hi - b) * b ^ 2 * tau) := add_le_add (add_le_add (min_le_right _ _) (min_le_right _ _)) (min_le_right _ _)
  refine (div_le_div_of_nonneg_right hsum htau.le).trans_eq ?_
  have ha_pos : 0 < a := h0.trans h1
  have hb_pos : 0 < b := ha_pos.trans_le h2
  have hd1 : 0 < a - lo := sub_pos.mpr h1
  have hd2 : 0 < hi - b := sub_pos.mpr h3
  field_simp [h0.ne', ha_pos.ne', hb_pos.ne', hd1.ne', hd2.ne', htau.ne']
theorem trapPieceEnv_antitone {lo a b hi : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi) :
    AntitoneOn (trapPieceEnv lo a b hi) (Set.Ici 0) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hu_pos
  · exact (trapPieceEnv_le_I0 v).trans_eq (by unfold trapPieceEnv; simp)
  · have hv_pos : 0 < v := hu_pos.trans_le huv
    unfold trapPieceEnv
    rw [ite_eq_right (not_le.mpr hu_pos), ite_eq_right (not_le.mpr hv_pos)]
    refine min_le_min le_rfl ?_
    have ha_pos : 0 < a := h0.trans h1
    have hb_pos : 0 < b := ha_pos.trans_le h2
    have hhi_pos : 0 < hi := hb_pos.trans h3
    have hd1 : 0 < a - lo := sub_pos.mpr h1
    have hd2 : 0 < hi - b := sub_pos.mpr h3
    have hp1 : min (1 / a) (2 / ((a - lo) * lo * v)) ≤ min (1 / a) (2 / ((a - lo) * lo * u)) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left huv (by positivity)))
    have hp2 : min (1 / a - 1 / b) (2 / (a ^ 2 * v)) ≤ min (1 / a - 1 / b) (2 / (a ^ 2 * u)) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left huv (by positivity)))
    have hp3 : min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * v)) ≤
        min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * u)) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left huv (by positivity)))
    have hnum_nn : 0 ≤ min (1 / a) (2 / ((a - lo) * lo * v)) +
        min (1 / a - 1 / b) (2 / (a ^ 2 * v)) +
        min (1 / b) (2 * hi / ((hi - b) * b ^ 2 * v)) := add_nonneg (add_nonneg (le_min (by positivity) (by positivity))
        (le_min (sub_nonneg.mpr (one_div_le_one_div_of_le ha_pos h2)) (by positivity)))
        (le_min (by positivity) (by positivity))
    exact (div_le_div_of_nonneg_left hnum_nn hu_pos huv).trans
      (div_le_div_of_nonneg_right (add_le_add (add_le_add hp1 hp2) hp3) hu_pos.le)
theorem primitive_Q_l1_weighted {u : ℕ} [NeZero u] (hu_odd : Odd u) (hu_sq : Squarefree u)
    (Q_set : Finset ℕ) (c : ℕ → ℝ) (hc0 : ∀ q ∈ Q_set, 0 ≤ c q) (hc1 : ∀ q ∈ Q_set, c q ≤ 1)
    {lower upper H : ℝ} (hwidth : lower ≤ upper)
    (hQ_odd : ∀ q ∈ Q_set, Odd q ∧ lower ≤ (q : ℝ) ∧ (q : ℝ) ≤ upper ∧ q.Coprime u)
    (hQ_pos : ∀ q ∈ Q_set, 0 < q)
    (hH : ∑ q ∈ Q_set, (1 / (q : ℝ)) ≤ H)
    (t : ℝ) :
    let fam := ChenSections.PrimitiveCharacters.primitiveFamily u
    let Qfn := fun (ξ : DirichletCharacter ℂ u) =>
      ∑ q ∈ Q_set, ((c q : ℝ) : ℂ) * ξ (q : ZMod u) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
    (∑ ξ ∈ fam, ‖Qfn ξ‖) ≤
      (u.totient : ℝ) *
        (ChenSections.SharedWindows.density u * Real.sqrt H +
          Real.sqrt (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
            Real.sqrt (H * (upper - lower) / 2)) := by
  classical
  intro fam Qfn
  let w : ℕ → ℝ := fun q => c q / Real.sqrt (q : ℝ)
  have hw_nn : ∀ q ∈ Q_set, 0 ≤ w q := fun q hq => div_nonneg (hc0 q hq) (Real.sqrt_nonneg _)
  have hw_sq_le : ∀ q ∈ Q_set, (w q) ^ 2 ≤ 1 / (q : ℝ) := fun q hq => by
    dsimp [w]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
    have h0 := hc0 q hq; have h1 := hc1 q hq
    nlinarith
  have hmass : ∑ q ∈ Q_set, (w q) ^ 2 ≤ H :=
    (Finset.sum_le_sum hw_sq_le).trans hH
  have hphi_pos : (0 : ℝ) < u.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos u)
  have hnorm_term : ∀ q ∈ Q_set,
      ‖((c q : ℝ) : ℂ) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ = w q := fun q hq => by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hQ_pos q hq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 q hq),
      show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    have hre : (-(1 / 2 : ℂ) - (t : ℂ) * I).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow]
    dsimp [w]; rw [div_eq_mul_inv]
  have hsq_expand : (∑ ξ ∈ fam, ‖Qfn ξ‖ ^ 2) / (u.totient : ℝ) ≤
      ChenSections.SharedWindows.density u * H +
        ChenSections.SharedWindows.correction u * (H * (upper - lower) / 2) := by
    have hlhs_re : (∑ ξ ∈ fam, ‖Qfn ξ‖ ^ 2) / (u.totient : ℝ) =
        (∑ a ∈ Q_set, ∑ b ∈ Q_set,
          (star (((c a : ℝ) : ℂ) * (a : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
            (((c b : ℝ) : ℂ) * (b : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I))) *
          ChenSections.SquarefreeCharacters.primitiveInner u a b).re := by
      have h1 : ∀ ξ ∈ fam, (‖Qfn ξ‖ ^ 2 : ℝ) = (star (Qfn ξ) * Qfn ξ).re := fun ξ _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl h1, ← Complex.re_sum, ← Complex.div_ofReal_re]
      congr 1
      unfold ChenSections.SquarefreeCharacters.primitiveInner Qfn
      simp only [fam, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp only [Int.cast_natCast, Complex.star_def, Complex.ofReal_natCast]
      ring
    rw [hlhs_re]
    have hstep1 : (∑ a ∈ Q_set, ∑ b ∈ Q_set,
          (star (((c a : ℝ) : ℂ) * (a : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
            (((c b : ℝ) : ℂ) * (b : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I))) *
          ChenSections.SquarefreeCharacters.primitiveInner u a b).re ≤
        ∑ a ∈ Q_set, ∑ b ∈ Q_set,
          (w a * w b) * ∏ p ∈ u.primeFactors, ChenSections.SharedWindows.localFactor p a b := by
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Complex.re_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star, hnorm_term a ha, hnorm_term b hb]
      have ha_cop : IsCoprime (a : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.mpr (hQ_odd a ha).2.2.2
      have hb_cop : IsCoprime (b : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.mpr (hQ_odd b hb).2.2.2
      rw [ChenSections.SquarefreeCharacters.squarefreePrimitiveProjector hu_sq a b ha_cop hb_cop,
        norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw_nn a ha) (hw_nn b hb))
      have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
          (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, f p ≤ g p) → ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
        intro s f g
        induction s using Finset.induction_on with
        | empty => intro _ _; simp
        | @insert p s hps ih =>
          intro hnn hle
          rw [Finset.prod_insert hps, Finset.prod_insert hps]
          exact mul_le_mul (hle p (Finset.mem_insert_self _ _))
            (ih (fun q hq => hnn q (Finset.mem_insert_of_mem hq))
                (fun q hq => hle q (Finset.mem_insert_of_mem hq)))
            (Finset.prod_nonneg fun q hq => hnn q (Finset.mem_insert_of_mem hq))
            ((hnn p (Finset.mem_insert_self _ _)).trans (hle p (Finset.mem_insert_self _ _)))
      apply hprod_le u.primeFactors _ _ (fun _ _ => norm_nonneg _)
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hodd_p : Odd p := hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hpr.two_le; omega
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        linarith
      unfold ChenSections.SharedWindows.localFactor
      by_cases hd : (p : ℤ) ∣ (b : ℤ) - a
      · simp only [hd, ite_true]
        have heq : (1 : ℂ) - 1 / ((p : ℂ) - 1) = (((p : ℝ) - 2) / ((p : ℝ) - 1) : ℝ) := by
          push_cast; field_simp [(by exact_mod_cast hp1.ne' : (p : ℂ) - 1 ≠ 0)]; ring
        rw [heq, Complex.norm_real, Real.norm_of_nonneg (by
          have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          exact div_nonneg (by linarith) hp1.le)]
      · simp only [hd, ite_false, zero_sub, norm_neg, norm_div, norm_one]
        have heq : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
          rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hp1.le]
        rw [heq]
    have hsplit : (∑ a ∈ Q_set, ∑ b ∈ Q_set,
          (w a * w b) * ∏ p ∈ u.primeFactors, ChenSections.SharedWindows.localFactor p a b) =
        ChenSections.SharedWindows.density u * (∑ a ∈ Q_set, (w a) ^ 2) +
          ChenSections.SharedWindows.offDiagonal Q_set u.primeFactors 1 w := by
      have hdiag : ∀ a ∈ Q_set,
          (w a * w a) * ∏ p ∈ u.primeFactors, ChenSections.SharedWindows.localFactor p a a =
            ChenSections.SharedWindows.density u * (w a) ^ 2 := fun a _ => by
        unfold ChenSections.SharedWindows.density ChenSections.SharedWindows.localFactor
        simp only [sub_self, dvd_zero, ite_true, sq]; ring
      unfold ChenSections.SharedWindows.offDiagonal ChenSections.SharedWindows.onCongruence
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.add_sum_erase Q_set _ ha, hdiag a ha]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : Q_set.filter (fun b => a ≠ b ∧ ((1 : ℕ) : ℤ) ∣ (b : ℤ) - a) = Q_set.erase a := by
        ext b; simp [ne_comm, and_comm]
      rw [hfilt]
    have hoff : ChenSections.SharedWindows.offDiagonal Q_set u.primeFactors 1 w ≤
        (H * (upper - lower) / 2) * ChenSections.SharedWindows.correction u := by
      have hbase : ∀ m : ℕ, Odd m →
          ChenSections.SharedWindows.offDiagonal Q_set ∅ m w ≤ (H * (upper - lower) / 2) / m := by
        intro m hm
        unfold ChenSections.SharedWindows.offDiagonal
        simp only [Finset.prod_empty, mul_one]
        exact ChenSections.SharedWindows.ordered_spacing w hm
          (fun a ha => ⟨(hQ_odd a ha).1, (hQ_odd a ha).2.1, (hQ_odd a ha).2.2.1⟩) hwidth hmass
      have hprod := ChenSections.SharedWindows.offDiagonal_le_product w hbase u.primeFactors 1
        odd_one (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
          hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩)
        (fun p _ => Nat.coprime_one_left p)
      rw [← ChenSections.SharedWindows.correction_product hu_sq] at hprod
      simpa using hprod
    have hdens_nn : 0 ≤ ChenSections.SharedWindows.density u := by
      unfold ChenSections.SharedWindows.density
      refine Finset.prod_nonneg fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hodd_p := hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hp3 : (3 : ℝ) ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
      exact div_nonneg (by linarith) (by linarith)
    calc _ ≤ _ := hstep1
      _ = _ := hsplit
      _ ≤ ChenSections.SharedWindows.density u * H +
          ChenSections.SharedWindows.correction u * (H * (upper - lower) / 2) := by
            linarith [mul_le_mul_of_nonneg_left hmass hdens_nn]
  have hcard_eq : (fam.card : ℝ) = (u.totient : ℝ) * ChenSections.SharedWindows.density u := by
    have hprod_eq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ Odd p) →
        ((ChenSections.PrimitiveCharacters.primitiveFamily (∏ p ∈ s, p)).card : ℝ) =
          ((∏ p ∈ s, p).totient : ℝ) * ∏ p ∈ s, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Nat.totient_one, Nat.cast_one, mul_one]
        have hf : ChenSections.PrimitiveCharacters.primitiveFamily 1 = {1} := by
          ext χ; have hχ1 : χ = 1 := Subsingleton.elim χ 1; subst hχ1
          simp only [Finset.mem_singleton, iff_true]
          unfold ChenSections.PrimitiveCharacters.primitiveFamily
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [DirichletCharacter.isPrimitive_def]; exact DirichletCharacter.conductor_one
        simp [hf]
      | @insert p s hps ih =>
        intro hp
        have hpr := (hp p (Finset.mem_insert_self _ _)).1
        have hodd_p := (hp p (Finset.mem_insert_self _ _)).2
        have hs : ∀ q ∈ s, q.Prime ∧ Odd q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
        have : Fact p.Prime := ⟨hpr⟩
        have : NeZero (∏ q ∈ s, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).1.ne_zero⟩
        have hcop : p.Coprime (∏ q ∈ s, q) :=
          Nat.coprime_prod_right_iff.mpr fun q hq =>
            (Nat.coprime_primes hpr (hs q hq).1).mpr fun he => hps (he ▸ hq)
        rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop, Nat.cast_mul,
          Nat.totient_prime hpr]
        have hcard_mul : (ChenSections.PrimitiveCharacters.primitiveFamily (p * ∏ q ∈ s, q)).card =
            (ChenSections.PrimitiveCharacters.primitiveFamily p).card *
              (ChenSections.PrimitiveCharacters.primitiveFamily (∏ q ∈ s, q)).card := by
          rw [← ChenSections.SquarefreeCharacters.primitiveFamily_image hcop, Finset.card_image_of_injective]
          · exact Finset.card_product _ _
          · exact (ChenSections.SquarefreeCharacters.glue_bijective hcop).1
        rw [hcard_mul, Nat.cast_mul, ih hs, ChenSections.PrimitiveCharacters.primitiveFamily_card p]
        have hp2 : 2 ≤ p := hpr.two_le
        have hp1 : (p : ℝ) - 1 ≠ 0 := by
          have h2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        rw [Nat.cast_sub hp2, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_ofNat, Nat.cast_one]
        field_simp [hp1]
    have hu_prod : ∏ p ∈ u.primeFactors, p = u := Nat.prod_primeFactors_of_squarefree hu_sq
    have hprime_odd : ∀ p ∈ u.primeFactors, p.Prime ∧ Odd p := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩
    have h := hprod_eq u.primeFactors hprime_odd
    rw [hu_prod] at h
    unfold ChenSections.SharedWindows.density fam
    exact h
  have hcs : (∑ ξ ∈ fam, ‖Qfn ξ‖) ^ 2 ≤ (fam.card : ℝ) * ∑ ξ ∈ fam, ‖Qfn ξ‖ ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq fam (fun _ => (1 : ℝ)) (fun ξ => ‖Qfn ξ‖)
  have hdens_nn : 0 ≤ ChenSections.SharedWindows.density u := by
    unfold ChenSections.SharedWindows.density
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd_p := hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp3 : (3 : ℝ) ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
    exact div_nonneg (by linarith) (by linarith)
  have hcorr_nn : 0 ≤ ChenSections.SharedWindows.correction u := by
    rw [ChenSections.SharedWindows.correction_product hu_sq]
    refine Finset.prod_nonneg fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd_p := hu_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hp3 : (3 : ℝ) ≤ p := by obtain ⟨k, hk⟩ := hodd_p; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have h1 : (0 : ℝ) ≤ 2 - 3 / (p : ℝ) := by
      have : 3 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp3
      linarith
    exact div_nonneg h1 (by linarith)
  have hH_nn : 0 ≤ H := (Finset.sum_nonneg fun q _ => by positivity).trans hH
  have hwidth_nn : 0 ≤ H * (upper - lower) / 2 := by nlinarith
  have hsum_sq_le : ∑ ξ ∈ fam, ‖Qfn ξ‖ ^ 2 ≤
      (u.totient : ℝ) * (ChenSections.SharedWindows.density u * H +
        ChenSections.SharedWindows.correction u * (H * (upper - lower) / 2)) :=
    (div_le_iff₀ hphi_pos).mp hsq_expand |>.trans_eq (mul_comm _ _)
  have hA_nn : 0 ≤ ChenSections.SharedWindows.density u * Real.sqrt H := by positivity
  have hB_nn : 0 ≤ Real.sqrt (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
      Real.sqrt (H * (upper - lower) / 2) := by positivity
  have hsq_final : (∑ ξ ∈ fam, ‖Qfn ξ‖) ^ 2 ≤
      ((u.totient : ℝ) *
        (ChenSections.SharedWindows.density u * Real.sqrt H +
          Real.sqrt (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
            Real.sqrt (H * (upper - lower) / 2))) ^ 2 := by
    have h1 : (fam.card : ℝ) * ∑ ξ ∈ fam, ‖Qfn ξ‖ ^ 2 ≤
        (u.totient : ℝ) ^ 2 *
          (ChenSections.SharedWindows.density u ^ 2 * H +
            (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
              (H * (upper - lower) / 2)) := by
      rw [hcard_eq]
      have hmul := mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg hphi_pos.le hdens_nn)
      refine hmul.trans_eq ?_; ring
    refine hcs.trans (h1.trans ?_)
    have h2 : ChenSections.SharedWindows.density u ^ 2 * H +
        (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
          (H * (upper - lower) / 2) ≤
        (ChenSections.SharedWindows.density u * Real.sqrt H +
          Real.sqrt (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
            Real.sqrt (H * (upper - lower) / 2)) ^ 2 := by
      have hsq1 : (ChenSections.SharedWindows.density u * Real.sqrt H) ^ 2 =
          ChenSections.SharedWindows.density u ^ 2 * H := by
        rw [mul_pow, Real.sq_sqrt hH_nn]
      have hsq2 : (Real.sqrt (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
          Real.sqrt (H * (upper - lower) / 2)) ^ 2 =
          (ChenSections.SharedWindows.density u * ChenSections.SharedWindows.correction u) *
            (H * (upper - lower) / 2) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hdens_nn hcorr_nn), Real.sq_sqrt hwidth_nn]
      nlinarith [mul_nonneg hA_nn hB_nn]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  exact le_of_sq_le_sq hsq_final (mul_nonneg hphi_pos.le (add_nonneg hA_nn hB_nn))
noncomputable def smoothPrimeSum (lo a b hi t : ℝ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊Real.exp hi⌋₊,
    χ (n : ZMod d) *
      (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * trapW lo a b hi (Real.log (n : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
noncomputable def smoothPurePrimeSum (lo a b hi t : ℝ) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 2 ⌊Real.exp hi⌋₊,
    if n.Prime then
      χ (n : ZMod d) * ((trapW lo a b hi (Real.log (n : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
    else 0
theorem sum_inv_rpow_three_halves_Ioc_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ioc M N, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 / Real.sqrt (M : ℝ) := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    have hdiff : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
      have hpos : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      nlinarith [hsq0, hsq1, hcast]
    have hrhs : 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
        2 / (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ))) := by
      have hpos : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≠ 0 := by positivity
      rw [show 2 / Real.sqrt (m : ℝ) - 2 / Real.sqrt ((m + 1 : ℕ) : ℝ) =
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) /
            (Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) by
          field_simp [hsm.ne', hsm1.ne'], hdiff]
      field_simp [hsm.ne', hsm1.ne', hpos]
    rw [hrhs]
    have hden_le : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤
        2 * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [hsq1, hsm, hsm1]
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hden_le
    refine le_trans ?_ h1
    field_simp [hm1_pos.ne', hsm1.ne']
    exact le_rfl
  by_cases hMN : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hlt : M ≤ N := by omega
    have htel : ∀ k : ℕ,
        ∑ m ∈ Finset.Ioc M (M + k), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
          2 / Real.sqrt (M : ℝ) - 2 / Real.sqrt ((M + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc : Finset.Ioc M (M + (k + 1)) = insert (M + k + 1) (Finset.Ioc M (M + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : M + k + 1 ∉ Finset.Ioc M (M + k) := by simp
        rw [hIoc, Finset.sum_insert hnotmem]
        have hs := hstep (M + k) (by omega)
        have hidx : M + (k + 1) = M + k + 1 := by omega
        rw [hidx]
        linarith
    have hk := htel (N - M)
    rw [Nat.add_sub_of_le hlt] at hk
    have hnn : 0 ≤ 2 / Real.sqrt (N : ℝ) := by positivity
    linarith
theorem sum_inv_sq_Ioc_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ioc M N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMN : N ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hlt : M ≤ N := by omega
    have htel : ∀ k : ℕ,
        ∑ m ∈ Finset.Ioc M (M + k), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
          1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc : Finset.Ioc M (M + (k + 1)) = insert (M + k + 1) (Finset.Ioc M (M + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : M + k + 1 ∉ Finset.Ioc M (M + k) := by simp
        rw [hIoc, Finset.sum_insert hnotmem]
        have hm_pos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k)
        have hm1_pos : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + k + 1)
        have hstep : (1 : ℝ) / ((M + k + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ) := by
          rw [show (1 : ℝ) / ((M + k : ℕ) : ℝ) - 1 / ((M + k + 1 : ℕ) : ℝ) =
              1 / (((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ)) by
              field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith [show ((M + k : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) by push_cast; linarith])
        have hidx : M + (k + 1) = M + k + 1 := by omega
        rw [hidx]; linarith
    have hk := htel (N - M)
    rw [Nat.add_sub_of_le hlt] at hk
    linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
theorem sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]
theorem sum_S2_prime_sq_le {lo hi : ℝ} (hlo14 : 14 ≤ lo) (hlo_hi : lo ≤ hi)
    (hPrimeSum : ∀ N1 N2 : ℕ, 1000 ≤ N1 → N1 ≤ N2 →
      ∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤
        Real.log (Real.log (N2 : ℝ) / Real.log (N1 : ℝ)) + 45 / 1000)
    (S2 : Finset ℕ)
    (hS2 : ∀ n ∈ S2, n ≤ ⌊Real.exp hi⌋₊ ∧ lo < Real.log (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) :
    ∑ n ∈ S2, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (hi / lo) + 23 / 1000 := by
  classical
  have h0 : 0 < lo := by linarith
  have hhi_pos : 0 < hi := by linarith
  have hexp1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp7_gt : (1050 : ℝ) ≤ Real.exp (lo / 2) := by
    have h7 : (1050 : ℝ) ≤ Real.exp 7 := by
      have hp := pow_le_pow_left₀ (by norm_num) hexp1 7
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    exact h7.trans (Real.exp_le_exp.mpr (by linarith))
  set N1 : ℕ := ⌊Real.exp (lo / 2)⌋₊
  set N2 : ℕ := ⌊Real.exp (hi / 2)⌋₊
  have hN1_ge : 1000 ≤ N1 := Nat.le_floor (by linarith)
  have hN12 : N1 ≤ N2 := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  set P2 : Finset ℕ := (Finset.Ioc N1 N2).filter Nat.Prime
  have hS2_sub : S2 ⊆ P2.image (fun p => p ^ 2) := by
    intro n hn
    obtain ⟨hn_le, hlog_gt, p, hp, rfl⟩ := hS2 n hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos 2
    have hlogp : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; ring
    rw [hlogp] at hlog_gt
    have hp_gt : Real.exp (lo / 2) < (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mp (by linarith)
    have hp_le : (p : ℝ) ≤ Real.exp (hi / 2) := by
      have hle1 : ((p ^ 2 : ℕ) : ℝ) ≤ Real.exp hi := by
        exact_mod_cast (Nat.le_floor_iff (Real.exp_pos hi).le).mp hn_le
      have hlog2 := Real.log_le_log hp2_pos hle1
      rw [hlogp, Real.log_exp] at hlog2
      exact (Real.log_le_iff_le_exp hp_pos).mp (by linarith)
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩, rfl⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mpr hp_gt
    · exact Nat.le_floor hp_le
  have hle1 : (∑ n ∈ S2, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ≤
      ∑ n ∈ P2.image (fun p => p ^ 2),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun n _ _ =>
      div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)) (Real.sqrt_nonneg _)
  rw [Finset.sum_image (fun p _ q _ hpq => by
    have hsq : p * p = q * q := by simpa [sq] using hpq
    nlinarith)] at hle1
  have hterm2 : ∀ p ∈ P2,
      (ArithmeticFunction.vonMangoldt (p ^ 2) / Real.log ((p ^ 2 : ℕ) : ℝ)) / Real.sqrt ((p ^ 2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * (ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ))) := fun p hp => by
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow,
      Real.sqrt_sq hp_pos.le]
    field_simp [hp_pos.ne', hlog_ne]; ring
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum] at hle1
  have hsub_P2 : ∑ p ∈ P2, ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hPS := hPrimeSum N1 N2 hN1_ge hN12
  have hlogN2 : Real.log (N2 : ℝ) ≤ hi / 2 := by
    have hpos : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast (show 0 < N2 by omega)
    rw [Real.log_le_iff_le_exp hpos]; exact Nat.floor_le (Real.exp_pos _).le
  have hlogN1 : lo / 2 - 1 / 1000 ≤ Real.log (N1 : ℝ) := by
    have hfl : Real.exp (lo / 2) - 1 < (N1 : ℝ) := Nat.sub_one_lt_floor _
    have hratio : (1000 / 1001 : ℝ) * Real.exp (lo / 2) ≤ (N1 : ℝ) := by linarith
    have hlog_le := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    have hlog_1001 : -1 / 1000 ≤ Real.log (1000 / 1001 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h1'
      linarith
    linarith
  have hlog_ratio : Real.log (Real.log (N2 : ℝ) / Real.log (N1 : ℝ)) ≤ Real.log (hi / lo) + 1 / 1000 := by
    have hN1_pos : 0 < Real.log (N1 : ℝ) := by linarith
    have hN2_pos : 0 < Real.log (N2 : ℝ) := hN1_pos.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hN12))
    have hfrac : Real.log (N2 : ℝ) / Real.log (N1 : ℝ) ≤ (hi / lo) * (1001 / 1000 : ℝ) := by
      rw [div_le_iff₀ hN1_pos]
      have h1' : hi / 2 ≤ (hi / lo) * (1001 / 1000 : ℝ) * (lo / 2 - 1 / 1000) := by
        have : (hi / lo) * (1001 / 1000 : ℝ) * (lo / 2 - 1 / 1000) - hi / 2 =
            (hi / lo) * (lo / 2000 - 1001 / 1000000) := by field_simp [h0.ne']; ring
        have hpos2 : 0 ≤ (hi / lo) * (lo / 2000 - 1001 / 1000000) :=
          mul_nonneg (div_nonneg hhi_pos.le h0.le) (by linarith)
        linarith
      have h2' : (hi / lo) * (1001 / 1000 : ℝ) * (lo / 2 - 1 / 1000) ≤
          (hi / lo) * (1001 / 1000 : ℝ) * Real.log (N1 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogN1 (by positivity)
      linarith
    have hl1 := Real.log_le_log (div_pos hN2_pos hN1_pos) hfrac
    rw [Real.log_mul (div_pos hhi_pos h0).ne' (by norm_num)] at hl1
    have hl2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
    linarith
  have hsum_bd : ∑ p ∈ P2, ArithmeticFunction.vonMangoldt p / ((p : ℝ) * Real.log (p : ℝ)) ≤
      Real.log (hi / lo) + 46 / 1000 := by
    have h1' := hsub_P2.trans hPS
    linarith
  have hcomb := hle1.trans (mul_le_mul_of_nonneg_left hsum_bd (by norm_num))
  linarith
theorem sum_S3_prime_cu_le {lo hi : ℝ} (hlo14 : 14 ≤ lo)
    (S3 : Finset ℕ)
    (hS3 : ∀ n ∈ S3, n ≤ ⌊Real.exp hi⌋₊ ∧ lo < Real.log (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ n = p ^ 3) :
    ∑ n ∈ S3, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (7 / 10 : ℝ) * Real.exp (-lo / 6) := by
  classical
  have hexp1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp14_3_gt : (102 : ℝ) ≤ Real.exp (lo / 3) := by
    have h14 : (102 : ℝ) ^ 3 ≤ Real.exp 14 := by
      have hp := pow_le_pow_left₀ (by norm_num) hexp1 14
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hpow : (102 : ℝ) ^ 3 ≤ (Real.exp (lo / 3)) ^ 3 := by
      rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (lo / 3) = lo by push_cast; ring]
      exact h14.trans (Real.exp_le_exp.mpr hlo14)
    by_contra hlt; push Not at hlt
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide))
  set M3 : ℕ := ⌊Real.exp (lo / 3)⌋₊
  set N3 : ℕ := ⌊Real.exp (hi / 3)⌋₊
  have hM3_ge : 100 ≤ M3 := Nat.le_floor (by linarith)
  set P3 : Finset ℕ := (Finset.Ioc M3 N3).filter Nat.Prime
  have hS3_sub : S3 ⊆ P3.image (fun p => p ^ 3) := by
    intro n hn
    obtain ⟨hn_le, hlog_gt, p, hp, rfl⟩ := hS3 n hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp3_pos : (0 : ℝ) < ((p ^ 3 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos 3
    have hlogp : Real.log ((p ^ 3 : ℕ) : ℝ) = 3 * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; ring
    rw [hlogp] at hlog_gt
    have hp_gt : Real.exp (lo / 3) < (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mp (by linarith)
    have hp_le : (p : ℝ) ≤ Real.exp (hi / 3) := by
      have hle1 : ((p ^ 3 : ℕ) : ℝ) ≤ Real.exp hi := by
        exact_mod_cast (Nat.le_floor_iff (Real.exp_pos hi).le).mp hn_le
      have hlog2 := Real.log_le_log hp3_pos hle1
      rw [hlogp, Real.log_exp] at hlog2
      exact (Real.log_le_iff_le_exp hp_pos).mp (by linarith)
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩, rfl⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mpr hp_gt
    · exact Nat.le_floor hp_le
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hS3_sub (f := fun n =>
    (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) fun n _ _ =>
      div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)) (Real.sqrt_nonneg _)
  rw [Finset.sum_image (fun p _ q _ hpq => by
    have : p ^ 3 = q ^ 3 := hpq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).ne this
    · exact (Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)).ne this.symm)] at hle1
  have hterm3 : ∀ p ∈ P3,
      (ArithmeticFunction.vonMangoldt (p ^ 3) / Real.log ((p ^ 3 : ℕ) : ℝ)) / Real.sqrt ((p ^ 3 : ℕ) : ℝ) =
        (1 / 3 : ℝ) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := fun p hp => by
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    have hsq3 : Real.sqrt ((p ^ 3 : ℕ) : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_pow, show (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_pos.le]
    rw [hsq3, ArithmeticFunction.vonMangoldt_apply_pow (by decide : 3 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
    field_simp [hp_pos.ne', hlog_ne, (Real.sqrt_pos.mpr hp_pos).ne']; ring
  rw [Finset.sum_congr rfl hterm3, ← Finset.mul_sum] at hle1
  have hsub3 : ∑ p ∈ P3, (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
      ∑ m ∈ Finset.Ioc M3 N3, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime (Finset.Ioc M3 N3))
      fun m _ _ => by positivity
  have hIoc3 := sum_inv_rpow_three_halves_Ioc_le M3 N3 (by omega)
  have hM3_lb : (100 / 102 : ℝ) * Real.exp (lo / 3) ≤ (M3 : ℝ) := by
    have hfl : Real.exp (lo / 3) - 1 < (M3 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hsqrt_M3' : (20 / 21 : ℝ) * Real.exp (lo / 6) ≤ Real.sqrt (M3 : ℝ) := by
    have hsq : ((20 / 21 : ℝ) * Real.exp (lo / 6)) ^ 2 ≤ (M3 : ℝ) := by
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (lo / 6) = lo / 3 by push_cast; ring]
      have : (20 / 21 : ℝ) ^ 2 ≤ 100 / 102 := by norm_num
      nlinarith [Real.exp_pos (lo / 3)]
    exact Real.le_sqrt_of_sq_le hsq
  have h1'' := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hsqrt_M3'
  have h2'' : (1 / 3 : ℝ) * (2 / ((20 / 21 : ℝ) * Real.exp (lo / 6))) = (7 / 10 : ℝ) * Real.exp (-lo / 6) := by
    rw [show -lo / 6 = -(lo / 6) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']; ring
  exact hle1.trans ((mul_le_mul_of_nonneg_left (hsub3.trans hIoc3) (by norm_num)).trans
    ((mul_le_mul_of_nonneg_left h1'' (by norm_num)).trans_eq h2''))
theorem sum_S4_prime_ge4_le {lo hi : ℝ} (hlo14 : 14 ≤ lo)
    (S4 : Finset ℕ)
    (hS4 : ∀ n ∈ S4, n ≤ ⌊Real.exp hi⌋₊ ∧ lo < Real.log (n : ℝ) ∧
      ∃ p k : ℕ, p.Prime ∧ 4 ≤ k ∧ n = p ^ k) :
    ∑ n ∈ S4, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      (21 / 10 : ℝ) * Real.exp (-lo / 4) := by
  classical
  have hexp1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp14_4_gt : (32 : ℝ) ≤ Real.exp (lo / 4) := by
    have h14 : (32 : ℝ) ^ 4 ≤ Real.exp 14 := by
      have hp := pow_le_pow_left₀ (by norm_num) hexp1 14
      rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
    have hpow : (32 : ℝ) ^ 4 ≤ (Real.exp (lo / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (lo / 4) = lo by push_cast; ring]
      exact h14.trans (Real.exp_le_exp.mpr hlo14)
    by_contra hlt; push Not at hlt
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide))
  set P4max : ℕ := ⌊Real.exp (hi / 4)⌋₊
  set Kmax : ℕ := ⌊hi / Real.log 2⌋₊ + 2
  set B4 : ℕ := ⌊Real.exp (lo / 4)⌋₊
  have hB4_ge : 32 ≤ B4 := Nat.le_floor hexp14_4_gt
  let pairs : Finset (Σ _ : ℕ, ℕ) := ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime).sigma fun p : ℕ =>
    (Finset.Icc (4 : ℕ) Kmax).filter fun k : ℕ => lo < (k : ℝ) * Real.log (p : ℝ)
  have hS4_sub : S4 ⊆ pairs.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hn_le, hlog_gt, p, k, hp, hk4, rfl⟩ := hS4 n hn
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
    have hlogpk : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlogpk] at hlog_gt
    have hle_hi : ((p ^ k : ℕ) : ℝ) ≤ Real.exp hi := by
      exact_mod_cast (Nat.le_floor_iff (Real.exp_pos hi).le).mp hn_le
    have hlog_le : (k : ℝ) * Real.log (p : ℝ) ≤ hi := by
      have h := Real.log_le_log hpk_pos hle_hi
      rwa [hlogpk, Real.log_exp] at h
    have hp_le : p ≤ P4max := by
      have h4 : (4 : ℝ) * Real.log (p : ℝ) ≤ hi := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith [Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)]
      exact Nat.le_floor ((Real.log_le_iff_le_exp hp_pos).mp (by linarith))
    have hk_le : k ≤ Kmax := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2p : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
      have hkR : (k : ℝ) ≤ hi / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
      have hfl : (k : ℝ) < (⌊hi / Real.log 2⌋₊ : ℝ) + 1 := hkR.trans_lt (Nat.lt_floor_add_one _)
      have : k < ⌊hi / Real.log 2⌋₊ + 1 := by exact_mod_cast hfl
      omega
    refine Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk4, hk_le⟩, hlog_gt⟩⟩, rfl⟩
  have hle_img : (∑ n ∈ S4, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ≤
      ∑ pk ∈ pairs, (1 / 4 : ℝ) * (1 / Real.sqrt ((pk.1 ^ pk.2 : ℕ) : ℝ)) := by
    have h1' := Finset.sum_le_sum_of_subset_of_nonneg hS4_sub (f := fun n =>
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) fun n _ _ =>
        div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)) (Real.sqrt_nonneg _)
    refine h1'.trans ((Finset.sum_image_le_of_nonneg fun _ _ =>
      div_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)) (Real.sqrt_nonneg _)).trans ?_)
    refine Finset.sum_le_sum fun pk hpk => ?_
    obtain ⟨hp_mem, hk_mem⟩ := Finset.mem_sigma.mp hpk
    have hpr : pk.1.Prime := (Finset.mem_filter.mp hp_mem).2
    have hk4 : 4 ≤ pk.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
    have hlog_ne : Real.log (pk.1 : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : pk.2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hpr, Nat.cast_pow, Real.log_pow]
    have hdiv : Real.log (pk.1 : ℝ) / ((pk.2 : ℝ) * Real.log (pk.1 : ℝ)) = 1 / (pk.2 : ℝ) := by
      field_simp [hlog_ne]
    rw [hdiv, div_eq_mul_inv, show (1 : ℝ) / Real.sqrt ((pk.1 : ℝ) ^ pk.2) = (Real.sqrt ((pk.1 : ℝ) ^ pk.2))⁻¹ by rw [one_div]]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk4))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Finset.sum_sigma] at hle_img
  have hgeom : ∀ p ∈ (Finset.Icc (2 : ℕ) P4max).filter Nat.Prime,
      (∑ k ∈ (Finset.Icc (4 : ℕ) Kmax).filter (fun k : ℕ => lo < (k : ℝ) * Real.log (p : ℝ)),
        (1 / 4 : ℝ) * (1 / Real.sqrt ((p ^ k : ℕ) : ℝ))) ≤
        if p ≤ B4 then Real.exp (-lo / 2) else 1 / (p : ℝ) ^ 2 := fun p hp => by
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set Ks : Finset ℕ := (Finset.Icc (4 : ℕ) Kmax).filter (fun k : ℕ => lo < (k : ℝ) * Real.log (p : ℝ))
    by_cases hne : Ks.Nonempty
    · set k0 := Ks.min' hne
      have hk0_mem : k0 ∈ Ks := Finset.min'_mem Ks hne
      have hk0_ge4 : 4 ≤ k0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1).1
      have hk0_lo : lo < (k0 : ℝ) * Real.log (p : ℝ) := (Finset.mem_filter.mp hk0_mem).2
      have hsqrt_pow : ∀ k : ℕ, 1 / Real.sqrt ((p ^ k : ℕ) : ℝ) = (1 / Real.sqrt (p : ℝ)) ^ k := fun k => by
        rw [Nat.cast_pow, sqrt_pow_nat hp_pos.le, one_div_pow]
      have hr_le : (1 / Real.sqrt (p : ℝ)) ≤ 3 / 4 := by
        have h1' : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
        calc 1 / Real.sqrt (p : ℝ) ≤ 1 / (4 / 3 : ℝ) := one_div_le_one_div_of_le (by norm_num) h1'
          _ = 3 / 4 := by norm_num
      have hsum_k : (∑ k ∈ Ks, (1 / 4 : ℝ) * (1 / Real.sqrt ((p ^ k : ℕ) : ℝ))) ≤
          (1 / Real.sqrt (p : ℝ)) ^ k0 := by
        have hsub : Ks ⊆ (Finset.range (Kmax + 1)).image (fun j => k0 + j) := by
          intro k hk
          have hk_le : k ≤ Kmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          have hk_ge : k0 ≤ k := Finset.min'_le Ks k hk
          exact Finset.mem_image.mpr ⟨k - k0, Finset.mem_range.mpr (by omega), by omega⟩
        have h1' := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun k => (1 / 4 : ℝ) * (1 / Real.sqrt ((p ^ k : ℕ) : ℝ))) fun _ _ _ => by positivity
        rw [Finset.sum_image (fun a _ b _ hab => by omega)] at h1'
        have h2' : ∑ j ∈ Finset.range (Kmax + 1), (1 / 4 : ℝ) * (1 / Real.sqrt ((p ^ (k0 + j) : ℕ) : ℝ)) =
            ((1 / 4 : ℝ) * (1 / Real.sqrt (p : ℝ)) ^ k0) *
              ∑ j ∈ Finset.range (Kmax + 1), (1 / Real.sqrt (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsqrt_pow, pow_add]; ring
        rw [h2'] at h1'
        have hgeom_sum : ∑ j ∈ Finset.range (Kmax + 1), (1 / Real.sqrt (p : ℝ)) ^ j ≤ 4 := by
          have hle_34 : ∑ j ∈ Finset.range (Kmax + 1), (1 / Real.sqrt (p : ℝ)) ^ j ≤
              ∑ j ∈ Finset.range (Kmax + 1), (3 / 4 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hr_le j
          refine hle_34.trans ?_
          rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
          rw [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num, div_neg]
          have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (Kmax + 1) := by positivity
          linarith
        exact h1'.trans (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (p : ℝ)) k0])
      refine hsum_k.trans ?_
      split_ifs with hpB
      · rw [← hsqrt_pow, show -lo / 2 = -(lo / 2) by ring, Real.exp_neg, ← one_div]
        refine one_div_le_one_div_of_le (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (lo / 2) = lo by push_cast; ring]
        have hpk0_pos : (0 : ℝ) < ((p ^ k0 : ℕ) : ℝ) := by exact_mod_cast pow_pos hpr.pos k0
        have hlog_eq : Real.log ((p ^ k0 : ℕ) : ℝ) = (k0 : ℝ) * Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
        exact ((Real.lt_log_iff_exp_lt hpk0_pos).mp (hlog_eq ▸ hk0_lo)).le
      · have hle4 : (1 / Real.sqrt (p : ℝ)) ^ k0 ≤ (1 / Real.sqrt (p : ℝ)) ^ 4 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hk0_ge4
        refine hle4.trans_eq ?_
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, one_div_pow, Real.sq_sqrt hp_pos.le, one_div_pow]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      split_ifs <;> positivity
  refine hle_img.trans ((Finset.sum_le_sum hgeom).trans ?_)
  have hsplit_p : ∑ p ∈ (Finset.Icc (2 : ℕ) P4max).filter Nat.Prime,
        (if p ≤ B4 then Real.exp (-lo / 2) else 1 / (p : ℝ) ^ 2) ≤
      (∑ _p ∈ Finset.Icc (1 : ℕ) B4, Real.exp (-lo / 2)) +
      (∑ m ∈ Finset.Ioc B4 P4max, (1 : ℝ) / (m : ℝ) ^ 2) := by
    have h1' := (Finset.sum_filter_add_sum_filter_not ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime)
      (fun p : ℕ => p ≤ B4) (fun p : ℕ => if p ≤ B4 then Real.exp (-lo / 2) else 1 / (p : ℝ) ^ 2)).symm
    rw [h1']
    refine add_le_add ?_ ?_
    · have heq : ∑ p ∈ ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime).filter (fun p : ℕ => p ≤ B4),
          (if p ≤ B4 then Real.exp (-lo / 2) else 1 / (p : ℝ) ^ 2) =
          ∑ _p ∈ ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime).filter (fun p : ℕ => p ≤ B4), Real.exp (-lo / 2) :=
        Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_filter.mp hp).2
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => (Real.exp_pos _).le
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hp).2⟩
    · have heq : ∑ p ∈ ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime).filter (fun p : ℕ => ¬ p ≤ B4),
          (if p ≤ B4 then Real.exp (-lo / 2) else 1 / (p : ℝ) ^ 2) =
          ∑ p ∈ ((Finset.Icc (2 : ℕ) P4max).filter Nat.Prime).filter (fun p : ℕ => ¬ p ≤ B4), 1 / (p : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun p hp => ite_eq_right (Finset.mem_filter.mp hp).2
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
      have hp2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      have hgt := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Ioc.mpr ⟨by omega, hp2⟩
  refine hsplit_p.trans ?_
  have hpart1 : (∑ _p ∈ Finset.Icc (1 : ℕ) B4, Real.exp (-lo / 2)) ≤ Real.exp (-lo / 4) := by
    rw [Finset.sum_const, Nat.card_Icc, show B4 + 1 - 1 = B4 by omega, nsmul_eq_mul]
    have hB4_le : (B4 : ℝ) ≤ Real.exp (lo / 4) := Nat.floor_le (Real.exp_pos _).le
    calc (B4 : ℝ) * Real.exp (-lo / 2)
        ≤ Real.exp (lo / 4) * Real.exp (-lo / 2) := mul_le_mul_of_nonneg_right hB4_le (Real.exp_pos _).le
      _ = Real.exp (-lo / 4) := by rw [← Real.exp_add]; congr 1; ring
  have hpart2 : (∑ m ∈ Finset.Ioc B4 P4max, (1 : ℝ) / (m : ℝ) ^ 2) ≤ (11 / 10 : ℝ) * Real.exp (-lo / 4) := by
    refine (sum_inv_sq_Ioc_le B4 P4max (by omega)).trans ?_
    have hB4_lb : (10 / 11 : ℝ) * Real.exp (lo / 4) ≤ (B4 : ℝ) := by
      have hfl : Real.exp (lo / 4) - 1 < (B4 : ℝ) := Nat.sub_one_lt_floor _
      linarith
    calc 1 / (B4 : ℝ)
        ≤ 1 / ((10 / 11 : ℝ) * Real.exp (lo / 4)) := one_div_le_one_div_of_le (by positivity) hB4_lb
      _ = (11 / 10 : ℝ) * Real.exp (-lo / 4) := by
          rw [show -lo / 4 = -(lo / 4) by ring, Real.exp_neg]
          field_simp [(Real.exp_pos _).ne']
  linarith
theorem smoothPurePrimeSum_sub_smoothPrimeSum_le {lo a b hi t : ℝ} {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d)
    (hlo14 : 14 ≤ lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (hPrimeSum : ∀ N1 N2 : ℕ, 1000 ≤ N1 → N1 ≤ N2 →
      ∑ n ∈ Finset.Ioc N1 N2, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log (n : ℝ)) ≤
        Real.log (Real.log (N2 : ℝ) / Real.log (N1 : ℝ)) + 45 / 1000) :
    ‖smoothPurePrimeSum lo a b hi t χ - smoothPrimeSum lo a b hi t χ‖ ≤
      (1 / 2 : ℝ) * Real.log (hi / lo) + 23 / 1000 +
        (7 / 10 : ℝ) * Real.exp (-lo / 6) + (21 / 10 : ℝ) * Real.exp (-lo / 4) := by
  classical
  have hlo_hi : lo ≤ hi := h1.le.trans (h2.trans h3.le)
  have hdiff_eq : smoothPurePrimeSum lo a b hi t χ - smoothPrimeSum lo a b hi t χ =
      ∑ n ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp hi⌋₊).filter (fun n : ℕ => ¬ n.Prime ∧ lo < Real.log (n : ℝ)),
        -(χ (n : ZMod d) *
          (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * trapW lo a b hi (Real.log (n : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) := by
    unfold smoothPurePrimeSum smoothPrimeSum
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    by_cases hp : n.Prime
    · simp only [hp, not_true_eq_false, false_and, ↓reduceIte,
        ArithmeticFunction.vonMangoldt_apply_prime hp, div_self hlog_pos.ne', one_mul, sub_self]
    · by_cases hlog : lo < Real.log (n : ℝ)
      · simp only [hp, not_false_eq_true, hlog, and_self, ↓reduceIte, zero_sub]
      · have htrap0 : trapW lo a b hi (Real.log (n : ℝ)) = 0 := by
          unfold trapW; rw [ite_eq_left (not_lt.mp hlog)]
        simp [hp, hlog, htrap0]
  rw [hdiff_eq]
  set S_pp : Finset ℕ := (Finset.Icc (2 : ℕ) ⌊Real.exp hi⌋₊).filter (fun n : ℕ => ¬ n.Prime ∧ lo < Real.log (n : ℝ))
  have hnorm_sum : ‖∑ n ∈ S_pp, -(χ (n : ZMod d) *
        (((ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * trapW lo a b hi (Real.log (n : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I))‖ ≤
      ∑ n ∈ S_pp, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have htr0 : 0 ≤ trapW lo a b hi (Real.log (n : ℝ)) := trapW_nonneg h1 h2 h3 _
    have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hvm_nn htr0),
      show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hre : (-(1 / 2 : ℂ) - (t : ℂ) * I).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    have hχ1 : ‖χ (n : ZMod d)‖ ≤ 1 := χ.norm_le_one _
    have htr1 : trapW lo a b hi (Real.log (n : ℝ)) ≤ 1 := trapW_le_one h1 h2 h3 _
    have hprod1 : ‖χ (n : ZMod d)‖ * (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) *
        trapW lo a b hi (Real.log (n : ℝ))) ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := by
      have h1' : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) * trapW lo a b hi (Real.log (n : ℝ)) ≤
          ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) := mul_le_of_le_one_right hvm_nn htr1
      exact (mul_le_of_le_one_left (mul_nonneg hvm_nn htr0) hχ1).trans h1'
    exact (mul_le_mul_of_nonneg_right hprod1 (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq (div_eq_mul_inv _ _).symm
  set S_nz : Finset ℕ := S_pp.filter (fun n => IsPrimePow n)
  have hS_nz_eq : ∑ n ∈ S_pp, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) =
      ∑ n ∈ S_nz, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) := by
    symm
    dsimp only [S_nz]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · rw [ite_eq_left hpp]
    · rw [ite_eq_right hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_div, zero_div]
  let isSqP : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  let isCuP : ℕ → Prop := fun n => ∃ p : ℕ, p.Prime ∧ n = p ^ 3
  set S2 : Finset ℕ := S_nz.filter isSqP
  set S3 : Finset ℕ := (S_nz.filter (fun n => ¬ isSqP n)).filter isCuP
  set S4 : Finset ℕ := (S_nz.filter (fun n => ¬ isSqP n)).filter (fun n => ¬ isCuP n)
  have hsplit_nz : ∑ n ∈ S_nz, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ) =
      (∑ n ∈ S2, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) +
      (∑ n ∈ S3, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) +
      (∑ n ∈ S4, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) := by
    have h1' := (Finset.sum_filter_add_sum_filter_not S_nz isSqP
      (fun n => (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ))).symm
    have h2' := (Finset.sum_filter_add_sum_filter_not (S_nz.filter (fun n => ¬ isSqP n)) isCuP
      (fun n => (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) / Real.sqrt (n : ℝ))).symm
    linarith
  have hS2_le := sum_S2_prime_sq_le hlo14 hlo_hi hPrimeSum S2 fun n hn => by
    obtain ⟨hnz, hp2⟩ := Finset.mem_filter.mp hn
    obtain ⟨hIcc, _, hlog_gt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hnz).1
    exact ⟨(Finset.mem_Icc.mp hIcc).2, hlog_gt, hp2⟩
  have hS3_le := sum_S3_prime_cu_le hlo14 S3 fun n hn => by
    obtain ⟨h1', hp3⟩ := Finset.mem_filter.mp hn
    obtain ⟨hIcc, _, hlog_gt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1
    exact ⟨(Finset.mem_Icc.mp hIcc).2, hlog_gt, hp3⟩
  have hS4_le := sum_S4_prime_ge4_le hlo14 S4 fun n hn => by
    obtain ⟨h1', hnotCu⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnz, hnotSq⟩ := Finset.mem_filter.mp h1'
    obtain ⟨hpp, hpp_is⟩ := Finset.mem_filter.mp hnz
    obtain ⟨hIcc, hnotP, hlog_gt⟩ := Finset.mem_filter.mp hpp
    rw [isPrimePow_nat_iff] at hpp_is
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hpp_is
    have hk4 : 4 ≤ k := by
      by_contra hlt; push Not at hlt
      interval_cases k
      · exact hnotP (by simpa using hp)
      · exact hnotSq ⟨p, hp, rfl⟩
      · exact hnotCu ⟨p, hp, rfl⟩
    exact ⟨(Finset.mem_Icc.mp hIcc).2, hlog_gt, p, k, hp, hk4, rfl⟩
  linarith [hnorm_sum, hS_nz_eq, hsplit_nz, hS2_le, hS3_le, hS4_le]
theorem induce_apply_of_coprime_nat {r d : ℕ} (hrd : r ∣ d) (ξ : DirichletCharacter ℂ r)
    (n : ℕ) (hcop : n.Coprime d) :
    ChenSections.TailConductor.induce r d ξ (n : ZMod d) = ξ (n : ZMod r) := by
  obtain ⟨s, rfl⟩ := hrd
  have h1 := ChenSections.TailConductor.induce_apply ξ (n : ℤ) (s := s)
  have hcs : IsCoprime (n : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.coprime_mul_left_right
  simpa only [Int.cast_natCast, ite_eq_left hcs] using h1
theorem norm_smoothPurePrimeSum_le_linear {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (_hprim : ψ.IsPrimitive) (_hψ : ψ ≠ 1)
    {lo a b hi t : ℝ} (hlo14 : 14 ≤ lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    (hPrimeDiff : ‖smoothPurePrimeSum lo a b hi t ψ - smoothPrimeSum lo a b hi t ψ‖ ≤
      (1 / 2 : ℝ) * Real.log (hi / lo) + 23 / 1000 +
        (7 / 10 : ℝ) * Real.exp (-lo / 6) + (21 / 10 : ℝ) * Real.exp (-lo / 4))
    (hContour : ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothPrimeSum lo a b hi t ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            trapPieceEnv lo a b hi |ρ.im - t|) +
        (if ψ (-1) = 1 then trapI0 lo a b hi * Real.exp (-(1 / 2 : ℝ) * lo) else 0) +
        (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo) *
          ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (trapI0 lo a b hi + trapV2 lo a b hi)) +
           5 * (2 * (trapI0 lo a b hi * Real.log 3 + 3 * trapV2 lo a b hi))) + ε)
    (hPois : ∀ (S : Finset ℂ), (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      ∀ u : ℝ, ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤ Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100)
    (K : ℕ) (T : ℕ → ℝ) (cN bN : ℕ → ℝ)
    (_hT0 : T 0 = 0) (_hT_mono : ∀ k < K, T k ≤ T (k + 1)) (_hTK : 8 ≤ T K)
    (hN_bound : ∀ (S : Finset ℂ),
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      (∀ u : ℝ, ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤ Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100) →
      ∀ k ≤ K, ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T k),
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤
        cN k * (Real.log (f : ℝ) + Real.log (4 + |t|)) + bN k)
    (hTail_bound : ∀ (S : Finset ℂ),
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) →
      (∀ u : ℝ, ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (3 / ((3 / 2 : ℝ) ^ 2 + (u - ρ.im) ^ 2)) ≤ Real.log (f : ℝ) + Real.log (4 + |u|) + 62 / 100) →
      ∑ ρ ∈ S.filter (fun ρ => T K < |ρ.im - t|),
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * trapPieceEnv lo a b hi |ρ.im - t| ≤
        ((5 / 3 : ℝ) * trapV2 lo a b hi / (T K - 1)) *
          (Real.log (f : ℝ) + Real.log (4 + |t|) + Real.log (1 + T K / 4) + 262 / 100))
    (hAbel : ∀ (S : Finset ℂ) (N : ℕ → ℝ) (tail : ℝ),
      (∀ k ≤ K, ∑ ρ ∈ S.filter (fun ρ => |ρ.im - t| ≤ T k),
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) ≤ N k) →
      (∑ ρ ∈ S.filter (fun ρ => T K < |ρ.im - t|),
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * trapPieceEnv lo a b hi |ρ.im - t| ≤ tail) →
      ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * trapPieceEnv lo a b hi |ρ.im - t| ≤
        (∑ k ∈ Finset.range K,
          (trapPieceEnv lo a b hi (T k) - trapPieceEnv lo a b hi (T (k + 1))) * N (k + 1)) +
        trapPieceEnv lo a b hi (T K) * N K + tail) :
    let E := trapPieceEnv lo a b hi
    let I0 := trapI0 lo a b hi
    let V2 := trapV2 lo a b hi
    let eL := (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo)
    let A_lin :=
      (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * cN (k + 1)) +
      E (T K) * cN K + (5 / 3 : ℝ) * V2 / (T K - 1) +
      eL * (10 * (I0 + V2))
    let B_lin :=
      (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * bN (k + 1)) +
      E (T K) * bN K +
      ((5 / 3 : ℝ) * V2 / (T K - 1)) * (Real.log (1 + T K / 4) + 262 / 100) +
      I0 * Real.exp (-(1 / 2 : ℝ) * lo) +
      eL * (180 * (I0 + V2) + 10 * (I0 * Real.log 3 + 3 * V2)) +
      ((1 / 2 : ℝ) * Real.log (hi / lo) + 23 / 1000 +
        (7 / 10 : ℝ) * Real.exp (-lo / 6) + (21 / 10 : ℝ) * Real.exp (-lo / 4))
    ‖smoothPurePrimeSum lo a b hi t ψ‖ ≤ A_lin * (Real.log (f : ℝ) + Real.log (4 + |t|)) + B_lin := by
  intro E I0 V2 eL A_lin B_lin
  have h0 : 0 < lo := by linarith
  have hI0_nn : 0 ≤ I0 := trapI0_nonneg h0 h1 h2 h3
  have hV2_nn : 0 ≤ V2 := trapV2_nonneg h0 h1 h2 h3
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_natCast_nonneg f
  have hlogt_nn : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hS_crit, hC⟩ := hContour ε hε
  have hPoisS := hPois S hS_crit
  set Lft : ℝ := Real.log (f : ℝ) + Real.log (4 + |t|)
  have hZ_le := hAbel S (fun k => cN k * Lft + bN k)
    (((5 / 3 : ℝ) * V2 / (T K - 1)) * (Lft + Real.log (1 + T K / 4) + 262 / 100))
    (hN_bound S hS_crit hPoisS) (hTail_bound S hS_crit hPoisS)
  have hZ_alg : (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * (cN (k + 1) * Lft + bN (k + 1))) +
        E (T K) * (cN K * Lft + bN K) +
        ((5 / 3 : ℝ) * V2 / (T K - 1)) * (Lft + Real.log (1 + T K / 4) + 262 / 100) =
      ((∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * cN (k + 1)) +
        E (T K) * cN K + (5 / 3 : ℝ) * V2 / (T K - 1)) * Lft +
      ((∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * bN (k + 1)) +
        E (T K) * bN K +
        ((5 / 3 : ℝ) * V2 / (T K - 1)) * (Real.log (1 + T K / 4) + 262 / 100)) := by
    have hdist : (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * (cN (k + 1) * Lft + bN (k + 1))) =
        (∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * cN (k + 1)) * Lft +
        ∑ k ∈ Finset.range K, (E (T k) - E (T (k + 1))) * bN (k + 1) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdist]; ring
  have hpole_le : (if ψ (-1) = 1 then I0 * Real.exp (-(1 / 2 : ℝ) * lo) else 0) ≤
      I0 * Real.exp (-(1 / 2 : ℝ) * lo) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hI0_nn (Real.exp_pos _).le
  have hleft_le : eL * ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) +
        5 * (2 * (I0 * Real.log 3 + 3 * V2))) ≤
      eL * (10 * (I0 + V2)) * Lft + eL * (180 * (I0 + V2) + 10 * (I0 * Real.log 3 + 3 * V2)) := by
    have h1' : (Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) ≤
        (5 * Lft + 90) * (2 * (I0 + V2)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      dsimp [Lft]; linarith
    have heL_nn : 0 ≤ eL := by dsimp [eL]; positivity
    have h2' := mul_le_mul_of_nonneg_left
      (add_le_add h1' (le_refl (5 * (2 * (I0 * Real.log 3 + 3 * V2))))) heL_nn
    refine h2'.trans_eq ?_; ring
  have htri : ‖smoothPurePrimeSum lo a b hi t ψ‖ ≤
      ‖smoothPurePrimeSum lo a b hi t ψ - smoothPrimeSum lo a b hi t ψ‖ +
      ‖smoothPrimeSum lo a b hi t ψ‖ := by
    have heq : smoothPurePrimeSum lo a b hi t ψ =
        (smoothPurePrimeSum lo a b hi t ψ - smoothPrimeSum lo a b hi t ψ) +
          smoothPrimeSum lo a b hi t ψ := by ring
    exact (congrArg norm heq).le.trans (norm_add_le _ _)
  have hC' : ‖smoothPrimeSum lo a b hi t ψ‖ ≤
      (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * E |ρ.im - t|) +
      (if ψ (-1) = 1 then I0 * Real.exp (-(1 / 2 : ℝ) * lo) else 0) +
      eL * ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) +
        5 * (2 * (I0 * Real.log 3 + 3 * V2))) + ε := hC
  dsimp only [A_lin, B_lin]
  rw [hZ_alg] at hZ_le
  linarith
noncomputable def profileKernel (b : ℝ) (s : ℂ) : ℂ :=
  (((s + 1) * (s + 2))⁻¹) * (1 - ((s + 1)⁻¹ + (s + 2)⁻¹) / (b : ℂ))
theorem continuous_finset_sum_local {ι α : Type*} [TopologicalSpace α] (S : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert has
    rw [hfun]; exact h1.add h2
theorem integrable_finset_sum_local {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i)) : Integrable (fun t : ℝ => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t : ℝ => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert has
    rw [hfun]; exact h1.add h2
theorem integral_finset_sum_local {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ S, Integrable (f i)) :
    ∫ t : ℝ, (∑ i ∈ S, f i t) = ∑ i ∈ S, ∫ t : ℝ, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t : ℝ => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert has
    rw [hfun, integral_add h1 (integrable_finset_sum_local s _ h2), ih h2, Finset.sum_insert has]
noncomputable def betaProfileFun (b : ℝ) (u : ℝ) : ℂ :=
  ChenMidRange.betaKernel u * (1 + (Real.log u : ℂ) / (b : ℂ))
theorem continuousAt_betaKernel_profile {u b : ℝ} (hu_pos : 0 < u) :
    ContinuousAt (betaProfileFun b) u := by
  have hg_eq : ∀ v : ℝ, 0 < v →
      betaProfileFun b v = if v ≤ 1 then ((v : ℂ) * (1 - (v : ℂ))) * (1 + (Real.log v : ℂ) / (b : ℂ)) else 0 := fun v hv => by
    dsimp [betaProfileFun, ChenMidRange.betaKernel]
    by_cases h1 : v ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv, h1⟩), ite_eq_left h1]
    · rw [Set.indicator_of_notMem (fun (h : v ∈ Set.Ioc (0 : ℝ) 1) => h1 h.2), ite_eq_right h1, zero_mul]
  have h1c : ContinuousAt (fun v : ℝ => ((v : ℂ) * (1 - (v : ℂ))) * (1 + (Real.log v : ℂ) / (b : ℂ))) u := by
    have hlog : ContinuousAt (fun v : ℝ => (Real.log v : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu_pos.ne')
    exact (Complex.continuous_ofReal.continuousAt.mul
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)).mul
      (continuousAt_const.add (hlog.div_const _))
  have hcont_fn : ContinuousAt (fun v : ℝ =>
      if v ≤ 1 then ((v : ℂ) * (1 - (v : ℂ))) * (1 + (Real.log v : ℂ) / (b : ℂ)) else 0) u := by
    by_cases hlt : u < 1
    · refine h1c.congr ?_
      filter_upwards [Iio_mem_nhds hlt] with v hv
      rw [ite_eq_left hv.le]
    · by_cases hgt : 1 < u
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with v hv
        rw [ite_eq_right (not_le.mpr hv)]
      · have heq1 : u = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq1
        rw [continuousAt_iff_continuous_left'_right']
        constructor
        · exact h1c.continuousWithinAt.congr (fun v hv => ite_eq_left (Set.mem_Iio.mp hv).le) (by simp)
        · exact continuousWithinAt_const.congr
            (fun v hv => ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hv))) (by simp)
  refine hcont_fn.congr ?_
  filter_upwards [Ioi_mem_nhds hu_pos] with v hv
  exact (hg_eq v hv).symm
theorem norm_profileKernel_le {b : ℝ} (hb : 2 / 3 ≤ b) (t : ℝ) :
    ‖profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
  unfold profileKernel
  have h1 := ChenMidRange.switched_kernel_norm ((1 / 2 : ℂ) + (t : ℂ) * I) (by simp) hb
  have h2 := ChenMidRange.betaKernel_poisson (s := (1 / 2 : ℂ) + (t : ℂ) * I) (by simp)
  have him : ((1 / 2 : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [him] at h2
  exact h1.trans (h2.trans_eq (one_div _))
theorem mellin_betaProfileFun_eq (b t : ℝ) :
    mellin (betaProfileFun b) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) =
      profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have h := (ChenMidRange.betaKernel_profile_mellin (s := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
    (by simp; norm_num) b).2
  have hfun : (fun u : ℝ => ChenMidRange.betaKernel u * (1 + (Real.log u : ℂ) / (b : ℂ))) =
      betaProfileFun b := rfl
  rw [hfun] at h
  have hhalf : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by norm_num
  rw [h, hhalf]; rfl
theorem continuous_profileKernel_crit (b : ℝ) :
    Continuous (fun t : ℝ => profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  unfold profileKernel
  have hs : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne1 : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) + 1 ≠ 0 := fun t =>
    Complex.ne_zero_of_re_pos (by simp; norm_num)
  have hne2 : ∀ t : ℝ, ((1 / 2 : ℂ) + (t : ℂ) * I) + 2 ≠ 0 := fun t =>
    Complex.ne_zero_of_re_pos (by simp; norm_num)
  exact (((hs.add continuous_const).mul (hs.add continuous_const)).inv₀
    fun t => mul_ne_zero (hne1 t) (hne2 t)).mul
    (continuous_const.sub ((((hs.add continuous_const).inv₀ hne1).add
      ((hs.add continuous_const).inv₀ hne2)).div_const _))
theorem integrable_inv_193_sq :
    Integrable (fun t : ℝ => ((193 / 100 : ℝ) ^ 2 + t ^ 2)⁻¹) := by
  have h0 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := by
    simpa [add_comm] using integrable_inv_one_add_sq
  have h1 := (h0.comp_div (show (193 / 100 : ℝ) ≠ 0 by norm_num)).const_mul ((193 / 100 : ℝ) ^ 2)⁻¹
  refine h1.congr (ae_of_all _ fun t => ?_); field_simp
theorem verticalIntegrable_betaKernel_profile {b : ℝ} (hb : 2 / 3 ≤ b) :
    VerticalIntegrable (mellin (betaProfileFun b)) (1 / 2 : ℝ) volume := by
  have hcont_m : Continuous (fun t : ℝ => mellin (betaProfileFun b) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    simp_rw [mellin_betaProfileFun_eq b]
    exact continuous_profileKernel_crit b
  refine integrable_inv_193_sq.mono' hcont_m.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [mellin_betaProfileFun_eq b t]; exact norm_profileKernel_le hb t
theorem integrable_log_div_193_sq :
    Integrable (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) := by
    have h1 : Continuous (fun t : ℝ => Real.log (4 + |t|)) :=
      (continuous_const.add continuous_abs).log fun t => by
        show (4 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]
    exact h1.div (continuous_const.add (continuous_pow 2)) fun t => by positivity
  have hIcc : IntegrableOn (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have hIoi : IntegrableOn (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 6 * u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 6
    refine hdom.mono' (hcont.aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [abs_of_pos ht0, Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))]
    have hlog : Real.log (4 + t) ≤ 6 * t ^ (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (4 + t) ^ (1 / 2 : ℝ) by positivity)
      rw [Real.log_rpow (by linarith)] at h1
      have h2 : (4 + t) ^ (1 / 2 : ℝ) ≤ 3 * t ^ (1 / 2 : ℝ) := by
        have h9 : (9 * t) ^ (1 / 2 : ℝ) = 3 * t ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) ht0.le]
          have : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by rw [← Real.sqrt_eq_rpow]; norm_num
          rw [this]
        exact (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans_eq h9
      linarith
    have hden : t ^ (2 : ℕ) ≤ (193 / 100 : ℝ) ^ 2 + t ^ 2 := by nlinarith
    have hdiv := div_le_div₀ (by positivity) hlog (pow_pos ht0 2) hden
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]; norm_num
  have hIio : IntegrableOn (fun t : ℝ => Real.log (4 + |t|) / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Iio (-1 : ℝ)) := by
    have := hIoi.comp_neg; simpa only [Set.neg_Ioi, abs_neg, neg_sq] using this
  have hun : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)) := by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_ge 1 u with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  rw [← integrableOn_univ, hun]
  exact hIcc.union (hIio.union hIoi)
theorem integrable_log_sq_div_193_sq :
    Integrable (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) := by
    have h1 : Continuous (fun t : ℝ => Real.log (4 + |t|)) :=
      (continuous_const.add continuous_abs).log fun t => by
        show (4 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t]
    exact (h1.pow 2).div (continuous_const.add (continuous_pow 2)) fun t => by positivity
  have hIcc : IntegrableOn (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have hIoi : IntegrableOn (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => 64 * u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul 64
    refine hdom.mono' (hcont.aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [abs_of_pos ht0, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    have hlog : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (4 + t) ^ (1 / 4 : ℝ) by positivity)
      rw [Real.log_rpow (by linarith)] at h1
      have h2 : (4 + t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
        have h16 : (16 * t) ^ (1 / 4 : ℝ) = 2 * t ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) ht0.le]
          have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]
        exact (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans_eq h16
      linarith
    have hsq_log : (Real.log (4 + t)) ^ 2 ≤ 64 * t ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      refine h1.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht0.le]; norm_num
    have hden : t ^ (2 : ℕ) ≤ (193 / 100 : ℝ) ^ 2 + t ^ 2 := by nlinarith
    have hdiv := div_le_div₀ (by positivity) hsq_log (pow_pos ht0 2) hden
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]; norm_num
  have hIio : IntegrableOn (fun t : ℝ => (Real.log (4 + |t|)) ^ 2 / ((193 / 100 : ℝ) ^ 2 + t ^ 2)) (Set.Iio (-1 : ℝ)) := by
    have := hIoi.comp_neg; simpa only [Set.neg_Ioi, abs_neg, neg_sq] using this
  have hun : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)) := by
    ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi, true_iff]
    rcases lt_or_ge u (-1) with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases lt_or_ge 1 u with h2 | h2
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h1, h2⟩
  rw [← integrableOn_univ, hun]
  exact hIcc.union (hIio.union hIoi)
theorem cpow_neg_div_eq {x n : ℕ} (hx : 0 < x) (hn : 0 < n) (t : ℝ) :
    ((((n : ℝ) / (x : ℝ) : ℝ) : ℂ)) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
      ((x : ℂ) / (n : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hu_pos : (0 : ℝ) < (n : ℝ) / (x : ℝ) := div_pos hnR hxR
  have hv_pos : (0 : ℝ) < (x : ℝ) / (n : ℝ) := div_pos hxR hnR
  have hdiv : (x : ℂ) / (n : ℂ) = (((x : ℝ) / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'),
    ← Complex.ofReal_log hu_pos.le, ← Complex.ofReal_log hv_pos.le,
    Real.log_div hnR.ne' hxR.ne', Real.log_div hxR.ne' hnR.ne']
  congr 1; push_cast; ring
theorem profile_mellin_inversion {x n : ℕ} (hx : 1 < x) (hn : 0 < n) {b : ℝ} (hb : 2 / 3 ≤ b) :
    (ChenMidRange.profile x b n : ℂ) =
      ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, ((x : ℂ) / (n : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
          profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hx0 : 0 < x := by omega
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hu_pos : (0 : ℝ) < (n : ℝ) / (x : ℝ) := div_pos hnR hxR
  have hg_cont : ContinuousAt (betaProfileFun b) ((n : ℝ) / (x : ℝ)) :=
    continuousAt_betaKernel_profile hu_pos
  have hconv0 := (ChenMidRange.betaKernel_profile_mellin (s := ((1 / 2 : ℝ) : ℂ)) (by simp; norm_num) b).1
  have hfun : (fun u : ℝ => ChenMidRange.betaKernel u * (1 + (Real.log u : ℂ) / (b : ℂ))) =
      betaProfileFun b := rfl
  rw [hfun] at hconv0
  have hvi : VerticalIntegrable (mellin (betaProfileFun b)) (1 / 2 : ℝ) volume :=
    verticalIntegrable_betaKernel_profile hb
  have hinv := mellinInv_mellin_eq (1 / 2 : ℝ) (betaProfileFun b) hu_pos hconv0 hvi hg_cont
  have hprof : (ChenMidRange.profile x b n : ℂ) = (Real.log (x : ℝ) : ℂ) * betaProfileFun b ((n : ℝ) / (x : ℝ)) := by
    simpa only [betaProfileFun] using ChenMidRange.profile_eq_betaKernel hx0 b n
  rw [hprof, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hscalar : ∀ A : ℂ,
      (Real.log (x : ℝ) : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * A) =
        ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * A := fun A => by
    ring
  rw [hscalar]
  refine congrArg (((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [cpow_neg_div_eq hx0 hn t, mellin_betaProfileFun_eq b t]
theorem cpow_div_triple_split {x q p2 p3 : ℕ} (hx : 0 < x) (hq : 0 < q) (hp2 : 0 < p2) (hp3 : 0 < p3) (t : ℝ) :
    ((x : ℂ) / ((q * p2 * p3 : ℕ) : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
      (x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) *
      (p2 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) *
      (p3 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_neg : -(1 / 2 : ℂ) - (t : ℂ) * I = -s := by dsimp [s]; ring
  rw [hs_neg]
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2
  have hp3R : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp3
  have hprodR : (0 : ℝ) < ((q * p2 * p3 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hq hp2) hp3
  have hcp_pos : ∀ (u : ℝ), 0 < u → (u : ℂ) ^ s = Complex.exp (s * (Real.log u : ℂ)) := fun u hu => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.ofReal_log hu.le, mul_comm]
  have hcp_neg : ∀ (u : ℝ), 0 < u → (u : ℂ) ^ (-s) = Complex.exp (-s * (Real.log u : ℂ)) := fun u hu => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), Complex.ofReal_log hu.le, mul_comm]
  have hdiv_cast : (x : ℂ) / ((q * p2 * p3 : ℕ) : ℂ) = (((x : ℝ) / ((q * p2 * p3 : ℕ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hdiv_cast, hcp_pos _ (div_pos hxR hprodR),
    show (x : ℂ) = ((x : ℝ) : ℂ) by rfl, hcp_pos _ hxR,
    show (q : ℂ) = ((q : ℝ) : ℂ) by rfl, hcp_neg _ hqR,
    show (p2 : ℂ) = ((p2 : ℝ) : ℂ) by rfl, hcp_neg _ hp2R,
    show (p3 : ℂ) = ((p3 : ℝ) : ℂ) by rfl, hcp_neg _ hp3R,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Real.log_div hxR.ne' hprodR.ne', Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_pos hqR hp2R).ne' hp3R.ne',
    Real.log_mul hqR.ne' hp2R.ne']
  push_cast; ring
theorem integrable_cpow_div_profileKernel {x n : ℕ} (hx : 0 < x) (hn : 0 < n) {b : ℝ} (hb : 2 / 3 ≤ b) :
    Integrable (fun t : ℝ => ((x : ℂ) / (n : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hxn_pos : 0 < (x : ℝ) / (n : ℝ) := div_pos hxR hnR
  have hcont : Continuous (fun t : ℝ => ((x : ℂ) / (n : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    have hne : (x : ℂ) / (n : ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast hxR.ne') (by exact_mod_cast hnR.ne')
    have hcp : Continuous (fun t : ℝ => ((x : ℂ) / (n : ℂ)) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      simp_rw [Complex.cpow_def_of_ne_zero hne]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    exact hcp.mul (continuous_profileKernel_crit b)
  refine (integrable_inv_193_sq.const_mul (Real.sqrt ((x : ℝ) / (n : ℝ)))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, show (x : ℂ) / (n : ℂ) = (((x : ℝ) / (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hxn_pos]
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
  rw [hre, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left (norm_profileKernel_le hb t) (Real.sqrt_nonneg _)
theorem integral_finset_sum_triple {ι₁ ι₂ ι₃ : Type*} (S1 : Finset ι₁) (S2 : Finset ι₂) (S3 : Finset ι₃)
    (F : ι₁ → ι₂ → ι₃ → ℝ → ℂ)
    (hF : ∀ i ∈ S1, ∀ j ∈ S2, ∀ k ∈ S3, Integrable (F i j k)) :
    (∑ i ∈ S1, ∑ j ∈ S2, ∑ k ∈ S3, ∫ t : ℝ, F i j k t) =
      ∫ t : ℝ, ∑ i ∈ S1, ∑ j ∈ S2, ∑ k ∈ S3, F i j k t := by
  have h1 : ∀ i ∈ S1, ∀ j ∈ S2,
      (∑ k ∈ S3, ∫ t : ℝ, F i j k t) = ∫ t : ℝ, ∑ k ∈ S3, F i j k t := fun i hi j hj =>
    (integral_finset_sum_local S3 (F i j) fun k hk => hF i hi j hj k hk).symm
  have h2 : ∀ i ∈ S1,
      (∑ j ∈ S2, ∑ k ∈ S3, ∫ t : ℝ, F i j k t) = ∫ t : ℝ, ∑ j ∈ S2, ∑ k ∈ S3, F i j k t := fun i hi => by
    rw [Finset.sum_congr rfl fun j hj => h1 i hi j hj]
    exact (integral_finset_sum_local S2 (fun j t => ∑ k ∈ S3, F i j k t) fun j hj =>
      integrable_finset_sum_local S3 (F i j) fun k hk => hF i hi j hj k hk).symm
  rw [Finset.sum_congr rfl fun i hi => h2 i hi]
  exact (integral_finset_sum_local S1 (fun i t => ∑ j ∈ S2, ∑ k ∈ S3, F i j k t) fun i hi =>
    integrable_finset_sum_local S2 (fun j t => ∑ k ∈ S3, F i j k t) fun j hj =>
      integrable_finset_sum_local S3 (F i j) fun k hk => hF i hi j hj k hk).symm
noncomputable def tripleTermIntegrand {d : ℕ} (x : ℕ) (b : ℝ) (χ : DirichletCharacter ℂ d)
    (w1 w2 w3 : ℝ) (q p2 p3 : ℕ) (t : ℝ) : ℂ :=
  (star (χ (2 : ZMod d)) * ((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) *
  ((w1 : ℂ) * χ (q : ZMod d) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
  ((w2 : ℂ) * χ (p2 : ZMod d) * (p2 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
  ((w3 : ℂ) * χ (p3 : ZMod d) * (p3 : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
  profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I)
private theorem mul_rearr_12 (w1 w2 w3 s2 c1 c2 c3 px pq p2 p3 K : ℂ) :
    w1 * w2 * w3 * (s2 * (c1 * c2 * c3)) * (px * pq * p2 * p3 * K) =
      (s2 * px) * (w1 * c1 * pq) * (w2 * c2 * p2) * (w3 * c3 * p3) * K := by ring
private theorem mul_rearr_12' (w1 w2 w3 s2 c1 c2 c3 px pq p2 p3 K : ℂ) :
    w1 * w2 * w3 * (s2 * c1 * c2 * c3) * (px * pq * p2 * p3 * K) =
      (s2 * px) * (w1 * c1 * pq) * (w2 * c2 * p2) * (w3 * c3 * p3) * K := by ring
theorem tripleChar_single_term_eq {x d q p2 p3 : ℕ} [NeZero d]
    (hx : 1 < x) (hq : 0 < q) (hp2 : 0 < p2) (hp3 : 0 < p3) {b : ℝ} (hb : 2 / 3 ≤ b)
    (χ : DirichletCharacter ℂ d) (w1 w2 w3 : ℝ) :
    (((w1 * w2 * w3 * ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
        (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d)) =
      ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, tripleTermIntegrand x b χ w1 w2 w3 q p2 p3 t := by
  have hx0 : 0 < x := by omega
  have hn_pos : 0 < q * p2 * p3 := Nat.mul_pos (Nat.mul_pos hq hp2) hp3
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, profile_mellin_inversion hx hn_pos hb]
  have hpull : ∀ (A1 A2 A3 K B C : ℂ), A1 * A2 * A3 * (K * B) * C = K * ((A1 * A2 * A3 * C) * B) := by
    intros; ring
  rw [hpull, ← integral_const_mul]
  refine congrArg (((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hχ_mul : χ ((q * p2 * p3 : ℕ) : ZMod d) = χ (q : ZMod d) * χ (p2 : ZMod d) * χ (p3 : ZMod d) := by
    push_cast; simp only [map_mul]
  dsimp only
  unfold tripleTermIntegrand
  rw [hχ_mul, cpow_div_triple_split hx0 hq hp2 hp3 t]
  exact mul_rearr_12 _ _ _ _ _ _ _ _ _ _ _ _
theorem integrable_tripleTermIntegrand {x d q p2 p3 : ℕ}
    (hx : 0 < x) (hq : 0 < q) (hp2 : 0 < p2) (hp3 : 0 < p3) {b : ℝ} (hb : 2 / 3 ≤ b)
    (χ : DirichletCharacter ℂ d) (w1 w2 w3 : ℝ) :
    Integrable (tripleTermIntegrand x b χ w1 w2 w3 q p2 p3) := by
  have hn_pos : 0 < q * p2 * p3 := Nat.mul_pos (Nat.mul_pos hq hp2) hp3
  have hbase := (integrable_cpow_div_profileKernel hx hn_pos hb).const_mul
    ((w1 : ℂ) * (w2 : ℂ) * (w3 : ℂ) *
      (star (χ (2 : ZMod d)) * χ (q : ZMod d) * χ (p2 : ZMod d) * χ (p3 : ZMod d)))
  refine hbase.congr (ae_of_all _ fun t => ?_)
  dsimp only
  unfold tripleTermIntegrand
  rw [cpow_div_triple_split hx hq hp2 hp3 t]
  exact mul_rearr_12' _ _ _ _ _ _ _ _ _ _ _ _
private theorem mul_triple_sum_eq {ι₁ ι₂ ι₃ : Type*} (S1 : Finset ι₁) (S2 : Finset ι₂) (S3 : Finset ι₃)
    (A : ℂ) (f1 : ι₁ → ℂ) (f2 : ι₂ → ℂ) (f3 : ι₃ → ℂ) (K : ℂ) :
    ∑ i ∈ S1, ∑ j ∈ S2, ∑ k ∈ S3, A * f1 i * f2 j * f3 k * K =
      A * (∑ i ∈ S1, f1 i) * (∑ j ∈ S2, f2 j) * (∑ k ∈ S3, f3 k) * K := by
  have h1 : A * ∑ i ∈ S1, f1 i = ∑ i ∈ S1, A * f1 i := Finset.mul_sum S1 f1 A
  rw [h1, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : A * f1 i * ∑ j ∈ S2, f2 j = ∑ j ∈ S2, A * f1 i * f2 j := Finset.mul_sum S2 f2 (A * f1 i)
  rw [h2, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : A * f1 i * f2 j * ∑ k ∈ S3, f3 k = ∑ k ∈ S3, A * f1 i * f2 j * f3 k :=
    Finset.mul_sum S3 f3 (A * f1 i * f2 j)
  rw [h3, Finset.sum_mul]
private theorem smoothPurePrimeSum_eq_filter {d : ℕ} [NeZero d] (lo a b hi t : ℝ) (χ : DirichletCharacter ℂ d) :
    smoothPurePrimeSum lo a b hi t χ =
      ∑ p ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp hi⌋₊).filter Nat.Prime,
        ((trapW lo a b hi (Real.log (p : ℝ)) : ℝ) : ℂ) * χ (p : ZMod d) *
          (p : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) := by
  classical
  unfold smoothPurePrimeSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring
theorem tripleChar_eq_integral {x d : ℕ} [NeZero d] (hx : 1 < x) {b : ℝ} (hb : 2 / 3 ≤ b)
    (χ : DirichletCharacter ℂ d)
    (Q_set : Finset ℕ) (c1 : ℕ → ℝ) (hQ_pos : ∀ q ∈ Q_set, 0 < q)
    {lo2 a2 b2 hi2 lo3 a3 b3 hi3 : ℝ} :
    let P2 := (Finset.Icc (2 : ℕ) ⌊Real.exp hi2⌋₊).filter Nat.Prime
    let P3 := (Finset.Icc (2 : ℕ) ⌊Real.exp hi3⌋₊).filter Nat.Prime
    let Qfn := fun t : ℝ => ∑ q ∈ Q_set, ((c1 q : ℝ) : ℂ) * χ (q : ZMod d) * (q : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)
    (∑ q ∈ Q_set, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
      (((c1 q * trapW lo2 a2 b2 hi2 (Real.log (p2 : ℝ)) * trapW lo3 a3 b3 hi3 (Real.log (p3 : ℝ)) *
          ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
        (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))) =
    ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ, star (χ (2 : ZMod d)) * ((x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) *
        Qfn t * smoothPurePrimeSum lo2 a2 b2 hi2 t χ * smoothPurePrimeSum lo3 a3 b3 hi3 t χ *
        profileKernel b ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  classical
  intro P2 P3 Qfn
  have hx0 : 0 < x := by omega
  let F3 : ℕ → ℕ → ℕ → ℝ → ℂ := fun q p2 p3 t =>
    tripleTermIntegrand x b χ (c1 q) (trapW lo2 a2 b2 hi2 (Real.log (p2 : ℝ)))
      (trapW lo3 a3 b3 hi3 (Real.log (p3 : ℝ))) q p2 p3 t
  have hsum_eq : (∑ q ∈ Q_set, ∑ p2 ∈ P2, ∑ p3 ∈ P3,
        (((c1 q * trapW lo2 a2 b2 hi2 (Real.log (p2 : ℝ)) * trapW lo3 a3 b3 hi3 (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3)) : ℝ) : ℂ) *
          (star (χ (2 : ZMod d)) * χ ((q * p2 * p3 : ℕ) : ZMod d))) =
      ((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
        ∑ q ∈ Q_set, ∑ p2 ∈ P2, ∑ p3 ∈ P3, ∫ t : ℝ, F3 q p2 p3 t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 hp2 => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p3 hp3 => ?_
    exact tripleChar_single_term_eq hx (hQ_pos q hq) (Finset.mem_filter.mp hp2).2.pos
      (Finset.mem_filter.mp hp3).2.pos hb χ _ _ _
  rw [hsum_eq, integral_finset_sum_triple Q_set P2 P3 F3 fun q hq p2 hp2 p3 hp3 =>
    integrable_tripleTermIntegrand hx0 (hQ_pos q hq) (Finset.mem_filter.mp hp2).2.pos
      (Finset.mem_filter.mp hp3).2.pos hb χ _ _ _]
  refine congrArg (((Real.log (x : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * ·) ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smoothPurePrimeSum_eq_filter lo2 a2 b2 hi2 t χ, smoothPurePrimeSum_eq_filter lo3 a3 b3 hi3 t χ]
  dsimp only [Qfn, F3, tripleTermIntegrand, P2, P3]
  exact mul_triple_sum_eq Q_set _ _ _ _ _ _ _
end SwitchedSpectralCoreProto
