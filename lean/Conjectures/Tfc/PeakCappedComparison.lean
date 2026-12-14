import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

theorem Conjectures.Tfc.PeakCappedComparison : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let B := Metric.ball (0:X) 1;
    let ω := (MeasureTheory.volume B).toReal;
    ∀ (q k H : ℝ) (u : X → ℝ), 999/100 ≤ q → q ≤ 10 → 0 < k → 0 < H →
    MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume →
    (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ H) →
    let K : X → ℝ := fun z => if z = 0 then 0 else k * ‖z‖^((1:ℝ)-(3:ℕ));
    H^(q-6) ≤ (∫ y : X, K (0-y) * |u y|^(6:ℝ)) →
    H^(4*(q-9)) ≤ (729/20) * (k^3 * ω^2 * (∫ x : X, |u x|^q))) := by
  classical
  intro X B ω q k H u hq_lo hq_hi hk hH hu_mem hu_le K hpot
  have hq_pos : 0 < q := by linarith
  have hq6_pos : 0 < q - 6 := by linarith
  have h18q_pos : 0 < 18 - q := by linarith
  have hω_eq : ω = Real.pi * 4 / 3 := by
    dsimp only [ω, B]
    rw [EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
  have hω_pos : 0 < ω := by
    rw [hω_eq]
    positivity
  have hI_int : Integrable (fun x : X => |u x| ^ q) volume := by
    have h1 := hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using h1
  let I : ℝ := ∫ x : X, |u x| ^ q
  have hI_nn : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hI_pos : 0 < I := by
    by_contra hle
    have hI0 : I = 0 := le_antisymm (not_lt.mp hle) hI_nn
    have hae0 : (fun x : X => |u x| ^ q) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) hI_int).mp hI0
    have hpot0 : (∫ y : X, K (0 - y) * |u y| ^ (6 : ℝ)) = 0 := by
      have hae : (fun y : X => K (0 - y) * |u y| ^ (6 : ℝ)) =ᵐ[volume] (fun _ : X => (0 : ℝ)) := by
        filter_upwards [hae0] with y hy
        change |u y| ^ q = 0 at hy
        have huy0 : |u y| = 0 := (Real.rpow_eq_zero (abs_nonneg _) hq_pos.ne').mp hy
        simp [huy0]
      rw [integral_congr_ae hae, integral_zero]
    have hHpow : 0 < H ^ (q - 6) := Real.rpow_pos_of_pos hH _
    linarith
  let a_coef : ℝ := (24 / (18 - q)) * k * ω * H ^ (6 : ℝ)
  let b_coef : ℝ := (6 / q) * k * H ^ (6 - q) * I
  have ha_pos : 0 < a_coef := by dsimp only [a_coef]; positivity
  have hb_pos : 0 < b_coef := by dsimp only [b_coef]; positivity
  let R : ℝ := (2 * b_coef / a_coef) ^ ((1 : ℝ) / 3)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let lam : ℝ := 6 / (q * R ^ 2 * H ^ (q - 6))
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let α : ℝ := 12 / (q - 6)
  have hα_gt1 : 1 < α := by
    dsimp only [α]
    rw [one_lt_div hq6_pos]
    linarith
  let ψ : ℝ → ℝ := fun r =>
    if r ≤ 0 then 0
    else if r ≤ R then r ^ (-2 : ℝ) * H ^ (6 : ℝ) - lam * H ^ q
    else (1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * r ^ (-2 - α)
  -- Pointwise upper bound on K (0 - y) * |u y| ^ 6
  have hpt : ∀ y : X, y ≠ 0 → |u y| ≤ H →
      K (0 - y) * |u y| ^ (6 : ℝ) ≤ k * (ψ ‖y‖ + lam * |u y| ^ q) := by
    intro y hy0 huyH
    have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hK_eq : K (0 - y) = k * ‖y‖ ^ (-2 : ℝ) := by
      dsimp only [K]
      simp only [zero_sub, neg_eq_zero, hy0, ↓reduceIte, norm_neg]
      norm_num
    rw [hK_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    set r : ℝ := ‖y‖
    set t : ℝ := |u y|
    have ht0 : 0 ≤ t := abs_nonneg _
    dsimp only [ψ]
    simp only [not_le.mpr hr_pos, ↓reduceIte]
    by_cases hrR : r ≤ R
    · simp only [hrR, ↓reduceIte]
      -- On [0, H], g s = r^(-2) * s^6 - lam * s^q is monotone
      let g : ℝ → ℝ := fun s => r ^ (-2 : ℝ) * s ^ (6 : ℝ) - lam * s ^ q
      have hcont : ContinuousOn g (Icc 0 H) := by
        refine ((continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num))).sub
          (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hq_pos.le))).continuousOn
      have hderiv : ∀ s ∈ Ioo 0 H,
          HasDerivAt g (r ^ (-2 : ℝ) * (6 * s ^ (5 : ℝ)) - lam * (q * s ^ (q - 1))) s := by
        intro s hs
        have hs0 : s ≠ 0 := hs.1.ne'
        have h1 : HasDerivAt (fun x : ℝ => x ^ (6 : ℝ)) (6 * s ^ ((6 : ℝ) - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs0)
        have h2 : HasDerivAt (fun x : ℝ => x ^ q) (q * s ^ (q - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl hs0)
        have h3 := (h1.const_mul (r ^ (-2 : ℝ))).sub (h2.const_mul lam)
        convert h3 using 1
        norm_num
      have hmono : MonotoneOn g (Icc 0 H) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 H) hcont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          exact (hderiv s hs).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hderiv s hs).deriv]
          have hsq : s ^ (q - 1) = s ^ (5 : ℝ) * s ^ (q - 6) := by
            rw [← Real.rpow_add hs.1]
            congr 1; ring
          have hsH : s ^ (q - 6) ≤ H ^ (q - 6) :=
            Real.rpow_le_rpow hs.1.le hs.2.le hq6_pos.le
          have hqlam : q * lam * H ^ (q - 6) = 6 * R ^ (-2 : ℝ) := by
            dsimp only [lam]
            have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
                Real.rpow_natCast]
            rw [hR2]
            have hHq_ne : H ^ (q - 6) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
            field_simp [hq_pos.ne', hR_pos.ne', hHq_ne]
          have hr_inv : R ^ (-2 : ℝ) ≤ r ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hr_pos hrR (by norm_num)
          have h1 : lam * (q * s ^ (q - 1)) ≤ 6 * r ^ (-2 : ℝ) * s ^ (5 : ℝ) := by
            rw [hsq]
            have hmul1 : (q * lam) * s ^ (q - 6) ≤ (q * lam) * H ^ (q - 6) :=
              mul_le_mul_of_nonneg_left hsH (mul_pos hq_pos hlam_pos).le
            have hmul2 : (q * lam) * s ^ (q - 6) ≤ 6 * r ^ (-2 : ℝ) := by linarith
            have hs5 : 0 ≤ s ^ (5 : ℝ) := Real.rpow_nonneg hs.1.le _
            have hmul3 := mul_le_mul_of_nonneg_right hmul2 hs5
            linarith
          linarith
      have hgt : g t ≤ g H := hmono ⟨ht0, huyH⟩ ⟨hH.le, le_rfl⟩ huyH
      dsimp only [g] at hgt
      linarith
    · simp only [hrR, ↓reduceIte]
      -- Weighted AM-GM (Young's inequality) with w₁ = 6/q, w₂ = (q-6)/q
      let w₁ : ℝ := 6 / q
      let w₂ : ℝ := (q - 6) / q
      have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; positivity
      have hw₂ : 0 ≤ w₂ := by dsimp only [w₂]; positivity
      have hw_sum : w₁ + w₂ = 1 := by
        dsimp only [w₁, w₂]
        field_simp [hq_pos.ne']
        ring
      let A : ℝ := (q / 6) * lam * t ^ q
      let B_val : ℝ := H ^ (6 : ℝ) * R ^ α * r ^ (-2 - α)
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      have hB_nn : 0 ≤ B_val := by dsimp only [B_val]; positivity
      have hyoung := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hA_nn hB_nn hw_sum
      have hrhs : w₁ * A + w₂ * B_val =
          (1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * r ^ (-2 - α) + lam * t ^ q := by
        dsimp only [w₁, w₂, A, B_val]
        field_simp [hq_pos.ne']
        ring
      have hlhs : A ^ w₁ * B_val ^ w₂ = r ^ (-2 : ℝ) * t ^ (6 : ℝ) := by
        have hqlam : (q / 6) * lam = R ^ (-2 : ℝ) * H ^ (-(q - 6)) := by
          dsimp only [lam]
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le,
            Real.rpow_natCast, Real.rpow_neg hH.le]
          have hHq_ne : H ^ (q - 6) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
          field_simp [hq_pos.ne', hR_pos.ne', hHq_ne]
        have hA_pow : A ^ w₁ = R ^ (-2 * w₁) * H ^ (-(q - 6) * w₁) * t ^ (6 : ℝ) := by
          dsimp only [A]
          rw [hqlam, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0 _),
            Real.mul_rpow (Real.rpow_nonneg hR_pos.le _) (Real.rpow_nonneg hH.le _),
            ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hH.le, ← Real.rpow_mul ht0]
          congr 2
          dsimp only [w₁]
          field_simp [hq_pos.ne']
        have hB_pow : B_val ^ w₂ = H ^ (6 * w₂) * R ^ (α * w₂) * r ^ ((-2 - α) * w₂) := by
          dsimp only [B_val]
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr_pos.le _),
            Real.mul_rpow (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hR_pos.le _),
            ← Real.rpow_mul hH.le, ← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hr_pos.le]
        rw [hA_pow, hB_pow]
        have hH_exp : -(q - 6) * w₁ + 6 * w₂ = 0 := by
          dsimp only [w₁, w₂]; field_simp [hq_pos.ne']; ring
        have hR_exp : -2 * w₁ + α * w₂ = 0 := by
          dsimp only [w₁, w₂, α]; field_simp [hq_pos.ne', hq6_pos.ne']; ring
        have hr_exp : (-2 - α) * w₂ = -2 := by
          dsimp only [w₂, α]; field_simp [hq_pos.ne', hq6_pos.ne']; ring
        calc
          R ^ (-2 * w₁) * H ^ (-(q - 6) * w₁) * t ^ (6 : ℝ) *
              (H ^ (6 * w₂) * R ^ (α * w₂) * r ^ ((-2 - α) * w₂))
              = (R ^ (-2 * w₁) * R ^ (α * w₂)) * (H ^ (-(q - 6) * w₁) * H ^ (6 * w₂)) *
                (r ^ ((-2 - α) * w₂) * t ^ (6 : ℝ)) := by ring
          _ = R ^ (-2 * w₁ + α * w₂) * H ^ (-(q - 6) * w₁ + 6 * w₂) *
                (r ^ ((-2 - α) * w₂) * t ^ (6 : ℝ)) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hH]
          _ = r ^ (-2 : ℝ) * t ^ (6 : ℝ) := by
            rw [hR_exp, hH_exp, hr_exp, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]
      linarith
  -- Radial integral of ψ
  have hinner_int : IntegrableOn (fun r : ℝ => r ^ 2 * ψ r) (Ioc 0 R) volume := by
    have hcont : ContinuousOn (fun r : ℝ => H ^ (6 : ℝ) - lam * H ^ q * r ^ 2) (Icc 0 R) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousOn
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun r hr => ?_) measurableSet_Ioc
    dsimp only [ψ]
    simp only [not_le.mpr hr.1, hr.2, ↓reduceIte]
    have hr2 : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]
      norm_num
    calc
      H ^ (6 : ℝ) - lam * H ^ q * r ^ 2 = (r ^ 2 * r ^ (-2 : ℝ)) * H ^ (6 : ℝ) - lam * H ^ q * r ^ 2 := by
        rw [hr2, one_mul]
      _ = r ^ 2 * (r ^ (-2 : ℝ) * H ^ (6 : ℝ) - lam * H ^ q) := by ring
  have houter_int : IntegrableOn (fun r : ℝ => r ^ 2 * ψ r) (Ioi R) volume := by
    have hpow : IntegrableOn (fun r : ℝ => r ^ (-α)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR_pos
    refine IntegrableOn.congr_fun (hpow.const_mul ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α)) (fun r hr => ?_) measurableSet_Ioi
    have hr_pos : 0 < r := lt_trans hR_pos (mem_Ioi.mp hr)
    dsimp only [ψ]
    simp only [not_le.mpr hr_pos, not_le.mpr (mem_Ioi.mp hr), ↓reduceIte]
    have hr2 : r ^ 2 * r ^ (-2 - α) = r ^ (-α) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]
      congr 1; push_cast; ring
    calc
      (1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * r ^ (-α)
          = (1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * (r ^ 2 * r ^ (-2 - α)) := by rw [hr2]
      _ = r ^ 2 * ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * r ^ (-2 - α)) := by ring
  have hrad_int : IntegrableOn (fun r : ℝ => r ^ 2 * ψ r) (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le]
    exact hinner_int.union houter_int
  have hψ_int : Integrable (fun y : X => ψ ‖y‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure X)]
    have hdim : Module.finrank ℝ X = 3 := by simp [X]
    simpa [hdim, smul_eq_mul] using hrad_int
  have hinner_val : ∫ r in Ioc 0 R, r ^ 2 * ψ r = (1 - 2 / q) * H ^ (6 : ℝ) * R := by
    have heq : ∫ r in Ioc 0 R, r ^ 2 * ψ r =
        ∫ r in Ioc 0 R, (H ^ (6 : ℝ) - lam * H ^ q * r ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      dsimp only [ψ]
      simp only [not_le.mpr hr.1, hr.2, ↓reduceIte]
      have hr2 : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]; norm_num
      calc
        r ^ 2 * (r ^ (-2 : ℝ) * H ^ (6 : ℝ) - lam * H ^ q)
            = (r ^ 2 * r ^ (-2 : ℝ)) * H ^ (6 : ℝ) - lam * H ^ q * r ^ 2 := by ring
        _ = H ^ (6 : ℝ) - lam * H ^ q * r ^ 2 := by rw [hr2, one_mul]
    rw [heq, ← intervalIntegral.integral_of_le hR_pos.le,
      intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 3 ≠ 0), Nat.cast_ofNat]
    have hlamH : lam * H ^ q * (R ^ 3 / 3) = (2 / q) * H ^ (6 : ℝ) * R := by
      dsimp only [lam]
      have hHq : H ^ q = H ^ (6 : ℝ) * H ^ (q - 6) := by
        rw [← Real.rpow_add hH]; congr 1; ring
      rw [hHq]
      have hHq_ne : H ^ (q - 6) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
      field_simp [hq_pos.ne', hR_pos.ne', hHq_ne]
      ring
    linarith
  have houter_val : ∫ r in Ioi R, r ^ 2 * ψ r =
      ((q - 6) ^ 2 / (q * (18 - q))) * H ^ (6 : ℝ) * R := by
    have heq : ∫ r in Ioi R, r ^ 2 * ψ r =
        ∫ r in Ioi R, ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α) * r ^ (-α) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr_pos : 0 < r := lt_trans hR_pos (mem_Ioi.mp hr)
      dsimp only [ψ]
      simp only [not_le.mpr hr_pos, not_le.mpr (mem_Ioi.mp hr), ↓reduceIte]
      have hr2 : r ^ 2 * r ^ (-2 - α) = r ^ (-α) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]; congr 1; push_cast; ring
      calc
        r ^ 2 * ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * r ^ (-2 - α))
            = ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α) * (r ^ 2 * r ^ (-2 - α)) := by ring
        _ = ((1 - 6 / q) * H ^ (6 : ℝ) * R ^ α) * r ^ (-α) := by rw [hr2]
    rw [heq, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hR_pos]
    have hRpow : R ^ α * R ^ (-α + 1) = R := by
      rw [← Real.rpow_add hR_pos]
      have : α + (-α + 1) = 1 := by ring
      rw [this, Real.rpow_one]
    have hden : -(-α + 1) = (18 - q) / (q - 6) := by
      dsimp only [α]; field_simp [hq6_pos.ne']; ring
    have hneg_div : -R ^ (-α + 1) / (-α + 1) = R ^ (-α + 1) / (-(-α + 1)) := by
      field_simp [(by linarith : -α + 1 ≠ 0)]
    calc
      (1 - 6 / q) * H ^ (6 : ℝ) * R ^ α * (-R ^ (-α + 1) / (-α + 1))
          = (1 - 6 / q) * H ^ (6 : ℝ) * (R ^ α * R ^ (-α + 1)) / (-(-α + 1)) := by
        rw [hneg_div]; ring
      _ = (1 - 6 / q) * H ^ (6 : ℝ) * R / ((18 - q) / (q - 6)) := by rw [hRpow, hden]
      _ = (q - 6) ^ 2 / (q * (18 - q)) * H ^ (6 : ℝ) * R := by
        field_simp [hq_pos.ne', hq6_pos.ne', h18q_pos.ne']
  have hψ_val : ∫ y : X, ψ ‖y‖ = (24 / (18 - q)) * ω * H ^ (6 : ℝ) * R := by
    have hvol := integral_fun_norm_addHaar (volume : Measure X) ψ
    have hdim : Module.finrank ℝ X = 3 := by simp [X]
    have hball : (volume : Measure X).real (ball (0 : X) 1) = ω := rfl
    rw [hdim, hball, nsmul_eq_mul, smul_eq_mul] at hvol
    have hrad_val : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) • ψ r = (8 / (18 - q)) * H ^ (6 : ℝ) * R := by
      simp_rw [show (3 - 1 : ℕ) = 2 by norm_num, smul_eq_mul]
      rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hinner_int houter_int,
        hinner_val, houter_val]
      have hcoef : (1 - 2 / q) + (q - 6) ^ 2 / (q * (18 - q)) = 8 / (18 - q) := by
        field_simp [hq_pos.ne', h18q_pos.ne']
        ring
      linear_combination (H ^ (6 : ℝ) * R) * hcoef
    rw [hvol, hrad_val]
    ring
  -- Integrate the pointwise bound
  have hK_meas : AEStronglyMeasurable (fun y : X => K (0 - y) * |u y| ^ (6 : ℝ)) volume := by
    have hK_m : Measurable (fun y : X => K (0 - y)) := by
      dsimp only [K]
      have hsub : Measurable (fun y : X => (0 : X) - y) := measurable_const.sub measurable_id
      have hpow : Measurable (fun y : X => k * ‖(0 : X) - y‖ ^ ((1 : ℝ) - (3 : ℕ))) := by
        fun_prop
      exact Measurable.ite (measurableSet_eq_fun hsub measurable_const) measurable_const hpow
    have hu_m : AEStronglyMeasurable (fun y : X => |u y| ^ (6 : ℝ)) volume :=
      (hu_mem.aestronglyMeasurable.aemeasurable.abs.pow_const (6 : ℝ)).aestronglyMeasurable
    exact hK_m.aestronglyMeasurable.mul hu_m
  have hrhs_int : Integrable (fun y : X => k * (ψ ‖y‖ + lam * |u y| ^ q)) volume :=
    (hψ_int.add (hI_int.const_mul lam)).const_mul k
  have hle_ae : ∀ᵐ y ∂(volume : Measure X),
      K (0 - y) * |u y| ^ (6 : ℝ) ≤ k * (ψ ‖y‖ + lam * |u y| ^ q) := by
    have hnz : ∀ᵐ y ∂(volume : Measure X), y ≠ (0 : X) := volume.ae_ne 0
    filter_upwards [hnz, hu_le] with y hy0 huyH
    exact hpt y hy0 huyH
  have hK_nn : ∀ y : X, 0 ≤ K (0 - y) * |u y| ^ (6 : ℝ) := by
    intro y
    dsimp only [K]
    split_ifs
    · simp
    · positivity
  have hK_int : Integrable (fun y : X => K (0 - y) * |u y| ^ (6 : ℝ)) volume := by
    refine hrhs_int.mono' hK_meas ?_
    filter_upwards [hle_ae] with y hy
    rw [Real.norm_of_nonneg (hK_nn y)]
    exact hy
  have hint_le : ∫ y : X, K (0 - y) * |u y| ^ (6 : ℝ) ≤ a_coef * R + b_coef * R ^ (-2 : ℝ) := by
    have h1 := integral_mono_ae hK_int hrhs_int hle_ae
    rw [integral_const_mul, integral_add hψ_int (hI_int.const_mul lam), integral_const_mul, hψ_val] at h1
    have h2 : k * (24 / (18 - q) * ω * H ^ (6 : ℝ) * R + lam * I) =
        a_coef * R + b_coef * R ^ (-2 : ℝ) := by
      dsimp only [a_coef, b_coef, lam, I]
      have hHpow : H ^ (6 - q) = (H ^ (q - 6))⁻¹ := by
        rw [show 6 - q = -(q - 6) by ring, Real.rpow_neg hH.le]
      have hRpow : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
      rw [hHpow, hRpow]
      have hHq_ne : H ^ (q - 6) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
      field_simp [hq_pos.ne', hR_pos.ne', hHq_ne, h18q_pos.ne']
    linarith
  -- Optimize at R = (2 * b_coef / a_coef)^(1/3) and cube both sides
  have hR3 : R ^ 3 = 2 * b_coef / a_coef := by
    dsimp only [R]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hab_opt : a_coef * R + b_coef * R ^ (-2 : ℝ) = (3 / 2) * a_coef * R := by
    have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
    rw [hR2]
    have hb_eq : b_coef = a_coef * R ^ 3 / 2 := by
      rw [hR3]; field_simp [ha_pos.ne']
    rw [hb_eq]
    field_simp [hR_pos.ne']
    ring
  have hH_le : H ^ (q - 6) ≤ (3 / 2) * a_coef * R := by linarith
  have hcube : (H ^ (q - 6)) ^ 3 ≤ (27 / 4) * a_coef ^ 2 * b_coef := by
    have h1 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hH _).le hH_le 3
    calc
      (H ^ (q - 6)) ^ 3 ≤ ((3 / 2) * a_coef * R) ^ 3 := h1
      _ = (27 / 8) * a_coef ^ 3 * R ^ 3 := by ring
      _ = (27 / 8) * a_coef ^ 3 * (2 * b_coef / a_coef) := by rw [hR3]
      _ = (27 / 4) * a_coef ^ 2 * b_coef := by field_simp [ha_pos.ne']; ring
  -- Bound constant: (27/4) * (24/(18-q))^2 * (6/q) ≤ 729/20 since 640 ≤ q*(18-q)^2
  have hq_poly : (640 : ℝ) ≤ q * (18 - q) ^ 2 := by
    have hfac : q * (18 - q) ^ 2 - 640 = (10 - q) * (q * (26 - q) - 64) := by ring
    have h1 : 0 ≤ 10 - q := by linarith
    have h2 : 0 ≤ q * (26 - q) - 64 := by nlinarith
    nlinarith
  have hconst_le : (27 / 4) * (24 / (18 - q)) ^ 2 * (6 / q) ≤ 729 / 20 := by
    have hden_pos : 0 < q * (18 - q) ^ 2 := by positivity
    rw [show (27 / 4 : ℝ) * (24 / (18 - q)) ^ 2 * (6 / q) = 23328 / (q * (18 - q) ^ 2) by
      field_simp [hq_pos.ne', h18q_pos.ne']; ring]
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 20)]
    linarith
  have hH_pow_eq : H ^ (4 * (q - 9)) * H ^ (18 - q) = (H ^ (q - 6)) ^ 3 := by
    rw [← Real.rpow_add hH, ← Real.rpow_natCast (H ^ (q - 6)) 3, ← Real.rpow_mul hH.le]
    congr 1; norm_num; ring
  have hH_rhs : a_coef ^ 2 * b_coef =
      ((24 / (18 - q)) ^ 2 * (6 / q)) * (k ^ 3 * ω ^ 2 * I) * H ^ (18 - q) := by
    dsimp only [a_coef, b_coef]
    have hH18 : (H ^ (6 : ℝ)) ^ 2 * H ^ (6 - q) = H ^ (18 - q) := by
      rw [← Real.rpow_natCast (H ^ (6 : ℝ)) 2, ← Real.rpow_mul hH.le, ← Real.rpow_add hH]
      congr 1; norm_num; ring
    calc
      (24 / (18 - q) * k * ω * H ^ (6 : ℝ)) ^ 2 * (6 / q * k * H ^ (6 - q) * I)
          = (24 / (18 - q)) ^ 2 * (6 / q) * (k ^ 3 * ω ^ 2 * I) *
              ((H ^ (6 : ℝ)) ^ 2 * H ^ (6 - q)) := by ring
      _ = (24 / (18 - q)) ^ 2 * (6 / q) * (k ^ 3 * ω ^ 2 * I) * H ^ (18 - q) := by rw [hH18]
  have hH18_pos : 0 < H ^ (18 - q) := Real.rpow_pos_of_pos hH _
  have hfinal_mul : H ^ (4 * (q - 9)) * H ^ (18 - q) ≤
      (729 / 20) * (k ^ 3 * ω ^ 2 * I) * H ^ (18 - q) := by
    rw [hH_pow_eq]
    calc
      (H ^ (q - 6)) ^ 3 ≤ (27 / 4) * a_coef ^ 2 * b_coef := hcube
      _ = ((27 / 4) * (24 / (18 - q)) ^ 2 * (6 / q)) * (k ^ 3 * ω ^ 2 * I * H ^ (18 - q)) := by
        rw [mul_assoc (27 / 4 : ℝ), hH_rhs]; ring
      _ ≤ (729 / 20) * (k ^ 3 * ω ^ 2 * I * H ^ (18 - q)) :=
        mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = (729 / 20) * (k ^ 3 * ω ^ 2 * I) * H ^ (18 - q) := by ring
  exact le_of_mul_le_mul_right hfinal_mul hH18_pos
