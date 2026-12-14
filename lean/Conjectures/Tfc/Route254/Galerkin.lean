import Conjectures.Tfc.Route254.Spectral

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route254Helpers

/-! ### Section 3: Hardy Inequality and Piecewise C1 Derivative Bound for Polynomials -/

lemma hardy_half {W : ℝ → ℝ} {W' : ℝ → ℝ}
    (hW : Continuous W) (hW' : Continuous W')
    (hd : ∀ θ, HasDerivAt W (W' θ) θ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (W θ) ^ 2 ≤
      Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (W' θ * Real.sin θ + W θ * Real.cos θ) ^ 2 := by
  let f : ℝ → ℝ := fun θ => W θ * Real.sin θ
  let f' : ℝ → ℝ := fun θ => W' θ * Real.sin θ + W θ * Real.cos θ
  have hf_deriv : ∀ θ, HasDerivAt f (f' θ) θ := fun θ => (hd θ).mul (Real.hasDerivAt_sin θ)
  have hf'_cont : Continuous f' := by dsimp only [f']; fun_prop
  have hstep : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
      ∫ θ in ε..(Real.pi / 2), (W θ) ^ 2 ≤
        (Real.pi / 2) ^ 2 * (2 * (f ε) ^ 2 / ε + 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2) := by
    intro ε hε hεπ
    have hftc : ∫ θ in ε..(Real.pi / 2), (2 * (f θ / θ) * f' θ - (f θ / θ) ^ 2) =
        (f (Real.pi / 2)) ^ 2 / (Real.pi / 2) - (f ε) ^ 2 / ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => (f θ) ^ 2 / θ) ?_ ?_
      · intro θ hθ
        rw [Set.uIcc_of_le hεπ.le] at hθ
        have hθ0 : θ ≠ 0 := by linarith [hθ.1]
        have h1 := ((hf_deriv θ).pow 2).div (hasDerivAt_id θ) hθ0
        refine h1.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        field_simp [hθ0]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hεπ.le]
        have hne : ∀ θ ∈ Set.Icc ε (Real.pi / 2), θ ≠ 0 := fun θ hθ => by linarith [hθ.1]
        have hq : ContinuousOn (fun θ => f θ / θ) (Set.Icc ε (Real.pi / 2)) :=
          (Continuous.mul hW Real.continuous_sin).continuousOn.div continuousOn_id hne
        exact ((continuousOn_const.mul hq).mul hf'_cont.continuousOn).sub (hq.pow 2)
    have hq_cont : ContinuousOn (fun θ => f θ / θ) (Set.Icc ε (Real.pi / 2)) :=
      (Continuous.mul hW Real.continuous_sin).continuousOn.div continuousOn_id (fun θ hθ => by linarith [hθ.1])
    have hi1 : IntervalIntegrable (fun θ => (f θ / θ) ^ 2) volume ε (Real.pi / 2) :=
      (hq_cont.pow 2).intervalIntegrable_of_Icc hεπ.le
    have hi2 : IntervalIntegrable (fun θ => 2 * (f θ / θ) * f' θ) volume ε (Real.pi / 2) :=
      ((continuousOn_const.mul hq_cont).mul hf'_cont.continuousOn).intervalIntegrable_of_Icc hεπ.le
    have hi3 : IntervalIntegrable (fun θ => (f' θ) ^ 2) volume ε (Real.pi / 2) :=
      (Continuous.pow hf'_cont 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi2 hi1] at hftc
    have hcs : ∫ θ in ε..(Real.pi / 2), 2 * (f θ / θ) * f' θ ≤
        ∫ θ in ε..(Real.pi / 2), ((1 / 2 : ℝ) * (f θ / θ) ^ 2 + 2 * (f' θ) ^ 2) := by
      refine intervalIntegral.integral_mono_on hεπ.le hi2
        ((hi1.const_mul (1 / 2)).add (hi3.const_mul 2)) (fun θ _ => ?_)
      nlinarith [sq_nonneg (f θ / θ - 2 * f' θ)]
    rw [intervalIntegral.integral_add (hi1.const_mul (1 / 2)) (hi3.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcs
    have hpi_nn : 0 ≤ (f (Real.pi / 2)) ^ 2 / (Real.pi / 2) := by positivity
    have hmono_f' : ∫ θ in ε..(Real.pi / 2), (f' θ) ^ 2 ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2 := by
      have hf'2 : Continuous (fun θ => (f' θ) ^ 2) := hf'_cont.pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf'2.intervalIntegrable 0 ε) (hf'2.intervalIntegrable ε (Real.pi / 2))
      have h0ε : 0 ≤ ∫ θ in (0 : ℝ)..ε, (f' θ) ^ 2 :=
        intervalIntegral.integral_nonneg hε.le (fun _ _ => sq_nonneg _)
      linarith
    have hq_bd : ∫ θ in ε..(Real.pi / 2), (f θ / θ) ^ 2 ≤
        2 * (f ε) ^ 2 / ε + 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2 := by
      have h2f : 2 * ((f ε) ^ 2 / ε) = 2 * (f ε) ^ 2 / ε := by ring
      linarith
    have hW_le_q : ∫ θ in ε..(Real.pi / 2), (W θ) ^ 2 ≤
        (Real.pi / 2) ^ 2 * ∫ θ in ε..(Real.pi / 2), (f θ / θ) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hεπ.le ((hW.pow 2).intervalIntegrable _ _)
        (hi1.const_mul _) (fun θ hθ => ?_)
      have hθ0 : 0 < θ := by linarith [hθ.1]
      have hsin : (2 / Real.pi) * θ ≤ Real.sin θ := Real.mul_le_sin hθ0.le hθ.2
      have hsin_div : 2 / Real.pi ≤ Real.sin θ / θ := (le_div_iff₀ hθ0).mpr hsin
      have hsq : (2 / Real.pi) ^ 2 ≤ (Real.sin θ / θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_div 2
      have hrew : (f θ / θ) ^ 2 = (W θ) ^ 2 * (Real.sin θ / θ) ^ 2 := by dsimp only [f]; ring
      rw [hrew]
      have h1 : (Real.pi / 2) ^ 2 * ((2 / Real.pi) ^ 2 * (W θ) ^ 2) = (W θ) ^ 2 := by
        field_simp [Real.pi_ne_zero]
      have hnnW : 0 ≤ (Real.pi / 2) ^ 2 * (W θ) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h2 : (Real.pi / 2) ^ 2 * (W θ) ^ 2 * (2 / Real.pi) ^ 2 ≤
          (Real.pi / 2) ^ 2 * (W θ) ^ 2 * (Real.sin θ / θ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hnnW
      linarith
    nlinarith [sq_nonneg (Real.pi / 2)]
  -- Let ε → 0+
  have hlim_lhs : Tendsto (fun ε => ∫ θ in ε..(Real.pi / 2), (W θ) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), (W θ) ^ 2)) := by
    have hcont : Continuous (fun ε : ℝ => ∫ θ in ε..(Real.pi / 2), (W θ) ^ 2) := by
      have h1 : Continuous (fun ε : ℝ => -(∫ θ in (Real.pi / 2)..ε, (W θ) ^ 2)) :=
        (intervalIntegral.continuous_primitive (fun a b => (hW.pow 2).intervalIntegrable a b) (Real.pi / 2)).neg
      exact h1.congr (fun ε => by rw [intervalIntegral.integral_symm, neg_neg])
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_f : Tendsto (fun ε : ℝ => (f ε) ^ 2 / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (f ε) ^ 2 / ε ∧ (f ε) ^ 2 / ε ≤ (W ε) ^ 2 * ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ⟨by positivity, ?_⟩
      dsimp only [f]
      have hsin2 : (Real.sin ε) ^ 2 ≤ ε ^ 2 := by
        have := Real.abs_sin_le_abs (x := ε)
        rw [abs_of_pos hε] at this
        rw [← sq_abs (Real.sin ε)]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [div_le_iff₀ hε]
      nlinarith [sq_nonneg (W ε)]
    have hhi : Tendsto (fun ε : ℝ => (W ε) ^ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => (W ε) ^ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 ((W 0) ^ 2 * 0)) :=
        ((hW.pow 2).mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have hlim_rhs : Tendsto (fun ε => (Real.pi / 2) ^ 2 *
      (2 * (f ε) ^ 2 / ε + 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2)) := by
    have h1 := ((hlim_f.const_mul 2).add
      (tendsto_const_nhds (x := 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2))).const_mul ((Real.pi / 2) ^ 2)
    convert h1 using 1
    · ext ε; ring
    · ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ θ in ε..(Real.pi / 2), (W θ) ^ 2 ≤
        (Real.pi / 2) ^ 2 * (2 * (f ε) ^ 2 / ε + 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (f' θ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with ε h1 h2
    exact hstep ε h1 h2
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

lemma hardy_full {W : ℝ → ℝ} {W' : ℝ → ℝ}
    (hW : Continuous W) (hW' : Continuous W')
    (hd : ∀ θ, HasDerivAt W (W' θ) θ) :
    ∫ θ in (0 : ℝ)..Real.pi, (W θ) ^ 2 ≤
      Real.pi ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, (W' θ * Real.sin θ + W θ * Real.cos θ) ^ 2 := by
  have h1 := hardy_half hW hW' hd
  have h2 := hardy_half (W := fun θ => W (Real.pi - θ)) (W' := fun θ => -W' (Real.pi - θ))
    (hW.comp (continuous_const.sub continuous_id))
    (hW'.comp (continuous_const.sub continuous_id)).neg
    (fun θ => by
      have h := (hd (Real.pi - θ)).comp θ ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ))
      refine (show HasDerivAt (fun θ => W (Real.pi - θ)) (W' (Real.pi - θ) * (0 - 1)) θ from h).congr_deriv ?_
      ring)
  have hsym1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), (W (Real.pi - θ)) ^ 2 =
      ∫ θ in (Real.pi / 2)..Real.pi, (W θ) ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left (fun θ => (W θ) ^ 2) Real.pi (a := 0) (b := Real.pi / 2)
    simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using this
  have hsym2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (-W' (Real.pi - θ) * Real.sin θ + W (Real.pi - θ) * Real.cos θ) ^ 2 =
      ∫ θ in (Real.pi / 2)..Real.pi, (W' θ * Real.sin θ + W θ * Real.cos θ) ^ 2 := by
    have hrew : (fun θ => (-W' (Real.pi - θ) * Real.sin θ + W (Real.pi - θ) * Real.cos θ) ^ 2) =
        fun θ => (W' (Real.pi - θ) * Real.sin (Real.pi - θ) + W (Real.pi - θ) * Real.cos (Real.pi - θ)) ^ 2 := by
      ext θ; rw [Real.sin_pi_sub, Real.cos_pi_sub]; ring
    rw [hrew]
    have := intervalIntegral.integral_comp_sub_left
      (fun θ => (W' θ * Real.sin θ + W θ * Real.cos θ) ^ 2) Real.pi (a := 0) (b := Real.pi / 2)
    simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using this
  rw [hsym1, hsym2] at h2
  have hW2 : Continuous (fun θ => (W θ) ^ 2) := hW.pow 2
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hW2.intervalIntegrable 0 (Real.pi / 2))
    (hW2.intervalIntegrable (Real.pi / 2) Real.pi)
  have hf'c : Continuous (fun θ => (W' θ * Real.sin θ + W θ * Real.cos θ) ^ 2) := by fun_prop
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf'c.intervalIntegrable 0 (Real.pi / 2))
    (hf'c.intervalIntegrable (Real.pi / 2) Real.pi)
  rw [← hsp1, ← hsp2, mul_add]
  linarith

end Route254Helpers

namespace Route254Helpers

noncomputable def vTheta (θ : ℝ) : ℝ := (1 + Real.cos θ) / 2

noncomputable def thetaStar : ℝ := Real.arccos (21 / 29)

lemma thetaStar_pos : 0 < thetaStar := by
  dsimp only [thetaStar]
  exact Real.arccos_pos.mpr (by norm_num)

lemma thetaStar_lt_pi : thetaStar < Real.pi := by
  dsimp only [thetaStar]
  exact Real.arccos_lt_pi.mpr (by norm_num)

lemma bOfV_eq_three_of_lt_thetaStar {θ : ℝ} (h0 : 0 < θ) (h1 : θ < thetaStar) :
    bOfV (vTheta θ) = 3 := by
  have hcos_gt : 21 / 29 < Real.cos θ := by
    have hmono := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, le_trans h1.le thetaStar_lt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨thetaStar_pos.le, thetaStar_lt_pi.le⟩) h1
    rw [show Real.cos thetaStar = 21 / 29 from Real.cos_arccos (by norm_num) (by norm_num)] at hmono
    exact hmono
  have hv_gt : 25 / 29 < vTheta θ := by dsimp only [vTheta]; linarith
  have hv_lt1 : vTheta θ < 1 := by
    dsimp only [vTheta]
    have hcos_lt : Real.cos θ < 1 := by
      have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨h0.le, le_trans h1.le thetaStar_lt_pi.le⟩) h0
      simpa using this
    linarith
  dsimp only [bOfV]
  rw [if_neg (ne_of_lt hv_lt1)]
  refine min_eq_left ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma bOfV_eq_rat_of_gt_thetaStar {θ : ℝ} (h0 : thetaStar < θ) (h1 : θ < Real.pi) :
    bOfV (vTheta θ) = (12 / 25 : ℝ) * vTheta θ / (1 - vTheta θ) := by
  have hcos_lt : Real.cos θ < 21 / 29 := by
    have hmono := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨thetaStar_pos.le, thetaStar_lt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨le_trans thetaStar_pos.le h0.le, h1.le⟩) h0
    rw [show Real.cos thetaStar = 21 / 29 from Real.cos_arccos (by norm_num) (by norm_num)] at hmono
    exact hmono
  have hv_lt : vTheta θ < 25 / 29 := by dsimp only [vTheta]; linarith
  have hv_ne1 : vTheta θ ≠ 1 := by linarith
  dsimp only [bOfV]
  rw [if_neg hv_ne1]
  refine min_eq_right ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma vTheta_pos_of_lt_pi {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    0 < vTheta θ := by
  dsimp only [vTheta]
  have hcos : -1 < Real.cos θ := by
    have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, h1.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) h1
    simpa using this
  linarith

lemma vTheta_lt_one_of_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi) :
    vTheta θ < 1 := by
  dsimp only [vTheta]
  have hcos : Real.cos θ < 1 := by
    have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨h0.le, h1.le⟩) h0
    simpa using this
  linarith

lemma sin_sq_eq_four_v (θ : ℝ) :
    (Real.sin θ) ^ 2 = 4 * vTheta θ * (1 - vTheta θ) := by
  dsimp only [vTheta]
  linarith [Real.sin_sq_add_cos_sq θ]

noncomputable def gDeriv (W W' : ℝ → ℝ) (θ : ℝ) : ℝ :=
  let v := vTheta θ
  let b := bOfV v
  let z := v * W θ
  let f' := W' θ * Real.sin θ + W θ * Real.cos θ
  let dv := -Real.sin θ / 2
  let db := if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * dv / (1 - v) ^ 2
  let cc := clampCubic b z
  let ccB := clampCubicDerivB b z
  let ccZ := clampCubicDerivZ b z
  if θ ≤ 0 ∨ Real.pi ≤ θ then 0
  else
    (-10 * dv / v ^ 3 * cc + 5 / v ^ 2 * (ccB * db + ccZ * (dv * W θ))) * Real.sin θ +
      5 / v * ccZ * (f' - W θ * Real.cos θ) +
      5 / v ^ 2 * cc * Real.cos θ

lemma hasDerivAt_g_left {W W' : ℝ → ℝ} (hd : ∀ θ, HasDerivAt W (W' θ) θ)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < thetaStar) :
    HasDerivAt (fun x => srcFun (cosI x) (W x) * Real.sin x) (gDeriv W W' θ) θ := by
  have hπ : θ < Real.pi := lt_trans h1 thetaStar_lt_pi
  have hv_pos : 0 < vTheta θ := vTheta_pos_of_lt_pi h0 hπ
  have hev : (fun x => srcFun (cosI x) (W x) * Real.sin x) =ᶠ[𝓝 θ]
      fun x => (5 / (vTheta x) ^ 2 * clampCubic 3 (vTheta x * W x)) * Real.sin x := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    have hxπ : x < Real.pi := lt_trans hx.2 thetaStar_lt_pi
    have hxv : 0 < vTheta x := vTheta_pos_of_lt_pi hx.1 hxπ
    have hxb : bOfV (vTheta x) = 3 := bOfV_eq_three_of_lt_thetaStar hx.1 hx.2
    change (if vTheta x = 0 then 0 else
      5 / (vTheta x) ^ 2 * clampCubic (bOfV (vTheta x)) (vTheta x * W x)) * Real.sin x = _
    rw [if_neg hxv.ne', hxb]
  have hdv : HasDerivAt vTheta (-Real.sin θ / 2) θ :=
    (((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)).div_const 2).congr_deriv (by ring)
  have hdz : HasDerivAt (fun x => vTheta x * W x) ((-Real.sin θ / 2) * W θ + vTheta θ * W' θ) θ :=
    hdv.mul (hd θ)
  have hdcc := hasDerivAt_clampCubic (hasDerivAt_const θ (3 : ℝ)) hdz (by norm_num : (0 : ℝ) < 3)
  have hdv2 : HasDerivAt (fun x => 5 / (vTheta x) ^ 2) (-10 * (-Real.sin θ / 2) / (vTheta θ) ^ 3) θ := by
    have h1 := (hasDerivAt_const θ (5 : ℝ)).div (hdv.pow 2) (pow_ne_zero 2 hv_pos.ne')
    convert h1 using 1
    simp only [Pi.pow_apply]
    field_simp [hv_pos.ne']; ring
  have hd_all := (hdv2.mul hdcc).mul (Real.hasDerivAt_sin θ)
  refine (hd_all.congr_of_eventuallyEq hev).congr_deriv ?_
  have hb3 : bOfV (vTheta θ) = 3 := bOfV_eq_three_of_lt_thetaStar h0 h1
  dsimp only [gDeriv]
  rw [if_neg (by push Not; exact ⟨h0, hπ⟩), if_pos h1, hb3]
  simp only [Pi.mul_apply]
  field_simp [hv_pos.ne']
  ring

lemma hasDerivAt_g_right {W W' : ℝ → ℝ} (hd : ∀ θ, HasDerivAt W (W' θ) θ)
    {θ : ℝ} (h0 : thetaStar < θ) (h1 : θ < Real.pi) :
    HasDerivAt (fun x => srcFun (cosI x) (W x) * Real.sin x) (gDeriv W W' θ) θ := by
  have hθ0 : 0 < θ := lt_trans thetaStar_pos h0
  have hv_pos : 0 < vTheta θ := vTheta_pos_of_lt_pi hθ0 h1
  have hv_lt1 : vTheta θ < 1 := vTheta_lt_one_of_pos hθ0 h1
  let bRat : ℝ → ℝ := fun x => (12 / 25 : ℝ) * vTheta x / (1 - vTheta x)
  have hev : (fun x => srcFun (cosI x) (W x) * Real.sin x) =ᶠ[𝓝 θ]
      fun x => (5 / (vTheta x) ^ 2 * clampCubic (bRat x) (vTheta x * W x)) * Real.sin x := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    have hx0 : 0 < x := lt_trans thetaStar_pos hx.1
    have hxv : 0 < vTheta x := vTheta_pos_of_lt_pi hx0 hx.2
    have hxb : bOfV (vTheta x) = bRat x := bOfV_eq_rat_of_gt_thetaStar hx.1 hx.2
    change (if vTheta x = 0 then 0 else
      5 / (vTheta x) ^ 2 * clampCubic (bOfV (vTheta x)) (vTheta x * W x)) * Real.sin x = _
    rw [if_neg hxv.ne', hxb]
  have hdv : HasDerivAt vTheta (-Real.sin θ / 2) θ :=
    (((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)).div_const 2).congr_deriv (by ring)
  have h1v_ne : 1 - vTheta θ ≠ 0 := by linarith
  have hdb : HasDerivAt bRat ((12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - vTheta θ) ^ 2) θ := by
    dsimp only [bRat]
    have hnum := hdv.const_mul (12 / 25 : ℝ)
    have hden := (hasDerivAt_const θ (1 : ℝ)).sub hdv
    convert hnum.div hden h1v_ne using 1
    simp only [Pi.sub_apply]
    field_simp [h1v_ne]; ring
  have hdz : HasDerivAt (fun x => vTheta x * W x) ((-Real.sin θ / 2) * W θ + vTheta θ * W' θ) θ :=
    hdv.mul (hd θ)
  have hb_pos : 0 < bRat θ := by dsimp only [bRat]; exact div_pos (by positivity) (by linarith)
  have hdcc := hasDerivAt_clampCubic hdb hdz hb_pos
  have hdv2 : HasDerivAt (fun x => 5 / (vTheta x) ^ 2) (-10 * (-Real.sin θ / 2) / (vTheta θ) ^ 3) θ := by
    have h1 := (hasDerivAt_const θ (5 : ℝ)).div (hdv.pow 2) (pow_ne_zero 2 hv_pos.ne')
    convert h1 using 1
    simp only [Pi.pow_apply]
    field_simp [hv_pos.ne']; ring
  have hd_all := (hdv2.mul hdcc).mul (Real.hasDerivAt_sin θ)
  refine (hd_all.congr_of_eventuallyEq hev).congr_deriv ?_
  have hbr : bOfV (vTheta θ) = bRat θ := bOfV_eq_rat_of_gt_thetaStar h0 h1
  dsimp only [gDeriv]
  rw [if_neg (by push Not; exact ⟨hθ0, h1⟩), if_neg (not_lt.mpr h0.le), hbr]
  simp only [Pi.mul_apply]
  field_simp [hv_pos.ne', h1v_ne]
  ring

lemma abs_gDeriv_le (W W' : ℝ → ℝ) (θ : ℝ) :
    |gDeriv W W' θ| ≤ 4000 * (1 + |W θ| + |W' θ * Real.sin θ + W θ * Real.cos θ|) := by
  by_cases hθ : θ ≤ 0 ∨ Real.pi ≤ θ
  · dsimp only [gDeriv]; rw [if_pos hθ, abs_zero]; positivity
  · push Not at hθ
    have h0 : 0 < θ := hθ.1
    have hπ : θ < Real.pi := hθ.2
    have hv_pos : 0 < vTheta θ := vTheta_pos_of_lt_pi h0 hπ
    have hv_lt1 : vTheta θ < 1 := vTheta_lt_one_of_pos h0 hπ
    have h1v_pos : 0 < 1 - vTheta θ := by linarith
    have hb_pos : 0 < bOfV (vTheta θ) := bOfV_pos hv_pos hv_lt1.le
    set v := vTheta θ
    set b := bOfV v
    set z := v * W θ
    set c := max (-b) (min b z)
    set y := wFun c
    set f' := W' θ * Real.sin θ + W θ * Real.cos θ
    have hc_le : |c| ≤ b := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hy_le_b : |y| ≤ b := le_trans (abs_w_le c) hc_le
    have hsb := slope_bound_17_3 hv_pos hv_lt1.le hc_le
    have hccZ_bd : |5 / v * clampCubicDerivZ b z| ≤ 6 := by
      have h1 : 5 / v * clampCubicDerivZ b z = (15 / v) * (y ^ 2 / (1 + 5 * y ^ 4)) := by
        dsimp only [clampCubicDerivZ, phi', y, c]; ring
      rw [h1, abs_of_nonneg hsb.1]
      linarith [hsb.2]
    have hsrc_bd : |5 / v ^ 2 * clampCubic b z| ≤ 6 * |W θ| := by
      have hsrc_eq : srcFun (cosI θ) (W θ) = 5 / v ^ 2 * clampCubic b z := by
        change (if v = 0 then 0 else _) = _
        rw [if_neg hv_pos.ne']
        simp only [clampCubic, phi, phi', b, z, v, vFun, cosI, vTheta]
      rw [← hsrc_eq]
      exact le_trans (abs_src_le (cosI θ) (W θ)) (by linarith [abs_nonneg (W θ)])
    have hterm3 : |5 / v ^ 2 * clampCubic b z * Real.cos θ| ≤ 6 * |W θ| := by
      rw [abs_mul]
      calc |5 / v ^ 2 * clampCubic b z| * |Real.cos θ|
          ≤ 6 * |W θ| * 1 := mul_le_mul hsrc_bd (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)
        _ = 6 * |W θ| := mul_one _
    have hterm2 : |5 / v * clampCubicDerivZ b z * (f' - W θ * Real.cos θ)| ≤ 6 * |f'| + 6 * |W θ| := by
      rw [abs_mul]
      have hsub : |f' - W θ * Real.cos θ| ≤ |f'| + |W θ| := by
        calc |f' - W θ * Real.cos θ| ≤ |f'| + |W θ * Real.cos θ| := abs_sub _ _
          _ = |f'| + |W θ| * |Real.cos θ| := by rw [abs_mul]
          _ ≤ |f'| + |W θ| * 1 := by gcongr; exact Real.abs_cos_le_one θ
          _ = |f'| + |W θ| := by ring
      calc |5 / v * clampCubicDerivZ b z| * |f' - W θ * Real.cos θ|
          ≤ 6 * (|f'| + |W θ|) := mul_le_mul hccZ_bd hsub (abs_nonneg _) (by norm_num)
        _ = 6 * |f'| + 6 * |W θ| := by ring
    -- Bound term 1: (-10 * dv / v^3 * cc + 5 / v^2 * (ccB * db + ccZ * (dv * W))) * sin θ
    -- Note dv * sin θ = - (sin θ)^2 / 2 = -2 * v * (1 - v)!
    have hdv_sin : (-Real.sin θ / 2) * Real.sin θ = -2 * v * (1 - v) := by
      have := sin_sq_eq_four_v θ
      dsimp only [v] at *
      linarith
    have h1a : |(-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ| ≤ 24 * |W θ| := by
      have hrew : (-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ =
          4 * (1 - v) * (5 / v ^ 2 * clampCubic b z) := by
        have h1 : (-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ =
            (-10 * ((-Real.sin θ / 2) * Real.sin θ) / v ^ 3) * clampCubic b z := by ring
        rw [h1, hdv_sin]
        field_simp [hv_pos.ne']; ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 - v))]
      calc 4 * (1 - v) * |5 / v ^ 2 * clampCubic b z|
          ≤ 4 * 1 * (6 * |W θ|) := mul_le_mul (by linarith) hsrc_bd (abs_nonneg _) (by positivity)
        _ = 24 * |W θ| := by ring
    have h1c : |5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ| ≤ 12 * |W θ| := by
      have hrew : 5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ =
          -2 * (1 - v) * (5 / v * clampCubicDerivZ b z) * W θ := by
        have h1 : 5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ =
            5 / v ^ 2 * clampCubicDerivZ b z * (((-Real.sin θ / 2) * Real.sin θ) * W θ) := by ring
        rw [h1, hdv_sin]
        field_simp [hv_pos.ne']
      rw [hrew, abs_mul, abs_mul,
        show |-2 * (1 - v)| = 2 * (1 - v) by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos h1v_pos]]
      calc 2 * (1 - v) * |5 / v * clampCubicDerivZ b z| * |W θ|
          ≤ (2 * 1 * 6) * |W θ| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact mul_le_mul (by linarith) hccZ_bd (abs_nonneg _) (by norm_num)
        _ = 12 * |W θ| := by ring
    have h1b : |5 / v ^ 2 * (clampCubicDerivB b z *
        (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) *
        Real.sin θ| ≤ 3000 * (1 + |W θ|) := by
      by_cases hlt : θ < thetaStar
      · simp [hlt]; positivity
      · rw [if_neg hlt]
        have hgt_eq : thetaStar ≤ θ := not_lt.mp hlt
        have hv_le : v ≤ 25 / 29 := by
          have hcos := Real.strictAntiOn_cos.antitoneOn
            (Set.mem_Icc.mpr ⟨thetaStar_pos.le, thetaStar_lt_pi.le⟩)
            (Set.mem_Icc.mpr ⟨h0.le, hπ.le⟩) hgt_eq
          rw [show Real.cos thetaStar = 21 / 29 from Real.cos_arccos (by norm_num) (by norm_num)] at hcos
          dsimp only [v, vTheta]; linarith
        have h1v_ge : 4 / 29 ≤ 1 - v := by linarith
        have hb_le_4v : b ≤ 4 * v := by
          dsimp only [b, bOfV]; rw [if_neg (ne_of_lt hv_lt1)]
          refine le_trans (min_le_right _ _) ?_
          rw [div_le_iff₀ h1v_pos]; nlinarith
        have hrew : 5 / v ^ 2 * (clampCubicDerivB b z *
            ((12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ =
            (-24 / 5 : ℝ) / (v * (1 - v)) * clampCubicDerivB b z := by
          have h1 : 5 / v ^ 2 * (clampCubicDerivB b z *
              ((12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ =
              5 / v ^ 2 * clampCubicDerivB b z * ((12 / 25 : ℝ) * ((-Real.sin θ / 2) * Real.sin θ) / (1 - v) ^ 2) := by ring
          rw [h1, hdv_sin]
          field_simp [hv_pos.ne', h1v_pos.ne']; ring
        rw [hrew, abs_mul, abs_div, show |(-24 / 5 : ℝ)| = 24 / 5 by norm_num,
          abs_of_pos (mul_pos hv_pos h1v_pos)]
        have hphi2_bd : ∀ u : ℝ, |u| ≤ 4 * v → |phi'' u| ≤ 24 * v := by
          intro u hu
          dsimp only [phi'']
          set wu := wFun u
          have hwu : |wu| ≤ 4 * v := le_trans (abs_w_le u) hu
          have hden1 : 1 ≤ 1 + 5 * wu ^ 4 := by linarith [pow_nonneg (sq_nonneg wu) 2]
          have hnum : |1 - 5 * wu ^ 4| ≤ 1 + 5 * wu ^ 4 := by
            rw [abs_le]; constructor <;> linarith [pow_nonneg (sq_nonneg wu) 2]
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos (pow_pos (by linarith : 0 < 1 + 5 * wu ^ 4) 3)]
          have hfrac : |1 - 5 * wu ^ 4| / (1 + 5 * wu ^ 4) ^ 3 ≤ 1 := by
            rw [div_le_one (pow_pos (by linarith) 3)]
            have hcube : 1 + 5 * wu ^ 4 ≤ (1 + 5 * wu ^ 4) ^ 3 := by
              nlinarith [sq_nonneg (1 + 5 * wu ^ 4)]
            linarith
          calc 6 * |wu| * |1 - 5 * wu ^ 4| / (1 + 5 * wu ^ 4) ^ 3
              = 6 * |wu| * (|1 - 5 * wu ^ 4| / (1 + 5 * wu ^ 4) ^ 3) := by ring
            _ ≤ 6 * (4 * v) * 1 := mul_le_mul (by linarith) hfrac (by positivity) (by positivity)
            _ = 24 * v := by ring
        have hccB_bd : |clampCubicDerivB b z| ≤ 24 * v * (v * |W θ| + 4 * v) := by
          dsimp only [clampCubicDerivB]
          split_ifs with h1 h2
          · rw [abs_mul]
            have hzb : |z - b| ≤ v * |W θ| + 4 * v := by
              calc |z - b| ≤ |z| + |b| := abs_sub _ _
                _ = v * |W θ| + b := by dsimp only [z]; rw [abs_mul, abs_of_pos hv_pos, abs_of_pos hb_pos]
                _ ≤ v * |W θ| + 4 * v := by linarith
            exact mul_le_mul (hphi2_bd b (by rw [abs_of_pos hb_pos]; exact hb_le_4v)) hzb
              (abs_nonneg _) (by positivity)
          · rw [abs_neg, abs_mul]
            have hzb : |z + b| ≤ v * |W θ| + 4 * v := by
              calc |z + b| ≤ |z| + |b| := abs_add_le _ _
                _ = v * |W θ| + b := by dsimp only [z]; rw [abs_mul, abs_of_pos hv_pos, abs_of_pos hb_pos]
                _ ≤ v * |W θ| + 4 * v := by linarith
            exact mul_le_mul (hphi2_bd (-b) (by rw [abs_neg, abs_of_pos hb_pos]; exact hb_le_4v)) hzb
              (abs_nonneg _) (by positivity)
          · rw [abs_zero]; positivity
        calc (24 / 5 : ℝ) / (v * (1 - v)) * |clampCubicDerivB b z|
            ≤ (24 / 5 : ℝ) / (v * (1 - v)) * (24 * v * (v * |W θ| + 4 * v)) :=
              mul_le_mul_of_nonneg_left hccB_bd (by positivity)
          _ = (576 / 5 : ℝ) * (v / (1 - v)) * (|W θ| + 4) := by
              field_simp [hv_pos.ne', h1v_pos.ne']; ring
          _ ≤ (576 / 5 : ℝ) * (25 / 4) * (|W θ| + 4) := by
              have hv_rat : v / (1 - v) ≤ 25 / 4 := by rw [div_le_iff₀ h1v_pos]; linarith
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left hv_rat (by norm_num)
          _ = 720 * |W θ| + 2880 := by ring
          _ ≤ 3000 * (1 + |W θ|) := by linarith [abs_nonneg (W θ)]
    dsimp only [gDeriv]
    rw [if_neg (by push Not; exact ⟨h0, hπ⟩)]
    have hsplit : ((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z +
        5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2) +
          clampCubicDerivZ b z * (-Real.sin θ / 2 * W θ))) * Real.sin θ) =
        ((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ) +
        (5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ) +
        (5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ) := by ring
    have htri := abs_add_le
      (((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z +
        5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2) +
          clampCubicDerivZ b z * (-Real.sin θ / 2 * W θ))) * Real.sin θ) +
        5 / v * clampCubicDerivZ b z * (f' - W θ * Real.cos θ))
      (5 / v ^ 2 * clampCubic b z * Real.cos θ)
    have htri2 := abs_add_le
      ((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z +
        5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2) +
          clampCubicDerivZ b z * (-Real.sin θ / 2 * W θ))) * Real.sin θ)
      (5 / v * clampCubicDerivZ b z * (f' - W θ * Real.cos θ))
    have htri3 := abs_add_le
      (((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ) +
        (5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ))
      (5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ)
    have htri4 := abs_add_le
      ((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z) * Real.sin θ)
      (5 / v ^ 2 * (clampCubicDerivB b z *
        (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ)
    have htriA : |(-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z +
        5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2) +
          clampCubicDerivZ b z * (-Real.sin θ / 2 * W θ))) * Real.sin θ| ≤
        |-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z * Real.sin θ| +
        |5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2)) * Real.sin θ| +
        |5 / v ^ 2 * (clampCubicDerivZ b z * ((-Real.sin θ / 2) * W θ)) * Real.sin θ| := by
      rw [hsplit]; linarith [htri3, htri4]
    have hgoal : |((-10 * (-Real.sin θ / 2) / v ^ 3 * clampCubic b z +
        5 / v ^ 2 * (clampCubicDerivB b z *
          (if θ < thetaStar then (0 : ℝ) else (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - v) ^ 2) +
          clampCubicDerivZ b z * (-Real.sin θ / 2 * W θ))) * Real.sin θ +
        5 / v * clampCubicDerivZ b z * (f' - W θ * Real.cos θ) +
        5 / v ^ 2 * clampCubic b z * Real.cos θ)| ≤ 4000 * (1 + |W θ| + |f'|) := by
      linarith [htri, htri2, htriA, h1a, h1b, h1c, hterm2, hterm3, abs_nonneg (W θ), abs_nonneg f']
    exact hgoal

end Route254Helpers

namespace Route254Helpers

lemma measurable_gDeriv {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W') :
    Measurable (gDeriv W W') := by
  have hm_w : Measurable wFun := continuous_w.measurable
  have hm_v : Measurable vTheta := by unfold vTheta; fun_prop
  have hm_b : Measurable (fun θ => bOfV (vTheta θ)) := by
    dsimp only [bOfV]
    refine Measurable.ite (isClosed_eq (by unfold vTheta; fun_prop) continuous_const).measurableSet
      measurable_const ?_
    exact measurable_const.min ((measurable_const.mul hm_v).div (measurable_const.sub hm_v))
  have hm_z : Measurable (fun θ => vTheta θ * W θ) := hm_v.mul hW.measurable
  have hm_c : Measurable (fun θ => max (-bOfV (vTheta θ)) (min (bOfV (vTheta θ)) (vTheta θ * W θ))) :=
    hm_b.neg.max (hm_b.min hm_z)
  have hm_phi : Measurable phi := hm_w.pow_const 3
  have hm_phi' : Measurable phi' :=
    (measurable_const.mul (hm_w.pow_const 2)).div
      (measurable_const.add (measurable_const.mul (hm_w.pow_const 4)))
  have hm_phi'' : Measurable phi'' :=
    ((measurable_const.mul hm_w).mul (measurable_const.sub (measurable_const.mul (hm_w.pow_const 4)))).div
      ((measurable_const.add (measurable_const.mul (hm_w.pow_const 4))).pow_const 3)
  have hm_cc : Measurable (fun θ => clampCubic (bOfV (vTheta θ)) (vTheta θ * W θ)) :=
    (hm_phi.comp hm_c).add ((hm_phi'.comp hm_c).mul (hm_z.sub hm_c))
  have hm_ccZ : Measurable (fun θ => clampCubicDerivZ (bOfV (vTheta θ)) (vTheta θ * W θ)) :=
    hm_phi'.comp hm_c
  have hm_ccB : Measurable (fun θ => clampCubicDerivB (bOfV (vTheta θ)) (vTheta θ * W θ)) := by
    dsimp only [clampCubicDerivB]
    have hs1 : MeasurableSet {θ : ℝ | bOfV (vTheta θ) < vTheta θ * W θ} :=
      measurableSet_lt hm_b hm_z
    have hs2 : MeasurableSet {θ : ℝ | vTheta θ * W θ < -bOfV (vTheta θ)} :=
      measurableSet_lt hm_z hm_b.neg
    exact Measurable.ite hs1 ((hm_phi''.comp hm_b).mul (hm_z.sub hm_b))
      (Measurable.ite hs2 (((hm_phi''.comp hm_b.neg).mul (hm_z.add hm_b)).neg) measurable_const)
  have hm_db : Measurable (fun θ => if θ < thetaStar then (0 : ℝ) else
      (12 / 25 : ℝ) * (-Real.sin θ / 2) / (1 - vTheta θ) ^ 2) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      ((measurable_const.mul (Real.continuous_sin.measurable.neg.div_const 2)).div
        ((measurable_const.sub hm_v).pow_const 2))
  have hm_set : MeasurableSet {θ : ℝ | θ ≤ 0 ∨ Real.pi ≤ θ} :=
    (isClosed_le continuous_id continuous_const).measurableSet.union
      (isClosed_le continuous_const continuous_id).measurableSet
  unfold gDeriv
  refine Measurable.ite hm_set measurable_const ?_
  have hm_dv : Measurable (fun θ : ℝ => -Real.sin θ / 2) := by fun_prop
  have hm_f' : Measurable (fun θ : ℝ => W' θ * Real.sin θ + W θ * Real.cos θ) :=
    (hW'.measurable.mul Real.continuous_sin.measurable).add (hW.measurable.mul Real.continuous_cos.measurable)
  exact (((((measurable_const.mul hm_dv).div (hm_v.pow_const 3)).mul hm_cc).add
    ((measurable_const.div (hm_v.pow_const 2)).mul
      ((hm_ccB.mul hm_db).add (hm_ccZ.mul (hm_dv.mul hW.measurable))))).mul
      Real.continuous_sin.measurable).add
    (((measurable_const.div hm_v).mul hm_ccZ).mul
      (hm_f'.sub (hW.measurable.mul Real.continuous_cos.measurable))) |>.add
    (((measurable_const.div (hm_v.pow_const 2)).mul hm_cc).mul Real.continuous_cos.measurable)

lemma intervalIntegrable_gDeriv {W W' : ℝ → ℝ} (hW : Continuous W) (hW' : Continuous W')
    (a b : ℝ) :
    IntervalIntegrable (gDeriv W W') volume a b ∧
      IntervalIntegrable (fun θ => (gDeriv W W' θ) ^ 2) volume a b := by
  let B : ℝ → ℝ := fun θ => 4000 * (1 + |W θ| + |W' θ * Real.sin θ + W θ * Real.cos θ|)
  have hBcont : Continuous B := by dsimp only [B]; fun_prop
  have hBint : IntervalIntegrable B volume a b := hBcont.intervalIntegrable a b
  have hB2int : IntervalIntegrable (fun θ => (B θ) ^ 2) volume a b :=
    (hBcont.pow 2).intervalIntegrable a b
  have hm := measurable_gDeriv hW hW'
  constructor
  · exact hBint.mono_fun' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun θ => by
        dsimp only
        rw [Real.norm_eq_abs]; exact abs_gDeriv_le W W' θ))
  · exact hB2int.mono_fun' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun θ => by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := abs_gDeriv_le W W' θ
        rw [← sq_abs (gDeriv W W' θ)]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2))

lemma ibp_cf_ns_smooth (W : FieldT) {W' : ℝ → ℝ}
    (hW' : Continuous W') (hd : ∀ θ, HasDerivAt (fun x => W (cosI x)) (W' θ) θ) (j : ℕ) :
    ((j : ℝ) + 1) * cfFun (nsFun W) j =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        gDeriv (fun x => W (cosI x)) W' θ * Real.cos (((j : ℝ) + 1) * θ) := by
  have hWc : Continuous (fun x => W (cosI x)) := W.continuous.comp continuous_cosI
  have hns : Continuous (nsFun W) := continuous_ns W
  let g : ℝ → ℝ := fun θ => srcFun (cosI θ) (W (cosI θ)) * Real.sin θ
  have hg_cont : Continuous g := (hns.comp continuous_cosI).mul Real.continuous_sin
  have hcf_eq : cfFun (nsFun W) j =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ * Real.sin (((j : ℝ) + 1) * θ) := by
    dsimp only [cfFun]
    rw [integral_mu_eq (fun t => nsFun W t * UFun j t) (hns.mul (continuous_U j))]
    congr 1
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp only [g, nsFun]
    calc
      srcFun (cosI θ) (W (cosI θ)) * UFun j (cosI θ) * (Real.sin θ) ^ 2
        = (srcFun (cosI θ) (W (cosI θ)) * Real.sin θ) * (UFun j (cosI θ) * Real.sin θ) := by ring
      _ = (srcFun (cosI θ) (W (cosI θ)) * Real.sin θ) * Real.sin (((j : ℝ) + 1) * θ) := by
          rw [U_cos_mul_sin j θ]
  rw [hcf_eq]
  have hjj : (j : ℝ) + 1 ≠ 0 := by positivity
  let V : ℝ → ℝ := fun θ => -Real.cos (((j : ℝ) + 1) * θ) / ((j : ℝ) + 1)
  have hV_deriv : ∀ θ, HasDerivAt V (Real.sin (((j : ℝ) + 1) * θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun x => ((j : ℝ) + 1) * x) ((j : ℝ) + 1) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((j : ℝ) + 1)
    have h2 := ((Real.hasDerivAt_cos (((j : ℝ) + 1) * θ)).comp θ h1).neg.div_const ((j : ℝ) + 1)
    refine h2.congr_deriv ?_
    field_simp [hjj]
  have hV_cont : Continuous V := by dsimp only [V]; fun_prop
  have hgsin_cont : Continuous (fun θ => g θ * Real.sin (((j : ℝ) + 1) * θ)) :=
    hg_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hg'_int1 := (intervalIntegrable_gDeriv hWc hW' 0 thetaStar).1
  have hg'_int2 := (intervalIntegrable_gDeriv hWc hW' thetaStar Real.pi).1
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := thetaStar) (u := g) (u' := gDeriv (fun x => W (cosI x)) W')
    (v := V) (v' := fun θ => Real.sin (((j : ℝ) + 1) * θ))
    hg_cont.continuousOn hV_cont.continuousOn
    (fun θ hθ => by
      rw [min_eq_left thetaStar_pos.le, max_eq_right thetaStar_pos.le] at hθ
      exact hasDerivAt_g_left hd hθ.1 hθ.2)
    (fun θ _ => hV_deriv θ) hg'_int1 (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := thetaStar) (b := Real.pi) (u := g) (u' := gDeriv (fun x => W (cosI x)) W')
    (v := V) (v' := fun θ => Real.sin (((j : ℝ) + 1) * θ))
    hg_cont.continuousOn hV_cont.continuousOn
    (fun θ hθ => by
      rw [min_eq_left thetaStar_lt_pi.le, max_eq_right thetaStar_lt_pi.le] at hθ
      exact hasDerivAt_g_right hd hθ.1 hθ.2)
    (fun θ _ => hV_deriv θ) hg'_int2 (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsplit_lhs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := thetaStar) (c := Real.pi)
    (f := fun θ => g θ * Real.sin (((j : ℝ) + 1) * θ))
    (hgsin_cont.intervalIntegrable _ _) (hgsin_cont.intervalIntegrable _ _)
  have hsplit_rhs := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := thetaStar) (c := Real.pi)
    (f := fun θ => gDeriv (fun x => W (cosI x)) W' θ * V θ)
    (hg'_int1.mul_continuousOn hV_cont.continuousOn)
    (hg'_int2.mul_continuousOn hV_cont.continuousOn)
  have hg0 : g 0 = 0 := by simp [g]
  have hgπ : g Real.pi = 0 := by simp [g]
  have hcomb : ∫ θ in (0 : ℝ)..Real.pi, g θ * Real.sin (((j : ℝ) + 1) * θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, gDeriv (fun x => W (cosI x)) W' θ * V θ) := by
    rw [← hsplit_lhs, hibp1, hibp2, ← hsplit_rhs, hg0, hgπ]
    ring
  have hneg_V : -(∫ θ in (0 : ℝ)..Real.pi, gDeriv (fun x => W (cosI x)) W' θ * V θ) =
      (1 / ((j : ℝ) + 1)) * ∫ θ in (0 : ℝ)..Real.pi,
        gDeriv (fun x => W (cosI x)) W' θ * Real.cos (((j : ℝ) + 1) * θ) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp only [V]; ring
  rw [hcomb, hneg_V]
  field_simp [hjj]

/-! ### Section 4: Finite Galerkin Contraction and Uniform C(I) Convergence -/

noncomputable def polyField (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) : FieldT :=
  ⟨fun t => ∑ i : Fin (N + 1), x i * UFun i.val t,
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_U i.val))⟩

lemma polyField_hasDerivAt (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    ∃ W' : ℝ → ℝ, Continuous W' ∧
      (∀ θ, HasDerivAt (fun θ => polyField N x (cosI θ)) (W' θ) θ) ∧
      (∀ θ, W' θ * Real.sin θ + polyField N x (cosI θ) * Real.cos θ =
        ∑ i : Fin (N + 1), x i * (((i.val : ℝ) + 1) * Real.cos (((i.val : ℝ) + 1) * θ))) := by
  let W' : ℝ → ℝ := fun θ =>
    ∑ i : Fin (N + 1), x i *
      ((Polynomial.Chebyshev.U ℝ (i.val : ℤ)).derivative.eval (Real.cos θ) * (-Real.sin θ))
  refine ⟨W', by dsimp only [W']; fun_prop, ?_, ?_⟩
  · intro θ
    have hterm : ∀ i : Fin (N + 1),
        HasDerivAt (fun θ => x i * UFun i.val (cosI θ))
          (x i * ((Polynomial.Chebyshev.U ℝ (i.val : ℤ)).derivative.eval (Real.cos θ) * (-Real.sin θ))) θ := by
      intro i
      have hp := Polynomial.hasDerivAt (Polynomial.Chebyshev.U ℝ (i.val : ℤ)) (Real.cos θ)
      have hc := hp.comp θ (Real.hasDerivAt_cos θ)
      exact hc.const_mul (x i)
    simpa [polyField, W'] using HasDerivAt.fun_sum (fun i _ => hterm i)
  · intro θ
    have hd0 : HasDerivAt (fun y => polyField N x (cosI y)) (W' θ) θ := by
      have hterm : ∀ i : Fin (N + 1),
          HasDerivAt (fun y => x i * UFun i.val (cosI y))
            (x i * ((Polynomial.Chebyshev.U ℝ (i.val : ℤ)).derivative.eval (Real.cos θ) * (-Real.sin θ))) θ := by
        intro i
        exact ((Polynomial.hasDerivAt (Polynomial.Chebyshev.U ℝ (i.val : ℤ)) (Real.cos θ)).comp θ
          (Real.hasDerivAt_cos θ)).const_mul (x i)
      simpa [polyField, W'] using HasDerivAt.fun_sum (fun i _ => hterm i)
    have hd1 : HasDerivAt (fun y => polyField N x (cosI y) * Real.sin y)
        (W' θ * Real.sin θ + polyField N x (cosI θ) * Real.cos θ) θ :=
      (hd0.mul (Real.hasDerivAt_sin θ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hfun : (fun θ => polyField N x (cosI θ) * Real.sin θ) =
        fun θ => ∑ i : Fin (N + 1), x i * Real.sin (((i.val : ℝ) + 1) * θ) := by
      ext y
      change (∑ i : Fin (N + 1), x i * UFun i.val (cosI y)) * Real.sin y = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_assoc, U_cos_mul_sin i.val y]
    have hd2 : HasDerivAt (fun θ => ∑ i : Fin (N + 1), x i * Real.sin (((i.val : ℝ) + 1) * θ))
        (∑ i : Fin (N + 1), x i * (((i.val : ℝ) + 1) * Real.cos (((i.val : ℝ) + 1) * θ))) θ := by
      refine HasDerivAt.fun_sum (fun i _ => ?_)
      have h1 : HasDerivAt (fun y => ((i.val : ℝ) + 1) * y) ((i.val : ℝ) + 1) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((i.val : ℝ) + 1)
      have h2 := ((Real.hasDerivAt_sin (((i.val : ℝ) + 1) * θ)).comp θ h1).const_mul (x i)
      exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    rw [hfun] at hd1
    exact hd1.unique hd2

lemma cf_polyField (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))) (l : ℕ) :
    cfFun (polyField N x) l = if h : l < N + 1 then x ⟨l, h⟩ else 0 := by
  change cfFun (fun t => ∑ i : Fin (N + 1), x i * UFun i.val t) l = _
  rw [cf_finset_sum Finset.univ (fun i => x i) (fun i => i.val) l]
  by_cases hl : l < N + 1
  · rw [dif_pos hl, Finset.sum_eq_single ⟨l, hl⟩]
    · simp
    · intro i _ hne
      have : l ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hl]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have : l ≠ i.val := fun h => hl (by omega)
    simp [this]


noncomputable def galerkinMap {k : ℕ} (c : Fin k → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : EuclideanSpace ℝ (Fin (N + 1)) :=
  WithLp.toLp 2 (fun i =>
    if h : i.val < k then c ⟨i.val, h⟩
    else cfFun (nsFun (polyField N x)) i.val / ((i.val : ℝ) + 1))

lemma galerkinMap_contracting {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) (N : ℕ) :
    ContractingWith (17 / 18 : NNReal) (galerkinMap c N) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hnorm_eq : ∀ z : EuclideanSpace ℝ (Fin (N + 1)),
      ‖z‖ ^ 2 = ∑ i : Fin (N + 1), (z i) ^ 2 := fun z => EuclideanSpace.real_norm_sq_eq z
  have hdist_sq : (dist (galerkinMap c N x) (galerkinMap c N y)) ^ 2 ≤
      ((17 / 18 : ℝ) * dist x y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hnorm_eq, mul_pow, hnorm_eq]
    have hterm : ∑ i : Fin (N + 1), ((galerkinMap c N x - galerkinMap c N y) i) ^ 2 ≤
        (1 / 36 : ℝ) * ∑ j ∈ Finset.range (N + 1),
          (cfFun (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t) j) ^ 2 := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simp only [PiLp.sub_apply, galerkinMap, WithLp.ofLp_toLp]
      by_cases hi : i.val < k
      · rw [dif_pos hi, dif_pos hi, sub_self, zero_pow two_ne_zero]
        positivity
      · rw [dif_neg hi, dif_neg hi, ← sub_div,
          ← cf_sub (continuous_ns (polyField N x)) (continuous_ns (polyField N y)) i.val, div_pow]
        have hge6 : (6 : ℝ) ≤ (i.val : ℝ) + 1 := by
          have : 5 ≤ i.val := le_trans hk5 (not_lt.mp hi)
          exact_mod_cast (by omega : 6 ≤ i.val + 1)
        have hsq36 : (36 : ℝ) ≤ ((i.val : ℝ) + 1) ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((i.val : ℝ) + 1) ^ 2)]
        nlinarith [sq_nonneg (cfFun (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t) i.val)]
    have hbes := bessel_cf (fun t => nsFun (polyField N x) t - nsFun (polyField N y) t)
      ((continuous_ns (polyField N x)).sub (continuous_ns (polyField N y))) (N + 1)
    have hlip : ∫ t, (nsFun (polyField N x) t - nsFun (polyField N y) t) ^ 2 ∂mu ≤
        (289 / 9 : ℝ) * ∫ t, (polyField N x t - polyField N y t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (((continuous_ns _).sub (continuous_ns _)).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (((polyField N x).continuous.sub (polyField N y).continuous).pow 2)))
        (fun t => ?_)
      have h := src_lip t (polyField N x t) (polyField N y t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    have hdiff_poly : ∫ t, (polyField N x t - polyField N y t) ^ 2 ∂mu =
        ∑ i : Fin (N + 1), ((x - y) i) ^ 2 := by
      have hrew : (fun t => (polyField N x t - polyField N y t) ^ 2) =
          fun t => (∑ i : Fin (N + 1), (x - y) i * UFun i.val t) ^ 2 := by
        ext t
        change ((∑ i : Fin (N + 1), x i * UFun i.val t) - (∑ i : Fin (N + 1), y i * UFun i.val t)) ^ 2 = _
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [PiLp.sub_apply]; ring
      rw [hrew, l2_poly_fin N (fun i => (x - y) i)]
    calc
      ∑ i : Fin (N + 1), ((galerkinMap c N x - galerkinMap c N y) i) ^ 2
        ≤ (1 / 36 : ℝ) * ((289 / 9 : ℝ) * ∑ i : Fin (N + 1), ((x - y) i) ^ 2) := by
            linarith [hdiff_poly, hlip, hbes, hterm]
      _ = (17 / 18 : ℝ) ^ 2 * ∑ i : Fin (N + 1), ((x - y) i) ^ 2 := by ring
  have h1 : 0 ≤ dist (galerkinMap c N x) (galerkinMap c N y) := dist_nonneg
  have h2 : 0 ≤ (17 / 18 : ℝ) * dist x y := mul_nonneg (by norm_num) dist_nonneg
  change dist (galerkinMap c N x) (galerkinMap c N y) ≤ (17 / 18 : ℝ) * dist x y
  nlinarith

lemma exists_galerkin_fixedPoint {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) (N : ℕ) :
    ∃ x : EuclideanSpace ℝ (Fin (N + 1)),
      (∀ i : Fin (N + 1), (h : i.val < k) → x i = c ⟨i.val, h⟩) ∧
      (∀ i : Fin (N + 1), k ≤ i.val →
        ((i.val : ℝ) + 1) * x i = cfFun (nsFun (polyField N x)) i.val) := by
  obtain ⟨x, hfix, -, -⟩ := (galerkinMap_contracting hk5 c N).exists_fixedPoint (0 : EuclideanSpace ℝ (Fin (N + 1))) (by simp)
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z i) hfix.symm
    simpa [galerkinMap, WithLp.ofLp_toLp, dif_pos hi] using h
  · intro i hi
    have h := congr_arg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z i) hfix.symm
    have hnot : ¬ i.val < k := not_lt.mpr hi
    simp only [galerkinMap, WithLp.ofLp_toLp, dif_neg hnot] at h
    rw [h]
    have hne : ((i.val : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]

noncomputable def galerkinSol {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  Classical.choose (exists_galerkin_fixedPoint hk5 c N)

lemma galerkinSol_low {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) (N : ℕ) (i : Fin (N + 1)) (h : i.val < k) :
    galerkinSol hk5 c N i = c ⟨i.val, h⟩ :=
  (Classical.choose_spec (exists_galerkin_fixedPoint hk5 c N)).1 i h

lemma galerkinSol_high {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) (N : ℕ) (i : Fin (N + 1)) (h : k ≤ i.val) :
    ((i.val : ℝ) + 1) * galerkinSol hk5 c N i = cfFun (nsFun (polyField N (galerkinSol hk5 c N))) i.val :=
  (Classical.choose_spec (exists_galerkin_fixedPoint hk5 c N)).2 i h

noncomputable def Mbound (R : ℝ) : ℝ :=
  Real.sqrt (10 ^ 9 * (1 + (349 * R + 1)))

lemma Mbound_pos {R : ℝ} (hR : 0 ≤ R) : 0 < Mbound R := by
  dsimp only [Mbound]
  exact Real.sqrt_pos.mpr (by positivity)

lemma galerkin_uniform_bounds_R {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (c : Fin k → ℝ) {R : ℝ} (hR : ∑ i : Fin k, (c i) ^ 2 ≤ R) :
    ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))),
      (∀ i : Fin (N + 1), (h : i.val < k) → x i = c ⟨i.val, h⟩) →
      (∀ i : Fin (N + 1), k ≤ i.val →
        ((i.val : ℝ) + 1) * x i = cfFun (nsFun (polyField N x)) i.val) →
      ∑ i : Fin (N + 1), (if k ≤ i.val then (((i.val : ℝ) + 1) ^ 4 * (x i) ^ 2) else 0) ≤
        (Mbound R) ^ 2 := by
  have hR_nn : 0 ≤ R := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hR
  let C0 : ℝ := ∑ i : Fin k, (c i) ^ 2
  have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let C1 : ℝ := 349 * R + 1
  have hC1_pos : 0 < C1 := by dsimp only [C1]; linarith
  intro N x hlow hhigh
  set W := polyField N x
  have hlow_sum : ∑ i : Fin (N + 1), (if i.val < k then (x i) ^ 2 else 0) ≤ C0 := by
    have hsub : ∑ i : Fin (N + 1), (if i.val < k then (x i) ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < k), (x i) ^ 2 := by
      rw [Finset.sum_filter]
    rw [hsub]
    let emb : Fin (N + 1) → Fin k := fun i => if h : i.val < k then ⟨i.val, h⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn emb (Finset.univ.filter (fun i : Fin (N + 1) => i.val < k) : Set (Fin (N + 1))) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [emb, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
      exact Fin.ext hab
    have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => i.val < k), (x i) ^ 2 =
        ∑ j ∈ (Finset.univ.filter (fun i : Fin (N + 1) => i.val < k)).image emb, (c j) ^ 2 := by
      rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [emb, dif_pos hi, hlow i hi]
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  -- Step 1: H^1 energy bound
  let H1 : ℝ := ∑ i : Fin (N + 1), (if k ≤ i.val then (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) else 0)
  have hH1_le : H1 ≤ ∑ j ∈ Finset.range (N + 1), (cfFun (nsFun W) j) ^ 2 := by
    dsimp only [H1]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases hi : k ≤ i.val
    · rw [if_pos hi, ← mul_pow, hhigh i hi]
    · rw [if_neg hi]; exact sq_nonneg _
  have hbes_ns : ∑ j ∈ Finset.range (N + 1), (cfFun (nsFun W) j) ^ 2 ≤
      (289 / 9 : ℝ) * ∑ i : Fin (N + 1), (x i) ^ 2 := by
    have h1 := bessel_cf (nsFun W) (continuous_ns W) (N + 1)
    have h2 : ∫ t, (nsFun W t) ^ 2 ∂mu ≤ (289 / 9 : ℝ) * ∫ t, (W t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous ((continuous_ns W).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (W.continuous.pow 2)))
        (fun t => ?_)
      have h := abs_src_le t (W t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    have h3 : ∫ t, (W t) ^ 2 ∂mu = ∑ i : Fin (N + 1), (x i) ^ 2 := l2_poly_fin N x
    linarith
  have hsplit_x2 : ∑ i : Fin (N + 1), (x i) ^ 2 ≤ C0 + H1 / 36 := by
    have hsp : ∑ i : Fin (N + 1), (x i) ^ 2 =
        (∑ i : Fin (N + 1), (if i.val < k then (x i) ^ 2 else 0)) +
        (∑ i : Fin (N + 1), (if k ≤ i.val then (x i) ^ 2 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i.val < k
      · rw [if_pos hi, if_neg (not_le.mpr hi), add_zero]
      · rw [if_neg hi, if_pos (not_lt.mp hi), zero_add]
    have htail : ∑ i : Fin (N + 1), (if k ≤ i.val then (x i) ^ 2 else 0) ≤ H1 / 36 := by
      dsimp only [H1]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : k ≤ i.val
      · rw [if_pos hi, if_pos hi]
        have hge : (36 : ℝ) ≤ ((i.val : ℝ) + 1) ^ 2 := by
          have : (6 : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ i.val + 1)
          nlinarith
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 36)]
        nlinarith [sq_nonneg (x i)]
      · rw [if_neg hi, if_neg hi]; norm_num
    linarith
  have hH1_bd : H1 ≤ 300 * C0 := by linarith
  have htot_H1 : ∑ i : Fin (N + 1), (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) ≤ C1 := by
    have hsp : ∑ i : Fin (N + 1), (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) =
        (∑ i : Fin (N + 1), (if i.val < k then (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) else 0)) + H1 := by
      dsimp only [H1]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i.val < k
      · rw [if_pos hi, if_neg (not_le.mpr hi), add_zero]
      · rw [if_neg hi, if_pos (not_lt.mp hi), zero_add]
    have hlow25 : ∑ i : Fin (N + 1), (if i.val < k then (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) else 0) ≤
        49 * C0 := by
      calc
        ∑ i : Fin (N + 1), (if i.val < k then (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) else 0)
          ≤ ∑ i : Fin (N + 1), 49 * (if i.val < k then (x i) ^ 2 else 0) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            by_cases hi : i.val < k
            · rw [if_pos hi, if_pos hi]
              have hle : ((i.val : ℝ) + 1) ^ 2 ≤ 49 := by
                have : (i.val : ℝ) + 1 ≤ 7 := by exact_mod_cast (by omega : i.val + 1 ≤ 7)
                nlinarith
              exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            · rw [if_neg hi, if_neg hi, mul_zero]
        _ = 49 * ∑ i : Fin (N + 1), (if i.val < k then (x i) ^ 2 else 0) := by rw [← Finset.mul_sum]
        _ ≤ 49 * C0 := mul_le_mul_of_nonneg_left hlow_sum (by norm_num)
    dsimp only [C1, C0] at *
    linarith
  -- Step 2: Apply Hardy + Piecewise-C1 IBP + cosine Bessel to bound H^2
  obtain ⟨W', hW'_cont, hW'_deriv, hf'_eq⟩ := polyField_hasDerivAt N x
  have hWc : Continuous (fun θ => W (cosI θ)) := W.continuous.comp continuous_cosI
  have hf'_L2 : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2 =
      ∑ i : Fin (N + 1), (((i.val : ℝ) + 1) ^ 2 * (x i) ^ 2) := by
    have hrew : (fun θ => (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2) =
        fun θ => ∑ i : Fin (N + 1), ∑ k : Fin (N + 1),
          (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1))) *
            (Real.cos (((i.val : ℝ) + 1) * θ) * Real.cos (((k.val : ℝ) + 1) * θ)) := by
      ext θ
      rw [hf'_eq θ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    have hinner : ∑ k : Fin (N + 1),
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1))) *
            (Real.cos (((i.val : ℝ) + 1) * θ) * Real.cos (((k.val : ℝ) + 1) * θ)) =
        ∑ k : Fin (N + 1),
          (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1))) * (if i.val = k.val then 1 else 0) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul]
      have hc := integral_cos_mul_cos i.val k.val
      calc
        (2 / Real.pi) * (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1)) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((i.val : ℝ) + 1) * θ) * Real.cos (((k.val : ℝ) + 1) * θ))
          = (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1))) *
            ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
              Real.cos (((i.val : ℝ) + 1) * θ) * Real.cos (((k.val : ℝ) + 1) * θ)) := by ring
        _ = (x i * ((i.val : ℝ) + 1) * (x k * ((k.val : ℝ) + 1))) * (if i.val = k.val then 1 else 0) := by
            rw [hc]
    rw [hinner, Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hki
      have : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hhardy := hardy_full hWc hW'_cont hW'_deriv
  have hH2_le : ∑ i : Fin (N + 1), (if k ≤ i.val then (((i.val : ℝ) + 1) ^ 4 * (x i) ^ 2) else 0) ≤
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (gDeriv (fun θ => W (cosI θ)) W' θ) ^ 2 := by
    have h1 : ∑ i : Fin (N + 1), (if k ≤ i.val then (((i.val : ℝ) + 1) ^ 4 * (x i) ^ 2) else 0) ≤
        ∑ j ∈ Finset.range (N + 1),
          ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
            gDeriv (fun θ => W (cosI θ)) W' θ * Real.cos (((j : ℝ) + 1) * θ)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : k ≤ i.val
      · rw [if_pos hi, ← ibp_cf_ns_smooth W hW'_cont hW'_deriv i.val, ← hhigh i hi]
        have : (((i.val : ℝ) + 1) * (((i.val : ℝ) + 1) * x i)) ^ 2 = ((i.val : ℝ) + 1) ^ 4 * (x i) ^ 2 := by
          ring
        rw [this]
      · rw [if_neg hi]; exact sq_nonneg _
    have hgi := intervalIntegrable_gDeriv hWc hW'_cont 0 Real.pi
    exact le_trans h1 (bessel_cos hgi.1 hgi.2 (N + 1))
  have hg'_L2 : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (gDeriv (fun θ => W (cosI θ)) W' θ) ^ 2 ≤
      48000000 * (2 + (Real.pi ^ 2 + 1) * C1) := by
    have hgi := intervalIntegrable_gDeriv hWc hW'_cont 0 Real.pi
    let RHS : ℝ → ℝ := fun θ =>
      48000000 * (1 + (W (cosI θ)) ^ 2 + (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2)
    have hf'_cont : Continuous (fun θ => W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) :=
      (hW'_cont.mul Real.continuous_sin).add (hWc.mul Real.continuous_cos)
    have hW2_cont : Continuous (fun θ => (W (cosI θ)) ^ 2) := hWc.pow 2
    have h1W2_cont : Continuous (fun θ => 1 + (W (cosI θ)) ^ 2) := continuous_const.add hW2_cont
    have hf'2_cont : Continuous (fun θ => (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2) :=
      hf'_cont.pow 2
    have hRHS_cont : Continuous RHS :=
      continuous_const.mul (h1W2_cont.add hf'2_cont)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        (gDeriv (fun θ => W (cosI θ)) W' θ) ^ 2 ≤ RHS θ := by
      intro θ _
      have h := abs_gDeriv_le (fun θ => W (cosI θ)) W' θ
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      dsimp only [RHS]
      set a := |W (cosI θ)|
      set b := |W' θ * Real.sin θ + W (cosI θ) * Real.cos θ|
      have h3 : (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
        nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
      have ha2 : a ^ 2 = (W (cosI θ)) ^ 2 := sq_abs _
      have hb2 : b ^ 2 = (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2 := sq_abs _
      rw [ha2, hb2] at h3
      nlinarith
    have hint_le : ∫ θ in (0 : ℝ)..Real.pi, (gDeriv (fun θ => W (cosI θ)) W' θ) ^ 2 ≤
        ∫ θ in (0 : ℝ)..Real.pi, RHS θ :=
      intervalIntegral.integral_mono_on Real.pi_pos.le hgi.2 (hRHS_cont.intervalIntegrable _ _) hpt
    have hRHS_eval : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, RHS θ =
        48000000 * (2 + (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (W (cosI θ)) ^ 2) +
          (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
            (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2)) := by
      dsimp only [RHS]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (h1W2_cont.intervalIntegrable _ _)
          (hf'2_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add intervalIntegrable_const
          (hW2_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one]
      field_simp [Real.pi_ne_zero]
    have hW_L2 : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (W (cosI θ)) ^ 2 ≤ Real.pi ^ 2 * C1 := by
      have h1 : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (W (cosI θ)) ^ 2 ≤
          Real.pi ^ 2 * ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
            (W' θ * Real.sin θ + W (cosI θ) * Real.cos θ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hhardy (by positivity : 0 ≤ 2 / Real.pi)
        linarith
      rw [hf'_L2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left htot_H1 (sq_nonneg Real.pi))
    have hstep_le : (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (gDeriv (fun θ => W (cosI θ)) W' θ) ^ 2 ≤
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, RHS θ :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    rw [hRHS_eval, hf'_L2] at hstep_le
    nlinarith
  have hpi_le : Real.pi ^ 2 ≤ 16 := by
    have : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos]
  have hM2 : (Mbound R) ^ 2 = 10 ^ 9 * (1 + C1) := by
    dsimp only [Mbound, C1]
    exact Real.sq_sqrt (by positivity)
  rw [hM2]
  nlinarith

abbrev graphK (k : ℕ) (c : Fin k → ℝ) (W : FieldT) : Prop :=
  (∀ i : Fin k, cfFun W i = c i) ∧
  (∀ j : ℕ, k ≤ j → ((j : ℝ) + 1) * cfFun W j = cfFun (nsFun W) j)

noncomputable abbrev fieldK (k : ℕ) (c : Fin k → ℝ) : FieldT :=
  Classical.epsilon (graphK k c)

noncomputable abbrev residualK (k : ℕ) (c : Fin k → ℝ) (i : Fin k) : ℝ :=
  cfFun (nsFun (fieldK k c)) i / ((i : ℝ) + 1) - c i

lemma field_eq_zero_of_l2_zero (D : FieldT) (h0 : ∫ t, (D t) ^ 2 ∂mu = 0) : D = 0 := by
  ext t
  change D t = 0
  by_contra hne
  have hpos : 0 < |D t| := abs_pos.mpr hne
  have hcont : Continuous (fun θ : ℝ => D (cosI θ)) := D.continuous.comp continuous_cosI
  set θ₀ : ℝ := Real.arccos t.val
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos_eq : cosI θ₀ = t := Subtype.ext (Real.cos_arccos t.property.1 t.property.2)
  have hDθ₀ : D (cosI θ₀) ≠ 0 := by rwa [hcos_eq]
  have hε : 0 < |D (cosI θ₀)| / 2 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀)) (|D (cosI θ₀)| / 2) hε
  -- Find a subinterval [a, b] ⊆ (0, π) inside (θ₀ - δ, θ₀ + δ)
  set r := min (δ / 2) (Real.pi / 4)
  have hr_pos : 0 < r := lt_min (by linarith) (by positivity)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_le_pi4 : r ≤ Real.pi / 4 := min_le_right _ _
  have hsub_exists : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < Real.pi ∧
      ∀ θ ∈ Set.Icc a b, |θ - θ₀| < δ := by
    by_cases hmid : θ₀ ≤ Real.pi / 2
    · refine ⟨θ₀ + r / 2, θ₀ + r, by linarith [hθ₀_mem.1], by linarith, by linarith, ?_⟩
      intro θ hθ
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2]
    · refine ⟨θ₀ - r, θ₀ - r / 2, by linarith, by linarith, by linarith [hθ₀_mem.2], ?_⟩
      intro θ hθ
      rw [abs_lt]
      constructor <;> linarith [hθ.1, hθ.2]
  obtain ⟨a, b, ha0, hab, hbpi, hdist⟩ := hsub_exists
  have hsin_min : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ θ ∈ Set.Icc a b, s₀ ≤ Real.sin θ := by
    refine ⟨min (Real.sin a) (Real.sin b),
      lt_min (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) hbpi), ?_⟩
    intro θ hθ
    by_cases h1 : θ ≤ Real.pi / 2
    · refine le_trans (min_le_left _ _) ?_
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 hθ.1
    · push Not at h1
      refine le_trans (min_le_right _ _) ?_
      have h2 : Real.sin (Real.pi - b) ≤ Real.sin (Real.pi - θ) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hθ.2])
      simpa [Real.sin_pi_sub] using h2
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := hsin_min
  let g : ℝ → ℝ := fun θ => (D (cosI θ)) ^ 2 * (Real.sin θ) ^ 2
  have hg_cont : Continuous g := (hcont.pow 2).mul (Real.continuous_sin.pow 2)
  have hg_nn : ∀ θ, 0 ≤ g θ := fun θ => by dsimp only [g]; positivity
  have hmu_eq : ∫ u, (D u) ^ 2 ∂mu = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, g θ :=
    integral_mu_eq (fun u => (D u) ^ 2) (D.continuous.pow 2)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a Real.pi)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg_cont.intervalIntegrable a b) (hg_cont.intervalIntegrable b Real.pi)
  have hi_0a : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ :=
    intervalIntegral.integral_nonneg ha0.le (fun θ _ => hg_nn θ)
  have hi_bpi : 0 ≤ ∫ θ in b..Real.pi, g θ :=
    intervalIntegral.integral_nonneg hbpi.le (fun θ _ => hg_nn θ)
  have hi_ab : (|D (cosI θ₀)| / 2) ^ 2 * s₀ ^ 2 * (b - a) ≤ ∫ θ in a..b, g θ := by
    have hconst : ∫ _ in a..b, ((|D (cosI θ₀)| / 2) ^ 2 * s₀ ^ 2) =
        (|D (cosI θ₀)| / 2) ^ 2 * s₀ ^ 2 * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg_cont.intervalIntegrable a b) (fun θ hθ => ?_)
    have hd : |D (cosI θ) - D (cosI θ₀)| < |D (cosI θ₀)| / 2 := by
      have h := hδ (by rw [Real.dist_eq]; exact hdist θ hθ)
      rwa [Real.dist_eq] at h
    have hD_low : |D (cosI θ₀)| / 2 ≤ |D (cosI θ)| := by
      have := abs_sub_abs_le_abs_sub (D (cosI θ₀)) (D (cosI θ))
      rw [abs_sub_comm] at this
      linarith
    have hD2 : (|D (cosI θ₀)| / 2) ^ 2 ≤ (D (cosI θ)) ^ 2 := by
      rw [← sq_abs (D (cosI θ))]
      exact pow_le_pow_left₀ (by positivity) hD_low 2
    have hS2 : s₀ ^ 2 ≤ (Real.sin θ) ^ 2 :=
      pow_le_pow_left₀ hs₀_pos.le (hs₀ θ hθ) 2
    exact mul_le_mul hD2 hS2 (sq_nonneg s₀) (sq_nonneg _)
  have hpos_int : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    have hpos_ab : 0 < (|D (cosI θ₀)| / 2) ^ 2 * s₀ ^ 2 * (b - a) := by
      have : 0 < b - a := by linarith
      positivity
    linarith
  have hpos_mu : 0 < ∫ u, (D u) ^ 2 ∂mu := by
    rw [hmu_eq]
    exact mul_pos (by positivity) hpos_int
  linarith

lemma graphK_unique {k : ℕ} (hk5 : 5 ≤ k) (c : Fin k → ℝ) {W₁ W₂ : FieldT}
    (h₁ : graphK k c W₁) (h₂ : graphK k c W₂) : W₁ = W₂ := by
  let D : FieldT := W₁ - W₂
  have hP := parseval_field D
  have hbd : ∀ M : ℕ, ∑ j ∈ Finset.range M, (cfFun D j) ^ 2 ≤
      (289 / 324 : ℝ) * ∫ t, (D t) ^ 2 ∂mu := by
    intro M
    have hterm : ∑ j ∈ Finset.range M, (cfFun D j) ^ 2 ≤
        (1 / 36 : ℝ) * ∑ j ∈ Finset.range M,
          (cfFun (fun t => nsFun W₁ t - nsFun W₂ t) j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hcfD : cfFun D j = cfFun W₁ j - cfFun W₂ j :=
        cf_sub W₁.continuous W₂.continuous j
      by_cases hj : j < k
      · rw [hcfD, h₁.1 ⟨j, hj⟩, h₂.1 ⟨j, hj⟩, sub_self, zero_pow two_ne_zero]
        positivity
      · have hj5 : k ≤ j := not_lt.mp hj
        have h1 : ((j : ℝ) + 1) * cfFun D j = cfFun (fun t => nsFun W₁ t - nsFun W₂ t) j := by
          rw [hcfD, mul_sub, h₁.2 j hj5, h₂.2 j hj5,
            cf_sub (continuous_ns W₁) (continuous_ns W₂) j]
        have hsq : ((j : ℝ) + 1) ^ 2 * (cfFun D j) ^ 2 =
            (cfFun (fun t => nsFun W₁ t - nsFun W₂ t) j) ^ 2 := by
          rw [← mul_pow, h1]
        have hge36 : (36 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
          have : (6 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ j + 1)
          nlinarith
        nlinarith [sq_nonneg (cfFun D j)]
    have hbes := bessel_cf (fun t => nsFun W₁ t - nsFun W₂ t)
      ((continuous_ns W₁).sub (continuous_ns W₂)) M
    have hlip : ∫ t, (nsFun W₁ t - nsFun W₂ t) ^ 2 ∂mu ≤
        (289 / 9 : ℝ) * ∫ t, (D t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (((continuous_ns W₁).sub (continuous_ns W₂)).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2)))
        (fun t => ?_)
      have h := src_lip t (W₁ t) (W₂ t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      change (srcFun t (W₁ t) - srcFun t (W₂ t)) ^ 2 ≤ (289 / 9 : ℝ) * (W₁ t - W₂ t) ^ 2
      linarith
    calc
      ∑ j ∈ Finset.range M, (cfFun D j) ^ 2
        ≤ (1 / 36 : ℝ) * ((289 / 9 : ℝ) * ∫ t, (D t) ^ 2 ∂mu) := by linarith
      _ = (289 / 324 : ℝ) * ∫ t, (D t) ^ 2 ∂mu := by ring
  have hlim : ∫ t, (D t) ^ 2 ∂mu ≤ (289 / 324 : ℝ) * ∫ t, (D t) ^ 2 ∂mu := by
    have htend : Tendsto (fun M => ∑ j ∈ Finset.range M, (cfFun D j) ^ 2) atTop
        (𝓝 (∫ t, (D t) ^ 2 ∂mu)) := by
      simpa [hP.2] using hP.1.hasSum.tendsto_sum_nat
    exact le_of_tendsto htend (Filter.Eventually.of_forall hbd)
  have hnn : 0 ≤ ∫ t, (D t) ^ 2 ∂mu :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hzero : ∫ t, (D t) ^ 2 ∂mu = 0 := by linarith
  have hD0 : D = 0 := field_eq_zero_of_l2_zero D hzero
  exact sub_eq_zero.mp hD0

lemma exists_graphK_with_rate {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (c : Fin k → ℝ) {R : ℝ} (hR : ∑ i : Fin k, (c i) ^ 2 ≤ R) :
    ∃ Wstar : FieldT, graphK k c Wstar ∧
      ∀ n : ℕ, k ≤ n →
        ‖polyField n (galerkinSol hk5 c n) - Wstar‖ ≤ 4 * Mbound R / Real.sqrt ((n : ℝ) + 1) := by
  have hR_nn : 0 ≤ R := le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hR
  set M := Mbound R
  have hM_pos : 0 < M := Mbound_pos hR_nn
  let xN := galerkinSol hk5 c
  let WN : ℕ → FieldT := fun N => polyField N (xN N)
  have hH2 : ∀ N : ℕ,
      ∑ i : Fin (N + 1), (if k ≤ i.val then (((i.val : ℝ) + 1) ^ 4 * (xN N i) ^ 2) else 0) ≤ M ^ 2 :=
    fun N => galerkin_uniform_bounds_R hk5 hk7 c hR N (xN N) (galerkinSol_low hk5 c N) (galerkinSol_high hk5 c N)
  have htail_sq : ∀ (N K : ℕ), k ≤ N → N ≤ K →
      ∑ i : Fin (K + 1), (if N < i.val then (xN K i) ^ 2 else 0) ≤ M ^ 2 / ((N : ℝ) + 2) ^ 4 := by
    intro N K hN5 hNK
    have h1 : ((N : ℝ) + 2) ^ 4 * ∑ i : Fin (K + 1), (if N < i.val then (xN K i) ^ 2 else 0) ≤ M ^ 2 := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (hH2 K)
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : N < i.val
      · have hi5 : k ≤ i.val := by omega
        rw [if_pos hi, if_pos hi5]
        have hle : ((N : ℝ) + 2) ^ 4 ≤ ((i.val : ℝ) + 1) ^ 4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          exact_mod_cast (by omega : N + 2 ≤ i.val + 1)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      · rw [if_neg hi, mul_zero]
        split_ifs <;> positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) + 2) ^ 4)]
    linarith
  have hdiff_l2 : ∀ (N K : ℕ), k ≤ N → (hNK : N ≤ K) →
      ∑ i : Fin (N + 1), (xN K ⟨i.val, by have := i.isLt; omega⟩ - xN N i) ^ 2 ≤
        9 * (M ^ 2 / ((N : ℝ) + 2) ^ 4) := by
    intro N K hN5 hNK
    set D : ℝ := ∑ i : Fin (N + 1), (xN K ⟨i.val, by have := i.isLt; omega⟩ - xN N i) ^ 2
    set T : ℝ := ∑ i : Fin (K + 1), (if N < i.val then (xN K i) ^ 2 else 0)
    have hD_le : D ≤ (1 / 36 : ℝ) * ∑ j ∈ Finset.range (N + 1),
        (cfFun (fun t => nsFun (WN K) t - nsFun (WN N) t) j) ^ 2 := by
      dsimp only [D]
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hi : i.val < k
      · rw [galerkinSol_low hk5 c K ⟨i.val, by omega⟩ hi, galerkinSol_low hk5 c N i hi, sub_self,
          zero_pow two_ne_zero]
        positivity
      · have hi5 : k ≤ i.val := not_lt.mp hi
        have h1 : ((i.val : ℝ) + 1) * (xN K ⟨i.val, by omega⟩ - xN N i) =
            cfFun (fun t => nsFun (WN K) t - nsFun (WN N) t) i.val := by
          rw [mul_sub, galerkinSol_high hk5 c K ⟨i.val, by omega⟩ hi5, galerkinSol_high hk5 c N i hi5,
            cf_sub (continuous_ns (WN K)) (continuous_ns (WN N)) i.val]
        have hge : (36 : ℝ) ≤ ((i.val : ℝ) + 1) ^ 2 := by
          have : (6 : ℝ) ≤ (i.val : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ i.val + 1)
          nlinarith
        have hsq : ((i.val : ℝ) + 1) ^ 2 * (xN K ⟨i.val, by omega⟩ - xN N i) ^ 2 =
            (cfFun (fun t => nsFun (WN K) t - nsFun (WN N) t) i.val) ^ 2 := by
          rw [← mul_pow, h1]
        nlinarith [sq_nonneg (xN K ⟨i.val, by omega⟩ - xN N i)]
    have hbes := bessel_cf (fun t => nsFun (WN K) t - nsFun (WN N) t)
      ((continuous_ns (WN K)).sub (continuous_ns (WN N))) (N + 1)
    have hlip : ∫ t, (nsFun (WN K) t - nsFun (WN N) t) ^ 2 ∂mu ≤
        (289 / 9 : ℝ) * ∫ t, (WN K t - WN N t) ^ 2 ∂mu := by
      rw [← integral_const_mul]
      refine integral_mono
        (integrable_mu_of_continuous (((continuous_ns _).sub (continuous_ns _)).pow 2))
        (integrable_mu_of_continuous (continuous_const.mul (((WN K).continuous.sub (WN N).continuous).pow 2)))
        (fun t => ?_)
      have h := src_lip t (WN K t) (WN N t)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
    have hpoly_diff : ∫ t, (WN K t - WN N t) ^ 2 ∂mu = D + T := by
      let dVec : Fin (K + 1) → ℝ := fun i =>
        if h : i.val < N + 1 then xN K i - xN N ⟨i.val, h⟩ else xN K i
      have hrew : (fun t => (WN K t - WN N t) ^ 2) =
          fun t => (∑ i : Fin (K + 1), dVec i * UFun i.val t) ^ 2 := by
        ext t
        congr 1
        change (∑ i : Fin (K + 1), xN K i * UFun i.val t) - (∑ i : Fin (N + 1), xN N i * UFun i.val t) = _
        let fN : Fin (K + 1) → ℝ := fun i =>
          if h : i.val < N + 1 then xN N ⟨i.val, h⟩ * UFun i.val t else 0
        have hsplit : ∑ i : Fin (K + 1), dVec i * UFun i.val t =
            (∑ i : Fin (K + 1), xN K i * UFun i.val t) -
            (∑ i : Fin (K + 1), if i.val < N + 1 then fN i else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp only [dVec, fN]
          by_cases h : i.val < N + 1
          · rw [dif_pos h, if_pos h, dif_pos h]; ring
          · rw [dif_neg h, if_neg h]; ring
        rw [hsplit]
        congr 1
        rw [← Finset.sum_filter]
        let emb : Fin (N + 1) → Fin (K + 1) := fun i => ⟨i.val, by omega⟩
        have himg : Finset.univ.image emb = Finset.univ.filter (fun i : Fin (K + 1) => i.val < N + 1) := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
          constructor
          · rintro ⟨j, rfl⟩; exact j.isLt
          · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
        rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext (Fin.mk.inj h))]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [emb, fN, dif_pos i.isLt]
      rw [hrew, l2_poly_fin K dVec]
      let dSq : Fin (K + 1) → ℝ := fun i =>
        if h : i.val < N + 1 then (xN K i - xN N ⟨i.val, h⟩) ^ 2 else 0
      have hsum_sp : ∑ i : Fin (K + 1), (dVec i) ^ 2 =
          (∑ i : Fin (K + 1), if i.val < N + 1 then dSq i else 0) + T := by
        dsimp only [T, dVec, dSq]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i.val < N + 1
        · rw [dif_pos hi, if_pos hi, dif_pos hi, if_neg (by omega), add_zero]
        · rw [dif_neg hi, if_neg hi, if_pos (by omega), zero_add]
      rw [hsum_sp]
      congr 1
      rw [← Finset.sum_filter]
      let emb : Fin (N + 1) → Fin (K + 1) := fun i => ⟨i.val, by omega⟩
      have himg : Finset.univ.image emb = Finset.univ.filter (fun i : Fin (K + 1) => i.val < N + 1) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
        constructor
        · rintro ⟨j, rfl⟩; exact j.isLt
        · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext (Fin.mk.inj h))]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [emb, dSq, dif_pos i.isLt]
    have hT := htail_sq N K hN5 hNK
    have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    linarith
  have hnorm_diff : ∀ (n m : ℕ), k ≤ n → n ≤ m →
      ‖WN m - WN n‖ ≤ 4 * M / Real.sqrt ((n : ℝ) + 1) := by
    intro n m hn5 hmn
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hpt : |WN m t - WN n t| ≤
        (∑ i : Fin (n + 1), ((i.val : ℝ) + 1) * |xN m ⟨i.val, by omega⟩ - xN n i|) +
        (∑ i : Fin (m + 1), if n < i.val then ((i.val : ℝ) + 1) * |xN m i| else 0) := by
      change |(∑ i : Fin (m + 1), xN m i * UFun i.val t) - (∑ i : Fin (n + 1), xN n i * UFun i.val t)| ≤ _
      have hdiff_eq : (∑ i : Fin (m + 1), xN m i * UFun i.val t) -
          (∑ i : Fin (n + 1), xN n i * UFun i.val t) =
          (∑ i : Fin (n + 1), (xN m ⟨i.val, by omega⟩ - xN n i) * UFun i.val t) +
          (∑ i : Fin (m + 1), if n < i.val then xN m i * UFun i.val t else 0) := by
        have hsplit : ∑ i : Fin (m + 1), xN m i * UFun i.val t =
            (∑ i : Fin (m + 1), if i.val < n + 1 then xN m i * UFun i.val t else 0) +
            (∑ i : Fin (m + 1), if n < i.val then xN m i * UFun i.val t else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i.val < n + 1
          · rw [if_pos hi, if_neg (by omega), add_zero]
          · rw [if_neg hi, if_pos (by omega), zero_add]
        rw [hsplit]
        have hfirst : (∑ i : Fin (m + 1), if i.val < n + 1 then xN m i * UFun i.val t else 0) =
            ∑ i : Fin (n + 1), xN m ⟨i.val, by omega⟩ * UFun i.val t := by
          rw [← Finset.sum_filter]
          let emb : Fin (n + 1) → Fin (m + 1) := fun i => ⟨i.val, by omega⟩
          have himg : Finset.univ.image emb = Finset.univ.filter (fun i : Fin (m + 1) => i.val < n + 1) := by
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
            constructor
            · rintro ⟨j, rfl⟩; exact j.isLt
            · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
          rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext (Fin.mk.inj h))]
        rw [hfirst]
        have hsub : (∑ i : Fin (n + 1), xN m ⟨i.val, by omega⟩ * UFun i.val t) -
            (∑ i : Fin (n + 1), xN n i * UFun i.val t) =
            ∑ i : Fin (n + 1), (xN m ⟨i.val, by omega⟩ - xN n i) * UFun i.val t := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        linarith
      rw [hdiff_eq]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_U_le i.val t) (abs_nonneg _)
      · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun i _ => ?_))
        by_cases hi : n < i.val
        · rw [if_pos hi, if_pos hi, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_U_le i.val t) (abs_nonneg _)
        · rw [if_neg hi, if_neg hi, abs_zero]
    have hp1 : ∑ i : Fin (n + 1), ((i.val : ℝ) + 1) * |xN m ⟨i.val, by omega⟩ - xN n i| ≤
        3 * M / Real.sqrt ((n : ℝ) + 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
        (fun i => (i.val : ℝ) + 1) (fun i => |xN m ⟨i.val, by omega⟩ - xN n i|)
      have hsum_sq : ∑ i : Fin (n + 1), ((i.val : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 3 := by
        calc
          ∑ i : Fin (n + 1), ((i.val : ℝ) + 1) ^ 2
            ≤ ∑ _ : Fin (n + 1), ((n : ℝ) + 2) ^ 2 := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              refine pow_le_pow_left₀ (by positivity) ?_ 2
              exact_mod_cast (by omega : i.val + 1 ≤ n + 2)
          _ = ((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 := by simp
          _ ≤ ((n : ℝ) + 2) ^ 3 := by nlinarith
      have hd := hdiff_l2 n m hn5 hmn
      have hd_abs : ∑ i : Fin (n + 1), |xN m ⟨i.val, by omega⟩ - xN n i| ^ 2 =
          ∑ i : Fin (n + 1), (xN m ⟨i.val, by omega⟩ - xN n i) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => sq_abs _)
      rw [hd_abs] at hcs
      have hprod : (∑ i : Fin (n + 1), ((i.val : ℝ) + 1) * |xN m ⟨i.val, by omega⟩ - xN n i|) ^ 2 ≤
          (3 * M / Real.sqrt ((n : ℝ) + 2)) ^ 2 := by
        have hsq_rt : (Real.sqrt ((n : ℝ) + 2)) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by positivity)
        have h1 : (∑ i : Fin (n + 1), ((i.val : ℝ) + 1) ^ 2) *
            (∑ i : Fin (n + 1), (xN m ⟨i.val, by omega⟩ - xN n i) ^ 2) ≤
            ((n : ℝ) + 2) ^ 3 * (9 * (M ^ 2 / ((n : ℝ) + 2) ^ 4)) :=
          mul_le_mul hsum_sq hd (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        have h2 : ((n : ℝ) + 2) ^ 3 * (9 * (M ^ 2 / ((n : ℝ) + 2) ^ 4)) =
            9 * M ^ 2 / ((n : ℝ) + 2) := by
          field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]
        have h3 : (3 * M / Real.sqrt ((n : ℝ) + 2)) ^ 2 = 9 * M ^ 2 / ((n : ℝ) + 2) := by
          rw [div_pow, hsq_rt]; ring
        rw [h3]
        linarith
      have hnn1 : 0 ≤ ∑ i : Fin (n + 1), ((i.val : ℝ) + 1) * |xN m ⟨i.val, by omega⟩ - xN n i| :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hnn2 : 0 ≤ 3 * M / Real.sqrt ((n : ℝ) + 2) := by positivity
      nlinarith
    have hp2 : (∑ i : Fin (m + 1), if n < i.val then ((i.val : ℝ) + 1) * |xN m i| else 0) ≤
        M / Real.sqrt ((n : ℝ) + 1) := by
      let S := Finset.univ.filter (fun i : Fin (m + 1) => n < i.val)
      have hrew : (∑ i : Fin (m + 1), if n < i.val then ((i.val : ℝ) + 1) * |xN m i| else 0) =
          ∑ i ∈ S, (1 / ((i.val : ℝ) + 1)) * (((i.val : ℝ) + 1) ^ 2 * |xN m i|) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hne : ((i.val : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
      rw [hrew]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun i => 1 / ((i.val : ℝ) + 1)) (fun i => ((i.val : ℝ) + 1) ^ 2 * |xN m i|)
      have htele : ∑ i ∈ S, (1 / ((i.val : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
        have hstep : ∀ k : ℕ, ∑ j ∈ Finset.range k,
            (1 / (((n + 1 + j : ℕ) : ℝ) + 1)) ^ 2 ≤
            1 / ((n : ℝ) + 1) - 1 / (((n + 1 + k : ℕ) : ℝ)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have h1 : (1 / (((n + 1 + k : ℕ) : ℝ) + 1)) ^ 2 ≤
                1 / ((n + 1 + k : ℕ) : ℝ) - 1 / (((n + 1 + (k + 1) : ℕ) : ℝ)) := by
              have ha : (0 : ℝ) < ((n + 1 + k : ℕ) : ℝ) := by positivity
              have hb : ((n + 1 + (k + 1) : ℕ) : ℝ) = ((n + 1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [hb]
              have hc : 1 / ((n + 1 + k : ℕ) : ℝ) - 1 / (((n + 1 + k : ℕ) : ℝ) + 1) =
                  1 / (((n + 1 + k : ℕ) : ℝ) * (((n + 1 + k : ℕ) : ℝ) + 1)) := by
                field_simp [ha.ne', (by linarith : ((n + 1 + k : ℕ) : ℝ) + 1 ≠ 0)]; ring
              rw [hc, div_pow, one_pow]
              refine div_le_div_of_nonneg_left zero_le_one (mul_pos ha (by linarith)) ?_
              nlinarith
            linarith
        let emb : Fin (m - n) → Fin (m + 1) := fun j => ⟨n + 1 + j.val, by omega⟩
        have himg : Finset.univ.image emb = S := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter, emb]
          constructor
          · rintro ⟨j, rfl⟩; simp only [Fin.val_mk]; omega
          · intro hi; exact ⟨⟨i.val - (n + 1), by omega⟩, Fin.ext (by simp only [Fin.val_mk]; omega)⟩
        rw [← himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by have := Fin.mk.inj h; omega))]
        simp only [emb]
        rw [Fin.sum_univ_eq_sum_range (fun j => (1 / (((n + 1 + j : ℕ) : ℝ) + 1)) ^ 2)]
        have ht := hstep (m - n)
        have hnn : 0 ≤ 1 / (((n + 1 + (m - n) : ℕ) : ℝ)) := by positivity
        linarith
      have hH2S : ∑ i ∈ S, (((i.val : ℝ) + 1) ^ 2 * |xN m i|) ^ 2 ≤ M ^ 2 := by
        refine le_trans ?_ (hH2 m)
        rw [← Finset.sum_filter]
        have hsub : S ⊆ Finset.univ.filter (fun i : Fin (m + 1) => k ≤ i.val) := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          omega
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
        refine le_of_eq (Finset.sum_congr rfl (fun i _ => ?_))
        rw [mul_pow, sq_abs]; ring
      have hprod : (∑ i ∈ S, (1 / ((i.val : ℝ) + 1)) * (((i.val : ℝ) + 1) ^ 2 * |xN m i|)) ^ 2 ≤
          (M / Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
        have hsq_rt : (Real.sqrt ((n : ℝ) + 1)) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
        rw [div_pow, hsq_rt]
        have h1 := mul_le_mul htele hH2S (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
        linarith [show (1 / ((n : ℝ) + 1)) * M ^ 2 = M ^ 2 / ((n : ℝ) + 1) by ring]
      have hnn1 : 0 ≤ ∑ i ∈ S, (1 / ((i.val : ℝ) + 1)) * (((i.val : ℝ) + 1) ^ 2 * |xN m i|) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hnn2 : 0 ≤ M / Real.sqrt ((n : ℝ) + 1) := by positivity
      nlinarith
    have hrt_le : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have h1 : 3 * M / Real.sqrt ((n : ℝ) + 2) ≤ 3 * M / Real.sqrt ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hrt_le
    have h12 : 3 * M / Real.sqrt ((n : ℝ) + 1) + M / Real.sqrt ((n : ℝ) + 1) =
        4 * M / Real.sqrt ((n : ℝ) + 1) := by ring
    change |WN m t - WN n t| ≤ _
    linarith
  have hcauchy : CauchySeq WN := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 7 (10 * M / ε) ^ 2 + 10)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    wlog hmn : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hn5 : k ≤ n := by
      have : (7 : ℝ) < N₀ := lt_of_le_of_lt (by nlinarith [le_max_left (7 : ℝ) (10 * M / ε)]) hN₀
      have h7N : 7 ≤ N₀ := by exact_mod_cast this.le
      omega
    rw [dist_eq_norm]
    have hbd := hnorm_diff n m hn5 hmn
    have hrt_big : 10 * M / ε < Real.sqrt ((n : ℝ) + 1) := by
      have h1 : (10 * M / ε) ^ 2 < (n : ℝ) + 1 := by
        have hle1 : (10 * M / ε) ^ 2 ≤ (max 7 (10 * M / ε)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        have hle2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [Real.lt_sqrt (by positivity)]
      exact h1
    have h4 : 4 * M / Real.sqrt ((n : ℝ) + 1) < ε := by
      have hrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_iff₀ hrt_pos]
      have h10 : 10 * M < Real.sqrt ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hrt_big
      linarith
    linarith
  obtain ⟨Wstar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Wstar, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have hcf_lim : Tendsto (fun N => cfFun (WN N) i.val) atTop (𝓝 (cfFun Wstar i.val)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hlim (ε / ((i.val : ℝ) + 1)) (by positivity)
      refine ⟨K, fun N hN => ?_⟩
      rw [Real.dist_eq, ← cf_sub (WN N).continuous Wstar.continuous i.val]
      dsimp only [cfFun]
      have hbd : |∫ t, ((WN N) t - Wstar t) * UFun i.val t ∂mu| ≤
          ∫ t, |((WN N) t - Wstar t) * UFun i.val t| ∂mu :=
        MeasureTheory.abs_integral_le_integral_abs
      have hpt : ∀ t : ISet, |((WN N) t - Wstar t) * UFun i.val t| ≤
          ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) := by
        intro t; rw [abs_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm (WN N - Wstar) t) (abs_U_le i.val t)
          (abs_nonneg _) (norm_nonneg _)
      have hint_le : ∫ t, |((WN N) t - Wstar t) * UFun i.val t| ∂mu ≤ ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) := by
        calc
          ∫ t, |((WN N) t - Wstar t) * UFun i.val t| ∂mu
            ≤ ∫ _ : ISet, ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) ∂mu :=
              integral_mono (integrable_mu_of_continuous ((((WN N).continuous.sub Wstar.continuous).mul (continuous_U i.val)).abs))
                (integrable_mu_of_continuous continuous_const) hpt
          _ = ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) * ∫ _ : ISet, (1 : ℝ) ∂mu := by
              have : (fun _ : ISet => ‖WN N - Wstar‖ * ((i.val : ℝ) + 1)) =
                  fun _ => ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) * 1 := by ext; ring
              rw [this, integral_const_mul]
          _ = ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) := by rw [mu_univ_eq_one, mul_one]
      have hdist := hK N hN
      rw [dist_eq_norm] at hdist
      have hlt : ‖WN N - Wstar‖ * ((i.val : ℝ) + 1) < ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)).mp hdist
        linarith
      linarith
    have hev : ∀ᶠ N in atTop, cfFun (WN N) i.val = c i := by
      filter_upwards [eventually_ge_atTop k] with N hN
      dsimp only [WN]
      rw [cf_polyField N (xN N) i.val, dif_pos (by omega), galerkinSol_low hk5 c N ⟨i.val, by omega⟩ i.isLt]
    exact tendsto_nhds_unique hcf_lim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  · intro j hj
    have hcf_lim : Tendsto (fun N => cfFun (WN N) j) atTop (𝓝 (cfFun Wstar j)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hlim (ε / ((j : ℝ) + 1)) (by positivity)
      refine ⟨K, fun N hN => ?_⟩
      rw [Real.dist_eq, ← cf_sub (WN N).continuous Wstar.continuous j]
      dsimp only [cfFun]
      have hbd : |∫ t, ((WN N) t - Wstar t) * UFun j t ∂mu| ≤
          ∫ t, |((WN N) t - Wstar t) * UFun j t| ∂mu :=
        MeasureTheory.abs_integral_le_integral_abs
      have hpt : ∀ t : ISet, |((WN N) t - Wstar t) * UFun j t| ≤
          ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by
        intro t; rw [abs_mul]
        exact mul_le_mul (ContinuousMap.norm_coe_le_norm (WN N - Wstar) t) (abs_U_le j t)
          (abs_nonneg _) (norm_nonneg _)
      have hint_le : ∫ t, |((WN N) t - Wstar t) * UFun j t| ∂mu ≤ ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by
        calc
          ∫ t, |((WN N) t - Wstar t) * UFun j t| ∂mu
            ≤ ∫ _ : ISet, ‖WN N - Wstar‖ * ((j : ℝ) + 1) ∂mu :=
              integral_mono (integrable_mu_of_continuous ((((WN N).continuous.sub Wstar.continuous).mul (continuous_U j)).abs))
                (integrable_mu_of_continuous continuous_const) hpt
          _ = ‖WN N - Wstar‖ * ((j : ℝ) + 1) * ∫ _ : ISet, (1 : ℝ) ∂mu := by
              have : (fun _ : ISet => ‖WN N - Wstar‖ * ((j : ℝ) + 1)) =
                  fun _ => ‖WN N - Wstar‖ * ((j : ℝ) + 1) * 1 := by ext; ring
              rw [this, integral_const_mul]
          _ = ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by rw [mu_univ_eq_one, mul_one]
      have hdist := hK N hN
      rw [dist_eq_norm] at hdist
      have hlt : ‖WN N - Wstar‖ * ((j : ℝ) + 1) < ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).mp hdist
        linarith
      linarith
    have hns_lim : Tendsto (fun N => cfFun (nsFun (WN N)) j) atTop (𝓝 (cfFun (nsFun Wstar) j)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hlim (ε / (6 * ((j : ℝ) + 1))) (by positivity)
      refine ⟨K, fun N hN => ?_⟩
      rw [Real.dist_eq, ← cf_sub (continuous_ns (WN N)) (continuous_ns Wstar) j]
      dsimp only [cfFun]
      have hbd : |∫ t, (nsFun (WN N) t - nsFun Wstar t) * UFun j t ∂mu| ≤
          ∫ t, |(nsFun (WN N) t - nsFun Wstar t) * UFun j t| ∂mu :=
        MeasureTheory.abs_integral_le_integral_abs
      have hpt : ∀ t : ISet, |(nsFun (WN N) t - nsFun Wstar t) * UFun j t| ≤
          6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by
        intro t; rw [abs_mul]
        have h1 : |nsFun (WN N) t - nsFun Wstar t| ≤ 6 * ‖WN N - Wstar‖ := by
          have hs := src_lip t (WN N t) (Wstar t)
          have hn : |WN N t - Wstar t| ≤ ‖WN N - Wstar‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (WN N - Wstar) t
          have hnn : 0 ≤ ‖WN N - Wstar‖ := norm_nonneg _
          change |srcFun t (WN N t) - srcFun t (Wstar t)| ≤ _
          linarith
        exact mul_le_mul h1 (abs_U_le j t) (abs_nonneg _) (by positivity)
      have hint_le : ∫ t, |(nsFun (WN N) t - nsFun Wstar t) * UFun j t| ∂mu ≤
          6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by
        calc
          ∫ t, |(nsFun (WN N) t - nsFun Wstar t) * UFun j t| ∂mu
            ≤ ∫ _ : ISet, 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) ∂mu :=
              integral_mono (integrable_mu_of_continuous ((((continuous_ns _).sub (continuous_ns _)).mul (continuous_U j)).abs))
                (integrable_mu_of_continuous continuous_const) hpt
          _ = 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) * ∫ _ : ISet, (1 : ℝ) ∂mu := by
              have : (fun _ : ISet => 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1)) =
                  fun _ => 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) * 1 := by ext; ring
              rw [this, integral_const_mul]
          _ = 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) := by rw [mu_univ_eq_one, mul_one]
      have hdist := hK N hN
      rw [dist_eq_norm] at hdist
      have hlt : 6 * ‖WN N - Wstar‖ * ((j : ℝ) + 1) < ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((j : ℝ) + 1))).mp hdist
        linarith
      linarith
    have hev : ∀ᶠ N in atTop, ((j : ℝ) + 1) * cfFun (WN N) j = cfFun (nsFun (WN N)) j := by
      filter_upwards [eventually_ge_atTop j] with N hN
      dsimp only [WN]
      rw [cf_polyField N (xN N) j, dif_pos (by omega)]
      exact galerkinSol_high hk5 c N ⟨j, by omega⟩ hj
    exact tendsto_nhds_unique (hcf_lim.const_mul ((j : ℝ) + 1)) (hns_lim.congr' (hev.mono fun _ h => h.symm))
  · intro n hn5
    have htend : Tendsto (fun m => ‖WN m - WN n‖) atTop (𝓝 ‖Wstar - WN n‖) :=
      (hlim.sub_const (WN n)).norm
    have hle : ‖Wstar - WN n‖ ≤ 4 * M / Real.sqrt ((n : ℝ) + 1) := by
      refine le_of_tendsto htend ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hnorm_diff n m hn5 hm
    rwa [norm_sub_rev] at hle

lemma exists_graphK {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (c : Fin k → ℝ) : ∃ W : FieldT, graphK k c W :=
  let ⟨W, hW, _⟩ := exists_graphK_with_rate hk5 hk7 c (le_refl (∑ i : Fin k, (c i) ^ 2))
  ⟨W, hW⟩

lemma fieldK_spec {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (c : Fin k → ℝ) : graphK k c (fieldK k c) :=
  Classical.epsilon_spec (exists_graphK hk5 hk7 c)

lemma fieldK_eq_of_graphK {k : ℕ} (hk5 : 5 ≤ k) (hk7 : k ≤ 7) {c : Fin k → ℝ} {W : FieldT}
    (hW : graphK k c W) : fieldK k c = W :=
  graphK_unique hk5 c (fieldK_spec hk5 hk7 c) hW


end Route254Helpers
