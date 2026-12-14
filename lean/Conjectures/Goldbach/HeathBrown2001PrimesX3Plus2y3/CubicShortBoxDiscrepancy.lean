import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortBoxSWBridge

/-!
# Short-Box & Full-Slice Siegel-Walfisz Discrepancy for Cubic Type II Convolutions

Completes Step 2B by lifting `halfOpenCell_conv_sub_zStarModel_bound` to arbitrary axis-aligned
integer boxes in `[-G, G]^3` (matching `t2ShortBox3` and super-box intersections in
`norm_typeII_sw_hb_regime`) and to full norm slices `(D, D + Δ_tot]` (for the `b`-side
replacement error):
1. `zStarModelWeight_le`: polynomial-in-`log D` pointwise upper bound on `zStarModelWeight A0 D`.
2. `short_box_conv_sub_zStarModel_discrepancy`: for every `τ > 0` and `A_Q, A_D : ℕ`,
   `convDeg1Weight A0 - zStarModelWeight A0 D` has discrepancy `<= G^3 / (log D)^A_D` on every
   axis-aligned box inside `[-G, G]^3` and every congruence class `mod M` (`1 <= M <= (log D)^A_Q`).
3. `full_slice_conv_sub_zStarModel_discrepancy`: immediate corollary on the entire slice
   `fundDomainIoc D Δ_tot`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Pointwise Upper Bound on `zStarModelWeight` & Card Bound on `fundDomainIoc` -/

/-- Pointwise polynomial-in-`log D` upper bound on `zStarModelWeight A0 D`. -/
theorem zStarModelWeight_le {τ : ℝ} (hτ0 : 0 < τ) :
    ∃ (C_w D₀ : ℝ), 0 < C_w ∧ 16 ≤ D₀ ∧
      ∀ {D Δ_tot : ℝ}, D₀ ≤ D → 0 ≤ Δ_tot → Δ_tot ≤ D →
        ∀ (A0 : Finset CubicInt),
          (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ)) →
          ∀ γ ∈ fundDomainIoc D Δ_tot,
            0 ≤ zStarModelWeight A0 D γ ∧ zStarModelWeight A0 D γ ≤ C_w * (Real.log D) ^ 16 := by
  obtain ⟨C_h, hCh_pos, hCh⟩ := sum_inv_norm_fundDomainFinset_le
  obtain ⟨c_surv, hcsurv_pos, hcsurv⟩ := idealSurvivalProd_ge_inv_log_pow
  set D₀ : ℝ := Real.exp (10 ^ 4)
  have hD₀16 : 16 ≤ D₀ := by
    have := Real.add_one_le_exp ((10 ^ 4 : ℝ)); dsimp [D₀]; linarith
  refine ⟨(C_h / (2 * τ)) / (gamma0 * c_surv), D₀, by have := gamma0_pos; positivity, hD₀16, ?_⟩
  intro D Δ_tot hD hΔ0 hΔle A0 hA0 γ hγ
  have hD16 : 16 ≤ D := le_trans hD₀16 hD
  have hDpos : 0 < D := by linarith
  have hlogD_ge : (10 ^ 4 : ℝ) ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos _) hD; rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  have hz3 : 3 ≤ zStar D := by
    have hu14 : (10 : ℝ) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hp : (10 : ℝ) ^ (4 : ℕ) ≤ Real.log D := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    refine Nat.le_floor ?_; linarith [Real.add_one_le_exp ((Real.log D) ^ ((1 : ℝ) / 4))]
  have hsurv_ge : c_surv / (Real.log D) ^ 16 ≤ idealSurvivalProd (zStar D) := by
    have h1 := hcsurv (zStar D) hz3
    have hlogz_le : Real.log (zStar D : ℝ) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hz_le : (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
      have := Real.log_le_log (by exact_mod_cast (show 0 < zStar D by omega)) hz_le
      rwa [Real.log_exp] at this
    have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
    have hpow_le : (Real.log (zStar D : ℝ)) ^ (64 : ℝ) ≤ (Real.log D) ^ 16 := by
      calc (Real.log (zStar D : ℝ)) ^ (64 : ℝ)
          ≤ ((Real.log D) ^ ((1 : ℝ) / 4)) ^ (64 : ℝ) := Real.rpow_le_rpow hlogz_pos.le hlogz_le (by norm_num)
        _ = (Real.log D) ^ (((1 : ℝ) / 4) * 64) := (Real.rpow_mul hlogD_pos.le _ _).symm
        _ = (Real.log D) ^ (16 : ℕ) := by rw [show ((1 : ℝ) / 4) * 64 = (16 : ℕ) by norm_num, Real.rpow_natCast]
    exact le_trans (div_le_div_of_nonneg_left hcsurv_pos.le (Real.rpow_pos_of_pos hlogz_pos _) hpow_le) h1
  have hA0_harm : ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤ C_h * Real.log D := by
    have hsub : A0 ⊆ fundDomainFinset D := by
      intro α₀ hα₀
      have ⟨hdom, hle⟩ := hA0 α₀ hα₀
      have hD2τ : 1 ≤ D ^ (2 * τ) := Real.one_le_rpow (by linarith) (by positivity)
      have hna_le : (α₀.norm.natAbs : ℝ) ≤ D := le_trans hle (div_le_self hDpos.le hD2τ)
      have hpos := norm_pos_of_inFundDomain hdom
      have hZ : (α₀.norm.natAbs : ℤ) = α₀.norm := Int.natAbs_of_nonneg hpos.le
      refine mem_fundDomainFinset.mpr ⟨hdom, ?_⟩
      have hR : (α₀.norm.natAbs : ℝ) = (α₀.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hZ]
      linarith
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (hCh (by linarith))
  have hγ_lo : D < (γ.norm : ℝ) := (mem_fundDomainIoc_iff.mp hγ).2.1
  have hconv_nn : 0 ≤ convDensitySum A0 (γ.norm : ℝ) := by
    refine Finset.sum_nonneg fun α₀ hα₀ => ?_
    have ⟨hdom, hle⟩ := hA0 α₀ hα₀
    have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
    have hXα_ge : D ^ (2 * τ) ≤ (γ.norm : ℝ) / (α₀.norm.natAbs : ℝ) := by
      rw [le_div_iff₀ hd0_pos]
      have h1 := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hDpos (2 * τ)).le
      rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1; linarith
    have hlog_pos : 0 < Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ)) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos (2 * τ)) hXα_ge
      rw [Real.log_rpow hDpos] at h1
      linarith [mul_pos (show 0 < 2 * τ by positivity) hlogD_pos]
    positivity
  have hconv_le : convDensitySum A0 (γ.norm : ℝ) ≤ C_h / (2 * τ) := by
    have hpt : ∀ α₀ ∈ A0, 1 / ((α₀.norm.natAbs : ℝ) * Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ))) ≤
        (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := by
      intro α₀ hα₀
      have ⟨hdom, hle⟩ := hA0 α₀ hα₀
      have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
      have hXα_ge : D ^ (2 * τ) ≤ (γ.norm : ℝ) / (α₀.norm.natAbs : ℝ) := by
        rw [le_div_iff₀ hd0_pos]
        have h1 := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hDpos (2 * τ)).le
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1; linarith
      have hlog_ge : 2 * τ * Real.log D ≤ Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos (2 * τ)) hXα_ge
        rwa [Real.log_rpow hDpos] at h1
      have hmul : (α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D) ≤
          (α₀.norm.natAbs : ℝ) * Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hd0_pos.le
      calc 1 / ((α₀.norm.natAbs : ℝ) * Real.log ((γ.norm : ℝ) / (α₀.norm.natAbs : ℝ)))
          ≤ 1 / ((α₀.norm.natAbs : ℝ) * (2 * τ * Real.log D)) := one_div_le_one_div_of_le (by positivity) hmul
        _ = (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := by ring
    calc convDensitySum A0 (γ.norm : ℝ)
        ≤ ∑ α₀ ∈ A0, (1 / (2 * τ * Real.log D)) * (1 / (α₀.norm.natAbs : ℝ)) := Finset.sum_le_sum hpt
      _ = (1 / (2 * τ * Real.log D)) * ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (2 * τ * Real.log D)) * (C_h * Real.log D) := mul_le_mul_of_nonneg_left hA0_harm (by positivity)
      _ = C_h / (2 * τ) := by field_simp [hτ0.ne', hlogD_pos.ne']
  unfold zStarModelWeight
  split_ifs
  · have hden_pos : 0 < gamma0 * idealSurvivalProd (zStar D) := mul_pos gamma0_pos (idealSurvivalProd_pos _)
    have hden_ge : gamma0 * (c_surv / (Real.log D) ^ 16) ≤ gamma0 * idealSurvivalProd (zStar D) :=
      mul_le_mul_of_nonneg_left hsurv_ge gamma0_pos.le
    refine ⟨div_nonneg hconv_nn hden_pos.le, ?_⟩
    calc convDensitySum A0 (γ.norm : ℝ) / (gamma0 * idealSurvivalProd (zStar D))
        ≤ (C_h / (2 * τ)) / (gamma0 * (c_surv / (Real.log D) ^ 16)) :=
          div_le_div₀ (by positivity) hconv_le (by have := gamma0_pos; positivity) hden_ge
      _ = (C_h / (2 * τ)) / (gamma0 * c_surv) * (Real.log D) ^ 16 := by
          field_simp [gamma0_pos.ne', hcsurv_pos.ne', (pow_pos hlogD_pos 16).ne']
  · exact ⟨le_rfl, by have := gamma0_pos; positivity⟩

private lemma card_fundDomainIoc_le :
    ∃ C_fd > 0, ∀ {D Δ : ℝ}, 1 ≤ D → 0 ≤ Δ → Δ ≤ D → ((fundDomainIoc D Δ).card : ℝ) ≤ C_fd * D := by
  obtain ⟨C_I, hCI_pos, hCI⟩ := typeI_ideal_count_B_all
  refine ⟨2 * (gamma0 + C_I), by have := gamma0_pos; positivity, fun {D} {Δ} hD hΔ0 hΔle => ?_⟩
  have hsub : fundDomainIoc D Δ ⊆ fundDomainFinset (2 * D) := by
    intro z hz
    have ⟨hdom, _, hhi⟩ := mem_fundDomainIoc_iff.mp hz
    exact mem_fundDomainFinset.mpr ⟨hdom, by linarith⟩
  have h1 := hCI 1 one_ne_zero (2 * D) (by linarith)
  have hfilt : (fundDomainFinset (2 * D)).filter (fun z => (1 : CubicInt) ∣ z) = fundDomainFinset (2 * D) := by
    ext z; simp
  have hnorm1 : ((1 : CubicInt).norm.natAbs : ℝ) = 1 := by simp [CubicInt.norm_one]
  rw [hfilt, hnorm1, div_one, div_one] at h1
  have hle := (abs_sub_le_iff.mp h1).1
  have h2D23 : (2 * D) ^ ((2 : ℝ) / 3) ≤ 2 * D := by
    calc (2 * D) ^ ((2 : ℝ) / 3) ≤ (2 * D) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 2 * D := Real.rpow_one _
  have hcard_le : ((fundDomainIoc D Δ).card : ℝ) ≤ ((fundDomainFinset (2 * D)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := mul_le_mul_of_nonneg_left h2D23 hCI_pos.le
  linarith

/-! ## Section 2: Master Short-Box & Full-Slice Discrepancy Theorems -/

private lemma ceil_add_two_le_four_mul {x : ℝ} (hx : 1 ≤ x) :
    ((⌈x⌉₊ + 2 : ℕ) : ℝ) ≤ 4 * x := by
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [Nat.cast_add]; norm_num; linarith

set_option maxHeartbeats 1200000 in
/-- **Master Short-Box Discrepancy Theorem for Cubic Type II Convolutions**:
    For every `τ > 0` and target log-power exponents `A_Q, A_D : ℕ`, there exists `D₀ >= 16` such
    that for all `D >= D₀`, `0 <= Δ_tot <= D`, `G >= 1` comparable to `D^(1/3)`, every admissible
    `A0`, every axis-aligned integer box `[x₁, x₂) × [y₁, y₂) × [z₁, z₂)`, every `1 <= M <= (log D)^A_Q`,
    and every `r ∈ cubicResidueFinset M`,
      `|∑_{γ ∈ fundDomainIoc D Δ_tot, γ ∈ Box ∩ [-G,G]^3, γ ≡ r (mod M)} (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| <= G^3 / (log D)^A_D`. -/
theorem short_box_conv_sub_zStarModel_discrepancy
    {τ : ℝ} (hτ0 : 0 < τ) (A_Q A_D : ℕ) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧
      ∀ {D Δ_tot : ℝ} {G : ℕ},
        D₀ ≤ D → 0 ≤ Δ_tot → Δ_tot ≤ D →
        1 ≤ G → D ^ ((1 : ℝ) / 3) ≤ 10 * (G : ℝ) → (G : ℝ) ≤ 10 * D ^ ((1 : ℝ) / 3) →
        ∀ (A0 : Finset CubicInt),
          (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) ∧ zStarRoughPred D α₀) →
          (∀ γ ∈ fundDomainIoc D Δ_tot, convDeg1Weight A0 γ ≤ 1) →
          ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ),
          ∀ {M : ℕ}, 1 ≤ M → (M : ℝ) ≤ (Real.log D) ^ A_Q →
          ∀ {r : CubicInt}, r ∈ cubicResidueFinset M →
            |∑ γ ∈ (fundDomainIoc D Δ_tot).filter (fun γ =>
                inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ r),
                (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
              (G : ℝ) ^ 3 / (Real.log D) ^ A_D := by
  set M_uv : ℕ := A_D + 25
  set M_N : ℕ := 3 * M_uv + 25
  set D_exp : ℕ := 6 * M_uv + 80
  obtain ⟨C_cell, D_cell, hCcell_pos, hDcell_16, hcell⟩ :=
    halfOpenCell_conv_sub_zStarModel_bound hτ0 A_Q D_exp
  obtain ⟨C_w, D_w, hCw_pos, hDw_16, hzw⟩ := zStarModelWeight_le hτ0
  obtain ⟨C_fd, hCfd_pos, hCfd⟩ := card_fundDomainIoc_le
  obtain ⟨C_lip, hClip_pos, hClip⟩ := minkowskiInv_lipschitz
  -- Asymptotic thresholds for `D`:
  -- 1. `(log D)^A_Q < zStar D` (for non-coprime residue vanishing)
  have hlim_z : Tendsto (fun D : ℝ => (Real.log D) ^ A_Q / Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (4 * A_Q) / Real.exp t) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * A_Q)).congr fun t => by
        rw [Real.exp_neg, div_eq_mul_inv]
    refine (h1.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with D hD
    have hlog_nn : 0 ≤ Real.log D := by
      have := Real.log_le_log (Real.exp_pos 1) hD; rw [Real.log_exp] at this; linarith
    dsimp only [Function.comp]
    rw [← Real.rpow_natCast ((Real.log D) ^ ((1 : ℝ) / 4)) (4 * A_Q), ← Real.rpow_mul hlog_nn,
      show ((1 : ℝ) / 4) * ((4 * A_Q : ℕ) : ℝ) = (A_Q : ℝ) by push_cast; ring, Real.rpow_natCast]
  -- 2. `zStar D < D^(2*τ)` (so `p < zStar D` cannot equal a degree-1 prime of norm `> D^(2*τ)`).
  have hlim_z2 : Tendsto (fun D : ℝ => Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) / D ^ (2 * τ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.exp ((-τ) * u)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hτ0) tendsto_id)
    have h1' : Tendsto (fun u : ℝ => Real.exp (-(τ * u))) atTop (nhds 0) :=
      h1.congr fun u => by ring_nf
    refine squeeze_zero' ?_ ?_ (h1'.comp Real.tendsto_log_atTop)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
      have : 0 < D := by linarith
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (Real.exp ((1 / τ) ^ (4 : ℕ) + 1))] with D hD
      have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
      have hu : (1 / τ) ^ (4 : ℕ) + 1 ≤ Real.log D := by
        have := Real.log_le_log (Real.exp_pos _) hD; rwa [Real.log_exp] at this
      set u := Real.log D
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
      have hu14 : u ^ ((1 : ℝ) / 4) ≤ τ * u := by
        have h1 : (1 / τ) ≤ u ^ ((1 : ℝ) / 4) := by
          have hp : (1 / τ) ^ (4 : ℕ) ≤ u := by linarith
          have hpow := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast (1 / τ) 4, ← Real.rpow_mul (by positivity)] at hpow
          norm_num at hpow; simpa [one_div] using hpow
        have h2 : (1 / τ) ^ (3 : ℕ) ≤ (u ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h1 3
        have h3 : (u ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) = u ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
        -- Wait: `1/τ <= u^(3/4)` since `1 <= u^(1/4)` (from `u >= 1`), so `u^(1/4) <= τ * u`!
        have hu1 : 1 ≤ u := by
          have : 0 ≤ (1 / τ) ^ (4 : ℕ) := by positivity
          linarith
        have h4 : (1 / τ) ≤ u ^ ((3 : ℝ) / 4) :=
          le_trans h1 (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu_pos.le ((1 : ℝ) / 4))
        rw [← Real.rpow_add hu_pos, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul hτ0.le
        rw [← mul_assoc, mul_one_div_cancel hτ0.ne', one_mul] at hmul2
        exact hmul2
      dsimp only [Function.comp]
      rw [Real.rpow_def_of_pos hDpos, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
  -- 3. Large enough `log D` so all constant factors are absorbed into `1 / (log D)^8`.
  have hlim_L : Tendsto (fun D : ℝ => (10 ^ 9 * (C_cell * (1 + C_fd) + (1 + C_w) * (C_lip + 1))) /
      Real.log D) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  -- 4. Large enough `D^(1/3) >= (log D)^M_uv` (so `ρ >= 1`, making `4*ρ + 2 <= 6*ρ`).
  have hlim_D13 : Tendsto (fun D : ℝ => (Real.log D) ^ M_uv / D ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M_uv).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3) Real.tendsto_log_atTop)
    have hmul := h0.const_mul ((3 : ℝ) ^ M_uv)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with D hD
    have hDpos : 0 < D := by linarith
    dsimp only [Function.comp]
    rw [← mul_assoc, ← mul_pow, show (3 : ℝ) * (1 / 3 * Real.log D) = Real.log D by ring,
      Real.rpow_def_of_pos hDpos, Real.exp_neg, ← div_eq_mul_inv]
    congr 2; ring
  obtain ⟨D1, hD1⟩ := (Metric.tendsto_atTop.mp hlim_z) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨D2, hD2⟩ := (Metric.tendsto_atTop.mp hlim_z2) (1 / 2 : ℝ) (by norm_num)
  obtain ⟨D3, hD3⟩ := (Metric.tendsto_atTop.mp hlim_L) 1 zero_lt_one
  obtain ⟨D4, hD4⟩ := (Metric.tendsto_atTop.mp hlim_D13) 1 zero_lt_one
  set D₀ : ℝ := max (max (max D_cell D_w) (max D1 D2)) (max (max D3 D4) (Real.exp (10 ^ 4)))
  have hD₀16 : 16 ≤ D₀ := le_trans hDcell_16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨D₀, hD₀16, ?_⟩
  intro D Δ_tot G hD hΔ0 hΔle hG1 hD13_le hG_le A0 hA0 hg_le1 x₁ x₂ y₁ y₂ z₁ z₂ M hM hM_le r hr
  have hD_cell : D_cell ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_w : D_w ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD))
  have hD_1 : D1 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_2 : D2 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD))
  have hD_3 : D3 ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD))
  have hD_4 : D4 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD))
  have hD_exp4 : Real.exp (10 ^ 4) ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
  have hDpos : 0 < D := by linarith [le_trans hD₀16 hD]
  have hD13_pos : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hDpos _
  set L : ℝ := Real.log D
  have hL_ge : (10 ^ 4 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hD_exp4; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hD_le_1000G3 : D ≤ 1000 * (G : ℝ) ^ 3 := by
    have hcube : (D ^ ((1 : ℝ) / 3)) ^ 3 = D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
    have h3 := pow_le_pow_left₀ hD13_pos.le hD13_le 3
    rw [hcube, mul_pow] at h3; norm_num at h3; linarith
  -- Verify `M < zStar D` and `(zStar D : ℝ) < D^(2*τ)`.
  have hM_lt_z : M < zStar D := by
    have h1 := hD1 D hD_1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : L ^ A_Q < (1 / 2) * Real.exp (L ^ ((1 : ℝ) / 4)) := (div_lt_iff₀ (Real.exp_pos _)).mp h1
    have hu14 : (10 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
      have hp : (10 : ℝ) ^ (4 : ℕ) ≤ L := by norm_num; linarith
      have := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this; exact this
    have hexp4 : 4 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := by linarith [Real.add_one_le_exp (L ^ ((1 : ℝ) / 4))]
    have hfl : Real.exp (L ^ ((1 : ℝ) / 4)) - 1 < (zStar D : ℝ) := by
      unfold zStar; linarith [Nat.lt_floor_add_one (Real.exp (L ^ ((1 : ℝ) / 4)))]
    have hlt : (M : ℝ) < (zStar D : ℝ) := by linarith
    exact_mod_cast hlt
  have hz_lt_D2τ : (zStar D : ℝ) < D ^ (2 * τ) := by
    have h1 := hD2 D hD_2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : Real.exp (L ^ ((1 : ℝ) / 4)) < (1 / 2) * D ^ (2 * τ) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hDpos (2 * τ))).mp h1
    have hfl : (zStar D : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
    have hpos : 0 < D ^ (2 * τ) := Real.rpow_pos_of_pos hDpos (2 * τ)
    linarith
  -- Trivial case 1: `Δ_tot = 0` (`fundDomainIoc D 0 = ∅`).
  by_cases hΔ_zero : Δ_tot = 0
  · subst hΔ_zero
    have hemp : (fundDomainIoc D 0).filter (fun γ =>
        inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro γ hγ
      have h1 := mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ).1
      linarith
    rw [hemp, Finset.sum_empty, abs_zero]; positivity
  have hΔ_pos : 0 < Δ_tot := lt_of_le_of_ne hΔ0 (Ne.symm hΔ_zero)
  -- Trivial case 2: `r ∉ cubicUnitResidues M` (every term in the sum is identically `0`!).
  by_cases hr_unit : r ∈ cubicUnitResidues M
  · -- Main case: `r ∈ cubicUnitResidues M`.
    -- Fold `vec3InfNorm (cubicToVec3 γ) ≤ G` into the axis-aligned box `[bx₁, bx₂) × [by₁, by₂) × [bz₁, bz₂)`.
    set bx₁ : ℤ := max x₁ (-(G : ℤ)); set bx₂ : ℤ := min x₂ ((G : ℤ) + 1)
    set by₁ : ℤ := max y₁ (-(G : ℤ)); set by₂ : ℤ := min y₂ ((G : ℤ) + 1)
    set bz₁ : ℤ := max z₁ (-(G : ℤ)); set bz₂ : ℤ := min z₂ ((G : ℤ) + 1)
    have hbox_iff : ∀ γ : CubicInt,
        (inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G) ↔
        inIntBox bx₁ bx₂ by₁ by₂ bz₁ bz₂ γ := by
      intro γ
      unfold inIntBox vec3InfNorm cubicToVec3
      dsimp only [bx₁, bx₂, by₁, by₂, bz₁, bz₂]
      constructor
      · rintro ⟨⟨ha1, ha2, hb1, hb2, hc1, hc2⟩, hinf⟩
        have haG : γ.a.natAbs ≤ G := le_trans (le_max_left _ _) hinf
        have hbG : γ.b.natAbs ≤ G := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinf
        have hcG : γ.c.natAbs ≤ G := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinf
        refine ⟨max_le ha1 (by omega), lt_min ha2 (by omega), max_le hb1 (by omega),
          lt_min hb2 (by omega), max_le hc1 (by omega), lt_min hc2 (by omega)⟩
      · rintro ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
        have h1 := le_of_max_le_left ha1; have h2 := le_of_max_le_right ha1
        have h3 := lt_of_lt_of_le ha2 (min_le_left _ _); have h4 := lt_of_lt_of_le ha2 (min_le_right _ _)
        have h5 := le_of_max_le_left hb1; have h6 := le_of_max_le_right hb1
        have h7 := lt_of_lt_of_le hb2 (min_le_left _ _); have h8 := lt_of_lt_of_le hb2 (min_le_right _ _)
        have h9 := le_of_max_le_left hc1; have h10 := le_of_max_le_right hc1
        have h11 := lt_of_lt_of_le hc2 (min_le_left _ _); have h12 := lt_of_lt_of_le hc2 (min_le_right _ _)
        exact ⟨⟨h1, h3, h5, h7, h9, h11⟩, max_le (by omega) (max_le (by omega) (by omega))⟩
    set S_tgt := (fundDomainIoc D Δ_tot).filter (fun γ =>
      inIntBox bx₁ bx₂ by₁ by₂ bz₁ bz₂ γ ∧ cubicCongr M γ r)
    have htgt_eq : (fundDomainIoc D Δ_tot).filter (fun γ =>
        inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ r) = S_tgt := by
      ext γ; simp only [S_tgt, Finset.mem_filter]; constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, (hbox_iff γ).mp ⟨h2, h3⟩, h4⟩
      · rintro ⟨h1, h2, h3⟩; have ⟨ha, hb⟩ := (hbox_iff γ).mpr h2; exact ⟨h1, ha, hb, h3⟩
    rw [htgt_eq]
    -- Partition `(D, D + Δ_tot] × [0, 1) × [0, 1)` into `R_N * R_uv * R_uv` half-open cells.
    set R_uv : ℕ := ⌈L ^ M_uv⌉₊ + 2
    set R_N : ℕ := ⌈L ^ M_N⌉₊ + 2
    have hRuv_ge2 : 2 ≤ R_uv := by omega
    have hRN_ge2 : 2 ≤ R_N := by omega
    have hRuv_pos : (0 : ℝ) < (R_uv : ℝ) := by exact_mod_cast (show 0 < R_uv by omega)
    have hRN_pos : (0 : ℝ) < (R_N : ℝ) := by exact_mod_cast (show 0 < R_N by omega)
    have hRuv_ge : L ^ M_uv ≤ (R_uv : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_add_right _ 2)
    have hRN_ge : L ^ M_N ≤ (R_N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_add_right _ 2)
    have hRuv_le : (R_uv : ℝ) ≤ 4 * L ^ M_uv := ceil_add_two_le_four_mul (one_le_pow₀ hL_ge1)
    have hRN_le : (R_N : ℝ) ≤ 4 * L ^ M_N := ceil_add_two_le_four_mul (one_le_pow₀ hL_ge1)
    set δ_D : ℝ := Δ_tot / (R_N : ℝ)
    have hδD_pos : 0 < δ_D := div_pos hΔ_pos hRN_pos
    set ρ : ℝ := C_lip * D ^ ((1 : ℝ) / 3) * (1 / (R_N : ℝ) + 2 / (R_uv : ℝ))
    have hρ_pos : 0 < ρ := by positivity
    -- Index set of all tiny cells.
    set Idx := (Finset.range R_N ×ˢ Finset.range R_uv) ×ˢ Finset.range R_uv
    let cellAt : ((ℕ × ℕ) × ℕ) → Finset CubicInt := fun idx =>
      (halfOpenCell (D + (idx.1.1 : ℝ) * δ_D) δ_D
        ((idx.1.2 : ℝ) / (R_uv : ℝ)) (((idx.1.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ))
        ((idx.2 : ℝ) / (R_uv : ℝ)) (((idx.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ))).filter (fun γ => cubicCongr M γ r)
    let anchorAt : ((ℕ × ℕ) × ℕ) → ℝ × ℝ × ℝ := fun idx =>
      minkowskiInv (D + (idx.1.1 : ℝ) * δ_D) ((idx.1.2 : ℝ) / (R_uv : ℝ)) ((idx.2 : ℝ) / (R_uv : ℝ))
    let isIntCell : ((ℕ × ℕ) × ℕ) → Prop := fun idx =>
      let p := anchorAt idx
      (bx₁ : ℝ) + ρ < p.1 ∧ p.1 < (bx₂ : ℝ) - ρ ∧
      (by₁ : ℝ) + ρ < p.2.1 ∧ p.2.1 < (by₂ : ℝ) - ρ ∧
      (bz₁ : ℝ) + ρ < p.2.2 ∧ p.2.2 < (bz₂ : ℝ) - ρ
    let isExtCell : ((ℕ × ℕ) × ℕ) → Prop := fun idx =>
      let p := anchorAt idx
      p.1 < (bx₁ : ℝ) - ρ ∨ (bx₂ : ℝ) + ρ < p.1 ∨
      p.2.1 < (by₁ : ℝ) - ρ ∨ (by₂ : ℝ) + ρ < p.2.1 ∨
      p.2.2 < (bz₁ : ℝ) - ρ ∨ (bz₂ : ℝ) + ρ < p.2.2
    -- Every `γ ∈ cellAt idx` is within `ρ` of `anchorAt idx` in all 3 coordinates.
    have hcell_lip : ∀ idx ∈ Idx, ∀ γ ∈ cellAt idx,
        |(γ.a : ℝ) - (anchorAt idx).1| ≤ ρ ∧
        |(γ.b : ℝ) - (anchorAt idx).2.1| ≤ ρ ∧
        |(γ.c : ℝ) - (anchorAt idx).2.2| ≤ ρ := by
      intro idx hidx γ hγ
      have hidx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).1).1
      have hidx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).1).2
      have hidx3 := Finset.mem_range.mp (Finset.mem_product.mp hidx).2
      have ⟨hioc, hua, hub, hvc, hvd⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1
      have ⟨hdom, hNlo, hNhi⟩ := mem_fundDomainIoc_iff.mp hioc
      have hinv := cubic_eq_minkowskiInv hdom
      have hD1 : D ≤ D + (idx.1.1 : ℝ) * δ_D :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδD_pos.le)
      have hD2 : D + (idx.1.1 : ℝ) * δ_D + δ_D ≤ 2 * D := by
        have hlt : ((idx.1.1 + 1 : ℕ) : ℝ) ≤ (R_N : ℝ) := by exact_mod_cast hidx1
        have h1 : ((idx.1.1 + 1 : ℕ) : ℝ) * δ_D ≤ Δ_tot := by
          dsimp only [δ_D]
          calc ((idx.1.1 + 1 : ℕ) : ℝ) * (Δ_tot / (R_N : ℝ))
              ≤ (R_N : ℝ) * (Δ_tot / (R_N : ℝ)) := mul_le_mul_of_nonneg_right hlt (div_nonneg hΔ0 hRN_pos.le)
            _ = Δ_tot := mul_div_cancel₀ _ hRN_pos.ne'
        push_cast at h1; linarith
      have hu_mem := torusU_mem_Ico_of_inFundDomain hdom
      have hv_mem := torusVFrac_mem_Ico γ
      have hlip := hClip (u₂ := (idx.1.2 : ℝ) / (R_uv : ℝ)) (v₂ := (idx.2 : ℝ) / (R_uv : ℝ))
        hDpos (by linarith : D ≤ (γ.norm : ℝ)) (by linarith) hD1 (by linarith)
        hu_mem.1 hu_mem.2.le (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hidx2.le) hRuv_pos.le)
        hv_mem.1 hv_mem.2.le (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hidx3.le) hRuv_pos.le)
      have hdN : |(γ.norm : ℝ) - (D + (idx.1.1 : ℝ) * δ_D)| / D ≤ 1 / (R_N : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        calc ((γ.norm : ℝ) - (D + (idx.1.1 : ℝ) * δ_D)) / D ≤ δ_D / D := div_le_div_of_nonneg_right (by linarith) hDpos.le
          _ = (Δ_tot / D) / (R_N : ℝ) := by dsimp only [δ_D]; ring
          _ ≤ 1 / (R_N : ℝ) := div_le_div_of_nonneg_right ((div_le_one hDpos).mpr hΔle) hRN_pos.le
      have hdu : |torusU γ - (idx.1.2 : ℝ) / (R_uv : ℝ)| ≤ 1 / (R_uv : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have hstep : ((idx.1.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ) - (idx.1.2 : ℝ) / (R_uv : ℝ) = 1 / (R_uv : ℝ) := by
          push_cast; ring
        linarith
      have hdv : |torusVFrac γ - (idx.2 : ℝ) / (R_uv : ℝ)| ≤ 1 / (R_uv : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have hstep : ((idx.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ) - (idx.2 : ℝ) / (R_uv : ℝ) = 1 / (R_uv : ℝ) := by
          push_cast; ring
        linarith
      have hdist_le : C_lip * D ^ ((1 : ℝ) / 3) *
          (|(γ.norm : ℝ) - (D + (idx.1.1 : ℝ) * δ_D)| / D +
            |torusU γ - (idx.1.2 : ℝ) / (R_uv : ℝ)| +
            |torusVFrac γ - (idx.2 : ℝ) / (R_uv : ℝ)|) ≤ ρ := by
        dsimp only [ρ]
        have h2uv : 1 / (R_uv : ℝ) + 1 / (R_uv : ℝ) = 2 / (R_uv : ℝ) := by ring
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ha_eq : (γ.a : ℝ) = (minkowskiInv (γ.norm : ℝ) (torusU γ) (torusVFrac γ)).1 := congrArg Prod.fst hinv
      have hb_eq : (γ.b : ℝ) = (minkowskiInv (γ.norm : ℝ) (torusU γ) (torusVFrac γ)).2.1 := congrArg (fun t => t.2.1) hinv
      have hc_eq : (γ.c : ℝ) = (minkowskiInv (γ.norm : ℝ) (torusU γ) (torusVFrac γ)).2.2 := congrArg (fun t => t.2.2) hinv
      rw [ha_eq, hb_eq, hc_eq]
      exact ⟨le_trans hlip.1 hdist_le, le_trans hlip.2.1 hdist_le, le_trans hlip.2.2 hdist_le⟩
    -- Partition `fundDomainIoc D Δ_tot` (filtered by `cubicCongr M · r`) into pairwise-disjoint `cellAt idx`.
    have hdisj : (Idx : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint cellAt := by
      intro i1 _ i2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro γ h1 h2
      have ⟨hioc1, hu1a, hu1b, hv1a, hv1b⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have ⟨hioc2, hu2a, hu2b, hv2a, hv2b⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have ⟨_, hN1a, hN1b⟩ := mem_fundDomainIoc_iff.mp hioc1
      have ⟨_, hN2a, hN2b⟩ := mem_fundDomainIoc_iff.mp hioc2
      have heq_step : ∀ {a b : ℕ} {x h : ℝ}, 0 < h →
          (a : ℝ) * h ≤ x → x < ((a + 1 : ℕ) : ℝ) * h →
          (b : ℝ) * h ≤ x → x < ((b + 1 : ℕ) : ℝ) * h → a = b := by
        intro a b x h hh ha1 ha2 hb1 hb2
        have h1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right (by linarith) hh.le
        have h2 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right (by linarith) hh.le
        have h1' : a < b + 1 := by exact_mod_cast h1
        have h2' : b < a + 1 := by exact_mod_cast h2
        omega
      have heq_ioc : ∀ {a b : ℕ} {x h : ℝ}, 0 < h →
          (a : ℝ) * h < x → x ≤ ((a + 1 : ℕ) : ℝ) * h →
          (b : ℝ) * h < x → x ≤ ((b + 1 : ℕ) : ℝ) * h → a = b := by
        intro a b x h hh ha1 ha2 hb1 hb2
        have h1 : (a : ℝ) < ((b + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right (by linarith) hh.le
        have h2 : (b : ℝ) < ((a + 1 : ℕ) : ℝ) := lt_of_mul_lt_mul_right (by linarith) hh.le
        have h1' : a < b + 1 := by exact_mod_cast h1
        have h2' : b < a + 1 := by exact_mod_cast h2
        omega
      have e1 : i1.1.1 = i2.1.1 := heq_ioc hδD_pos (x := (γ.norm : ℝ) - D)
        (by linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      have e2 : i1.1.2 = i2.1.2 := heq_step (inv_pos.mpr hRuv_pos) (x := torusU γ)
        (by simpa [div_eq_mul_inv] using hu1a) (by simpa [div_eq_mul_inv] using hu1b)
        (by simpa [div_eq_mul_inv] using hu2a) (by simpa [div_eq_mul_inv] using hu2b)
      have e3 : i1.2 = i2.2 := heq_step (inv_pos.mpr hRuv_pos) (x := torusVFrac γ)
        (by simpa [div_eq_mul_inv] using hv1a) (by simpa [div_eq_mul_inv] using hv1b)
        (by simpa [div_eq_mul_inv] using hv2a) (by simpa [div_eq_mul_inv] using hv2b)
      exact hne (Prod.ext (Prod.ext e1 e2) e3)
    have hcov : (fundDomainIoc D Δ_tot).filter (fun γ => cubicCongr M γ r) = Idx.biUnion cellAt := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_biUnion, cellAt, halfOpenCell, mem_fundDomainIoc_iff]
      constructor
      · rintro ⟨⟨hdom, hNlo, hNhi⟩, hcM⟩
        set j : ℕ := ⌈((γ.norm : ℝ) - D) / δ_D⌉₊ - 1
        have hratio_pos : 0 < ((γ.norm : ℝ) - D) / δ_D := div_pos (by linarith) hδD_pos
        have hratio_le : ((γ.norm : ℝ) - D) / δ_D ≤ (R_N : ℝ) := by
          dsimp only [δ_D]; rw [div_div_eq_mul_div, div_le_iff₀ hΔ_pos]
          have hsub : (γ.norm : ℝ) - D ≤ Δ_tot := by linarith
          calc ((γ.norm : ℝ) - D) * (R_N : ℝ) ≤ Δ_tot * (R_N : ℝ) := mul_le_mul_of_nonneg_right hsub hRN_pos.le
            _ = (R_N : ℝ) * Δ_tot := mul_comm _ _
        have hceil_ge1 : 1 ≤ ⌈((γ.norm : ℝ) - D) / δ_D⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
        have hceil_le : ⌈((γ.norm : ℝ) - D) / δ_D⌉₊ ≤ R_N := Nat.ceil_le.mpr hratio_le
        have hj_lt : j < R_N := by omega
        have hj_lo : (j : ℝ) * δ_D < (γ.norm : ℝ) - D := by
          have h1 : (j : ℝ) < ((γ.norm : ℝ) - D) / δ_D := by
            by_cases hj0 : j = 0
            · rw [hj0, Nat.cast_zero]; exact hratio_pos
            · have hlt : j < ⌈((γ.norm : ℝ) - D) / δ_D⌉₊ := by omega
              exact (Nat.lt_ceil).mp hlt
          exact (lt_div_iff₀ hδD_pos).mp h1
        have hj_hi : (γ.norm : ℝ) - D ≤ ((j + 1 : ℕ) : ℝ) * δ_D := by
          have heq : j + 1 = ⌈((γ.norm : ℝ) - D) / δ_D⌉₊ := by omega
          rw [heq]; exact (div_le_iff₀ hδD_pos).mp (Nat.le_ceil _)
        set l : ℕ := ⌊torusU γ * (R_uv : ℝ)⌋₊
        set m : ℕ := ⌊torusVFrac γ * (R_uv : ℝ)⌋₊
        have hu_mem := torusU_mem_Ico_of_inFundDomain hdom
        have hv_mem := torusVFrac_mem_Ico γ
        have hl_lt : l < R_uv := Nat.floor_lt' (by omega) |>.mpr (by
          have := mul_lt_mul_of_pos_right hu_mem.2 hRuv_pos; simpa using this)
        have hm_lt : m < R_uv := Nat.floor_lt' (by omega) |>.mpr (by
          have := mul_lt_mul_of_pos_right hv_mem.2 hRuv_pos; simpa using this)
        refine ⟨((j, l), m), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt,
          Finset.mem_range.mpr hl_lt⟩, Finset.mem_range.mpr hm_lt⟩, ⟨⟨hdom, by linarith, by push_cast at hj_hi; linarith⟩,
          (div_le_iff₀ hRuv_pos).mpr (Nat.floor_le (mul_nonneg hu_mem.1 hRuv_pos.le)),
          (lt_div_iff₀ hRuv_pos).mpr (by push_cast; exact Nat.lt_floor_add_one _),
          (div_le_iff₀ hRuv_pos).mpr (Nat.floor_le (mul_nonneg hv_mem.1 hRuv_pos.le)),
          (lt_div_iff₀ hRuv_pos).mpr (by push_cast; exact Nat.lt_floor_add_one _)⟩, hcM⟩
      · rintro ⟨idx, hidx, ⟨⟨hdom, hNlo, hNhi⟩, _⟩, hcM⟩
        have hidx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).1).1
        have hlt : ((idx.1.1 + 1 : ℕ) : ℝ) ≤ (R_N : ℝ) := by exact_mod_cast hidx1
        have h1 : ((idx.1.1 + 1 : ℕ) : ℝ) * δ_D ≤ Δ_tot := by
          dsimp only [δ_D]
          calc ((idx.1.1 + 1 : ℕ) : ℝ) * (Δ_tot / (R_N : ℝ))
              ≤ (R_N : ℝ) * (Δ_tot / (R_N : ℝ)) := mul_le_mul_of_nonneg_right hlt (div_nonneg hΔ0 hRN_pos.le)
            _ = Δ_tot := mul_div_cancel₀ _ hRN_pos.ne'
        push_cast at h1
        exact ⟨⟨hdom, by linarith [mul_nonneg (Nat.cast_nonneg idx.1.1) hδD_pos.le], by linarith⟩, hcM⟩
    -- Split `S_tgt` into interior cells and boundary points.
    set IdxInt := Idx.filter isIntCell
    set S_int := IdxInt.biUnion cellAt
    have hSint_sub : S_int ⊆ S_tgt := by
      intro γ hγ
      obtain ⟨idx, hidx, hγc⟩ := Finset.mem_biUnion.mp hγ
      have ⟨hidxI, hint⟩ := Finset.mem_filter.mp hidx
      have ⟨ha, hb, hc⟩ := hcell_lip idx hidxI γ hγc
      have hγ_all : γ ∈ (fundDomainIoc D Δ_tot).filter (fun γ => cubicCongr M γ r) :=
        hcov ▸ Finset.mem_biUnion.mpr ⟨idx, hidxI, hγc⟩
      have ⟨hioc, hcM⟩ := Finset.mem_filter.mp hγ_all
      refine Finset.mem_filter.mpr ⟨hioc, ?_, hcM⟩
      dsimp only [isIntCell] at hint
      have ha' := abs_sub_le_iff.mp ha
      have hb' := abs_sub_le_iff.mp hb
      have hc' := abs_sub_le_iff.mp hc
      refine ⟨by exact_mod_cast (show (bx₁ : ℝ) < (γ.a : ℝ) by linarith).le,
              by exact_mod_cast (show (γ.a : ℝ) < (bx₂ : ℝ) by linarith),
              by exact_mod_cast (show (by₁ : ℝ) < (γ.b : ℝ) by linarith).le,
              by exact_mod_cast (show (γ.b : ℝ) < (by₂ : ℝ) by linarith),
              by exact_mod_cast (show (bz₁ : ℝ) < (γ.c : ℝ) by linarith).le,
              by exact_mod_cast (show (γ.c : ℝ) < (bz₂ : ℝ) by linarith)⟩
    set S_bdy := S_tgt \ S_int
    have hsum_split :
        (∑ γ ∈ S_tgt, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) =
        (∑ idx ∈ IdxInt, ∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) +
        (∑ γ ∈ S_bdy, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) := by
      have h1 := Finset.sum_sdiff hSint_sub (f := fun γ => convDeg1Weight A0 γ - zStarModelWeight A0 D γ)
      have h2 : ∑ γ ∈ S_int, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) =
          ∑ idx ∈ IdxInt, ∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) :=
        Finset.sum_biUnion (hdisj.subset (Finset.filter_subset _ _))
      linarith
    -- Bound 1: Sum over all interior cells using `halfOpenCell_conv_sub_zStarModel_bound`.
    have hInt_bd : |∑ idx ∈ IdxInt, ∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
        (1 / 2) * ((G : ℝ) ^ 3 / L ^ A_D) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hcell_bd : ∀ idx ∈ IdxInt,
          |∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
          C_cell * (D / L ^ D_exp + δ_D ^ 2 / (D * L) +
            (δ_D / D) * L ^ 17 * (((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card : ℝ)) := by
        intro idx hidx
        have hidxI := (Finset.mem_filter.mp hidx).1
        have hidx1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidxI).1).1
        have hidx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hidxI).1).2
        have hidx3 := Finset.mem_range.mp (Finset.mem_product.mp hidxI).2
        have hD'hi : D + (idx.1.1 : ℝ) * δ_D + δ_D ≤ D + Δ_tot := by
          have hlt : ((idx.1.1 + 1 : ℕ) : ℝ) ≤ (R_N : ℝ) := by exact_mod_cast hidx1
          have h1 : ((idx.1.1 + 1 : ℕ) : ℝ) * δ_D ≤ Δ_tot := by
            dsimp only [δ_D]
            calc ((idx.1.1 + 1 : ℕ) : ℝ) * (Δ_tot / (R_N : ℝ))
                ≤ (R_N : ℝ) * (Δ_tot / (R_N : ℝ)) := mul_le_mul_of_nonneg_right hlt (div_nonneg hΔ0 hRN_pos.le)
              _ = Δ_tot := mul_div_cancel₀ _ hRN_pos.ne'
          push_cast at h1; linarith
        have hstep_le : (1 : ℝ) / (R_uv : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hRuv_ge2)
        have hidx2_le : ((idx.1.2 + 1 : ℕ) : ℝ) ≤ (R_uv : ℝ) := by exact_mod_cast hidx2
        have hidx3_le : ((idx.2 + 1 : ℕ) : ℝ) ≤ (R_uv : ℝ) := by exact_mod_cast hidx3
        have hsub2 : ((idx.1.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ) - (idx.1.2 : ℝ) / (R_uv : ℝ) ≤ 1 / 2 := by
          rw [← sub_div]; have : ((idx.1.2 + 1 : ℕ) : ℝ) - (idx.1.2 : ℝ) = 1 := by push_cast; ring
          rw [this]; exact hstep_le
        have hsub3 : ((idx.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ) - (idx.2 : ℝ) / (R_uv : ℝ) ≤ 1 / 2 := by
          rw [← sub_div]; have : ((idx.2 + 1 : ℕ) : ℝ) - (idx.2 : ℝ) = 1 := by push_cast; ring
          rw [this]; exact hstep_le
        have hbound := hcell hD_cell hΔ0 hΔle
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδD_pos.le)) hδD_pos.le hD'hi
          (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ idx.1.2) hRuv_pos.le)
          (div_le_one_of_le₀ hidx2_le hRuv_pos.le) hsub2
          (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ idx.2) hRuv_pos.le)
          (div_le_one_of_le₀ hidx3_le hRuv_pos.le) hsub3
          hM hM_le hr_unit A0 hA0
        have hfeq : (halfOpenCell (D + (idx.1.1 : ℝ) * δ_D) δ_D
              ((idx.1.2 : ℝ) / (R_uv : ℝ)) (((idx.1.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ))
              ((idx.2 : ℝ) / (R_uv : ℝ)) (((idx.2 + 1 : ℕ) : ℝ) / (R_uv : ℝ))).filter
              (fun γ => cubicCongr M γ r ∧ zStarRoughPred D γ) =
            (cellAt idx).filter (fun γ => zStarRoughPred D γ) := by
          ext γ; dsimp only [cellAt]; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]; tauto
        rw [hfeq] at hbound
        exact hbound
      have hcard_idx : (IdxInt.card : ℝ) ≤ (R_N : ℝ) * (R_uv : ℝ) ^ 2 := by
        have h1 : IdxInt.card ≤ Idx.card := Finset.card_filter_le _ _
        have h2 : Idx.card = R_N * R_uv * R_uv := by simp [Idx, Finset.card_product]
        have h3 : (IdxInt.card : ℝ) ≤ (R_N : ℝ) * (R_uv : ℝ) * (R_uv : ℝ) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← h2]; exact_mod_cast h1
        linarith [show (R_N : ℝ) * (R_uv : ℝ) * (R_uv : ℝ) = (R_N : ℝ) * (R_uv : ℝ) ^ 2 by ring]
      have hsum_zcards : ∑ idx ∈ IdxInt, (((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card : ℝ) ≤ C_fd * D := by
        have hnat : ∑ idx ∈ IdxInt, ((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card ≤ (fundDomainIoc D Δ_tot).card := by
          calc ∑ idx ∈ IdxInt, ((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card
              ≤ ∑ idx ∈ IdxInt, (cellAt idx).card := Finset.sum_le_sum fun idx _ => Finset.card_filter_le _ _
            _ = (IdxInt.biUnion cellAt).card := (Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))).symm
            _ ≤ (Idx.biUnion cellAt).card := Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _))
            _ = ((fundDomainIoc D Δ_tot).filter (fun γ => cubicCongr M γ r)).card := by rw [hcov]
            _ ≤ (fundDomainIoc D Δ_tot).card := Finset.card_filter_le _ _
        exact le_trans (by exact_mod_cast hnat) (hCfd (by linarith) hΔ0 hΔle)
      have hsum_all : ∑ idx ∈ IdxInt, |∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
          C_cell * ((R_N : ℝ) * (R_uv : ℝ) ^ 2 * (D / L ^ D_exp) +
            (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (δ_D ^ 2 / (D * L)) +
            (δ_D / D) * L ^ 17 * (C_fd * D)) := by
        calc ∑ idx ∈ IdxInt, |∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)|
            ≤ ∑ idx ∈ IdxInt, C_cell * (D / L ^ D_exp + δ_D ^ 2 / (D * L) +
                (δ_D / D) * L ^ 17 * (((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card : ℝ)) :=
              Finset.sum_le_sum hcell_bd
          _ = C_cell * ((IdxInt.card : ℝ) * (D / L ^ D_exp) + (IdxInt.card : ℝ) * (δ_D ^ 2 / (D * L)) +
                (δ_D / D) * L ^ 17 * ∑ idx ∈ IdxInt, (((cellAt idx).filter (fun γ => zStarRoughPred D γ)).card : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ C_cell * ((R_N : ℝ) * (R_uv : ℝ) ^ 2 * (D / L ^ D_exp) +
                (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (δ_D ^ 2 / (D * L)) +
                (δ_D / D) * L ^ 17 * (C_fd * D)) := by
              refine mul_le_mul_of_nonneg_left ?_ hCcell_pos.le
              have t1 := mul_le_mul_of_nonneg_right hcard_idx (by positivity : 0 ≤ D / L ^ D_exp)
              have t2 := mul_le_mul_of_nonneg_right hcard_idx (by positivity : 0 ≤ δ_D ^ 2 / (D * L))
              have t3 := mul_le_mul_of_nonneg_left hsum_zcards (by positivity : 0 ≤ (δ_D / D) * L ^ 17)
              linarith
      -- Bound each of the 3 terms by `64 * (1 + C_fd) * D / L^(A_D + 1)`.
      have ht1 : (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (D / L ^ D_exp) ≤ 64 * (D / L ^ (A_D + 1)) := by
        have hprod : (R_N : ℝ) * (R_uv : ℝ) ^ 2 ≤ 64 * L ^ (5 * M_uv + 25) := by
          have h1 : (R_uv : ℝ) ^ 2 ≤ 16 * L ^ (2 * M_uv) := by
            calc (R_uv : ℝ) ^ 2 ≤ (4 * L ^ M_uv) ^ 2 := pow_le_pow_left₀ hRuv_pos.le hRuv_le 2
              _ = 16 * L ^ (2 * M_uv) := by rw [mul_pow, ← pow_mul]; ring
          calc (R_N : ℝ) * (R_uv : ℝ) ^ 2 ≤ (4 * L ^ M_N) * (16 * L ^ (2 * M_uv)) :=
                mul_le_mul hRN_le h1 (by positivity) (by positivity)
            _ = 64 * L ^ (5 * M_uv + 25) := by
                have heq : L ^ M_N * L ^ (2 * M_uv) = L ^ (5 * M_uv + 25) := by
                  rw [← pow_add]; congr 1; dsimp [M_N]; omega
                linarith [show (4 * L ^ M_N) * (16 * L ^ (2 * M_uv)) = 64 * (L ^ M_N * L ^ (2 * M_uv)) by ring]
        have hpow_ge : L ^ (5 * M_uv + 25) * L ^ (A_D + 1) ≤ L ^ D_exp := by
          rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by dsimp [D_exp, M_uv]; omega)
        calc (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (D / L ^ D_exp)
            ≤ (64 * L ^ (5 * M_uv + 25)) * (D / L ^ D_exp) := mul_le_mul_of_nonneg_right hprod (by positivity)
          _ ≤ (64 * L ^ (5 * M_uv + 25)) * (D / (L ^ (5 * M_uv + 25) * L ^ (A_D + 1))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hDpos.le (by positivity) hpow_ge) (by positivity)
          _ = 64 * (D / L ^ (A_D + 1)) := by
              have hne : L ^ (5 * M_uv + 25) ≠ 0 := (pow_pos hL_pos _).ne'
              calc (64 * L ^ (5 * M_uv + 25)) * (D / (L ^ (5 * M_uv + 25) * L ^ (A_D + 1)))
                  = 64 * (L ^ (5 * M_uv + 25) / L ^ (5 * M_uv + 25)) * (D / L ^ (A_D + 1)) := by ring
                _ = 64 * 1 * (D / L ^ (A_D + 1)) := by rw [div_self hne]
                _ = 64 * (D / L ^ (A_D + 1)) := by ring
      have ht2 : (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (δ_D ^ 2 / (D * L)) ≤ 16 * (D / L ^ (A_D + 1)) := by
        have hrew : (R_N : ℝ) * (R_uv : ℝ) ^ 2 * (δ_D ^ 2 / (D * L)) =
            ((R_uv : ℝ) ^ 2 / (R_N : ℝ)) * (Δ_tot ^ 2 / (D * L)) := by
          dsimp only [δ_D]; field_simp [hRN_pos.ne', hDpos.ne', hL_pos.ne']
        rw [hrew]
        have h1 : (R_uv : ℝ) ^ 2 / (R_N : ℝ) ≤ 16 / L ^ (A_D + 1) := by
          have hu2 : (R_uv : ℝ) ^ 2 ≤ 16 * L ^ (2 * M_uv) := by
            calc (R_uv : ℝ) ^ 2 ≤ (4 * L ^ M_uv) ^ 2 := pow_le_pow_left₀ hRuv_pos.le hRuv_le 2
              _ = 16 * L ^ (2 * M_uv) := by rw [mul_pow, ← pow_mul]; ring
          have hpow : L ^ (2 * M_uv) * L ^ (A_D + 1) ≤ (R_N : ℝ) := by
            refine le_trans ?_ hRN_ge
            rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by dsimp [M_N, M_uv]; omega)
          calc (R_uv : ℝ) ^ 2 / (R_N : ℝ)
              ≤ (16 * L ^ (2 * M_uv)) / (L ^ (2 * M_uv) * L ^ (A_D + 1)) :=
                div_le_div₀ (by positivity) hu2 (by positivity) hpow
            _ = 16 / L ^ (A_D + 1) := by field_simp [(pow_pos hL_pos (2 * M_uv)).ne', (pow_pos hL_pos (A_D + 1)).ne']
        have h2 : Δ_tot ^ 2 / (D * L) ≤ D := by
          have hΔ2 : Δ_tot ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hΔ0 hΔle 2
          calc Δ_tot ^ 2 / (D * L) ≤ D ^ 2 / (D * 1) :=
                div_le_div₀ (sq_nonneg D) hΔ2 (by positivity) (mul_le_mul_of_nonneg_left hL_ge1 hDpos.le)
            _ = D := by field_simp [hDpos.ne']
        calc ((R_uv : ℝ) ^ 2 / (R_N : ℝ)) * (Δ_tot ^ 2 / (D * L))
            ≤ (16 / L ^ (A_D + 1)) * D := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 16 * (D / L ^ (A_D + 1)) := by ring
      have ht3 : (δ_D / D) * L ^ 17 * (C_fd * D) ≤ C_fd * (D / L ^ (A_D + 1)) := by
        have hrew : (δ_D / D) * L ^ 17 * (C_fd * D) = C_fd * (Δ_tot * (L ^ 17 / (R_N : ℝ))) := by
          dsimp only [δ_D]; field_simp [hDpos.ne', hRN_pos.ne']
        rw [hrew]
        have h1 : L ^ 17 / (R_N : ℝ) ≤ 1 / L ^ (A_D + 1) := by
          have hpow : L ^ 17 * L ^ (A_D + 1) ≤ (R_N : ℝ) := by
            refine le_trans ?_ hRN_ge
            rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by dsimp [M_N, M_uv]; omega)
          calc L ^ 17 / (R_N : ℝ) ≤ L ^ 17 / (L ^ 17 * L ^ (A_D + 1)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
            _ = 1 / L ^ (A_D + 1) := by field_simp [(pow_pos hL_pos 17).ne', (pow_pos hL_pos (A_D + 1)).ne']
        calc C_fd * (Δ_tot * (L ^ 17 / (R_N : ℝ)))
            ≤ C_fd * (D * (1 / L ^ (A_D + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hΔle h1 (by positivity) hDpos.le) hCfd_pos.le
          _ = C_fd * (D / L ^ (A_D + 1)) := by ring
      have hL3 : (10 ^ 9 * (C_cell * (1 + C_fd) + (1 + C_w) * (C_lip + 1))) ≤ L := by
        have h1 := hD3 D hD_3
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact (div_lt_iff₀ hL_pos).mp h1 |>.le.trans (by rw [one_mul])
      have hcomb_int : C_cell * (64 + 16 + C_fd) * (1000 * (G : ℝ) ^ 3) / L ^ (A_D + 1) ≤
          (1 / 2) * ((G : ℝ) ^ 3 / L ^ A_D) := by
        have hcoef : C_cell * (64 + 16 + C_fd) * 1000 ≤ (1 / 2) * L := by
          have hnn : 0 ≤ (1 + C_w) * (C_lip + 1) := by positivity
          linarith [show C_cell * (64 + 16 + C_fd) * 1000 ≤ 10 ^ 6 * (C_cell * (1 + C_fd)) by
            have := mul_nonneg hCcell_pos.le hCfd_pos.le; linarith]
        rw [pow_succ L A_D]
        have hrew : C_cell * (64 + 16 + C_fd) * (1000 * (G : ℝ) ^ 3) / (L ^ A_D * L) =
            (C_cell * (64 + 16 + C_fd) * 1000 / L) * ((G : ℝ) ^ 3 / L ^ A_D) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hL_pos).mpr hcoef) (by positivity)
      have hD_step : C_cell * ((64 + 16 + C_fd) * (D / L ^ (A_D + 1))) ≤
          C_cell * (64 + 16 + C_fd) * (1000 * (G : ℝ) ^ 3) / L ^ (A_D + 1) := by
        have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD_le_1000G3 (by positivity : 0 ≤ L ^ (A_D + 1)))
          (by positivity : 0 ≤ C_cell * (64 + 16 + C_fd))
        linarith [show C_cell * ((64 + 16 + C_fd) * (D / L ^ (A_D + 1))) = C_cell * (64 + 16 + C_fd) * (D / L ^ (A_D + 1)) by ring,
          show C_cell * (64 + 16 + C_fd) * (1000 * (G : ℝ) ^ 3 / L ^ (A_D + 1)) = C_cell * (64 + 16 + C_fd) * (1000 * (G : ℝ) ^ 3) / L ^ (A_D + 1) by ring]
      exact le_trans hsum_all (le_trans (mul_le_mul_of_nonneg_left (by linarith) hCcell_pos.le) (le_trans hD_step hcomb_int))
    -- Bound 2: Boundary points `S_bdy = S_tgt \ S_int` all lie in the 6 face slabs of width `2 * ρ` inside `[-G, G]^3`.
    have hBdy_bd : |∑ γ ∈ S_bdy, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
        (1 / 2) * ((G : ℝ) ^ 3 / L ^ A_D) := by
      have hslab : ∀ γ ∈ S_bdy,
          |(γ.a : ℝ) - (bx₁ : ℝ)| ≤ 2 * ρ ∨ |(γ.a : ℝ) - (bx₂ : ℝ)| ≤ 2 * ρ ∨
          |(γ.b : ℝ) - (by₁ : ℝ)| ≤ 2 * ρ ∨ |(γ.b : ℝ) - (by₂ : ℝ)| ≤ 2 * ρ ∨
          |(γ.c : ℝ) - (bz₁ : ℝ)| ≤ 2 * ρ ∨ |(γ.c : ℝ) - (bz₂ : ℝ)| ≤ 2 * ρ := by
        intro γ hγ
        have ⟨hγ_tgt, hγ_nint⟩ := Finset.mem_sdiff.mp hγ
        have ⟨hioc, hbox, hcM⟩ := Finset.mem_filter.mp hγ_tgt
        have hγ_all : γ ∈ Idx.biUnion cellAt := hcov ▸ Finset.mem_filter.mpr ⟨hioc, hcM⟩
        obtain ⟨idx, hidx, hγc⟩ := Finset.mem_biUnion.mp hγ_all
        have hnot_int : ¬ isIntCell idx := fun hint =>
          hγ_nint (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨hidx, hint⟩, hγc⟩)
        have ⟨ha, hb, hc⟩ := hcell_lip idx hidx γ hγc
        have ha' := abs_sub_le_iff.mp ha
        have hb' := abs_sub_le_iff.mp hb
        have hc' := abs_sub_le_iff.mp hc
        have hboxR : (bx₁ : ℝ) ≤ (γ.a : ℝ) ∧ (γ.a : ℝ) < (bx₂ : ℝ) ∧
            (by₁ : ℝ) ≤ (γ.b : ℝ) ∧ (γ.b : ℝ) < (by₂ : ℝ) ∧
            (bz₁ : ℝ) ≤ (γ.c : ℝ) ∧ (γ.c : ℝ) < (bz₂ : ℝ) :=
          ⟨by exact_mod_cast hbox.1, by exact_mod_cast hbox.2.1,
           by exact_mod_cast hbox.2.2.1, by exact_mod_cast hbox.2.2.2.1,
           by exact_mod_cast hbox.2.2.2.2.1, by exact_mod_cast hbox.2.2.2.2.2⟩
        by_contra hnone
        push Not at hnone
        apply hnot_int
        have h1 : (bx₁ : ℝ) + 2 * ρ < (γ.a : ℝ) := by
          have := (abs_of_nonneg (by linarith : 0 ≤ (γ.a : ℝ) - (bx₁ : ℝ))) ▸ hnone.1; linarith
        have h2 : (γ.a : ℝ) < (bx₂ : ℝ) - 2 * ρ := by
          have := (abs_of_nonpos (by linarith : (γ.a : ℝ) - (bx₂ : ℝ) ≤ 0)) ▸ hnone.2.1; linarith
        have h3 : (by₁ : ℝ) + 2 * ρ < (γ.b : ℝ) := by
          have := (abs_of_nonneg (by linarith : 0 ≤ (γ.b : ℝ) - (by₁ : ℝ))) ▸ hnone.2.2.1; linarith
        have h4 : (γ.b : ℝ) < (by₂ : ℝ) - 2 * ρ := by
          have := (abs_of_nonpos (by linarith : (γ.b : ℝ) - (by₂ : ℝ) ≤ 0)) ▸ hnone.2.2.2.1; linarith
        have h5 : (bz₁ : ℝ) + 2 * ρ < (γ.c : ℝ) := by
          have := (abs_of_nonneg (by linarith : 0 ≤ (γ.c : ℝ) - (bz₁ : ℝ))) ▸ hnone.2.2.2.2.1; linarith
        have h6 : (γ.c : ℝ) < (bz₂ : ℝ) - 2 * ρ := by
          have := (abs_of_nonpos (by linarith : (γ.c : ℝ) - (bz₂ : ℝ) ≤ 0)) ▸ hnone.2.2.2.2.2; linarith
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      have hS_G : ∀ γ ∈ S_bdy, vec3InfNorm (cubicToVec3 γ) ≤ G := fun γ hγ =>
        ((hbox_iff γ).mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).2.1).2
      have hcard_bdy := card_box_six_face_slabs_le G (bx₁ : ℝ) (bx₂ : ℝ) (by₁ : ℝ) (by₂ : ℝ) (bz₁ : ℝ) (bz₂ : ℝ)
        (2 * ρ) (by positivity) S_bdy hS_G hslab
      have hpt_bd : ∀ γ ∈ S_bdy, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ (1 + C_w) * L ^ 16 := by
        intro γ hγ
        have hγ_ioc : γ ∈ fundDomainIoc D Δ_tot := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1
        have hg_nn : 0 ≤ convDeg1Weight A0 γ := Nat.cast_nonneg _
        have hg_le := hg_le1 γ hγ_ioc
        have hzw_bd := hzw hD_w hΔ0 hΔle A0 (fun α₀ hα₀ => ⟨(hA0 α₀ hα₀).1, (hA0 α₀ hα₀).2.1⟩) γ hγ_ioc
        have hL16 : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hL_ge1
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hρ_le : ρ ≤ 30 * C_lip * ((G : ℝ) / L ^ M_uv) := by
        have hRN_ge_uv : L ^ M_uv ≤ (R_N : ℝ) := le_trans (pow_le_pow_right₀ hL_ge1 (by dsimp [M_N]; omega)) hRN_ge
        have h1 : 1 / (R_N : ℝ) + 2 / (R_uv : ℝ) ≤ 3 / L ^ M_uv := by
          have ha := one_div_le_one_div_of_le (by positivity) hRN_ge_uv
          have hb := one_div_le_one_div_of_le (by positivity) hRuv_ge
          linarith [show (2 : ℝ) / (R_uv : ℝ) = 2 * (1 / (R_uv : ℝ)) by ring,
            show (3 : ℝ) / L ^ M_uv = 1 / L ^ M_uv + 2 * (1 / L ^ M_uv) by ring]
        calc ρ = C_lip * D ^ ((1 : ℝ) / 3) * (1 / (R_N : ℝ) + 2 / (R_uv : ℝ)) := rfl
          _ ≤ C_lip * (10 * (G : ℝ)) * (3 / L ^ M_uv) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hD13_le hClip_pos.le) h1 (by positivity) (by positivity)
          _ = 30 * C_lip * ((G : ℝ) / L ^ M_uv) := by ring
      have hG_div_ge1 : (1 : ℝ) ≤ 10 * ((G : ℝ) / L ^ M_uv) := by
        have h1 := hD4 D hD_4
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        have h2 : L ^ M_uv ≤ D ^ ((1 : ℝ) / 3) := (div_lt_iff₀ hD13_pos).mp h1 |>.le.trans (by rw [one_mul])
        rw [show 10 * ((G : ℝ) / L ^ M_uv) = (10 * (G : ℝ)) / L ^ M_uv by ring, one_le_div (by positivity)]
        linarith
      have h2G1 : (2 * (G : ℝ) + 1) ^ 2 ≤ 9 * (G : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG1
        calc (2 * (G : ℝ) + 1) ^ 2 ≤ (3 * (G : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 9 * (G : ℝ) ^ 2 := by ring
      have hcard_clean : (S_bdy.card : ℝ) ≤ 6 * (120 * C_lip + 20) * 9 * ((G : ℝ) ^ 3 / L ^ M_uv) := by
        have h4ρ2 : 2 * (2 * ρ) + 2 ≤ (120 * C_lip + 20) * ((G : ℝ) / L ^ M_uv) := by linarith
        calc (S_bdy.card : ℝ) ≤ 6 * (2 * (2 * ρ) + 2) * (2 * (G : ℝ) + 1) ^ 2 := hcard_bdy
          _ ≤ 6 * ((120 * C_lip + 20) * ((G : ℝ) / L ^ M_uv)) * (9 * (G : ℝ) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h4ρ2 (by norm_num)) h2G1 (sq_nonneg _) (by positivity)
          _ = 6 * (120 * C_lip + 20) * 9 * ((G : ℝ) ^ 3 / L ^ M_uv) := by ring
      have hL3 : (10 ^ 9 * (C_cell * (1 + C_fd) + (1 + C_w) * (C_lip + 1))) ≤ L := by
        have h1 := hD3 D hD_3
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact (div_lt_iff₀ hL_pos).mp h1 |>.le.trans (by rw [one_mul])
      calc |∑ γ ∈ S_bdy, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)|
          ≤ ∑ γ ∈ S_bdy, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _γ ∈ S_bdy, (1 + C_w) * L ^ 16 := Finset.sum_le_sum hpt_bd
        _ = (S_bdy.card : ℝ) * ((1 + C_w) * L ^ 16) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * (120 * C_lip + 20) * 9 * ((G : ℝ) ^ 3 / L ^ M_uv)) * ((1 + C_w) * L ^ 16) :=
            mul_le_mul_of_nonneg_right hcard_clean (by positivity)
        _ = (6 * (120 * C_lip + 20) * 9 * (1 + C_w) / L ^ 9) * ((G : ℝ) ^ 3 / L ^ A_D) := by
            have hrew : L ^ M_uv = L ^ A_D * L ^ 16 * L ^ 9 := by
              dsimp only [M_uv]; rw [← pow_add, ← pow_add]
            rw [hrew]; field_simp [(pow_pos hL_pos A_D).ne', (pow_pos hL_pos 16).ne', (pow_pos hL_pos 9).ne']
        _ ≤ (1 / 2) * ((G : ℝ) ^ 3 / L ^ A_D) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (pow_pos hL_pos 9)]
            have hL_le_L9 : L ≤ L ^ 9 := le_self_pow₀ hL_ge1 (by norm_num : 9 ≠ 0)
            have hnn : 0 ≤ C_cell * (1 + C_fd) := by positivity
            have h1 : 6 * (120 * C_lip + 20) * 9 * (1 + C_w) ≤ 10 ^ 5 * ((1 + C_w) * (C_lip + 1)) := by
              have := mul_nonneg hCw_pos.le hClip_pos.le; linarith
            linarith
    rw [hsum_split]
    have htri := abs_add_le
      (∑ idx ∈ IdxInt, ∑ γ ∈ cellAt idx, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))
      (∑ γ ∈ S_bdy, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))
    linarith
  · -- Non-coprime residue class `r ∉ cubicUnitResidues M`: every term vanishes identically!
    have hzero : ∑ γ ∈ (fundDomainIoc D Δ_tot).filter (fun γ =>
        inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr M γ r),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) = 0 := by
      refine Finset.sum_eq_zero fun γ hγ => ?_
      have ⟨hγ_ioc, _, _, hcM⟩ := Finset.mem_filter.mp hγ
      have hncop_r : ¬ Nat.Coprime r.norm.natAbs M := fun hcop =>
        hr_unit (Finset.mem_filter.mpr ⟨hr, hcop⟩)
      have hncop_γ : ¬ Nat.Coprime γ.norm.natAbs M := fun hcop =>
        hncop_r ((coprime_norm_of_cubicCongr hcM).mp hcop)
      obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hncop_γ)
      have hp_dvd_γ : p ∣ γ.norm.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hp_le_M : p ≤ M := Nat.le_of_dvd (by omega) (dvd_trans hpg (Nat.gcd_dvd_right _ _))
      have hp_lt_z : p < zStar D := lt_of_le_of_lt hp_le_M hM_lt_z
      have hnot_zr : ¬ zStarRoughPred D γ := fun h => h p hp_pr hp_lt_z hp_dvd_γ
      have hzw0 : zStarModelWeight A0 D γ = 0 := by unfold zStarModelWeight; simp only [hnot_zr, ↓reduceIte]
      have hconv0 : convDeg1Weight A0 γ = 0 := by
        unfold convDeg1Weight
        have hemp : A0.filter (fun α₀ => ∃ π₁ : CubicInt, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro α₀ hα
          have ⟨hα0_mem, π₁, hdp, hγ_eq⟩ := Finset.mem_filter.mp hα
          have ⟨hdom_α, hnorm_α, hrough_α⟩ := hA0 α₀ hα0_mem
          have hnorm_prod : γ.norm.natAbs = α₀.norm.natAbs * π₁.norm.natAbs := by
            rw [hγ_eq, canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
          rw [hnorm_prod] at hp_dvd_γ
          rcases hp_pr.dvd_mul.mp hp_dvd_γ with hpα | hpπ
          · exact hrough_α p hp_pr hp_lt_z hpα
          · have hp_eq : p = π₁.norm.natAbs := (Nat.prime_dvd_prime_iff_eq hp_pr hdp.2).mp hpπ
            have hγ_dom := (mem_fundDomainIoc_iff.mp hγ_ioc).1
            have hγ_gt_D : D < (γ.norm.natAbs : ℝ) := by
              have hZ : (γ.norm.natAbs : ℤ) = γ.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hγ_dom).le
              have hR : (γ.norm.natAbs : ℝ) = (γ.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hZ]
              linarith [(mem_fundDomainIoc_iff.mp hγ_ioc).2.1]
            have hπ_gt : D ^ (2 * τ) < (π₁.norm.natAbs : ℝ) := by
              have hd0_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
                exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom_α).ne'
              have hprodR : (γ.norm.natAbs : ℝ) = (α₀.norm.natAbs : ℝ) * (π₁.norm.natAbs : ℝ) := by
                exact_mod_cast hnorm_prod
              have h1 := mul_le_mul_of_nonneg_left hnorm_α (Real.rpow_pos_of_pos hDpos (2 * τ)).le
              rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hDpos (2 * τ)).ne'] at h1
              have h2 : (α₀.norm.natAbs : ℝ) * D ^ (2 * τ) < (α₀.norm.natAbs : ℝ) * (π₁.norm.natAbs : ℝ) := by
                linarith
              exact lt_of_mul_lt_mul_left h2 hd0_pos.le
            have hp_lt_R : (p : ℝ) < (zStar D : ℝ) := by exact_mod_cast hp_lt_z
            have hp_eq_R : (p : ℝ) = (π₁.norm.natAbs : ℝ) := by exact_mod_cast hp_eq
            linarith
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      rw [hconv0, hzw0, sub_zero]
    rw [hzero, abs_zero]; positivity

/-- **Full-Slice Replacement Corollary** (for the `b`-side replacement error):
    summing `convDeg1Weight A0 γ - zStarModelWeight A0 D γ` over the ENTIRE slice
    `fundDomainIoc D Δ_tot` saves an arbitrary power of `log D`. -/
theorem full_slice_conv_sub_zStarModel_discrepancy
    {τ : ℝ} (hτ0 : 0 < τ) (A_D : ℕ) :
    ∃ D₀ : ℝ, 16 ≤ D₀ ∧
      ∀ {D Δ_tot : ℝ}, D₀ ≤ D → 0 ≤ Δ_tot → Δ_tot ≤ D →
        ∀ (A0 : Finset CubicInt),
          (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) ∧ zStarRoughPred D α₀) →
          (∀ γ ∈ fundDomainIoc D Δ_tot, convDeg1Weight A0 γ ≤ 1) →
          |∑ γ ∈ fundDomainIoc D Δ_tot, (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
            D / (Real.log D) ^ A_D := by
  obtain ⟨D1, hD1_16, hbox⟩ := short_box_conv_sub_zStarModel_discrepancy hτ0 0 (A_D + 1)
  set D₀ : ℝ := max D1 (Real.exp 1000)
  have hD₀16 : 16 ≤ D₀ := le_trans hD1_16 (le_max_left _ _)
  refine ⟨D₀, hD₀16, fun {D} {Δ_tot} hD hΔ0 hΔle A0 hA0 hg1 => ?_⟩
  have hD1 : D1 ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := by linarith [le_trans hD₀16 hD]
  have hL_ge : (1000 : ℝ) ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hD)
    rwa [Real.log_exp] at this
  set G : ℕ := ⌈8 * D ^ ((1 : ℝ) / 3)⌉₊ + 1
  have hG1 : 1 ≤ G := by omega
  have hD13_ge1 : (1 : ℝ) ≤ D ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  have hG_ge : 8 * D ^ ((1 : ℝ) / 3) ≤ (G : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  have hG_le : (G : ℝ) ≤ 10 * D ^ ((1 : ℝ) / 3) := by
    have h1 : (⌈8 * D ^ ((1 : ℝ) / 3)⌉₊ : ℝ) < 8 * D ^ ((1 : ℝ) / 3) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (G : ℝ) = (⌈8 * D ^ ((1 : ℝ) / 3)⌉₊ : ℝ) + 1 := by push_cast [G]; rfl
    linarith
  have hD13_le : D ^ ((1 : ℝ) / 3) ≤ 10 * (G : ℝ) := by linarith
  have hG_le10 : (G : ℝ) ≤ 10 * D ^ ((1 : ℝ) / 3) := hG_le
  have hfilt : (fundDomainIoc D Δ_tot).filter (fun γ =>
      inIntBox (-(G : ℤ)) ((G : ℤ) + 1) (-(G : ℤ)) ((G : ℤ) + 1) (-(G : ℤ)) ((G : ℤ) + 1) γ ∧
      vec3InfNorm (cubicToVec3 γ) ≤ G ∧ cubicCongr 1 γ 0) = fundDomainIoc D Δ_tot := by
    ext γ; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hγ
    have ⟨hdom, _, hhi⟩ := mem_fundDomainIoc_iff.mp hγ
    have hinf := (vec3InfNorm_bounds_of_inFundDomain hdom).2
    have hN13 : (γ.norm : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * D ^ ((1 : ℝ) / 3) := by
      calc (γ.norm : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * D) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by exact_mod_cast (norm_pos_of_inFundDomain hdom).le) (by linarith) (by norm_num)
        _ = 2 ^ ((1 : ℝ) / 3) * D ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hDpos.le
        _ ≤ 2 * D ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right
            (by calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2) (by positivity)
    have hinf_le : vec3InfNorm (cubicToVec3 γ) ≤ G := by exact_mod_cast (show (vec3InfNorm (cubicToVec3 γ) : ℝ) ≤ (G : ℝ) by linarith)
    unfold vec3InfNorm cubicToVec3 at hinf_le
    have haG : γ.a.natAbs ≤ G := le_trans (le_max_left _ _) hinf_le
    have hbG : γ.b.natAbs ≤ G := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinf_le
    have hcG : γ.c.natAbs ≤ G := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinf_le
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, hinf_le, ⟨by simp, by simp, by simp⟩⟩
  have h0_mem : (0 : CubicInt) ∈ cubicResidueFinset 1 :=
    mem_cubicResidueFinset_iff.mpr ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hbd := hbox hD1 hΔ0 hΔle hG1 hD13_le hG_le10 A0 hA0 hg1
    (-(G : ℤ)) ((G : ℤ) + 1) (-(G : ℤ)) ((G : ℤ) + 1) (-(G : ℤ)) ((G : ℤ) + 1)
    le_rfl (by simp) h0_mem
  rw [hfilt] at hbd
  refine le_trans hbd ?_
  have hG3 : (G : ℝ) ^ 3 ≤ 1000 * D := by
    have hcube : (D ^ ((1 : ℝ) / 3)) ^ 3 = D := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
    calc (G : ℝ) ^ 3 ≤ (10 * D ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) hG_le 3
      _ = 1000 * (D ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      _ = 1000 * D := by rw [hcube]
  rw [pow_succ]
  calc (G : ℝ) ^ 3 / ((Real.log D) ^ A_D * Real.log D)
      ≤ (1000 * D) / ((Real.log D) ^ A_D * 1000) :=
        div_le_div₀ (by positivity) hG3 (by positivity) (mul_le_mul_of_nonneg_left hL_ge (by positivity))
    _ = D / (Real.log D) ^ A_D := by field_simp [(pow_pos (show 0 < Real.log D by linarith) A_D).ne']

end

end HeathBrown2001
