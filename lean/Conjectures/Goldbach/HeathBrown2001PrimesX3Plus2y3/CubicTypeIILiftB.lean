import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIILift

/-!
# Type II `b`-Side Replacement (`convDeg1Weight` → `zStarModelNormWeight`)

Combines `CubicTypeIILift` (squarefree unique canonical factorization, `b`-side non-squarefree
excision) with `CubicShortBoxDiscrepancy.full_slice_conv_sub_zStarModel_discrepancy` to replace
the convolution indicator on the `b`-side by `zStarModelNormWeight A0 D d` up to `N^2 / (log N)^4`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

private lemma surv_lo_of_log_le_liftB {c x y z : ℝ} {n : ℕ} (hc : 0 < c) (hx : 0 < x)
    (hxy : x ^ n ≤ y) (hz : c / x ^ n ≤ z) :
    c / y ≤ z :=
  le_trans (div_le_div_of_nonneg_left hc.le (pow_pos hx n) hxy) hz

set_option maxHeartbeats 2400000 in
/-- **`b`-Side Replacement Theorem**:
    replaces the convolution indicator `1_{d = u * p, u ∈ S_prev, p prime}` on the `b`-side
    by `zStarModelNormWeight A0 D d` up to `N^2 / (log N)^4`. -/
theorem typeII_bSide_replace_conv_by_zStarModel
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) {r Y : ℕ} (hY : 24 ≤ Y) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
        ∀ {D : ℝ} {U_lo P_hi : ℕ},
          X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
          X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
          ∀ (S_prev : Finset ℕ),
            (∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
              (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
              (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ))) →
            let M_set := primeProdSet r U_lo P_hi
            let A0 := (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
            |(∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                bIdealWeight N Y (m * d) *
                  (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
             (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d)| ≤
              (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨D_fs, hDfs16, hfs⟩ := full_slice_conv_sub_zStarModel_discrepancy hτ0 10
  obtain ⟨C_h, hCh_pos, hCh⟩ := sum_inv_norm_fundDomainFinset_le
  obtain ⟨c_surv, hcsurv_pos, hcsurv⟩ := idealSurvivalProd_ge_inv_log_pow
  obtain ⟨C_fd, hCfd_pos, hCfd⟩ := card_fundDomainFinset_le_linear
  obtain ⟨C_sq, hCsq_pos, hCsq⟩ := card_fundDomainFinset_sq_prime_dvd_le
  set K_div : ℕ := ⌊1 / (2 * τ)⌋₊
  set C_mult : ℝ := (2 : ℝ) ^ K_div * (3 : ℝ) ^ r
  set C_mod : ℝ := C_h / (2 * τ * gamma0 * c_surv) + 1
  have hCmod_pos : 0 < C_mod := by have := gamma0_pos; positivity
  have hlim_zstar_lo : Tendsto (fun N : ℕ =>
      (Real.log (N : ℝ)) ^ 20 / Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ 80 / Real.exp t) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 80).congr fun t => by rw [Real.exp_neg, div_eq_mul_inv]
    refine (h1.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    dsimp only [Function.comp]
    rw [show ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) ^ 80 = (Real.log (N : ℝ)) ^ 20 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLnn,
        show ((1 : ℝ) / 4) * ((80 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  have hlim_zstar_hi : Tendsto (fun N : ℕ =>
      Real.exp ((4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) / (N : ℝ) ^ (2 * τ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (show -(τ) < 0 by linarith) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ + 16)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL_ge : (4 / τ) ^ (4 : ℕ) ≤ Real.log (N : ℝ) := by
      have hle : Real.exp ((4 / τ) ^ (4 : ℕ)) ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ ≤ N by omega))
      have := Real.log_le_log (Real.exp_pos _) hle; rwa [Real.log_exp] at this
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
    have h14_le : (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ τ * Real.log (N : ℝ) := by
      have hmul : 4 * Real.log (N : ℝ) ≤ (τ * Real.log (N : ℝ)) ^ (4 : ℕ) := by
        have hL1 : 1 ≤ Real.log (N : ℝ) := by
          have : (1 : ℝ) ≤ 4 / τ := by rw [le_div_iff₀ (by positivity)]; linarith
          exact le_trans (one_le_pow₀ this) hL_ge
        have h4 : (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 : ℕ) := by
          have h3 : (4 / τ) ^ (4 : ℕ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) :=
            le_trans hL_ge (le_self_pow₀ hL1 (by norm_num : 3 ≠ 0))
          calc (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right h3 hLpos.le
            _ = (Real.log (N : ℝ)) ^ (4 : ℕ) := by ring
        have hτ4 : 4 ≤ (4 / τ) ^ (4 : ℕ) * τ ^ (4 : ℕ) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_pos (by positivity) 4).ne']; norm_num
        calc 4 * Real.log (N : ℝ) ≤ ((4 / τ) ^ (4 : ℕ) * τ ^ (4 : ℕ)) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right hτ4 hLpos.le
          _ = τ ^ (4 : ℕ) * ((4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ)) := by ring
          _ ≤ τ ^ (4 : ℕ) * (Real.log (N : ℝ)) ^ (4 : ℕ) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (τ * Real.log (N : ℝ)) ^ (4 : ℕ) := (mul_pow _ _ _).symm
      have hrp := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hrp
      exact hrp
    dsimp only [Function.comp]
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr; linarith
  have hMconst_pos : 0 < idealMainTermConst Y := by
    rw [← idealMainTermConst_eq_ratio]
    exact div_pos
      (mul_pos coprimeLatticeDensity_one_pos
        (Finset.prod_pos fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2))
      (mul_pos gamma0_pos
        (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2))
  set B_err : ℝ := 100 * (idealMainTermConst Y + 1) * (C_mult + 1) * ((4 : ℝ) ^ 16 * C_mod + 1) * (C_sq + 1)
  have hBerr_pos : 0 < B_err := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_zstar_lo) (1 / (4 * B_err)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_zstar_hi) 1 zero_lt_one
  set L_req : ℝ := max (max ((Real.log ((Y : ℝ) + 100)) ^ 4 + 100) (max (Real.log D_fs) 100))
    ((2 * (idealMainTermConst Y + 1) * C_fd * (3 : ℝ) ^ 10) + 100)
  set N₀ : ℕ := max (max N₁ N₂) (max (⌈Real.exp L_req⌉₊ + 16) 16)
  refine ⟨N₀, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro N hN X D U_lo P_hi hDlo hDhi hUlo hPhi S_prev hS_prev M_set A0
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hXpos : 0 < X := by dsimp only [X]; push_cast; positivity
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge_req : L_req ≤ L := by
    have hN_big : ⌈Real.exp L_req⌉₊ + 16 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have h1 : Real.exp L_req ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hL100 : 100 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_req))
  have hLpos : 0 < L := by linarith
  have hLge1 : 1 ≤ L := by linarith
  have hX_ge_N3 : (N : ℝ) ^ (3 : ℕ) ≤ X := by
    dsimp only [X]; exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)
  have hD_ge_N : (N : ℝ) ≤ D := by
    have h1 : (N : ℝ) ≤ X ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) hX_ge_N3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at this
      exact this
    have h2 : X ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hlogD_ge_L : L ≤ Real.log D := Real.log_le_log hNpos hD_ge_N
  have hD_ge_Dfs : D_fs ≤ D := by
    have h1 : Real.log D_fs ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_req))
    have h2 : D_fs ≤ (N : ℝ) := by
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by linarith [hDfs16]), Real.exp_log hNpos] at this
    exact le_trans h2 hD_ge_N
  have hD16 : 16 ≤ D := le_trans hDfs16 hD_ge_Dfs
  have hDpos : 0 < D := by linarith
  have hzst_ge_exp : Real.exp (L ^ ((1 : ℝ) / 4)) - 1 ≤ (zStar D : ℝ) := by
    have h1 : L ^ ((1 : ℝ) / 4) ≤ (Real.log D) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hLpos.le hlogD_ge_L (by norm_num)
    have h2 : Real.exp (L ^ ((1 : ℝ) / 4)) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) - 1 < (zStar D : ℝ) := by
      unfold zStar; linarith [Nat.lt_floor_add_one (Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)))]
    linarith
  have hzst_gt_Y : Y + 10 ≤ zStar D := by
    have h1 : (Real.log ((Y : ℝ) + 100)) ^ 4 + 100 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_req)
    have h2 : Real.log ((Y : ℝ) + 100) ≤ L ^ ((1 : ℝ) / 4) := by
      have hlogY_nn : 0 ≤ Real.log ((Y : ℝ) + 100) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
      have hp := Real.rpow_le_rpow (pow_nonneg hlogY_nn 4) (show (Real.log ((Y : ℝ) + 100)) ^ (4 : ℕ) ≤ L by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogY_nn, show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    have h3 : (Y : ℝ) + 100 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := by
      have := Real.exp_le_exp.mpr h2; rwa [Real.exp_log (by positivity)] at this
    have h4 : ((Y + 10 : ℕ) : ℝ) ≤ (zStar D : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hlogD_le_4L : Real.log D ≤ 4 * L := by
    have hX_le_N4 : X ≤ (N : ℝ) ^ (4 : ℕ) := by
      dsimp only [X]; push_cast
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    have hD_le_X : D ≤ X := le_trans hDhi (Real.rpow_le_self_of_one_le (by linarith) (by linarith))
    have h1 := Real.log_le_log hDpos (le_trans hD_le_X hX_le_N4)
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hzst_le_N2τ : (zStar D : ℝ) ≤ (N : ℝ) ^ (2 * τ) := by
    have h2 := hN₂ N hN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 : Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) ^ (2 * τ) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h2; linarith
    have h4 : (zStar D : ℝ) ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) :=
      le_trans (Nat.floor_le (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le_4L (by norm_num)))
    exact le_trans h4 h3
  have hzst_le_D2τ : (zStar D : ℝ) ≤ D ^ (2 * τ) :=
    le_trans hzst_le_N2τ (Real.rpow_le_rpow hNpos.le hD_ge_N (by positivity))
  have hzst_le_U : zStar D ≤ U_lo := by
    have hU_ge : (N : ℝ) ^ (2 * τ) ≤ (U_lo : ℝ) := by
      have hN1 : (N : ℝ) ≤ X := le_trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : 3 ≠ 0)) hX_ge_N3
      exact le_trans (Real.rpow_le_rpow hNpos.le hN1 (by positivity)) hUlo
    exact_mod_cast le_trans hzst_le_N2τ hU_ge
  have hA0_adm : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) ∧ zStarRoughPred D α₀ := by
    intro α₀ hα
    have ⟨hfd, hS⟩ := Finset.mem_filter.mp hα
    exact ⟨(mem_fundDomainFinset.mp hfd).1, (hS_prev _ hS).2.1, (hS_prev _ hS).2.2.1⟩
  have hconv_le1 : ∀ γ ∈ fundDomainIoc D D, convDeg1Weight A0 γ ≤ 1 :=
    convDeg1Weight_le_one_of_minFac_sep hDpos S_prev A0
      (fun α₀ hα => ⟨(mem_fundDomainFinset.mp (Finset.mem_filter.mp hα).1).1, (Finset.mem_filter.mp hα).2⟩)
      (fun u hu => ⟨(hS_prev u hu).1, (hS_prev u hu).2.2.2⟩)
  have hzmod_ub : ∀ x : ℝ, D ≤ x → 0 ≤ zStarModelRealWeight A0 D x ∧ zStarModelRealWeight A0 D x ≤ C_mod * (4 * L) ^ 16 := by
    intro x hx
    have hconv := convDensitySum_le_of_ge hτ0 hD16 hx (fun α₀ hα => ⟨(hA0_adm α₀ hα).1, (hA0_adm α₀ hα).2.1⟩)
    refine ⟨div_nonneg hconv.1 (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le, ?_⟩
    have hA0_sub : A0 ⊆ fundDomainFinset D := fun α₀ hα => by
      have hfd := (Finset.mem_filter.mp hα).1
      have ⟨hdom, hle⟩ := mem_fundDomainFinset.mp hfd
      exact mem_fundDomainFinset.mpr ⟨hdom, le_trans hle (div_le_self hDpos.le (Real.one_le_rpow (by linarith) (by positivity)))⟩
    have hSA0_le : ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤ C_h * Real.log D :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA0_sub fun _ _ _ => by positivity) (hCh (by linarith))
    have hlogD_pos : 0 < Real.log D := lt_of_lt_of_le hLpos hlogD_ge_L
    have hconv_le : convDensitySum A0 x ≤ C_h / (2 * τ) := by
      calc convDensitySum A0 x ≤ (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) := hconv.2
        _ ≤ (C_h * Real.log D) / (2 * τ * Real.log D) := div_le_div_of_nonneg_right hSA0_le (by positivity)
        _ = C_h / (2 * τ) := by field_simp [hτ0.ne', hlogD_pos.ne']
    have hsurv_lo : c_surv / (4 * L) ^ 16 ≤ idealSurvivalProd (zStar D) := by
      have h1 := hcsurv (zStar D) (by omega)
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have hlogz_le : Real.log (zStar D : ℝ) ≤ (4 * L) ^ ((1 : ℝ) / 4) := by
        have hz_le : (zStar D : ℝ) ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) :=
          le_trans (Nat.floor_le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow hlogD_pos.le hlogD_le_4L (by norm_num)))
        have := Real.log_le_log (by exact_mod_cast (show 0 < zStar D by omega)) hz_le
        rwa [Real.log_exp] at this
      have hlogz_pow : (Real.log (zStar D : ℝ)) ^ 64 ≤ (4 * L) ^ 16 := by
        calc (Real.log (zStar D : ℝ)) ^ 64 ≤ ((4 * L) ^ ((1 : ℝ) / 4)) ^ 64 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ zStar D by omega))) hlogz_le 64
          _ = (4 * L) ^ 16 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                show ((1 : ℝ) / 4) * ((64 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlogz_pos : 0 < Real.log (zStar D : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
      exact surv_lo_of_log_le_liftB hcsurv_pos hlogz_pos hlogz_pow h1
    have hden_lo : gamma0 * (c_surv / (4 * L) ^ 16) ≤ gamma0 * idealSurvivalProd (zStar D) :=
      mul_le_mul_of_nonneg_left hsurv_lo gamma0_pos.le
    calc zStarModelRealWeight A0 D x
        = convDensitySum A0 x / (gamma0 * idealSurvivalProd (zStar D)) := rfl
      _ ≤ (C_h / (2 * τ)) / (gamma0 * (c_surv / (4 * L) ^ 16)) :=
          div_le_div₀ (by positivity) hconv_le (mul_pos gamma0_pos (div_pos hcsurv_pos (by positivity))) hden_lo
      _ = (C_h / (2 * τ * gamma0 * c_surv)) * (4 * L) ^ 16 := by
          field_simp [hτ0.ne', gamma0_pos.ne', hcsurv_pos.ne', hLpos.ne']
      _ ≤ C_mod * (4 * L) ^ 16 :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_mod]; linarith) (by positivity)
  set M_sub := M_set.filter (fun m : ℕ => (m : ℝ) ≤ X / D)
  set B_M := (fundDomainFinset (X / D)).filter (fun β => β.norm.natAbs ∈ M_sub)
  set ind : ℕ → ℝ := fun d => if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then 1 else 0
  set f_int : ℕ → ℝ := fun d => ind d - zStarModelNormWeight A0 D d
  have hLHS_eq :
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * ind d) -
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) =
      ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * f_int d := by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ m, (∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * ind d) -
        (∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) =
        ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * f_int d := fun m => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by dsimp only [f_int]; ring
    simp_rw [hrew]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
    refine Finset.sum_eq_zero fun d hd => ?_
    exfalso
    have hgt : X / D < (m : ℝ) := lt_of_not_ge fun hle => hnot (Finset.mem_filter.mpr ⟨hm, hle⟩)
    have ⟨hd_s, hd_lo, _⟩ := Finset.mem_filter.mp hd
    have hmd_le : (m : ℝ) * (d : ℝ) ≤ X := by
      have : m * d ≤ 3 * N ^ 3 := le_trans (Nat.mul_le_mul_left m (mem_harmanSiftSet_iff.mp hd_s).2.1) (Nat.mul_div_le _ _)
      dsimp only [X]; exact_mod_cast this
    have hmd_gt : X < (m : ℝ) * (d : ℝ) := by
      have := mul_lt_mul'' hgt hd_lo (by positivity) hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    linarith
  rw [hLHS_eq]
  set Δ_β : CubicInt → ℝ := fun β => min D (X / (β.norm.natAbs : ℝ) - D)
  set FullSum : ℝ := idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ fundDomainIoc D (Δ_β β),
    (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)
  have hscale_X : idealCompScale N Y * X = idealMainTermConst Y * (N : ℝ) ^ 2 := by
    dsimp only [X]; push_cast; exact idealCompScale_mul_three_cube (N := N) (by omega) Y
  -- Step A: `|FullSum| ≤ (1/2) * N^2 / L^4`.
  have hFull_bd : |FullSum| ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
    dsimp only [FullSum]
    rw [abs_mul, abs_of_nonneg (idealCompScale_nonneg N Y)]
    have hsum_le : |∑ β ∈ B_M, ∑ γ ∈ fundDomainIoc D (Δ_β β), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
        (B_M.card : ℝ) * (D / (Real.log D) ^ 10) := by
      calc |∑ β ∈ B_M, ∑ γ ∈ fundDomainIoc D (Δ_β β), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)|
          ≤ ∑ β ∈ B_M, |∑ γ ∈ fundDomainIoc D (Δ_β β), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β ∈ B_M, (D / (Real.log D) ^ 10) := Finset.sum_le_sum fun β hβ => by
            have ⟨_, hβ_M⟩ := Finset.mem_filter.mp hβ
            have hβ_le : (β.norm.natAbs : ℝ) ≤ X / D := (Finset.mem_filter.mp hβ_M).2
            have hβ_pos : (0 : ℝ) < (β.norm.natAbs : ℝ) := by
              exact_mod_cast (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hβ_M).1).1
            have hΔ0 : 0 ≤ Δ_β β := le_min hDpos.le (by
              have : D ≤ X / (β.norm.natAbs : ℝ) := (le_div_iff₀ hβ_pos).mpr (by
                have := (le_div_iff₀ hDpos).mp hβ_le; linarith)
              linarith)
            have hΔle : Δ_β β ≤ D := min_le_left _ _
            have hsub_ioc : fundDomainIoc D (Δ_β β) ⊆ fundDomainIoc D D := fun γ hγ => by
              have ⟨hd, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hγ
              exact mem_fundDomainIoc_iff.mpr ⟨hd, hlo, by linarith⟩
            exact hfs hD_ge_Dfs hΔ0 hΔle A0 hA0_adm (fun γ hγ => hconv_le1 γ (hsub_ioc hγ))
        _ = (B_M.card : ℝ) * (D / (Real.log D) ^ 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hXD_ge1 : 1 ≤ X / D := (one_le_div hDpos).mpr (le_trans hDhi (Real.rpow_le_self_of_one_le hX1 (by linarith)))
    have hBM_card : (B_M.card : ℝ) ≤ C_fd * (X / D) :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (hCfd (X / D) hXD_ge1)
    have hL_big : 2 * (idealMainTermConst Y + 1) * C_fd * (3 : ℝ) ^ 10 ≤ L :=
      le_trans (by linarith) (le_trans (le_max_right _ _) hL_ge_req)
    have hlogD_pow : L ^ 10 ≤ (Real.log D) ^ 10 := pow_le_pow_left₀ hLpos.le hlogD_ge_L 10
    calc idealCompScale N Y * |∑ β ∈ B_M, ∑ γ ∈ fundDomainIoc D (Δ_β β), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)|
        ≤ idealCompScale N Y * ((C_fd * (X / D)) * (D / (Real.log D) ^ 10)) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_le (mul_le_mul_of_nonneg_right hBM_card (by positivity)))
            (idealCompScale_nonneg N Y)
      _ = (idealCompScale N Y * X) * (C_fd / (Real.log D) ^ 10) := by field_simp [hDpos.ne']
      _ = idealMainTermConst Y * C_fd * (N : ℝ) ^ 2 / (Real.log D) ^ 10 := by rw [hscale_X]; ring
      _ ≤ idealMainTermConst Y * C_fd * (N : ℝ) ^ 2 / L ^ 10 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hLpos 10) hlogD_pow
      _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
          have hL6_ge : 2 * idealMainTermConst Y * C_fd ≤ L ^ 6 := by
            have h1 : 2 * idealMainTermConst Y * C_fd ≤ L := by nlinarith [show (1 : ℝ) ≤ (3 : ℝ) ^ 10 by norm_num]
            exact le_trans h1 (le_self_pow₀ hLge1 (by norm_num : 6 ≠ 0))
          rw [div_le_iff₀ (pow_pos hLpos 10)]
          have hrew : (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) * L ^ 10 = (1 / 2 : ℝ) * L ^ 6 * (N : ℝ) ^ 2 := by
            field_simp [hLpos.ne']
          rw [hrew]; nlinarith [sq_nonneg (N : ℝ)]
  -- Step B: Split at `Squarefree (m * d)` and prove exact agreement on the squarefree part.
  have hvanish : ∀ γ ∈ fundDomainIoc D D, ¬ zStarRoughPred D γ →
      convDeg1Weight A0 γ - zStarModelWeight A0 D γ = 0 := by
    intro γ hγ hnr
    have h2 : zStarModelWeight A0 D γ = 0 := by unfold zStarModelWeight; simp [hnr]
    have h1 : convDeg1Weight A0 γ = 0 := by
      unfold convDeg1Weight
      have hempty : A0.filter (fun α₀ => ∃ π₁, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro α₀ hα ⟨π₁, hπ₁, hγ_eq⟩
        apply hnr
        intro q hq hqz hqd
        have hγn : γ.norm.natAbs = α₀.norm.natAbs * π₁.norm.natAbs := by
          conv_lhs => rw [hγ_eq]; rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
        rw [hγn] at hqd
        rcases hq.dvd_mul.mp hqd with hqα | hqπ
        · exact (hA0_adm α₀ hα).2.2 q hq hqz hqα
        · have heq : q = π₁.norm.natAbs := (Nat.prime_dvd_prime_iff_eq hq hπ₁.2).mp hqπ
          have hγ_gt : D < (γ.norm.natAbs : ℝ) := by
            have ⟨hdom, hlo, _⟩ := mem_fundDomainIoc_iff.mp hγ
            rwa [norm_natAbs_cast_eq_of_inFundDomain hdom]
          have hα_le := (hA0_adm α₀ hα).2.1
          have hπ_gt : D ^ (2 * τ) < (π₁.norm.natAbs : ℝ) := by
            have hα_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
              exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain (hA0_adm α₀ hα).1).ne'
            have h1 : D / (D / D ^ (2 * τ)) = D ^ (2 * τ) := by
              field_simp [hDpos.ne', (Real.rpow_pos_of_pos hDpos _).ne']
            have h2 : D / (α₀.norm.natAbs : ℝ) < (π₁.norm.natAbs : ℝ) := by
              rw [div_lt_iff₀ hα_pos]
              have : (π₁.norm.natAbs : ℝ) * (α₀.norm.natAbs : ℝ) = (γ.norm.natAbs : ℝ) := by
                rw [hγn]; push_cast; ring
              linarith
            have h3 : D / (D / D ^ (2 * τ)) ≤ D / (α₀.norm.natAbs : ℝ) :=
              div_le_div_of_nonneg_left hDpos.le hα_pos hα_le
            linarith
          have hqR : (q : ℝ) < (zStar D : ℝ) := by exact_mod_cast hqz
          rw [heq] at hqR; linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [h1, h2, sub_self]
  have hf_bound_γ : ∀ γ ∈ fundDomainIoc D D, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ 1 + C_mod * (4 * L) ^ 16 := by
    intro γ hγ
    have h1 : 0 ≤ convDeg1Weight A0 γ := Nat.cast_nonneg _
    have h2 : convDeg1Weight A0 γ ≤ 1 := hconv_le1 γ hγ
    have hz := hzmod_ub (γ.norm : ℝ) (mem_fundDomainIoc_iff.mp hγ).2.1.le
    have h3 : 0 ≤ zStarModelWeight A0 D γ := by
      unfold zStarModelWeight; split_ifs
      · exact hz.1
      · exact le_rfl
    have h4 : zStarModelWeight A0 D γ ≤ C_mod * (4 * L) ^ 16 := by
      unfold zStarModelWeight; split_ifs
      · exact hz.2
      · positivity
    rw [abs_le]; constructor <;> linarith
  have hf_bound_d : ∀ d : ℕ, D < (d : ℝ) → |f_int d| ≤ 1 + C_mod * (4 * L) ^ 16 := by
    intro d hdlo
    have h1 : 0 ≤ ind d := by dsimp only [ind]; split_ifs <;> norm_num
    have h2 : ind d ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    have hz := hzmod_ub (d : ℝ) hdlo.le
    rw [abs_le]; constructor <;> dsimp only [f_int, zStarModelNormWeight] <;> linarith
  have hsq_agree :
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          bIdealWeight N Y (m * d) * f_int d) =
      idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
          (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs)),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) := by
    have hcard_prod : ∀ m ∈ M_sub, ∀ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
        ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card =
        (B_M.filter (fun β => β.norm.natAbs = m)).card *
        ((fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d)).card := by
      intro m hm d hd
      have ⟨hd1, hsq_md⟩ := Finset.mem_filter.mp hd
      have ⟨hd_hs, hd_lo, hd_hi⟩ := Finset.mem_filter.mp hd1
      have ⟨hd_pos, hd_div, hd_rough⟩ := mem_harmanSiftSet_iff.mp hd_hs
      have ⟨hm_M, hm_le⟩ := Finset.mem_filter.mp hm
      have ⟨hm_pos, _, _, _, hm_pf⟩ := mem_primeProdSet_iff.mp hm_M
      have hmd_le : m * d ≤ 3 * N ^ 3 := le_trans (Nat.mul_le_mul_left m hd_div) (Nat.mul_div_le _ _)
      have hle_Y_of_dvd : ∀ p : ℕ, p.Prime → p ∣ primorial Y → p ≤ Y := by
        intro p hp hpP
        unfold primorial at hpP
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hpP
        have hq' := Finset.mem_filter.mp hq
        have heq := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
        have := (Finset.mem_Icc.mp hq'.1).2; omega
      have hmd_cop : Nat.Coprime (m * d) (primorial Y) := by
        refine Nat.Coprime.mul_left ?_ ?_
        · exact Nat.coprime_of_dvd fun p hp hpm hpP => by
            have h1 := (hm_pf p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)).1
            have h2 := hle_Y_of_dvd p hp hpP
            omega
        · exact Nat.coprime_of_dvd fun p hp hpd hpP => by
            have h2 := hle_Y_of_dvd p hp hpP
            exact hd_rough p hp (by omega) hpd
      rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun (p : CubicInt × CubicInt) _ => canonRep (p.1 * p.2)) ?_ ?_ ?_
      · rintro ⟨β, γ⟩ hp
        have ⟨hβ, hγ⟩ := Finset.mem_product.mp hp
        have ⟨hβ_B, hβ_m⟩ := Finset.mem_filter.mp hβ
        have ⟨hγ_I, hγ_d⟩ := Finset.mem_filter.mp hγ
        have hβ_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hβ_B).1).1
        have hγ_dom := (mem_fundDomainIoc_iff.mp hγ_I).1
        have hne : β * γ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hβ_dom) (ne_zero_of_inFundDomain hγ_dom)
        have hnorm : (canonRep (β * γ)).norm.natAbs = m * d := by
          rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul, hβ_m, hγ_d]
        have hcdom := canonRep_inFundDomain hne
        have hfd : canonRep (β * γ) ∈ fundDomainFinset (3 * (N : ℝ) ^ 3) := by
          rw [mem_fundDomainFinset]
          refine ⟨hcdom, ?_⟩
          rw [← norm_natAbs_cast_eq_of_inFundDomain hcdom, hnorm]
          exact_mod_cast hmd_le
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfd, ?_⟩, hnorm⟩
        exact hnorm.symm ▸ hmd_cop
      · rintro ⟨β₁, γ₁⟩ hp1 ⟨β₂, γ₂⟩ hp2 heq
        have ⟨hβ1, hγ1⟩ := Finset.mem_product.mp hp1
        have ⟨hβ2, hγ2⟩ := Finset.mem_product.mp hp2
        have hβ1_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hβ1).1).1).1
        have hβ2_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hβ2).1).1).1
        have hγ1_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ1).1).1
        have hγ2_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ2).1).1
        have hne1 : β₁ * γ₁ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hβ1_dom) (ne_zero_of_inFundDomain hγ1_dom)
        have hne2 : β₂ * γ₂ ≠ 0 := mul_ne_zero (ne_zero_of_inFundDomain hβ2_dom) (ne_zero_of_inFundDomain hγ2_dom)
        set z := canonRep (β₁ * γ₁)
        have hz_ne : z ≠ 0 := canonRep_ne_zero hne1
        have hz_norm : z.norm.natAbs = m * d := by
          dsimp only [z]; rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul,
            (Finset.mem_filter.mp hβ1).2, (Finset.mem_filter.mp hγ1).2]
        have hγ1_dvd : γ₁ ∣ z := (canonRep_associated hne1).dvd_iff_dvd_right.mpr (dvd_mul_left γ₁ β₁)
        have hγ2_dvd : γ₂ ∣ z := by
          rw [show z = canonRep (β₂ * γ₂) from heq]
          exact (canonRep_associated hne2).dvd_iff_dvd_right.mpr (dvd_mul_left γ₂ β₂)
        have hγ_eq : γ₁ = γ₂ :=
          (existsUnique_canonDivisor_of_squarefree_norm hz_ne hz_norm hsq_md).unique
            ⟨hγ1_dom, hγ1_dvd, (Finset.mem_filter.mp hγ1).2⟩
            ⟨hγ2_dom, hγ2_dvd, (Finset.mem_filter.mp hγ2).2⟩
        have hβ1_dvd : β₁ ∣ z := (canonRep_associated hne1).dvd_iff_dvd_right.mpr (dvd_mul_right β₁ γ₁)
        have hβ2_dvd : β₂ ∣ z := by
          rw [show z = canonRep (β₂ * γ₂) from heq]
          exact (canonRep_associated hne2).dvd_iff_dvd_right.mpr (dvd_mul_right β₂ γ₂)
        have hβ_eq : β₁ = β₂ :=
          (existsUnique_canonDivisor_of_squarefree_norm (m := d) (d := m) hz_ne (by rw [hz_norm, mul_comm]) (by rw [mul_comm]; exact hsq_md)).unique
            ⟨hβ1_dom, hβ1_dvd, (Finset.mem_filter.mp hβ1).2⟩
            ⟨hβ2_dom, hβ2_dvd, (Finset.mem_filter.mp hβ2).2⟩
        exact Prod.ext hβ_eq hγ_eq
      · intro z hz
        have ⟨hz_sift, hz_norm⟩ := Finset.mem_filter.mp hz
        have hz_fd := (Finset.mem_filter.mp hz_sift).1
        have hz_dom := (mem_fundDomainFinset.mp hz_fd).1
        have hz_ne : z ≠ 0 := ne_zero_of_inFundDomain hz_dom
        obtain ⟨γ, ⟨hγ_dom, ⟨w, hw⟩, hγ_norm⟩, _⟩ :=
          existsUnique_canonDivisor_of_squarefree_norm hz_ne hz_norm hsq_md
        have hw_ne : w ≠ 0 := fun h0 => hz_ne (by rw [hw, h0, mul_zero])
        have hw_norm : w.norm.natAbs = m := by
          have h1 : d * w.norm.natAbs = m * d := by
            rw [← hγ_norm, ← Int.natAbs_mul, ← CubicInt.norm_mul, ← hw, hz_norm, hγ_norm]
          exact Nat.eq_of_mul_eq_mul_right hd_pos (by linarith)
        set β := canonRep w
        have hβ_dom := canonRep_inFundDomain hw_ne
        have hβ_norm : β.norm.natAbs = m := by rw [canonRep_norm_natAbs, hw_norm]
        have hβ_mem : β ∈ B_M.filter (fun β' => β'.norm.natAbs = m) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hβ_dom, ?_⟩, hβ_norm.symm ▸ hm⟩, hβ_norm⟩
          rw [← norm_natAbs_cast_eq_of_inFundDomain hβ_dom, hβ_norm]; exact hm_le
        have hγ_mem : γ ∈ (fundDomainIoc D D).filter (fun γ' => γ'.norm.natAbs = d) := by
          refine Finset.mem_filter.mpr ⟨mem_fundDomainIoc_iff.mpr ⟨hγ_dom, ?_, ?_⟩, hγ_norm⟩
          · rw [← norm_natAbs_cast_eq_of_inFundDomain hγ_dom, hγ_norm]; exact hd_lo
          · rw [← norm_natAbs_cast_eq_of_inFundDomain hγ_dom, hγ_norm]; linarith
        refine ⟨(β, γ), Finset.mem_product.mpr ⟨hβ_mem, hγ_mem⟩, ?_⟩
        have hassoc : Associated (β * γ) z := by
          rw [hw, mul_comm β γ]; exact (Associated.refl γ).mul_mul (canonRep_associated hw_ne)
        rw [canonRep_eq_of_associated hassoc, canonRep_eq_self_of_inFundDomain hz_dom]
    have hLHS_rew :
        (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
            bIdealWeight N Y (m * d) * f_int d) =
        idealCompScale N Y * ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
            (((B_M.filter (fun β => β.norm.natAbs = m)).card : ℝ) *
             (((fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d)).card : ℝ)) * f_int d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      unfold bIdealWeight
      rw [hcard_prod m hm d hd, Nat.cast_mul]; ring
    rw [hLHS_rew]; congr 1
    have hrhs_step1 :
        ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs)),
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) =
        ∑ β ∈ B_M, ∑ γ ∈ ((fundDomainIoc D (Δ_β β)).filter (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
            (fun γ => zStarRoughPred D γ),
          f_int γ.norm.natAbs := by
      refine Finset.sum_congr rfl fun β _ => ?_
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have ⟨hγ_ioc, hsq_βγ⟩ := Finset.mem_filter.mp hγ
      have hγ_D : γ ∈ fundDomainIoc D D := by
        have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
        exact mem_fundDomainIoc_iff.mpr ⟨hdom, hlo, by linarith [min_le_left D (X / (β.norm.natAbs : ℝ) - D)]⟩
      by_cases hr : zStarRoughPred D γ
      · simp only [hr, ↓reduceIte]
        have hsq_γ : Squarefree γ.norm.natAbs := hsq_βγ.squarefree_of_dvd (dvd_mul_left _ _)
        have hc := convDeg1Weight_eq_indicator_of_squarefree hDpos S_prev
          (fun u hu => (hS_prev u hu).2.1) (fun u hu => ⟨(hS_prev u hu).1, (hS_prev u hu).2.2.2⟩)
          γ hγ_D hsq_γ
        have hz : zStarModelWeight A0 D γ = zStarModelNormWeight A0 D γ.norm.natAbs := by
          unfold zStarModelWeight zStarModelNormWeight zStarModelRealWeight
          simp only [hr, ↓reduceIte]
          rw [← norm_natAbs_cast_eq_of_inFundDomain (mem_fundDomainIoc_iff.mp hγ_D).1]
        rw [hc, hz]
      · simp only [hr, ↓reduceIte]
        exact (hvanish γ hγ_D hr).symm
    rw [hrhs_step1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun β : CubicInt => β.norm.natAbs) (t := M_sub)
      (fun β hβ => (Finset.mem_filter.mp hβ).2)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hinner_const : ∀ β ∈ B_M.filter (fun β' => β'.norm.natAbs = m),
        ∑ γ ∈ ((fundDomainIoc D (Δ_β β)).filter (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
            (fun γ => zStarRoughPred D γ), f_int γ.norm.natAbs =
        ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          (((fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d)).card : ℝ) * f_int d := by
      intro β hβ
      have hβm : β.norm.natAbs = m := (Finset.mem_filter.mp hβ).2
      have hm_pos : 0 < m := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1
      set T_d := ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d))
      set S_γ := ((fundDomainIoc D (Δ_β β)).filter (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
          (fun γ => zStarRoughPred D γ)
      have hmaps_γ : ∀ γ ∈ S_γ, γ.norm.natAbs ∈ T_d := by
        intro γ hγ
        have ⟨hγ1, hrough⟩ := Finset.mem_filter.mp hγ
        have ⟨hγ_ioc, hsq⟩ := Finset.mem_filter.mp hγ1
        have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
        have hcast := norm_natAbs_cast_eq_of_inFundDomain hdom
        have hhi2D : (γ.norm.natAbs : ℝ) ≤ 2 * D := by linarith [min_le_left D (X / (β.norm.natAbs : ℝ) - D)]
        have hhiX : (γ.norm.natAbs : ℝ) ≤ X / (m : ℝ) := by
          dsimp only [Δ_β] at hhi
          rw [hβm] at hhi
          linarith [min_le_right D (X / (m : ℝ) - D)]
        have hmd_le : m * γ.norm.natAbs ≤ 3 * N ^ 3 := by
          have h1 : (m : ℝ) * (γ.norm.natAbs : ℝ) ≤ X := by
            have := (le_div_iff₀ (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm_pos)).mp hhiX; linarith
          dsimp only [X] at h1; exact_mod_cast h1
        have hle_div : γ.norm.natAbs ≤ 3 * N ^ 3 / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hmd_le)
        have hpos_γ : 1 ≤ γ.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hdom).ne'
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_harmanSiftSet_iff.mpr ⟨hpos_γ, hle_div, hrough⟩,
          hcast.symm ▸ hlo, hhi2D⟩, hβm ▸ hsq⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubicInt => γ.norm.natAbs) (t := T_d) hmaps_γ]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hfib_eq : S_γ.filter (fun γ => γ.norm.natAbs = d) = (fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d) := by
        ext γ
        simp only [S_γ, Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨hγ_ioc, _⟩, _⟩, rfl⟩
          have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
          exact ⟨mem_fundDomainIoc_iff.mpr ⟨hdom, hlo, by linarith [min_le_left D (X / (β.norm.natAbs : ℝ) - D)]⟩, rfl⟩
        · rintro ⟨hγ_D, rfl⟩
          have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hγ_D
          have ⟨hd1, hsq⟩ := Finset.mem_filter.mp hd
          have ⟨hd_hs, _, _⟩ := Finset.mem_filter.mp hd1
          have ⟨_, hd_div, hrough⟩ := mem_harmanSiftSet_iff.mp hd_hs
          have hmd_le : (m : ℝ) * (γ.norm.natAbs : ℝ) ≤ X := by
            have : m * γ.norm.natAbs ≤ 3 * N ^ 3 := le_trans (Nat.mul_le_mul_left m hd_div) (Nat.mul_div_le _ _)
            dsimp only [X]; exact_mod_cast this
          have hcast := norm_natAbs_cast_eq_of_inFundDomain hdom
          have hle_X : (γ.norm : ℝ) ≤ X / (β.norm.natAbs : ℝ) := by
            rw [hβm, le_div_iff₀ (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm_pos), ← hcast]; linarith
          refine ⟨⟨⟨mem_fundDomainIoc_iff.mpr ⟨hdom, hlo, ?_⟩, hβm.symm ▸ hsq⟩, hrough⟩, rfl⟩
          have : D + Δ_β β = min (2 * D) (X / (β.norm.natAbs : ℝ)) := by
            dsimp only [Δ_β]; rw [add_min]; congr 1 <;> ring
          rw [this]; exact le_min (by linarith) hle_X
      rw [hfib_eq]
      calc ∑ γ ∈ (fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d), f_int γ.norm.natAbs
          = ∑ _γ ∈ (fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d), f_int d :=
            Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2]
        _ = (((fundDomainIoc D D).filter (fun γ => γ.norm.natAbs = d)).card : ℝ) * f_int d := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner_const, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  -- Step C: Non-squarefree excision on both sides.
  set L_exc : ℕ := zStar D - 1
  have hLexc_ge1 : 1 ≤ L_exc := by omega
  have hLexc_ge_half : Real.exp (L ^ ((1 : ℝ) / 4)) / 2 ≤ (L_exc : ℝ) := by
    have h1 : (L_exc : ℝ) = (zStar D : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ zStar D)
    have hexp_ge4 : 4 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := by
      have hL4 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ≤ L := by linarith
        have := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h16r : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have h2 : Real.exp 2 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr hL4
      have he2 : 4 ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    linarith
  set BadZ := (fundDomainFinset X).filter (fun z => ∃ q : ℕ, q.Prime ∧ L_exc < q ∧ q ^ 2 ∣ z.norm.natAbs)
  have hBadZ_card : (BadZ.card : ℝ) ≤ C_sq * X / (L_exc : ℝ) := hCsq hX1 hLexc_ge1
  have hsq_of_rough : ∀ {m d : ℕ}, m ∈ M_sub → (∀ p : ℕ, p.Prime → p < zStar D → ¬ p ∣ d) →
      ¬ Squarefree (m * d) → ∃ q : ℕ, q.Prime ∧ L_exc < q ∧ q ^ 2 ∣ m * d := by
    intro m d hm hd_rough hnsq
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, hq, hq2⟩ := hnsq
    refine ⟨q, hq, ?_, by simpa [sq] using hq2⟩
    by_contra hle
    have hq_lt : q < zStar D := by omega
    have hq_dvd_md : q ∣ m * d := dvd_trans (dvd_mul_right q q) hq2
    rcases hq.dvd_mul.mp hq_dvd_md with hqm | hqd
    · have ⟨hm1, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1
      have := (hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩)).1
      omega
    · exact hd_rough q hq hq_lt hqd
  have hrem_int :
      |∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          bIdealWeight N Y (m * d) * f_int d| ≤
        idealCompScale N Y * ((2 : ℝ) ^ K_div * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) := by
    calc |∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
            bIdealWeight N Y (m * d) * f_int d|
        ≤ ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
            bIdealWeight N Y (m * d) * (1 + C_mod * (4 * L) ^ 16) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_))
          rw [abs_mul, abs_of_nonneg (bIdealWeight_nonneg N Y (m * d))]
          exact mul_le_mul_of_nonneg_left (hf_bound_d d (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2.1)
            (bIdealWeight_nonneg N Y (m * d))
      _ = idealCompScale N Y * ((1 + C_mod * (4 * L) ^ 16) *
            ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
              (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by unfold bIdealWeight; ring
      _ ≤ idealCompScale N Y * ((1 + C_mod * (4 * L) ^ 16) * ((2 : ℝ) ^ K_div * (BadZ.card : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (idealCompScale_nonneg N Y)
          have hnat : ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
                ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card ≤
              2 ^ K_div * BadZ.card := by
            have h1 : ∀ m ∈ M_sub,
                ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
                  ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card ≤
                (BadZ.filter (fun z => m ∣ z.norm.natAbs)).card := by
              intro m hm
              have hm_pos : 0 < m := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1
              rw [← Finset.card_biUnion]
              · refine Finset.card_le_card fun z hz => ?_
                obtain ⟨d, hd, hz_mem⟩ := Finset.mem_biUnion.mp hz
                have ⟨hz_sift, hz_norm⟩ := Finset.mem_filter.mp hz_mem
                have ⟨hd1, hnsq⟩ := Finset.mem_filter.mp hd
                have hd_rough := (mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hd1).1).2.2
                have hz_fd : z ∈ fundDomainFinset X := by
                  have h := (Finset.mem_filter.mp hz_sift).1
                  dsimp only [X]; push_cast; exact h
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz_fd, hz_norm.symm ▸ hsq_of_rough hm hd_rough hnsq⟩,
                  ⟨d, hz_norm⟩⟩
              · intro d1 _ d2 _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro z h1 h2
                exact hne (Nat.eq_of_mul_eq_mul_left hm_pos ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            calc ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                    (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
                    ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card
                ≤ ∑ m ∈ M_sub, (BadZ.filter (fun z => m ∣ z.norm.natAbs)).card := Finset.sum_le_sum h1
              _ = ∑ z ∈ BadZ, (M_sub.filter (fun m => m ∣ z.norm.natAbs)).card := by
                  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
              _ ≤ ∑ _z ∈ BadZ, 2 ^ K_div := Finset.sum_le_sum fun z hz => by
                  have ⟨hz_dom, hz_le⟩ := mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1
                  have hz_pos : 1 ≤ z.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hz_dom).ne'
                  have hz_leX : (z.norm.natAbs : ℝ) ≤ X := by rw [norm_natAbs_cast_eq_of_inFundDomain hz_dom]; exact hz_le
                  exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
                    (card_primeProdSet_divisors_le hX1 hτ0 hUlo hz_pos hz_leX)
              _ = 2 ^ K_div * BadZ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have hcast : ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
                (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card : ℝ) =
              ((∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
                ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d)).card : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hcast]; exact_mod_cast hnat
      _ = idealCompScale N Y * ((2 : ℝ) ^ K_div * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) := by ring
  have hrem_lift :
      |idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
          (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs)),
        (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
        idealCompScale N Y * (C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (idealCompScale_nonneg N Y)]
    refine mul_le_mul_of_nonneg_left ?_ (idealCompScale_nonneg N Y)
    have hdrop : ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs)),
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) =
        ∑ β ∈ B_M, ∑ γ ∈ ((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
            (fun γ => zStarRoughPred D γ),
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) := by
      refine Finset.sum_congr rfl fun β _ => ?_
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      have hγ_D : γ ∈ fundDomainIoc D D := by
        have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ).1
        exact mem_fundDomainIoc_iff.mpr ⟨hdom, hlo, by linarith [min_le_left D (X / (β.norm.natAbs : ℝ) - D)]⟩
      split_ifs with hr
      · rfl
      · exact (hvanish γ hγ_D hr).symm
    rw [hdrop]
    calc |∑ β ∈ B_M, ∑ γ ∈ ((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
            (fun γ => zStarRoughPred D γ), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)|
        ≤ ∑ β ∈ B_M, ∑ γ ∈ ((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
            (fun γ => zStarRoughPred D γ), (1 + C_mod * (4 * L) ^ 16) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun β _ =>
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun γ hγ => ?_))
          have hγ_D : γ ∈ fundDomainIoc D D := by
            have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
            exact mem_fundDomainIoc_iff.mpr ⟨hdom, hlo, by linarith [min_le_left D (X / (β.norm.natAbs : ℝ) - D)]⟩
          exact hf_bound_γ γ hγ_D
      _ = (1 + C_mod * (4 * L) ^ 16) *
            ((∑ β ∈ B_M, (((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
                (fun γ => zStarRoughPred D γ)).card : ℕ) : ℝ) := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]; ring
      _ ≤ (1 + C_mod * (4 * L) ^ 16) * (C_mult * (BadZ.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnat : ∑ β ∈ B_M, (((fundDomainIoc D (Δ_β β)).filter
                (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
                (fun γ => zStarRoughPred D γ)).card ≤
              (2 ^ K_div * 3 ^ r) * BadZ.card := by
            have hper_β : ∀ β ∈ B_M,
                (((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
                  (fun γ => zStarRoughPred D γ)).card ≤
                (BadZ.filter (fun z => β.norm.natAbs ∣ z.norm.natAbs)).card := by
              intro β hβ
              have ⟨hβ_fd, hβ_M⟩ := Finset.mem_filter.mp hβ
              have hβ_dom := (mem_fundDomainFinset.mp hβ_fd).1
              have hβ_ne : β ≠ 0 := ne_zero_of_inFundDomain hβ_dom
              refine Finset.card_le_card_of_injOn (fun γ => canonRep (β * γ)) ?_ ?_
              · intro γ hγ
                have ⟨hγ1, hrough⟩ := Finset.mem_filter.mp hγ
                have ⟨hγ_ioc, hnsq⟩ := Finset.mem_filter.mp hγ1
                have ⟨hγ_dom, _, hγ_hi⟩ := mem_fundDomainIoc_iff.mp hγ_ioc
                have hne : β * γ ≠ 0 := mul_ne_zero hβ_ne (ne_zero_of_inFundDomain hγ_dom)
                have hnorm_z : (canonRep (β * γ)).norm.natAbs = β.norm.natAbs * γ.norm.natAbs := by
                  rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
                have hle_X : ((canonRep (β * γ)).norm : ℝ) ≤ X := by
                  have hhiX : (γ.norm : ℝ) ≤ X / (β.norm.natAbs : ℝ) := by
                    have := min_le_right D (X / (β.norm.natAbs : ℝ) - D); linarith
                  have hβpos : (0 : ℝ) < (β.norm.natAbs : ℝ) :=
                    by exact_mod_cast (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hβ_M).1).1
                  rw [← norm_natAbs_cast_eq_of_inFundDomain (canonRep_inFundDomain hne),
                    hnorm_z, Nat.cast_mul, norm_natAbs_cast_eq_of_inFundDomain hγ_dom]
                  have := (le_div_iff₀ hβpos).mp hhiX; linarith
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr
                  ⟨canonRep_inFundDomain hne, hle_X⟩, hnorm_z.symm ▸ hsq_of_rough hβ_M hrough hnsq⟩,
                  ⟨γ.norm.natAbs, hnorm_z⟩⟩
              · intro γ₁ h₁ γ₂ h₂ heq
                have h1_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).1
                have h2_dom := (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).1
                have hne1 : β * γ₁ ≠ 0 := mul_ne_zero hβ_ne (ne_zero_of_inFundDomain h1_dom)
                have hne2 : β * γ₂ ≠ 0 := mul_ne_zero hβ_ne (ne_zero_of_inFundDomain h2_dom)
                have heq' : canonRep (β * γ₁) = canonRep (β * γ₂) := heq
                have hassoc : Associated (β * γ₁) (β * γ₂) :=
                  (canonRep_associated hne1).symm.trans (by rw [heq']; exact canonRep_associated hne2)
                rcases hassoc with ⟨u, hu⟩
                have hγ_eq : γ₁ * (u : CubicInt) = γ₂ := mul_left_cancel₀ hβ_ne (by linear_combination hu)
                have hcr := canonRep_eq_of_associated ⟨u, hγ_eq⟩
                rwa [canonRep_eq_self_of_inFundDomain h1_dom, canonRep_eq_self_of_inFundDomain h2_dom] at hcr
            calc ∑ β ∈ B_M, (((fundDomainIoc D (Δ_β β)).filter (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs))).filter
                    (fun γ => zStarRoughPred D γ)).card
                ≤ ∑ β ∈ B_M, (BadZ.filter (fun z => β.norm.natAbs ∣ z.norm.natAbs)).card := Finset.sum_le_sum hper_β
              _ = ∑ z ∈ BadZ, (B_M.filter (fun β => β.norm.natAbs ∣ z.norm.natAbs)).card := by
                  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
              _ ≤ ∑ _z ∈ BadZ, (2 ^ K_div * 3 ^ r) := Finset.sum_le_sum fun z hz => by
                  have ⟨hz_dom, hz_le⟩ := mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1
                  have hz_pos : 1 ≤ z.norm.natAbs := Int.natAbs_pos.mpr (norm_pos_of_inFundDomain hz_dom).ne'
                  have hz_leX : (z.norm.natAbs : ℝ) ≤ X := by rw [norm_natAbs_cast_eq_of_inFundDomain hz_dom]; exact hz_le
                  set M_z := M_sub.filter (fun m => m ∣ z.norm.natAbs)
                  have hMz_card : M_z.card ≤ 2 ^ K_div :=
                    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
                      (card_primeProdSet_divisors_le hX1 hτ0 hUlo hz_pos hz_leX)
                  have hfib : (B_M.filter (fun β => β.norm.natAbs ∣ z.norm.natAbs)).card =
                      ∑ m ∈ M_z, ((B_M.filter (fun β => β.norm.natAbs ∣ z.norm.natAbs)).filter (fun β => β.norm.natAbs = m)).card :=
                    Finset.card_eq_sum_card_fiberwise fun β hβ =>
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2, (Finset.mem_filter.mp hβ).2⟩
                  rw [hfib]
                  calc ∑ m ∈ M_z, ((B_M.filter (fun β => β.norm.natAbs ∣ z.norm.natAbs)).filter (fun β => β.norm.natAbs = m)).card
                      ≤ ∑ _m ∈ M_z, 3 ^ r := Finset.sum_le_sum fun m hm => by
                        have hmM := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
                        have ⟨hm1, _, hmsq, hmr, _⟩ := mem_primeProdSet_iff.mp hmM
                        have hsub : (B_M.filter (fun β => β.norm.natAbs ∣ z.norm.natAbs)).filter (fun β => β.norm.natAbs = m) ⊆
                            (fundDomainFinset (m : ℝ)).filter (fun β => β.norm.natAbs = m) := by
                          intro β hβ
                          have ⟨hβ1, hβm⟩ := Finset.mem_filter.mp hβ
                          have hβ_dom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hβ1).1).1).1
                          exact Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hβ_dom,
                            by rw [← norm_natAbs_cast_eq_of_inFundDomain hβ_dom, hβm]⟩, hβm⟩
                        exact le_trans (Finset.card_le_card hsub)
                          (card_fundDomain_norm_eq_le_three_pow r hm1 hmsq hmr)
                    _ = M_z.card * 3 ^ r := by rw [Finset.sum_const, smul_eq_mul]
                    _ ≤ 2 ^ K_div * 3 ^ r := Nat.mul_le_mul_right _ hMz_card
              _ = (2 ^ K_div * 3 ^ r) * BadZ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          dsimp only [C_mult]
          exact_mod_cast hnat
      _ = C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ) := by ring
  have hsplit_int :
      (∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * f_int d) =
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => Squarefree (m * d)),
          bIdealWeight N Y (m * d) * f_int d) +
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          bIdealWeight N Y (m * d) * f_int d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  have hsplit_lift :
      FullSum =
      idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
          (fun γ => Squarefree (β.norm.natAbs * γ.norm.natAbs)), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) +
      idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
          (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs)), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) := by
    dsimp only [FullSum]; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  have hrew_tot :
      (∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * f_int d) =
      FullSum +
      (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
          bIdealWeight N Y (m * d) * f_int d) -
      idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
          (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs)), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) := by
    linarith [hsplit_int, hsplit_lift, hsq_agree]
  rw [hrew_tot]
  have ht1 := abs_sub
    (FullSum + ∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
      bIdealWeight N Y (m * d) * f_int d)
    (idealCompScale N Y * ∑ β ∈ B_M, ∑ γ ∈ (fundDomainIoc D (Δ_β β)).filter
        (fun γ => ¬ Squarefree (β.norm.natAbs * γ.norm.natAbs)), (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))
  have ht2 := abs_add_le FullSum
    (∑ m ∈ M_sub, ∑ d ∈ ((harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D)).filter (fun d => ¬ Squarefree (m * d)),
      bIdealWeight N Y (m * d) * f_int d)
  have h2K_le : (2 : ℝ) ^ K_div ≤ C_mult := by
    dsimp only [C_mult]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K_div]
  have hrem_tot :
      idealCompScale N Y * ((2 : ℝ) ^ K_div * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) +
      idealCompScale N Y * (C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) ≤
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
    have hL16 : 1 + C_mod * (4 * L) ^ 16 ≤ ((4 : ℝ) ^ 16 * C_mod + 1) * L ^ 16 := by
      have h1 : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hLge1
      have h2 : (4 * L) ^ 16 = (4 : ℝ) ^ 16 * L ^ 16 := mul_pow 4 L 16
      rw [h2]; nlinarith
    have hlim := hN₁ N hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hLpos.le 20) (Real.exp_pos _).le)] at hlim
    have hexp_pos : 0 < Real.exp (L ^ ((1 : ℝ) / 4)) := Real.exp_pos _
    have hBad_exp : (BadZ.card : ℝ) ≤ 2 * C_sq * X / Real.exp (L ^ ((1 : ℝ) / 4)) := by
      calc (BadZ.card : ℝ) ≤ C_sq * X / (L_exc : ℝ) := hBadZ_card
        _ ≤ C_sq * X / (Real.exp (L ^ ((1 : ℝ) / 4)) / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg hCsq_pos.le hXpos.le) (div_pos hexp_pos (by norm_num)) hLexc_ge_half
        _ = 2 * C_sq * X / Real.exp (L ^ ((1 : ℝ) / 4)) := by ring
    have hCmult_nn : 0 ≤ C_mult := mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    have h4C_nn : 0 ≤ (4 : ℝ) ^ 16 * C_mod + 1 := by linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) 16) hCmod_pos.le]
    have hmain_le : 2 * idealCompScale N Y * C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ) ≤
        B_err * (N : ℝ) ^ 2 * (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) := by
      have h1 : 2 * idealCompScale N Y * C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ) ≤
          2 * idealCompScale N Y * C_mult * (((4 : ℝ) ^ 16 * C_mod + 1) * L ^ 16) * (2 * C_sq * X / Real.exp (L ^ ((1 : ℝ) / 4))) := by
        have hnn_pre : 0 ≤ 2 * idealCompScale N Y * C_mult :=
          mul_nonneg (mul_nonneg (by norm_num) (idealCompScale_nonneg N Y)) hCmult_nn
        have hstep1 := mul_le_mul_of_nonneg_left hL16 hnn_pre
        exact mul_le_mul hstep1 hBad_exp (Nat.cast_nonneg _)
          (mul_nonneg hnn_pre (mul_nonneg h4C_nn (pow_nonneg hLpos.le 16)))
      have hrew : 2 * idealCompScale N Y * C_mult * (((4 : ℝ) ^ 16 * C_mod + 1) * L ^ 16) *
            (2 * C_sq * X / Real.exp (L ^ ((1 : ℝ) / 4))) =
          (4 * idealMainTermConst Y * C_mult * ((4 : ℝ) ^ 16 * C_mod + 1) * C_sq) *
            (N : ℝ) ^ 2 * (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) := by
        calc 2 * idealCompScale N Y * C_mult * (((4 : ℝ) ^ 16 * C_mod + 1) * L ^ 16) *
              (2 * C_sq * X / Real.exp (L ^ ((1 : ℝ) / 4)))
            = 4 * (idealCompScale N Y * X) * C_mult * ((4 : ℝ) ^ 16 * C_mod + 1) * C_sq *
              (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) := by ring
          _ = (4 * idealMainTermConst Y * C_mult * ((4 : ℝ) ^ 16 * C_mod + 1) * C_sq) *
              (N : ℝ) ^ 2 * (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) := by rw [hscale_X]; ring
      have hcoef : 4 * idealMainTermConst Y * C_mult * ((4 : ℝ) ^ 16 * C_mod + 1) * C_sq ≤ B_err := by
        dsimp only [B_err]
        have hprod1 := mul_le_mul (show idealMainTermConst Y ≤ idealMainTermConst Y + 1 by linarith)
          (show C_mult ≤ C_mult + 1 by linarith) hCmult_nn (by linarith)
        have hprod2 := mul_le_mul le_rfl (show C_sq ≤ C_sq + 1 by linarith) hCsq_pos.le h4C_nn
        have hprod12 := mul_le_mul hprod1 hprod2 (mul_nonneg h4C_nn hCsq_pos.le) (mul_nonneg (by linarith) (by linarith))
        have hnn_rhs : 0 ≤ (idealMainTermConst Y + 1) * (C_mult + 1) * (((4 : ℝ) ^ 16 * C_mod + 1) * (C_sq + 1)) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg h4C_nn (by linarith))
        linarith [show 4 * idealMainTermConst Y * C_mult * ((4 : ℝ) ^ 16 * C_mod + 1) * C_sq =
            4 * (idealMainTermConst Y * C_mult * (((4 : ℝ) ^ 16 * C_mod + 1) * C_sq)) by ring,
          show 100 * (idealMainTermConst Y + 1) * (C_mult + 1) * ((4 : ℝ) ^ 16 * C_mod + 1) * (C_sq + 1) =
            100 * ((idealMainTermConst Y + 1) * (C_mult + 1) * (((4 : ℝ) ^ 16 * C_mod + 1) * (C_sq + 1))) by ring]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg (N : ℝ)))
        (div_nonneg (pow_nonneg hLpos.le 16) hexp_pos.le)
      linarith
    have hL20_eq : L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4)) = (L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4))) / L ^ 4 := by
      field_simp [hLpos.ne']
    have hfin : B_err * (N : ℝ) ^ 2 * (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
      rw [hL20_eq]
      have h1 : B_err * (L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4))) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hlim.le hBerr_pos.le
        have hsimp : B_err * (1 / (4 * B_err)) = 1 / 4 := by field_simp [hBerr_pos.ne']
        linarith
      have hN2L4_nn : 0 ≤ (N : ℝ) ^ 2 / L ^ 4 := div_nonneg (sq_nonneg (N : ℝ)) (pow_nonneg hLpos.le 4)
      have h2 := mul_le_mul_of_nonneg_right h1 hN2L4_nn
      linarith [show B_err * (N : ℝ) ^ 2 * ((L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4))) / L ^ 4) =
          (B_err * (L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4)))) * ((N : ℝ) ^ 2 / L ^ 4) by ring]
    have hsum_le : idealCompScale N Y * ((2 : ℝ) ^ K_div * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) +
        idealCompScale N Y * (C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) ≤
        2 * idealCompScale N Y * C_mult * (1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ) := by
      have hnn : 0 ≤ idealCompScale N Y * ((1 + C_mod * (4 * L) ^ 16) * (BadZ.card : ℝ)) :=
        mul_nonneg (idealCompScale_nonneg N Y) (mul_nonneg (by positivity) (Nat.cast_nonneg BadZ.card))
      have h1 := mul_le_mul_of_nonneg_right h2K_le hnn
      linarith
    linarith
  linarith

end

end HeathBrown2001
