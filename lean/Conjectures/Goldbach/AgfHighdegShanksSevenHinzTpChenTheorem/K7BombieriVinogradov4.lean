import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BV4a

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 4: Unweighted Prime Count `shanks_bv_boxW_prime_count`

This module assembles the full Bombieri-Vinogradov theorem `shanks_bv_boxW_prime_count` on `boxWPrimes w`
for balanced totally-positive targets `IsBalancedTP w` and primary moduli up to `√(N w) / (log (N w))^B`:
1. Subdivide `boxW w` into `M0^3` pairwise-disjoint half-open cells `gridSubBox (boxWLo w) (boxWHi w) M0 r`
   with `M0 = ⌈(Real.log S) ^ m_exp⌉₊` (`S = (N w)^(1/3)`), removing the log weight from `CMGold.pwt`
   with uniform `(7 / M0)` precision on each cell.
2. On each closed cell `embBox L_r U_r`, apply `shanks_vaughan_identity` with `U_cut = V_cut = ⌊S^(1/2)⌋₊`:
   - Type-I sums (`S₁_approx`, `S₂`) are bounded by `typeI_embBox_bv_error`;
   - Prime-power replacements (`pwt - wt` and `kTypeIIPrimePowDiff`) are bounded by
     `embBox_pwt_sub_wt_bv_bound` and `typeII_pwt_sub_wt_bv_bound`;
   - Type-II bilinear sums (`α_r` supported on `S^(3/8) ≤ N m ≤ S^(21/8)`, `β_pwt` prime-supported)
     are bounded by `shanks_bilinear_bv` with Siegel-Walfisz discharged by `embBox_sw_pwt_nonprincipal`;
   - Log-variation and straddling prime-annulus remainders (`S₁_rem`, `Δ_straddle`) split into
     `O(S^2)` cell boundaries (`cell_sdiff_bv_bound`) plus disjoint cell interiors summing once over
     `boxW w` (`boxW_kTau_rem_bv_bound`, `boxW_straddle_bv_bound`).
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

private lemma exists_log_rpow_le_rpow_bv (P : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x → (Real.log x) ^ P ≤ x ^ s := by
  have hev := ((isLittleO_log_rpow_rpow_atTop P hs).bound zero_lt_one).and
    (Filter.eventually_ge_atTop (2 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  refine ⟨max 2 X0, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hb, hx2⟩ := hX0 x ((le_max_right _ _).trans hx)
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le P),
    Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le s)] at hb
  exact hb

set_option maxHeartbeats 8000000 in
/-- Bombieri-Vinogradov theorem for unweighted primes in the thin 3D box `boxW w` (`IsBalancedTP w`):
since `spanI_injOn_boxW` guarantees at most one generator per prime ideal in `boxW w`, the main term
for `p ∈ boxWPrimes w` with `d ∣ w - p` (`IsCoprime w d`) is `((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)`. -/
theorem shanks_bv_boxW_prime_count (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ w : 𝓞 K7, IsBalancedTP w → 2 ≤ CMGold.nrm w →
      ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.sqrt (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ B →
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
          |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          C * (CMGold.nrm w : ℝ) / (Real.log (CMGold.nrm w : ℝ)) ^ A := by
  have hkb := kBallConst_pos
  let a_nat : ℕ := ⌈A⌉₊ + 1
  let m_exp : ℕ := a_nat + 12
  let A_bilin : ℝ := ((3 * m_exp + a_nat + 4 : ℕ) : ℝ)
  let A_th : ℝ := ((a_nat + 12 : ℕ) : ℝ)
  have hA_bilin : 0 < A_bilin := by dsimp [A_bilin, m_exp, a_nat]; positivity
  have hA_th : 0 < A_th := by dsimp [A_th, a_nat]; positivity
  have hm1_top : 1 ≤ m_exp := by dsimp [m_exp]; omega
  obtain ⟨B_bilin, C_rem, C_bilin, C_tI, C_op, C_tp, C_sd, C_τ40,
    hB_pos, hC_rem, hC_bilin, hC_tI, hC_op, hC_tp, hC_sd, hC_τ40, hcells_decomp⟩ :=
    bv_boxW_cells_decomposition m_exp hm1_top A_bilin hA_bilin
  obtain ⟨C_str, hC_str, hstraddle⟩ := boxW_straddle_bv_bound A_th hA_th
  -- Polylog vs power threshold for all power-saving terms (`S^(-1/6)`, `S^(-7/40)`, `S^(-37/40)`):
  -- absorb `(Real.log S) ^ (3 * m_exp + a_nat + 12) ≤ S ^ (1 / 10)`!
  let P_poly : ℝ := ((3 * m_exp + a_nat + 12 : ℕ) : ℝ)
  obtain ⟨S_poly, hS_poly2, hpoly_le⟩ := exists_log_rpow_le_rpow_bv P_poly (s := 1 / (10 : ℝ)) (by norm_num)
  let S_sw_thr : ℝ := Real.exp (8 * max 8 ((8 : ℝ) ^ B_bilin))
  let S0 : ℝ := max (max 1024 S_poly) S_sw_thr
  have hS0_ge1024 : 1024 ≤ S0 := (le_max_left _ _).trans (le_max_left _ _)
  let X_max : ℝ := S0 ^ 3
  have hX_max_ge8 : 8 ≤ X_max :=
    (by norm_num : (8 : ℝ) ≤ 1024 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hS0_ge1024 3)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let Q_max_small : ℝ := Real.sqrt X_max / (Real.log (2 : ℝ)) ^ B_bilin
  let C_small : ℝ :=
    (kBallConst * Q_max_small) * (4 * kBallConst * X_max) * (Real.log X_max) ^ A / 2 + 1
  have hC_small_pos : 0 < C_small := by
    dsimp [C_small, Q_max_small]
    have hlogX_pos : 0 < Real.log X_max := Real.log_pos (by linarith)
    positivity
  let C_large : ℝ :=
    (3 : ℝ) ^ a_nat *
      ((2 * kBallConst) ^ 4 +
        120 * C_rem +
        8 * C_bilin +
        64 * C_tI * c_hi_boxW ^ 2 +
        64 * C_op +
        128 * C_tp +
        256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) +
        64 * C_str * ((12 : ℝ) ^ A_th + 8))
  have hC_large_pos : 0 < C_large := by dsimp [C_large]; positivity
  refine ⟨B_bilin, max C_small C_large, hB_pos, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro w hw hnw2 Q hQ hQ_le
  let Xw : ℝ := (CMGold.nrm w : ℝ)
  have hXw_ge2 : 2 ≤ Xw := by dsimp [Xw]; exact_mod_cast hnw2
  have hXw_pos : 0 < Xw := by linarith
  have hlogX_pos : 0 < Real.log Xw := Real.log_pos (by linarith)
  have hdenA_pos : 0 < (Real.log Xw) ^ A := Real.rpow_pos_of_pos hlogX_pos A
  let S : ℝ := Xw ^ (1 / (3 : ℝ))
  have hS3 : S ^ 3 = Xw := cube_rpow_one_third hXw_pos.le
  by_cases hS_small : S < S0
  · -- Small-`S` regime (`Xw < S0 ^ 3 = X_max`): finite bounded range
    have hXw_le_max : Xw ≤ X_max := by
      rw [← hS3]
      exact pow_le_pow_left₀ (by positivity) hS_small.le 3
    have hlogX_ge2 : Real.log (2 : ℝ) ≤ Real.log Xw := Real.log_le_log (by norm_num) hXw_ge2
    have hlogX_le_max : Real.log Xw ≤ Real.log X_max := Real.log_le_log hXw_pos hXw_le_max
    have hQ_le_max : (Q : ℝ) ≤ Q_max_small := by
      refine hQ_le.trans ?_
      dsimp [Q_max_small]
      exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hXw_le_max)
        (Real.rpow_pos_of_pos hlog2_pos B_bilin)
        (Real.rpow_le_rpow hlog2_pos.le hlogX_ge2 hB_pos.le)
    have hbox_card : ((boxW w).card : ℝ) ≤ 2 * kBallConst * X_max := by
      have hinj : Set.InjOn primary (boxW w : Set (𝓞 K7)) :=
        primary_injOn_embBox
          (fun v => by have := hw.1 v; unfold boxWLo; positivity)
          (fun v => by unfold boxWLo boxWHi; linarith [hw.1 v])
      have hsub_p : (boxW w).image primary ⊆ kPrimaryBall (boxWXtilde w) := by
        intro a ha
        rcases Finset.mem_image.1 ha with ⟨z, hz, rfl⟩
        have hz0 : z ≠ 0 := by
          intro h0
          obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
          have hpos := boxW_pos hw.1 hz v0
          rw [h0] at hpos; simp at hpos
        refine mem_kPrimaryBall.2 ⟨isPrimary_primary hz0, ?_⟩
        rw [nrm_primary]
        exact (boxW_nrm_bounds hw.1 hz).2
      have hc_nat : (boxW w).card ≤ (kPrimaryBall (boxWXtilde w)).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub_p
      calc ((boxW w).card : ℝ)
          ≤ ((kPrimaryBall (boxWXtilde w)).card : ℝ) := by exact_mod_cast hc_nat
        _ ≤ kBallConst * (boxWXtilde w : ℝ) := card_kPrimaryBall_le _
        _ ≤ kBallConst * (2 * Xw) :=
            mul_le_mul_of_nonneg_left (boxWXtilde_le_two_nrm (by omega)) hkb.le
        _ ≤ kBallConst * (2 * X_max) :=
            mul_le_mul_of_nonneg_left (by linarith only [hXw_le_max]) hkb.le
        _ = 2 * kBallConst * X_max := by ring
    have hper_d : ∀ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
        |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
          ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤ 4 * kBallConst * X_max := by
      intro d hd
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
      have hc1 : (((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) ≤ ((boxW w).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (Finset.card_le_card (Finset.filter_subset _ _))
      have hc2 : ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ) ≤ ((boxW w).card : ℝ) := by
        have hp_le : ((boxWPrimes w).card : ℝ) ≤ ((boxW w).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        exact (div_le_self (Nat.cast_nonneg _) hphi1).trans hp_le
      calc |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)|
          ≤ (((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) +
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ) := by
            have := abs_sub (((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ)
              (((boxWPrimes w).card : ℝ) / (kPhi d : ℝ))
            have hnn1 : 0 ≤ (((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) :=
              Nat.cast_nonneg _
            have hnn2 : 0 ≤ ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ) := by positivity
            rwa [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at this
        _ ≤ 2 * ((boxW w).card : ℝ) := by linarith only [hc1, hc2]
        _ ≤ 4 * kBallConst * X_max := by linarith only [hbox_card]
    have hsum_small :
        ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
            |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          (kBallConst * Q_max_small) * (4 * kBallConst * X_max) := by
      calc ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
                ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)|
          ≤ ∑ _d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d), (4 * kBallConst * X_max) :=
            Finset.sum_le_sum hper_d
        _ ≤ ∑ _d ∈ kPrimaryBall Q, (4 * kBallConst * X_max) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = ((kPrimaryBall Q).card : ℝ) * (4 * kBallConst * X_max) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (kBallConst * (Q : ℝ)) * (4 * kBallConst * X_max) :=
            mul_le_mul_of_nonneg_right (card_kPrimaryBall_le Q) (by positivity)
        _ ≤ (kBallConst * Q_max_small) * (4 * kBallConst * X_max) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le_max hkb.le) (by positivity)
    have hpowA_le : (Real.log Xw) ^ A ≤ (Real.log X_max) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le hlogX_le_max hA.le
    have hbound_small :
        (kBallConst * Q_max_small) * (4 * kBallConst * X_max) ≤
          C_small * Xw / (Real.log Xw) ^ A := by
      rw [le_div_iff₀ hdenA_pos]
      have hM_nn : 0 ≤ (kBallConst * Q_max_small) * (4 * kBallConst * X_max) := by
        dsimp [Q_max_small]; positivity
      calc (kBallConst * Q_max_small) * (4 * kBallConst * X_max) * (Real.log Xw) ^ A
          ≤ (kBallConst * Q_max_small) * (4 * kBallConst * X_max) * (Real.log X_max) ^ A :=
            mul_le_mul_of_nonneg_left hpowA_le hM_nn
        _ = (((kBallConst * Q_max_small) * (4 * kBallConst * X_max) * (Real.log X_max) ^ A) / 2) * 2 := by
            ring
        _ ≤ C_small * Xw := by
            refine mul_le_mul ?_ hXw_ge2 (by norm_num) hC_small_pos.le
            dsimp [C_small]; linarith
    exact (hsum_small.trans hbound_small).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hXw_pos.le) hdenA_pos.le)
  · -- Large-`S` regime (`S0 ≤ S`)
    have hS0_le : S0 ≤ S := not_lt.1 hS_small
    have hS_ge1024 : (1024 : ℝ) ≤ S := hS0_ge1024.trans hS0_le
    have hS_ge2 : (2 : ℝ) ≤ S := by linarith
    have hS_pos : 0 < S := by linarith
    have hS_poly_le : S_poly ≤ S := ((le_max_right _ _).trans (le_max_left _ _)).trans hS0_le
    have hS_sw_le : S_sw_thr ≤ S := (le_max_right _ _).trans hS0_le
    have hlogS_ge64 : (64 : ℝ) ≤ Real.log S := by
      have h1 : (8 * max 8 ((8 : ℝ) ^ B_bilin)) ≤ Real.log S := by
        have h := Real.log_le_log (Real.exp_pos _) hS_sw_le
        rwa [Real.log_exp] at h
      have h2 : (8 : ℝ) ≤ max 8 ((8 : ℝ) ^ B_bilin) := le_max_left _ _
      linarith
    have hlogS_ge1 : 1 ≤ Real.log S := by linarith
    have hlogS_pos : 0 < Real.log S := by linarith
    have hlogX_eq : Real.log Xw = 3 * Real.log S := by
      rw [← hS3, Real.log_pow]; push_cast; rfl
    have hlogX_ge_S : Real.log S ≤ Real.log Xw := by linarith
    -- `Q ≤ S ^ (3 / 2) / (Real.log S) ^ B_bilin` and `Q ≤ S ^ (3 / 2)`
    have hsqrt_Xw : Real.sqrt Xw = S ^ (3 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]
      norm_num
    have hQ_le_S : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) / (Real.log S) ^ B_bilin := by
      rw [← hsqrt_Xw]
      exact hQ_le.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (Real.rpow_pos_of_pos hlogS_pos B_bilin)
        (Real.rpow_le_rpow hlogS_pos.le hlogX_ge_S hB_pos.le))
    have hQ_le_S32 : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) :=
      hQ_le_S.trans (div_le_self (by positivity) (Real.one_le_rpow hlogS_ge1 hB_pos.le))
    have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 3 * Real.log S := by
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have h1 := Real.log_le_log hQ_pos hQ_le_S32
      rw [Real.log_rpow hS_pos] at h1
      linarith
    have hlogXw1_le : Real.log Xw + 1 ≤ 4 * Real.log S := by linarith
    -- Grid parameter `M0 = ⌈(Real.log S) ^ m_exp⌉₊` and Vaughan cutoffs `U_cut = V_cut = ⌊S^(1/2)⌋₊`
    let M0 : ℕ := ⌈(Real.log S) ^ m_exp⌉₊
    have hM0_ge_pow : (Real.log S) ^ m_exp ≤ (M0 : ℝ) := Nat.le_ceil _
    have hM0_ge64 : (64 : ℝ) ≤ (M0 : ℝ) := by
      have hm1 : 1 ≤ m_exp := by dsimp [m_exp]; omega
      have hp : (Real.log S) ^ 1 ≤ (Real.log S) ^ m_exp := pow_le_pow_right₀ hlogS_ge1 hm1
      rw [pow_one] at hp
      exact (hlogS_ge64.trans hp).trans hM0_ge_pow
    have hM0_1 : 1 ≤ M0 := by
      have : (1 : ℝ) ≤ (M0 : ℝ) := by linarith
      exact_mod_cast this
    have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_1
    have hM0_le : (M0 : ℝ) ≤ 2 * (Real.log S) ^ m_exp := by
      have h1 := (Nat.ceil_lt_add_one (pow_nonneg hlogS_pos.le m_exp)).le
      have h2 : (1 : ℝ) ≤ (Real.log S) ^ m_exp := one_le_pow₀ hlogS_ge1
      linarith
    have hM0_cube_le : (M0 : ℝ) ^ 3 ≤ 8 * (Real.log S) ^ (3 * m_exp) := by
      calc (M0 : ℝ) ^ 3
          ≤ (2 * (Real.log S) ^ m_exp) ^ 3 := pow_le_pow_left₀ hM0_pos.le hM0_le 3
        _ = 8 * ((Real.log S) ^ m_exp) ^ 3 := by ring
        _ = 8 * (Real.log S) ^ (3 * m_exp) := by rw [← pow_mul, mul_comm m_exp 3]
    let U_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
    let V_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
    have hS12_ge32 : (32 : ℝ) ≤ S ^ (1 / (2 : ℝ)) := by
      have h32 : (32 : ℝ) = (1024 : ℝ) ^ (1 / (2 : ℝ)) := by
        rw [← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h32]
      exact Real.rpow_le_rpow (by norm_num) hS_ge1024 (by norm_num)
    have hU_le_S12 : (U_cut : ℝ) ≤ S ^ (1 / (2 : ℝ)) := Nat.floor_le (by positivity)
    have hS12_lt_U1 : S ^ (1 / (2 : ℝ)) < (U_cut : ℝ) + 1 := Nat.lt_floor_add_one _
    have hU_ge31 : (31 : ℝ) ≤ (U_cut : ℝ) := by linarith
    have hU_ge2 : 2 ≤ U_cut := by
      have : (2 : ℝ) ≤ (U_cut : ℝ) := by linarith
      exact_mod_cast this
    have hU_ge1 : 1 ≤ U_cut := by omega
    have hV_ge2 : 2 ≤ V_cut := hU_ge2
    have hV_ge1 : 1 ≤ V_cut := hU_ge1
    have hV_ge_half : (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) ≤ (V_cut : ℝ) := by
      change (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) ≤ (U_cut : ℝ)
      linarith
    let V_hi : ℕ := ⌊(1 + 7 / (M0 : ℝ)) * (V_cut : ℝ)⌋₊
    have hVV_hi : V_cut ≤ V_hi := by
      refine Nat.le_floor ?_
      have : (1 : ℝ) ≤ 1 + 7 / (M0 : ℝ) := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 7) hM0_pos.le]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) this
    have hVhi_le : (V_hi : ℝ) ≤ (1 + 7 / (M0 : ℝ)) * (V_cut : ℝ) :=
      Nat.floor_le (by positivity)
    have hVhi_le2 : V_hi ≤ 2 * V_cut := by
      have h1 : 1 + 7 / (M0 : ℝ) ≤ 2 := by
        have : 7 / (M0 : ℝ) ≤ 1 := (div_le_one hM0_pos).2 (by linarith)
        linarith
      have h2 : (V_hi : ℝ) ≤ ((2 * V_cut : ℕ) : ℝ) := by
        push_cast
        exact hVhi_le.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
      exact_mod_cast h2
    have hVdiff_div : ((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) ≤ 7 / (M0 : ℝ) := by
      have hVp : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV_ge1
      rw [div_le_iff₀ hVp]
      have : (V_hi : ℝ) - (V_cut : ℝ) ≤ (7 / (M0 : ℝ)) * (V_cut : ℝ) := by linarith
      exact this
    let D_Q := (kPrimaryBall Q).filter (fun d => IsCoprime w d)
    have htot2 := hcells_decomp w hw hnw2 hS_ge1024 hS_sw_le Q hQ hQ_le_S
    -- Polylog bound `(Real.log S) ^ (3 * m_exp + a_nat + 12) ≤ S ^ (1 / 10)`
    have hpoly_S : (Real.log S) ^ (3 * m_exp + a_nat + 12) ≤ S ^ (1 / (10 : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact hpoly_le S hS_poly_le
    -- Convert `(Real.log Xw)^A ≤ (3 : ℝ)^a_nat * (Real.log S)^a_nat`
    have hlogXw_A_le : (Real.log Xw) ^ A ≤ (3 : ℝ) ^ a_nat * (Real.log S) ^ a_nat := by
      have hA_le : A ≤ (a_nat : ℝ) := (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
      have hlogX_ge1 : 1 ≤ Real.log Xw := hlogS_ge1.trans hlogX_ge_S
      calc (Real.log Xw) ^ A
          ≤ (Real.log Xw) ^ (a_nat : ℝ) := Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hA_le
        _ = (Real.log Xw) ^ a_nat := Real.rpow_natCast _ _
        _ = (3 * Real.log S) ^ a_nat := by rw [hlogX_eq]
        _ = (3 : ℝ) ^ a_nat * (Real.log S) ^ a_nat := mul_pow _ _ _
    have hsuff_S : ∀ K : ℝ,
        ∑ d ∈ D_Q,
            |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          K * Xw / (Real.log S) ^ a_nat →
        0 ≤ K →
        ∑ d ∈ D_Q,
            |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          ((3 : ℝ) ^ a_nat * K) * Xw / (Real.log Xw) ^ A := by
      intro K hbd hK_nn
      refine hbd.trans ?_
      rw [div_le_div_iff₀ (pow_pos hlogS_pos a_nat) hdenA_pos]
      calc (K * Xw) * (Real.log Xw) ^ A
          ≤ (K * Xw) * ((3 : ℝ) ^ a_nat * (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left hlogXw_A_le (mul_nonneg hK_nn hXw_pos.le)
        _ = (((3 : ℝ) ^ a_nat * K) * Xw) * (Real.log S) ^ a_nat := by ring
    -- Helper: `(Real.log S)^k ≤ (Real.log S)^(3 * m_exp + 12) * S^(1/10) / (Real.log S)^a_nat` etc.
    have hpow_le_poly : ∀ j : ℕ, j ≤ 3 * m_exp + 12 →
        (Real.log S) ^ j * (Real.log S) ^ a_nat ≤ S ^ (1 / (10 : ℝ)) := by
      intro j hj
      calc (Real.log S) ^ j * (Real.log S) ^ a_nat
          = (Real.log S) ^ (j + a_nat) := (pow_add _ _ _).symm
        _ ≤ (Real.log S) ^ (3 * m_exp + a_nat + 12) :=
            pow_le_pow_right₀ hlogS_ge1 (by omega)
        _ ≤ S ^ (1 / (10 : ℝ)) := hpoly_S
    have hpow_div_a : ∀ j : ℕ, j ≤ 3 * m_exp + 12 →
        (Real.log S) ^ j ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := by
      intro j hj
      rw [le_div_iff₀ (pow_pos hlogS_pos a_nat)]
      exact hpow_le_poly j hj
    -- Bound each of the 8 global pieces by `K_i * Xw / (Real.log S) ^ a_nat`:
    -- Piece 1: `(2 * kBallConst * (Real.log Q + 1))^4`
    have hp1 : (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
        ((2 * kBallConst) ^ 4) * Xw / (Real.log S) ^ a_nat := by
      have h1 : (Real.log (Q : ℝ) + 1) ^ 4 ≤ 81 * (Real.log S) ^ 4 := by
        calc (Real.log (Q : ℝ) + 1) ^ 4 ≤ (3 * Real.log S) ^ 4 :=
              pow_le_pow_left₀ (by have := Real.log_natCast_nonneg Q; positivity) hlogQ_le 4
          _ = 81 * (Real.log S) ^ 4 := by ring
      have h2 : 81 * (Real.log S) ^ 4 ≤ Xw / (Real.log S) ^ a_nat := by
        have ha : (Real.log S) ^ 4 ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat :=
          hpow_div_a 4 (by dsimp [m_exp]; omega)
        have hb : 81 * S ^ (1 / (10 : ℝ)) ≤ Xw := by
          rw [← hS3]
          have h10 : S ^ (1 / (10 : ℝ)) ≤ S ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_one] at h10
          have hS2_81 : (81 : ℝ) ≤ S ^ 2 :=
            (by norm_num : (81 : ℝ) ≤ 1024 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hS_ge1024 2)
          calc 81 * S ^ (1 / (10 : ℝ))
              ≤ 81 * S := mul_le_mul_of_nonneg_left h10 (by norm_num)
            _ ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right hS2_81 hS_pos.le
            _ = S ^ 3 := by ring
        calc 81 * (Real.log S) ^ 4
            ≤ 81 * (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
              mul_le_mul_of_nonneg_left ha (by norm_num)
          _ = (81 * S ^ (1 / (10 : ℝ))) / (Real.log S) ^ a_nat := by ring
          _ ≤ Xw / (Real.log S) ^ a_nat :=
              div_le_div_of_nonneg_right hb (by positivity)
      calc (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4
          = (2 * kBallConst) ^ 4 * (Real.log (Q : ℝ) + 1) ^ 4 := by ring
        _ ≤ (2 * kBallConst) ^ 4 * (81 * (Real.log S) ^ 4) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 * kBallConst) ^ 4 * (Xw / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((2 * kBallConst) ^ 4) * Xw / (Real.log S) ^ a_nat := by ring
    -- Piece 2 (combined `2 * (5 / (M0 * log S)) * kTau_rem`):
    have hp2 :
        2 * ((5 / ((M0 : ℝ) * Real.log S)) *
            (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
              ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2))) ≤
          (120 * C_rem) * Xw / (Real.log S) ^ a_nat := by
      have hlog_part : (Real.log Xw + 1) ^ 2 *
            ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2) ≤
          400 * (Real.log S) ^ 4 := by
        have h1 : (Real.log Xw + 1) ^ 2 ≤ 16 * (Real.log S) ^ 2 :=
          (pow_le_pow_left₀ (by positivity) hlogXw1_le 2).trans_eq (by ring)
        have h2 : (Real.log (Q : ℝ) + 1) ^ 2 ≤ 9 * (Real.log S) ^ 2 :=
          (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg Q; positivity) hlogQ_le 2).trans_eq
            (by ring)
        nlinarith only [h1, h2, sq_nonneg (Real.log S)]
      have hM0_div : 4000 * (Real.log S) ^ 4 / ((M0 : ℝ) * Real.log S) ≤
          120 / (Real.log S) ^ a_nat := by
        have hM_ge : (Real.log S) ^ (a_nat + 5) * 64 ≤ (M0 : ℝ) * Real.log S := by
          have hexp_split : m_exp + 1 = (a_nat + 5) + 8 := rfl
          have h1 : (Real.log S) ^ (a_nat + 5) * 64 ≤
              (Real.log S) ^ (a_nat + 5) * (Real.log S) ^ 8 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (64 : ℝ) ≤ (Real.log S) ^ 1 := by simpa using hlogS_ge64
            exact this.trans (pow_le_pow_right₀ hlogS_ge1 (by omega))
          calc (Real.log S) ^ (a_nat + 5) * 64
              ≤ (Real.log S) ^ ((a_nat + 5) + 8) := h1.trans_eq (pow_add _ _ _).symm
            _ = (Real.log S) ^ m_exp * Real.log S := by rw [← hexp_split, pow_succ]
            _ ≤ (M0 : ℝ) * Real.log S := mul_le_mul_of_nonneg_right hM0_ge_pow hlogS_pos.le
        calc 4000 * (Real.log S) ^ 4 / ((M0 : ℝ) * Real.log S)
            ≤ 4000 * (Real.log S) ^ 4 / ((Real.log S) ^ (a_nat + 5) * 64) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
          _ = (4000 / 64 : ℝ) / ((Real.log S) ^ a_nat * Real.log S) := by
              have hden_eq : (Real.log S) ^ (a_nat + 5) * 64 =
                  ((Real.log S) ^ a_nat * Real.log S * 64) * (Real.log S) ^ 4 := by
                rw [show a_nat + 5 = a_nat + 1 + 4 by omega, pow_add _ (a_nat + 1) 4,
                  pow_succ _ a_nat]
                ring
              rw [hden_eq, mul_div_mul_right _ _ (pow_pos hlogS_pos 4).ne']
              ring
          _ ≤ 120 / (Real.log S) ^ a_nat := by
              calc (4000 / 64 : ℝ) / ((Real.log S) ^ a_nat * Real.log S)
                  ≤ (4000 / 64 : ℝ) / ((Real.log S) ^ a_nat * 1) :=
                    div_le_div_of_nonneg_left (by norm_num) (by positivity)
                      (mul_le_mul_of_nonneg_left hlogS_ge1 (by positivity))
                _ ≤ 120 / (Real.log S) ^ a_nat := by
                    rw [mul_one]
                    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc 2 * ((5 / ((M0 : ℝ) * Real.log S)) *
              (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
                ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)))
          = 2 * ((5 / ((M0 : ℝ) * Real.log S)) *
              ((C_rem * Xw) * ((Real.log Xw + 1) ^ 2 *
                ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)))) := by ring
        _ ≤ 2 * ((5 / ((M0 : ℝ) * Real.log S)) *
              ((C_rem * Xw) * (400 * (Real.log S) ^ 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_part (mul_nonneg hC_rem.le hXw_pos.le))
                (by positivity))
              (by norm_num)
        _ = C_rem * Xw * (4000 * (Real.log S) ^ 4 / ((M0 : ℝ) * Real.log S)) := by ring
        _ ≤ C_rem * Xw * (120 / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left hM0_div (by positivity)
        _ = (120 * C_rem) * Xw / (Real.log S) ^ a_nat := by ring
    -- Piece 3: `(M0 : ℝ)^3 * (C_bilin * Xw / (Real.log S) ^ A_bilin)`
    have hp3 :
        (M0 : ℝ) ^ 3 * (C_bilin * Xw / (Real.log S) ^ A_bilin) ≤
          (8 * C_bilin) * Xw / (Real.log S) ^ a_nat := by
      have hAb_eq : (Real.log S) ^ A_bilin =
          (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ a_nat * (Real.log S) ^ 4 := by
        dsimp [A_bilin]
        rw [Real.rpow_natCast, pow_add, pow_add]
      rw [hAb_eq]
      calc (M0 : ℝ) ^ 3 * (C_bilin * Xw /
              ((Real.log S) ^ (3 * m_exp) * (Real.log S) ^ a_nat * (Real.log S) ^ 4))
          ≤ (8 * (Real.log S) ^ (3 * m_exp)) * (C_bilin * Xw /
              ((Real.log S) ^ (3 * m_exp) * (Real.log S) ^ a_nat * 1)) := by
            refine mul_le_mul hM0_cube_le ?_ (by positivity) (by positivity)
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul_of_nonneg_left (one_le_pow₀ hlogS_ge1) (by positivity)
        _ = (8 * C_bilin) * Xw / (Real.log S) ^ a_nat := by
            rw [mul_one, mul_div_assoc',
              show 8 * (Real.log S) ^ (3 * m_exp) * (C_bilin * Xw) =
                ((8 * C_bilin) * Xw) * (Real.log S) ^ (3 * m_exp) by ring,
              show (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ a_nat =
                (Real.log S) ^ a_nat * (Real.log S) ^ (3 * m_exp) by ring,
              mul_div_mul_right _ _ (pow_pos hlogS_pos (3 * m_exp)).ne']
    -- Piece 4: `(M0 : ℝ)^3 * Type-I` (`O(M0^3 * S^(17/6) * (log S)^5)`)
    have hp4 :
        (M0 : ℝ) ^ 3 *
            (8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
              ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
                (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4)) ≤
          (64 * C_tI * c_hi_boxW ^ 2) * Xw / (Real.log S) ^ a_nat := by
      have hQ13 : (Q : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 / (2 : ℝ)) := by
        have h := Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le_S32 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hS_pos.le] at h
        convert h using 2; norm_num
      have hQS : (Q : ℝ) * S ≤ S ^ (17 / (6 : ℝ)) := by
        calc (Q : ℝ) * S ≤ S ^ (3 / (2 : ℝ)) * S ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hQ_le_S32 hS_pos.le
          _ = S ^ (5 / (2 : ℝ)) := by rw [← Real.rpow_add hS_pos]; norm_num
          _ ≤ S ^ (17 / (6 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hS2Q : S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) ≤ S ^ (17 / (6 : ℝ)) := by
        calc S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ))
            ≤ S ^ (2 : ℝ) * S ^ (1 / (2 : ℝ)) * S ^ (1 / (3 : ℝ)) := by
              rw [Real.rpow_two]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hQ13 (sq_nonneg S)) (by positivity)
          _ = S ^ (17 / (6 : ℝ)) := by
              rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; norm_num
      have hS_t3 : S + S ^ 2 * S ^ (1 / (3 : ℝ)) ≤ 2 * S ^ (17 / (6 : ℝ)) := by
        have ha : S ≤ S ^ (17 / (6 : ℝ)) := by
          conv_lhs => rw [← Real.rpow_one S]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hb : S ^ 2 * S ^ (1 / (3 : ℝ)) ≤ S ^ (17 / (6 : ℝ)) := by
          rw [← Real.rpow_two, ← Real.rpow_add hS_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have hlogQ4 : (Real.log (Q : ℝ) + 1) ^ 4 ≤ 81 * (Real.log S) ^ 4 :=
        (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg Q; positivity) hlogQ_le 4).trans_eq
          (by ring)
      have hbrack :
          (Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
              (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4 ≤
            164 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 4 := by
        have h1 : (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4 ≤
            162 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 4 :=
          (mul_le_mul hS_t3 hlogQ4 (by have := Real.log_natCast_nonneg Q; positivity)
            (by positivity)).trans_eq (by ring)
        have h2 : (1 : ℝ) ≤ (Real.log S) ^ 4 := one_le_pow₀ hlogS_ge1
        have h3 : 2 * S ^ (17 / (6 : ℝ)) ≤ 2 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 4 :=
          le_mul_of_one_le_right (by positivity) h2
        linarith only [hQS, hS2Q, h1, h3]
      have hlog4096 : (4096 : ℝ) ≤ (Real.log S) ^ 2 := by
        have : (4096 : ℝ) = 64 ^ 2 := by norm_num
        rw [this]; exact pow_le_pow_left₀ (by norm_num) hlogS_ge64 2
      have hS44_le : S ^ (17 / (6 : ℝ)) * S ^ (1 / (10 : ℝ)) ≤ Xw := by
        rw [← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_add hS_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h164_log :
          164 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 4 ≤
            S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := by
        calc 164 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 4
            ≤ (Real.log S) ^ 2 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 4 := by
              have h164 : (164 : ℝ) ≤ (Real.log S) ^ 2 := (by norm_num : (164 : ℝ) ≤ 4096).trans hlog4096
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h164 (by positivity)) hlogS_pos.le) (by positivity)
          _ = (Real.log S) ^ (3 * m_exp + 7) := by
              have hexp : 2 + 3 * m_exp + 1 + 4 = 3 * m_exp + 7 := by omega
              rw [← hexp, pow_add, pow_add, pow_add, pow_one]
          _ ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := hpow_div_a (3 * m_exp + 7) (by omega)
      calc (M0 : ℝ) ^ 3 *
              (8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
                ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
                  (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4))
          ≤ (8 * (Real.log S) ^ (3 * m_exp)) *
              (8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
                (164 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 4)) :=
            mul_le_mul hM0_cube_le
              (mul_le_mul_of_nonneg_left hbrack (by positivity))
              (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)
        _ = (64 * C_tI * c_hi_boxW ^ 2) * S ^ (17 / (6 : ℝ)) *
              (164 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 4) := by ring
        _ ≤ (64 * C_tI * c_hi_boxW ^ 2) * S ^ (17 / (6 : ℝ)) *
              (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left h164_log (by positivity)
        _ = (64 * C_tI * c_hi_boxW ^ 2) *
              (S ^ (17 / (6 : ℝ)) * S ^ (1 / (10 : ℝ))) / (Real.log S) ^ a_nat := by ring
        _ ≤ (64 * C_tI * c_hi_boxW ^ 2) * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS44_le (by positivity)) (by positivity)
    -- Shared helper for Pieces 5, 6, 7: `(4096 : ℝ) ≤ (Real.log S) ^ 2`
    have hlog4096 : (4096 : ℝ) ≤ (Real.log S) ^ 2 := by
      have : (4096 : ℝ) = 64 ^ 2 := by norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num) hlogS_ge64 2
    have hlogQ2_le : (Real.log (Q : ℝ) + 1) ^ 2 ≤ 9 * (Real.log S) ^ 2 :=
      (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg Q; positivity) hlogQ_le 2).trans_eq
        (by ring)
    have hlogXw2_le : (Real.log Xw + 1) ^ 2 ≤ 16 * (Real.log S) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hlogXw1_le 2).trans_eq (by ring)
    -- Piece 5: `(M0 : ℝ)^3 * outer pwt-wt` (`O(M0^3 * Xw^(21/40) * (log S)^4)`)
    have hp5 :
        (M0 : ℝ) ^ 3 *
            (C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) ≤
          (64 * C_op) * Xw / (Real.log S) ^ a_nat := by
      have hX40_ge1 : (1 : ℝ) ≤ Xw ^ (1 / (40 : ℝ)) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hlog2_ge1 : (1 : ℝ) ≤ (Real.log S) ^ 2 := one_le_pow₀ hlogS_ge1
      have hsum_term : Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2 ≤
          10 * Xw ^ (1 / (40 : ℝ)) * (Real.log S) ^ 2 := by
        nlinarith only [hlogQ2_le, hX40_ge1, hlog2_ge1]
      have hXw_pow : Xw ^ (1 / (2 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * S ^ (1 / (10 : ℝ)) ≤ Xw := by
        have hXw_S : Xw = S ^ (3 : ℝ) := by rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
        rw [hXw_S, ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hS_pos.le,
          ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h1280_log :
          1280 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2 ≤
            S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := by
        have h1280 : (1280 : ℝ) ≤ (Real.log S) ^ 2 := (by norm_num : (1280 : ℝ) ≤ 4096).trans hlog4096
        calc 1280 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2
            ≤ (Real.log S) ^ 2 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1280 (by positivity)) (by positivity)) (by positivity)
          _ = (Real.log S) ^ (3 * m_exp + 6) := by
              have hexp : 2 + 3 * m_exp + 2 + 2 = 3 * m_exp + 6 := by omega
              rw [← hexp, pow_add, pow_add, pow_add]
          _ ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := hpow_div_a (3 * m_exp + 6) (by omega)
      calc (M0 : ℝ) ^ 3 *
              (C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
                (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2))
          ≤ (8 * (Real.log S) ^ (3 * m_exp)) *
              (C_op * Xw ^ (1 / (2 : ℝ)) * (16 * (Real.log S) ^ 2) *
                (10 * Xw ^ (1 / (40 : ℝ)) * (Real.log S) ^ 2)) := by
            refine mul_le_mul hM0_cube_le ?_ (by have := Real.log_natCast_nonneg Q; positivity)
              (by positivity)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hlogXw2_le (by positivity))
              hsum_term (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)
        _ = C_op * (Xw ^ (1 / (2 : ℝ)) * Xw ^ (1 / (40 : ℝ))) *
              (1280 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2) := by ring
        _ ≤ C_op * (Xw ^ (1 / (2 : ℝ)) * Xw ^ (1 / (40 : ℝ))) *
              (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left h1280_log (by positivity)
        _ = C_op * (Xw ^ (1 / (2 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * S ^ (1 / (10 : ℝ))) /
              (Real.log S) ^ a_nat := by ring
        _ ≤ C_op * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hXw_pow hC_op.le) (by positivity)
        _ ≤ (64 * C_op) * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right (by nlinarith only [hC_op, hXw_pos]) (by positivity)
    -- Piece 6: `(M0 : ℝ)^3 * Type-II pwt-wt` (`O(M0^3 * S^(113/40) * (log S)^4)`)
    have hp6 :
        (M0 : ℝ) ^ 3 *
            (C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
              (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) ≤
          (128 * C_tp) * Xw / (Real.log S) ^ a_nat := by
      have hX80_ge1 : (1 : ℝ) ≤ Xw ^ (1 / (80 : ℝ)) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hlog2_ge1 : (1 : ℝ) ≤ (Real.log S) ^ 2 := one_le_pow₀ hlogS_ge1
      have hsum_term : Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2 ≤
          10 * Xw ^ (1 / (80 : ℝ)) * (Real.log S) ^ 2 := by
        nlinarith only [hlogQ2_le, hX80_ge1, hlog2_ge1]
      have hsqrt_V_ge : (1 / 2 : ℝ) * S ^ (1 / (4 : ℝ)) ≤ Real.sqrt (V_cut : ℝ) := by
        have h1 : ((1 / 2 : ℝ) * S ^ (1 / (4 : ℝ))) ^ 2 ≤ (V_cut : ℝ) := by
          calc ((1 / 2 : ℝ) * S ^ (1 / (4 : ℝ))) ^ 2
              = (1 / 4 : ℝ) * (S ^ (1 / (4 : ℝ)) * S ^ (1 / (4 : ℝ))) := by ring
            _ = (1 / 4 : ℝ) * S ^ (1 / (2 : ℝ)) := by rw [← Real.rpow_add hS_pos]; norm_num
            _ ≤ (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ (V_cut : ℝ) := hV_ge_half
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * S ^ (1 / (4 : ℝ)))]
        exact Real.sqrt_le_sqrt h1
      have hV_ratio :
          Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ) ≤ 2 * S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) := by
        have hXw81 : Xw ^ (81 / (80 : ℝ)) = S ^ (243 / (80 : ℝ)) := by
          have hXw_S : Xw = S ^ (3 : ℝ) := by rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
          rw [hXw_S, ← Real.rpow_mul hS_pos.le]; congr 1; norm_num
        rw [hXw81]
        calc S ^ (243 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)
            ≤ S ^ (243 / (80 : ℝ)) / ((1 / 2 : ℝ) * S ^ (1 / (4 : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_V_ge
          _ = 2 * (S ^ (243 / (80 : ℝ)) / S ^ (1 / (4 : ℝ))) := by ring
          _ = 2 * S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) := by rw [← Real.rpow_sub hS_pos]
      have hS117_le :
          S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) * Xw ^ (1 / (80 : ℝ)) * S ^ (1 / (10 : ℝ)) ≤ Xw := by
        have hXw_S : Xw = S ^ (3 : ℝ) := by rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
        rw [hXw_S, ← Real.rpow_mul hS_pos.le, ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2560_log :
          2560 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2 ≤
            S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := by
        have h2560 : (2560 : ℝ) ≤ (Real.log S) ^ 2 := (by norm_num : (2560 : ℝ) ≤ 4096).trans hlog4096
        calc 2560 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2
            ≤ (Real.log S) ^ 2 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2560 (by positivity)) (by positivity)) (by positivity)
          _ = (Real.log S) ^ (3 * m_exp + 6) := by
              have hexp : 2 + 3 * m_exp + 2 + 2 = 3 * m_exp + 6 := by omega
              rw [← hexp, pow_add, pow_add, pow_add]
          _ ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := hpow_div_a (3 * m_exp + 6) (by omega)
      calc (M0 : ℝ) ^ 3 *
              (C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
                (Real.log Xw + 1) ^ 2 *
                (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2))
          ≤ (8 * (Real.log S) ^ (3 * m_exp)) *
              (C_tp * (2 * S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ))) *
                (16 * (Real.log S) ^ 2) *
                (10 * Xw ^ (1 / (80 : ℝ)) * (Real.log S) ^ 2)) := by
            refine mul_le_mul hM0_cube_le ?_ (by have := Real.log_natCast_nonneg Q; positivity)
              (by positivity)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hV_ratio hC_tp.le) hlogXw2_le
                (by positivity) (by positivity))
              hsum_term (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)
        _ = C_tp * (S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) * Xw ^ (1 / (80 : ℝ))) *
              (2560 * (Real.log S) ^ (3 * m_exp) * (Real.log S) ^ 2 * (Real.log S) ^ 2) := by ring
        _ ≤ C_tp * (S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) * Xw ^ (1 / (80 : ℝ))) *
              (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left h2560_log (by positivity)
        _ = C_tp * (S ^ (243 / (80 : ℝ) - 1 / (4 : ℝ)) * Xw ^ (1 / (80 : ℝ)) * S ^ (1 / (10 : ℝ))) /
              (Real.log S) ^ a_nat := by ring
        _ ≤ C_tp * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS117_le hC_tp.le) (by positivity)
        _ ≤ (128 * C_tp) * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right (by nlinarith only [hC_tp, hXw_pos]) (by positivity)
    -- Piece 7: `(M0 : ℝ)^3 * cell boundary E_r` (`O(M0^3 * Xw^(89/120) * (log S)^3)`)
    have hp7 :
        (M0 : ℝ) ^ 3 *
            (16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
              Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) ≤
          (256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2)) * Xw / (Real.log S) ^ a_nat := by
      have hX40_ge1 : (1 : ℝ) ≤ Xw ^ (1 / (40 : ℝ)) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hlog2_ge1 : (1 : ℝ) ≤ (Real.log S) ^ 2 := one_le_pow₀ hlogS_ge1
      have hsum_term : Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2 ≤
          10 * Xw ^ (1 / (40 : ℝ)) * (Real.log S) ^ 2 := by
        nlinarith only [hlogQ2_le, hX40_ge1, hlog2_ge1]
      have hXw_pow :
          Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * S ^ (1 / (10 : ℝ)) ≤ Xw := by
        have hXw_S : Xw = S ^ (3 : ℝ) := by rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
        rw [hXw_S, ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hS_pos.le, ← Real.rpow_mul hS_pos.le,
          ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h1280_log :
          1280 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 2 ≤
            S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := by
        have h1280 : (1280 : ℝ) ≤ (Real.log S) ^ 2 := (by norm_num : (1280 : ℝ) ≤ 4096).trans hlog4096
        calc 1280 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 2
            ≤ (Real.log S) ^ 2 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1280 (by positivity)) hlogS_pos.le) (by positivity)
          _ = (Real.log S) ^ (3 * m_exp + 5) := by
              have hexp : 2 + 3 * m_exp + 1 + 2 = 3 * m_exp + 5 := by omega
              rw [← hexp, pow_add, pow_add, pow_add, pow_one]
          _ ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat := hpow_div_a (3 * m_exp + 5) (by omega)
      let K_sd : ℝ := C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2)
      have hK_sd_pos : 0 < K_sd := by dsimp [K_sd]; positivity
      have hfac_sd_nn :
          0 ≤ 16 * K_sd * Real.log S * Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) := by
        positivity
      calc (M0 : ℝ) ^ 3 *
              (16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
                Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
                (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2))
          = (M0 : ℝ) ^ 3 *
              ((16 * K_sd * Real.log S * Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ))) *
                (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) := by
            dsimp [K_sd]; ring
        _ ≤ (8 * (Real.log S) ^ (3 * m_exp)) *
              ((16 * K_sd * Real.log S * Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ))) *
                (10 * Xw ^ (1 / (40 : ℝ)) * (Real.log S) ^ 2)) :=
            mul_le_mul hM0_cube_le
              (mul_le_mul_of_nonneg_left hsum_term hfac_sd_nn)
              (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)
        _ = K_sd * (Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) * Xw ^ (1 / (40 : ℝ))) *
              (1280 * (Real.log S) ^ (3 * m_exp) * Real.log S * (Real.log S) ^ 2) := by
            dsimp [K_sd]; ring
        _ ≤ K_sd * (Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) * Xw ^ (1 / (40 : ℝ))) *
              (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
            mul_le_mul_of_nonneg_left h1280_log (by positivity)
        _ = K_sd *
              (Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) * Xw ^ (1 / (40 : ℝ)) * S ^ (1 / (10 : ℝ))) /
              (Real.log S) ^ a_nat := by ring
        _ ≤ K_sd * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hXw_pow hK_sd_pos.le) (by positivity)
        _ ≤ (256 * K_sd) * Xw / (Real.log S) ^ a_nat :=
            div_le_div_of_nonneg_right (by nlinarith only [hK_sd_pos, hXw_pos]) (by positivity)
        _ = (256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2)) * Xw / (Real.log S) ^ a_nat := by
            dsimp [K_sd]; ring
    -- Piece 8: `(1 / Real.log S) * interior straddle over boxW w`
    have hp8 :
        (1 / Real.log S) *
            ∑ d ∈ D_Q,
              ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
                ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, kStraddleTerm U_cut V_cut V_hi z) ≤
          (64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat := by
      have hstr_bd := hstraddle hw hnw2 hQ hU_ge1 hV_ge2 hVV_hi hVhi_le2
      have hlogU_le : Real.log (U_cut : ℝ) + 1 ≤ 2 * Real.log S := by
        have hUp : (0 : ℝ) < (U_cut : ℝ) := by exact_mod_cast hU_ge1
        have h1 := Real.log_le_log hUp hU_le_S12
        rw [Real.log_rpow hS_pos] at h1
        linarith
      have hlogV_ge : (1 / 4 : ℝ) * Real.log S ≤ Real.log (V_cut : ℝ) := by
        have hS14 : S ^ (1 / (4 : ℝ)) ≤ (V_cut : ℝ) := by
          have h1 : S ^ (1 / (4 : ℝ)) ≤ (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) := by
            have hsplit : S ^ (1 / (2 : ℝ)) = S ^ (1 / (4 : ℝ)) * S ^ (1 / (4 : ℝ)) := by
              rw [← Real.rpow_add hS_pos]; norm_num
            have hge2 : (2 : ℝ) ≤ S ^ (1 / (4 : ℝ)) := by
              have h2 : (2 : ℝ) = (16 : ℝ) ^ (1 / (4 : ℝ)) := by
                have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
                rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              rw [h2]
              exact Real.rpow_le_rpow (by norm_num) (by linarith : (16 : ℝ) ≤ S) (by norm_num)
            rw [hsplit]
            have hp : 0 ≤ S ^ (1 / (4 : ℝ)) := by positivity
            nlinarith only [hge2, hp]
          exact h1.trans hV_ge_half
        have h := Real.log_le_log (Real.rpow_pos_of_pos hS_pos _) hS14
        rwa [Real.log_rpow hS_pos] at h
      have hAth_inv :
          (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th ≤
            (4 : ℝ) ^ A_th / (Real.log S) ^ (a_nat + 12) := by
        have h1 : (Real.log S / 4) ^ A_th ≤ (Real.log (V_cut : ℝ)) ^ A_th :=
          Real.rpow_le_rpow (by positivity) (by linarith only [hlogV_ge]) hA_th.le
        calc (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th
            ≤ (1 : ℝ) / (Real.log S / 4) ^ A_th :=
              one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) A_th) h1
          _ = (4 : ℝ) ^ A_th / (Real.log S) ^ A_th := by
              rw [Real.div_rpow hlogS_pos.le (by norm_num)]
              field_simp [(Real.rpow_pos_of_pos hlogS_pos A_th).ne',
                (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) A_th).ne']
          _ = (4 : ℝ) ^ A_th / (Real.log S) ^ (a_nat + 12) := by
              have hden : (Real.log S) ^ A_th = (Real.log S) ^ (a_nat + 12) :=
                Real.rpow_natCast _ _
              rw [hden]
      have h7_M0 : 7 / (M0 : ℝ) ≤ 7 / (Real.log S) ^ (a_nat + 12) := by
        have hm_eq : m_exp = a_nat + 12 := rfl
        rw [← hm_eq]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogS_pos m_exp) hM0_ge_pow
      have hmain_str :
          (1 / Real.log S) *
              (Xw * (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
                (((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                  (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th)) ≤
            (18 * ((4 : ℝ) ^ A_th + 7)) * Xw / (Real.log S) ^ a_nat := by
        have hsum_ann :
            ((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th ≤
              ((4 : ℝ) ^ A_th + 7) / (Real.log S) ^ (a_nat + 12) := by
          have ha := hVdiff_div.trans h7_M0
          linarith only [ha, hAth_inv,
            show 7 / (Real.log S) ^ (a_nat + 12) + (4 : ℝ) ^ A_th / (Real.log S) ^ (a_nat + 12) =
              ((4 : ℝ) ^ A_th + 7) / (Real.log S) ^ (a_nat + 12) by ring]
        have hlog_prod :
            (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 ≤ 18 * (Real.log S) ^ 3 :=
          (mul_le_mul hlogU_le hlogQ2_le
            (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)).trans_eq (by ring)
        have hpow12 : (Real.log S) ^ 3 / (Real.log S * (Real.log S) ^ (a_nat + 12)) ≤
            1 / (Real.log S) ^ a_nat := by
          have h1 : (Real.log S) ^ (a_nat + 3) ≤ Real.log S * (Real.log S) ^ (a_nat + 12) := by
            have : (Real.log S) ^ (a_nat + 3) ≤ (Real.log S) ^ (a_nat + 13) :=
              pow_le_pow_right₀ hlogS_ge1 (by omega)
            simpa only [pow_succ'] using this
          calc (Real.log S) ^ 3 / (Real.log S * (Real.log S) ^ (a_nat + 12))
              ≤ (Real.log S) ^ 3 / (Real.log S) ^ (a_nat + 3) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h1
            _ = 1 / (Real.log S) ^ a_nat := by
                rw [pow_add]
                field_simp [(pow_pos hlogS_pos a_nat).ne', (pow_pos hlogS_pos 3).ne']
        calc (1 / Real.log S) *
                (Xw * (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
                  (((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                    (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th))
            ≤ (1 / Real.log S) *
                (Xw * (18 * (Real.log S) ^ 3) *
                  (((4 : ℝ) ^ A_th + 7) / (Real.log S) ^ (a_nat + 12))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hdiff_nn : 0 ≤ ((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                  (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th := by
                have hd : 0 ≤ ((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) :=
                  div_nonneg (sub_nonneg.2 (by exact_mod_cast hVV_hi)) (Nat.cast_nonneg _)
                have hv : 0 < Real.log (V_cut : ℝ) :=
                  Real.log_pos (by exact_mod_cast (by omega : 1 < V_cut))
                have := Real.rpow_pos_of_pos hv A_th
                positivity
              have hm1 : Xw * (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 ≤
                  Xw * (18 * (Real.log S) ^ 3) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hlog_prod hXw_pos.le
              exact mul_le_mul hm1 hsum_ann hdiff_nn (by positivity)
          _ = (18 * ((4 : ℝ) ^ A_th + 7)) * Xw *
                ((Real.log S) ^ 3 / (Real.log S * (Real.log S) ^ (a_nat + 12))) := by ring
          _ ≤ (18 * ((4 : ℝ) ^ A_th + 7)) * Xw * (1 / (Real.log S) ^ a_nat) :=
              mul_le_mul_of_nonneg_left hpow12 (by positivity)
          _ = (18 * ((4 : ℝ) ^ A_th + 7)) * Xw / (Real.log S) ^ a_nat := by ring
      have herr_str :
          (1 / Real.log S) *
              (Real.log (2 * (V_cut : ℝ)) *
                ((Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) +
                  Xw ^ (2 / (3 : ℝ)) *
                    ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) *
                      (V_cut : ℝ) ^ (1 / (3 : ℝ))) +
                  ((U_cut : ℝ) * (V_cut : ℝ) +
                    Xw ^ (2 / (3 : ℝ)) *
                      ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
                    (Real.log (Q : ℝ) + 1) ^ 2)) ≤
            40 * Xw / (Real.log S) ^ a_nat := by
        have hlog2V : Real.log (2 * (V_cut : ℝ)) ≤ 2 * Real.log S := by
          have hVp : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV_ge1
          have h2V_le : 2 * (V_cut : ℝ) ≤ S ^ 2 := by
            have h1 : 2 * (V_cut : ℝ) ≤ 2 * S ^ (1 / (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hU_le_S12 (by norm_num)
            have h2 : 2 * S ^ (1 / (2 : ℝ)) ≤ S * S :=
              mul_le_mul (by linarith : (2 : ℝ) ≤ S)
                ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
                  (Real.rpow_one S)) (by positivity) hS_pos.le
            exact h1.trans (h2.trans_eq (sq S).symm)
          have h := Real.log_le_log (by positivity) h2V_le
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have hUV_S : (U_cut : ℝ) * (V_cut : ℝ) ≤ S := by
          calc (U_cut : ℝ) * (V_cut : ℝ)
              ≤ S ^ (1 / (2 : ℝ)) * S ^ (1 / (2 : ℝ)) :=
                mul_le_mul hU_le_S12 hU_le_S12 (Nat.cast_nonneg _) (by positivity)
            _ = S := by rw [← Real.rpow_add hS_pos]; norm_num
        have hUV13 : (U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 / (3 : ℝ)) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          exact Real.rpow_le_rpow (by positivity) hUV_S (by norm_num)
        have hQ13 : (Q : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 / (2 : ℝ)) := by
          have h := Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le_S32 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_mul hS_pos.le] at h
          convert h using 2; norm_num
        have hXw23 : Xw ^ (2 / (3 : ℝ)) = S ^ 2 := by
          dsimp [S]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXw_pos.le]
          congr 1; norm_num
        have ht_a : (Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) ≤ S ^ (17 / (6 : ℝ)) := by
          rw [mul_assoc]
          calc (Q : ℝ) * ((U_cut : ℝ) * (V_cut : ℝ))
              ≤ S ^ (3 / (2 : ℝ)) * S ^ (1 : ℝ) := by
                rw [Real.rpow_one]
                exact mul_le_mul hQ_le_S32 hUV_S (by positivity) (by positivity)
            _ = S ^ (5 / (2 : ℝ)) := by rw [← Real.rpow_add hS_pos]; norm_num
            _ ≤ S ^ (17 / (6 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have ht_b :
            Xw ^ (2 / (3 : ℝ)) *
              ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ))) ≤
              S ^ (17 / (6 : ℝ)) := by
          rw [hXw23, mul_assoc ((Q : ℝ) ^ (1 / (3 : ℝ)))]
          calc S ^ 2 * ((Q : ℝ) ^ (1 / (3 : ℝ)) *
                ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ))))
              ≤ S ^ (2 : ℝ) * (S ^ (1 / (2 : ℝ)) * S ^ (1 / (3 : ℝ))) := by
                rw [Real.rpow_two]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hQ13 hUV13 (by positivity) (by positivity)) (sq_nonneg S)
            _ = S ^ (17 / (6 : ℝ)) := by
                rw [← Real.rpow_add hS_pos, ← Real.rpow_add hS_pos]; norm_num
        have ht_c :
            ((U_cut : ℝ) * (V_cut : ℝ) +
              Xw ^ (2 / (3 : ℝ)) *
                ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
              (Real.log (Q : ℝ) + 1) ^ 2 ≤
            18 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2 := by
          rw [hXw23]
          have hc1 : (U_cut : ℝ) * (V_cut : ℝ) ≤ S ^ (17 / (6 : ℝ)) :=
            hUV_S.trans ((Real.rpow_one S).symm.le.trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
          have hc2 : S ^ 2 * ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ))) ≤
              S ^ (17 / (6 : ℝ)) := by
            calc S ^ 2 * ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))
                ≤ S ^ (2 : ℝ) * S ^ (1 / (3 : ℝ)) := by
                  rw [Real.rpow_two]
                  exact mul_le_mul_of_nonneg_left hUV13 (sq_nonneg S)
              _ = S ^ (7 / (3 : ℝ)) := by rw [← Real.rpow_add hS_pos]; norm_num
              _ ≤ S ^ (17 / (6 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hc12 : (U_cut : ℝ) * (V_cut : ℝ) +
              S ^ 2 * ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ))) ≤
              2 * S ^ (17 / (6 : ℝ)) := by
            linarith only [hc1, hc2]
          exact (mul_le_mul hc12 hlogQ2_le
            (by have := Real.log_natCast_nonneg Q; positivity) (by positivity)).trans_eq (by ring)
        have hbrack_str :
            (Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) +
              Xw ^ (2 / (3 : ℝ)) *
                ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) *
                  (V_cut : ℝ) ^ (1 / (3 : ℝ))) +
              ((U_cut : ℝ) * (V_cut : ℝ) +
                Xw ^ (2 / (3 : ℝ)) *
                  ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
                (Real.log (Q : ℝ) + 1) ^ 2 ≤
            20 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (Real.log S) ^ 2 := one_le_pow₀ hlogS_ge1
          have h2 : 2 * S ^ (17 / (6 : ℝ)) ≤ 2 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2 :=
            le_mul_of_one_le_right (by positivity) h1
          linarith only [ht_a, ht_b, ht_c, h2]
        have hS44 : S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2 ≤ Xw / (Real.log S) ^ a_nat := by
          have h1 : (Real.log S) ^ 2 ≤ S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat :=
            hpow_div_a 2 (by dsimp [m_exp]; omega)
          have h2 : S ^ (17 / (6 : ℝ)) * S ^ (1 / (10 : ℝ)) ≤ Xw := by
            rw [← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_add hS_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          calc S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2
              ≤ S ^ (17 / (6 : ℝ)) * (S ^ (1 / (10 : ℝ)) / (Real.log S) ^ a_nat) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (S ^ (17 / (6 : ℝ)) * S ^ (1 / (10 : ℝ))) / (Real.log S) ^ a_nat := by ring
            _ ≤ Xw / (Real.log S) ^ a_nat :=
                div_le_div_of_nonneg_right h2 (by positivity)
        calc (1 / Real.log S) *
                (Real.log (2 * (V_cut : ℝ)) *
                  ((Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) +
                    Xw ^ (2 / (3 : ℝ)) *
                      ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) *
                        (V_cut : ℝ) ^ (1 / (3 : ℝ))) +
                    ((U_cut : ℝ) * (V_cut : ℝ) +
                      Xw ^ (2 / (3 : ℝ)) *
                        ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
                      (Real.log (Q : ℝ) + 1) ^ 2))
            ≤ (1 / Real.log S) *
                ((2 * Real.log S) * (20 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hlog2V hbrack_str
                  (by have := Real.log_natCast_nonneg Q; positivity) (by positivity))
                (by positivity)
          _ = 40 * (S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2) := by
              rw [show (1 / Real.log S) * ((2 * Real.log S) * (20 * S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2)) =
                (Real.log S / Real.log S) * (40 * (S ^ (17 / (6 : ℝ)) * (Real.log S) ^ 2)) by ring,
                div_self hlogS_pos.ne', one_mul]
          _ ≤ 40 * (Xw / (Real.log S) ^ a_nat) :=
              mul_le_mul_of_nonneg_left hS44 (by norm_num)
          _ = 40 * Xw / (Real.log S) ^ a_nat := by ring
      have hmul_str := mul_le_mul_of_nonneg_left hstr_bd (by positivity : 0 ≤ 1 / Real.log S)
      have h4_le_12 : (4 : ℝ) ^ A_th ≤ (12 : ℝ) ^ A_th :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hA_th.le
      have hcomb_str :
          C_str * ((18 * ((4 : ℝ) ^ A_th + 7)) * Xw / (Real.log S) ^ a_nat +
              40 * Xw / (Real.log S) ^ a_nat) ≤
            (64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat := by
        have hcommon : 0 ≤ C_str * (Xw / (Real.log S) ^ a_nat) := by positivity
        have hcoef : 18 * ((4 : ℝ) ^ A_th + 7) + 40 ≤ 64 * ((12 : ℝ) ^ A_th + 8) := by
          have : 0 ≤ (12 : ℝ) ^ A_th := by positivity
          linarith
        calc C_str * ((18 * ((4 : ℝ) ^ A_th + 7)) * Xw / (Real.log S) ^ a_nat +
                40 * Xw / (Real.log S) ^ a_nat)
            = (18 * ((4 : ℝ) ^ A_th + 7) + 40) * (C_str * (Xw / (Real.log S) ^ a_nat)) := by ring
          _ ≤ (64 * ((12 : ℝ) ^ A_th + 8)) * (C_str * (Xw / (Real.log S) ^ a_nat)) :=
              mul_le_mul_of_nonneg_right hcoef hcommon
          _ = (64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat := by ring
      refine hmul_str.trans ?_
      have hdist_str :
          (1 / Real.log S) * (C_str *
            (Xw * (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
              (((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th) +
              Real.log (2 * (V_cut : ℝ)) *
                ((Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) +
                  Xw ^ (2 / (3 : ℝ)) *
                    ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) *
                      (V_cut : ℝ) ^ (1 / (3 : ℝ))) +
                  ((U_cut : ℝ) * (V_cut : ℝ) +
                    Xw ^ (2 / (3 : ℝ)) *
                      ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
                    (Real.log (Q : ℝ) + 1) ^ 2))) =
          C_str *
            ((1 / Real.log S) *
              (Xw * (Real.log (U_cut : ℝ) + 1) * (Real.log (Q : ℝ) + 1) ^ 2 *
                (((V_hi : ℝ) - (V_cut : ℝ)) / (V_cut : ℝ) +
                  (1 : ℝ) / (Real.log (V_cut : ℝ)) ^ A_th)) +
            (1 / Real.log S) *
              (Real.log (2 * (V_cut : ℝ)) *
                ((Q : ℝ) * (U_cut : ℝ) * (V_cut : ℝ) +
                  Xw ^ (2 / (3 : ℝ)) *
                    ((Q : ℝ) ^ (1 / (3 : ℝ)) * (U_cut : ℝ) ^ (1 / (3 : ℝ)) *
                      (V_cut : ℝ) ^ (1 / (3 : ℝ))) +
                  ((U_cut : ℝ) * (V_cut : ℝ) +
                    Xw ^ (2 / (3 : ℝ)) *
                      ((U_cut : ℝ) ^ (1 / (3 : ℝ)) * (V_cut : ℝ) ^ (1 / (3 : ℝ)))) *
                    (Real.log (Q : ℝ) + 1) ^ 2))) := by ring
      rw [hdist_str]
      exact (mul_le_mul_of_nonneg_left (add_le_add hmain_str herr_str) hC_str.le).trans hcomb_str
    -- Final assembly of the 8 global pieces!
    have hK_sum_le :
        ∑ d ∈ D_Q,
            |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          ((2 * kBallConst) ^ 4 +
            120 * C_rem +
            8 * C_bilin +
            64 * C_tI * c_hi_boxW ^ 2 +
            64 * C_op +
            128 * C_tp +
            256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) +
            64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat := by
      have hadd_all :
          ((2 * kBallConst) ^ 4) * Xw / (Real.log S) ^ a_nat +
          (120 * C_rem) * Xw / (Real.log S) ^ a_nat +
          (8 * C_bilin) * Xw / (Real.log S) ^ a_nat +
          (64 * C_tI * c_hi_boxW ^ 2) * Xw / (Real.log S) ^ a_nat +
          (64 * C_op) * Xw / (Real.log S) ^ a_nat +
          (128 * C_tp) * Xw / (Real.log S) ^ a_nat +
          (256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2)) * Xw / (Real.log S) ^ a_nat +
          (64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat =
          ((2 * kBallConst) ^ 4 +
            120 * C_rem +
            8 * C_bilin +
            64 * C_tI * c_hi_boxW ^ 2 +
            64 * C_op +
            128 * C_tp +
            256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) +
            64 * C_str * ((12 : ℝ) ^ A_th + 8)) * Xw / (Real.log S) ^ a_nat := by ring
      linarith only [htot2, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hadd_all]
    have hfin := hsuff_S _ hK_sum_le (by positivity)
    have hC_eq :
        (3 : ℝ) ^ a_nat *
          ((2 * kBallConst) ^ 4 +
            120 * C_rem +
            8 * C_bilin +
            64 * C_tI * c_hi_boxW ^ 2 +
            64 * C_op +
            128 * C_tp +
            256 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) +
            64 * C_str * ((12 : ℝ) ^ A_th + 8)) = C_large := rfl
    rw [hC_eq] at hfin
    exact hfin.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hXw_pos.le) hdenA_pos.le)

end Shanks7
end
