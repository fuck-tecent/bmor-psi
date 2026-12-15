import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzLevel
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzBilatSieves

/-!
Layer 2D Part 2E (`BfiS1KuzRight`):
Right-bilateral Kuznetsov engine `bfi_kuz_right_bilateral_bound` for Case 2A right-only fallback
and ALL of Case 2B!
- Supports arbitrary `p`-dependent Left coefficients `a_c : (ℕ × ℕ) → ℕ → ℂ` (`Y₁ = 1` via
  `r7_band_packet_sieve_left` per `p`),
- Supports arbitrary `B ≥ 1` (NO `B ≤ 4 * U₀` cap!) via `bfi_kuz_bilateral_right_sieve` and
  `bilDiff_diag_pairs_le`,
- Supports arbitrary factored `(r_f p, s_f p)` with `r_f p * s_f p = g_tot * p.1 * p.2`,
- Keeps `Z_rat` and `1 + 4 * N₀ / Q_lev` as a SUM (not a product) for zero loss on the
  exceptional spectrum!
-/

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

/-- Reference-scale comparison for `X_ref / 64 ≤ Xp ≤ X_ref` (`(64^2)^(1/4) = 8`). -/
theorem scale_comparison_64 {X_ref Xp Y : ℝ}
    (hXref : 0 < X_ref) (hlo : X_ref / 64 ≤ Xp) (hhi : Xp ≤ X_ref) (hY : 1 ≤ Y) :
    let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
    let Zp : ℝ := max 1 ((4 * Real.pi / Xp) ^ 2)
    1 + |Real.log Xp| ≤ 6 * (1 + |Real.log X_ref|) ∧
    (1 + Xp) ^ 4 ≤ (1 + X_ref) ^ 4 ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 4 →
      Zp ^ a ≤ 8 * (max 1 (Z_ref / Y)) ^ ((1 : ℝ) / 4) * Y ^ a) := by
  intro Z_ref Zp
  have hXp_pos : 0 < Xp := by linarith only [hXref, hlo]
  have hY_pos : 0 < Y := by linarith only [hY]
  refine ⟨?_, ?_, ?_⟩
  · have hlog_lo : Real.log X_ref - Real.log 64 ≤ Real.log Xp := by
      have h1 := Real.log_le_log (by positivity) hlo
      rwa [Real.log_div hXref.ne' (by norm_num)] at h1
    have hlog_hi : Real.log Xp ≤ Real.log X_ref := Real.log_le_log hXp_pos hhi
    have hlog64 : Real.log 64 ≤ 5 := by
      have h1 : Real.log 64 = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith only [h1, Real.log_two_lt_d9]
    have habs : |Real.log Xp| ≤ |Real.log X_ref| + 5 := by
      rw [abs_le]; constructor
      · linarith only [hlog_lo, hlog64, neg_abs_le (Real.log X_ref)]
      · linarith only [hlog_hi, le_abs_self (Real.log X_ref)]
    have hnn := abs_nonneg (Real.log X_ref)
    linarith only [habs, hnn]
  · exact pow_le_pow_left₀ (by positivity) (by linarith only [hhi]) 4
  · intro a ha0 ha14
    have hZp_le : Zp ≤ 4096 * Z_ref := by
      unfold Zp Z_ref
      refine max_le (by linarith only [le_max_left (1 : ℝ) ((4 * Real.pi / X_ref) ^ 2)]) ?_
      have hdiv : 4 * Real.pi / Xp ≤ 64 * (4 * Real.pi / X_ref) := by
        have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * Real.pi) (by positivity) hlo
        exact h1.trans_eq (by field_simp [hXref.ne'])
      have hsq : (4 * Real.pi / Xp) ^ 2 ≤ 4096 * (4 * Real.pi / X_ref) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hdiv 2
        exact this.trans_eq (by ring)
      exact hsq.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hZref1 : 1 ≤ Z_ref := le_max_left _ _
    have hZp_split : Zp ≤ 4096 * (max 1 (Z_ref / Y)) * Y := by
      have h1 : Z_ref ≤ max 1 (Z_ref / Y) * Y := by
        have hdiv : Z_ref / Y ≤ max 1 (Z_ref / Y) := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hdiv hY_pos.le
        rwa [div_mul_cancel₀ _ hY_pos.ne'] at hmul
      linarith only [hZp_le, h1]
    have hZp_pow := Real.rpow_le_rpow (by unfold Zp; positivity) hZp_split ha0
    rw [Real.mul_rpow (by positivity) hY_pos.le, Real.mul_rpow (by norm_num) (by positivity)] at hZp_pow
    have h4096 : (4096 : ℝ) ^ a ≤ 8 := by
      have h1 : (4096 : ℝ) ^ a ≤ (4096 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ha14
      have h2 : (4096 : ℝ) ^ ((1 : ℝ) / 4) = 8 := by
        rw [show (4096 : ℝ) = (8 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
      linarith only [h1, h2]
    have hrat : (max 1 (Z_ref / Y)) ^ a ≤ (max 1 (Z_ref / Y)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) ha14
    refine hZp_pow.trans ?_
    have h1 := mul_le_mul h4096 hrat (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hY_pos.le a)

set_option maxHeartbeats 2400000 in
/-- Engine 2R (`bfi_kuz_right_bilateral_bound`): right-bilateral Kuznetsov bound for arbitrary
`p`-dependent Left coefficients `a_c p` (`Y₁ = 1`) and `bilDiffCoeff` Right coefficients (`Y₂`)
for ANY `B ≥ 1` (NO `B ≤ 4 * U₀` cap!) and factored levels `r_f p * s_f p = g_tot * p.1 * p.2`! -/
theorem bfi_kuz_right_bilateral_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_rb : ℝ, 0 < C_rb ∧
      ∀ (U₀ scale g_tot : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot →
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (v : ℕ) (C M₀ B N₀ Y₂ A_sq Kχ Kw α β ξ : ℝ),
        1 ≤ C → 1 ≤ M₀ → 1 ≤ B → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev →
        0 ≤ A_sq → 0 ≤ Kχ → 0 ≤ Kw →
      ∀ (S_m : Finset ℕ) (a_c : (ℕ × ℕ) → ℕ → ℂ),
        (∀ m ∈ S_m, M₀ / 4 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * M₀) →
        (∀ p ∈ Pairs, coeffSq S_m (a_c p) ≤ A_sq) →
      ∀ (χ W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N_tot) / (S₀ * C * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        let T_R : ℝ := (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 *
          min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
          B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev
        ‖∑ p ∈ Pairs,
            ∑ m ∈ S_m,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C ξ m (2 ^ v * n)‖ ≤
          C_rb * (1 + |ξ|) ^ 6 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            ((max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4) + (1 + 4 * N₀ / Q_lev)) *
            ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            (1 + 4 * M₀ / Q_lev) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Kχ * Kw ^ 2 *
            (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            (U₀ : ℝ) * Real.sqrt A_sq * Real.sqrt T_R := by
  obtain ⟨A, hA_nn, hres⟩ := weighted_resolution_bfi
  obtain ⟨C_phi, hCphi1, hCphi⟩ := exists_phiTest_C4_bound
  obtain ⟨C_dl, hCdl_pos, hCdl⟩ := exists_dispLogS_fourier_decay 8
  obtain ⟨C_R, hCR_pos, hCR⟩ := bfi_kuz_bilateral_right_sieve hδ
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  have hdi_pos : 0 < bfiDiConst := bfiDiConst_pos
  set C_logR : ℝ := 2 * (1 + (δ / 2)⁻¹) * (128 : ℝ) ^ (δ / 2)
  set C_p1 : ℝ := 8 * (4 * Real.sqrt bfiDiConst) * (1000 * Real.sqrt C_R)
  set C_p2 : ℝ := 4 * bfiDiConst * C_logR * 4 * Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2))
  set C_rb_val : ℝ := Real.pi * C_dl * (6 * r7KernelConstant * C_phi * (A + 1)) * (C_p1 + C_p2)
  refine ⟨max 1 C_rb_val, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro U₀ scale g_tot hU₀ hscale hg_tot Q_lev R₀ S₀ hR₀ hS₀ Pairs r_f s_f hPairs εp hεp
    v C M₀ B N₀ Y₂ A_sq Kχ Kw α β ξ hC hM₀ hB1 hN1 hN2 hY₂ hYQ hAsq hKχ hKw
    S_m a_c hSm_rng ha_sq χ W₁ W₂ hχ_sm hχ_supp hχ_bd hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
    N_tot X_ref Z_ref T_R
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast hU₀
  have hUpos : (0 : ℝ) < (U₀ : ℝ) := lt_of_lt_of_le zero_lt_one hU1
  have hg1 : (1 : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast hg_tot
  have hQlev1 : 1 ≤ Q_lev := by
    unfold Q_lev; exact one_le_mul_of_one_le_of_one_le hg1 (one_le_pow₀ hU1)
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN1
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  have hMmax1 : 1 ≤ ⌊4 * M₀⌋₊ := Nat.le_floor (by push_cast; linarith only [hM₀])
  have hNmax1 : 1 ≤ ⌊2 * N₀⌋₊ := Nat.le_floor (by push_cast; linarith only [hN1])
  have hSm_sub : S_m ⊆ Finset.Icc 1 ⌊4 * M₀⌋₊ := fun m hm => by
    have hr := hSm_rng m hm
    refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hr.2⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hr.1, hM₀]
    exact_mod_cast hm_pos
  set S_n : Finset ℕ := (Finset.Icc 1 ⌊2 * N₀⌋₊).filter (fun n => N₀ / 2 ≤ (n : ℝ))
  have hSn_sub : S_n ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := Finset.filter_subset _ _
  have hSn_rng (n : ℕ) (hn : n ∈ S_n) :
      N_tot / 4 ≤ ((2 ^ v * n : ℕ) : ℝ) ∧ ((2 ^ v * n : ℕ) : ℝ) ≤ 4 * N_tot := by
    have hf := Finset.mem_filter.mp hn
    have hle : (n : ℝ) ≤ 2 * N₀ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hf.1).2).trans (Nat.floor_le (by linarith only [hN1]))
    have hp : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
    push_cast; unfold N_tot
    exact ⟨by rw [mul_div_assoc]; nlinarith only [hf.2, hp], by nlinarith only [hle, hp]⟩
  -- Choose `R7Resolution` for every `p ∈ Pairs`.
  let r_p (p : ℕ × ℕ) : ℕ := if p ∈ Pairs then r_f p else 1
  let s_p (p : ℕ × ℕ) : ℕ := if p ∈ Pairs then s_f p else 1
  let e_p (p : ℕ × ℕ) : ℤ := if p ∈ Pairs then εp p else 1
  have hrp_odd (p : ℕ × ℕ) : Odd (r_p p) := by
    dsimp only [r_p]; split_ifs with hp
    · exact (hPairs p hp).2.2.2.2.2.1
    · exact odd_one
  have hsp_odd (p : ℕ × ℕ) : Odd (s_p p) := by
    dsimp only [s_p]; split_ifs with hp
    · exact (hPairs p hp).2.2.2.2.2.2.1
    · exact odd_one
  have hrp_cop (p : ℕ × ℕ) : (r_p p).Coprime (s_p p) := by
    dsimp only [r_p, s_p]; split_ifs with hp
    · exact (hPairs p hp).2.2.2.2.2.2.2.1
    · exact Nat.coprime_one_left _
  have hep_one (p : ℕ × ℕ) : |e_p p| = 1 := by
    dsimp only [e_p]; split_ifs with hp
    · exact hεp p hp
    · norm_num
  have hnz_p (p : ℕ × ℕ) : NeZero (r_p p * s_p p) := ⟨(Nat.mul_pos (hrp_odd p).pos (hsp_odd p).pos).ne'⟩
  have hex_P (p : ℕ × ℕ) := hres (r_p p) (s_p p) (hrp_odd p) (hsp_odd p) (hrp_cop p) (e_p p) (hep_one p)
  let Pp (p : ℕ × ℕ) : R7Resolution (r_p p) (s_p p) (e_p p) A 1 := Classical.choose (hex_P p)
  have hPp (p : ℕ × ℕ) := Classical.choose_spec (hex_P p)
  -- Reference scale comparison `X_ref / 64 ≤ Xp p ≤ X_ref`.
  let Xp (p : ℕ × ℕ) : ℝ := 4 * Real.pi * Real.sqrt (M₀ * N_tot) / ((s_p p : ℝ) * C * Real.sqrt (r_p p : ℝ))
  have hXp_cmp (p : ℕ × ℕ) (hp : p ∈ Pairs) : X_ref / 64 ≤ Xp p ∧ Xp p ≤ X_ref := by
    have hpr := hPairs p hp
    have hr_eq : r_p p = r_f p := ite_eq_left hp
    have hs_eq : s_p p = s_f p := ite_eq_left hp
    unfold Xp X_ref; rw [hr_eq, hs_eq]
    have hr_lo : R₀ ≤ (r_f p : ℝ) := hpr.2.2.2.2.2.2.2.2.2.1
    have hr_hi : (r_f p : ℝ) ≤ 16 * R₀ := hpr.2.2.2.2.2.2.2.2.2.2.1
    have hs_lo : S₀ ≤ (s_f p : ℝ) := hpr.2.2.2.2.2.2.2.2.2.2.2.1
    have hs_hi : (s_f p : ℝ) ≤ 16 * S₀ := hpr.2.2.2.2.2.2.2.2.2.2.2.2
    have hsq_lo : Real.sqrt R₀ ≤ Real.sqrt (r_f p : ℝ) := Real.sqrt_le_sqrt hr_lo
    have hsq_hi : Real.sqrt (r_f p : ℝ) ≤ 4 * Real.sqrt R₀ := by
      have h1 := Real.sqrt_le_sqrt hr_hi
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (16 : ℝ) = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hden_lo : S₀ * C * Real.sqrt R₀ ≤ (s_f p : ℝ) * C * Real.sqrt (r_f p : ℝ) := by
      have h1 : S₀ * C ≤ (s_f p : ℝ) * C := mul_le_mul_of_nonneg_right hs_lo (by linarith only [hC])
      exact mul_le_mul h1 hsq_lo (Real.sqrt_nonneg _) (by positivity)
    have hden_hi : (s_f p : ℝ) * C * Real.sqrt (r_f p : ℝ) ≤ 64 * (S₀ * C * Real.sqrt R₀) := by
      have h1 : (s_f p : ℝ) * C ≤ (16 * S₀) * C := mul_le_mul_of_nonneg_right hs_hi (by linarith only [hC])
      have h2 := mul_le_mul h1 hsq_hi (Real.sqrt_nonneg _) (by positivity)
      exact h2.trans_eq (by ring)
    have hnum_nn : 0 ≤ 4 * Real.pi * Real.sqrt (M₀ * N_tot) := by positivity
    have hden_pos : 0 < (s_f p : ℝ) * C * Real.sqrt (r_f p : ℝ) := lt_of_lt_of_le (by positivity) hden_lo
    constructor
    · rw [div_div, mul_comm _ (64 : ℝ)]
      exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_hi
    · exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_lo
  -- Restrict `n`-sum to `S_n`.
  have hsum_restrict :
      (∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ m (2 ^ v * n)) =
      ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
        a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          geomDisp (r_p p) (s_p p) (e_p p) C ξ m (2 ^ v * n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [show r_p p = r_f p from ite_eq_left hp, show s_p p = s_f p from ite_eq_left hp,
      show e_p p = εp p from ite_eq_left hp]
    refine Finset.sum_congr rfl fun m _ => ?_
    symm; refine Finset.sum_subset hSn_sub fun n hn hnot => ?_
    have hlt : (n : ℝ) < N₀ / 2 := by
      by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hn, hge⟩)
    have hdiv : (n : ℝ) / N₀ < 1 / 2 := (div_lt_iff₀ (by linarith only [hN1])).mpr (by linarith only [hlt])
    unfold bilDiffCoeff
    rw [hχ_supp _ (fun h => by linarith only [h.1, hdiv]), zero_mul, mul_zero, zero_mul]
  -- Pull `geomDisp` to `t`-integral via `bfi_kuz_geom_eq_integral` + `bfi_kuz_geom_integrable`.
  have hterm_int (p : ℕ × ℕ) (hp : p ∈ Pairs) (m : ℕ) (hm : m ∈ S_m) (n : ℕ) (hn : n ∈ S_n) :
      Integrable (fun t : ℝ => a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n))) :=
    (bfi_kuz_geom_integrable (ε := e_p p) (ξ := ξ) (hrp_odd p).pos (hsp_odd p).pos hC hM₀ hNtot1
      (hSm_rng m hm).1 (hSm_rng m hm).2 (hSn_rng n hn).1 (hSn_rng n hn).2).const_mul _
  have hint_tot :
      Integrable (fun t : ℝ => ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
        a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n))) :=
    integrable_finset_sum_E Pairs fun p hp => integrable_finset_sum_E S_m fun m hm =>
      integrable_finset_sum_E S_n fun n hn => hterm_int p hp m hm n hn
  have hsum_int :
      (∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
        a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          geomDisp (r_p p) (s_p p) (e_p p) C ξ m (2 ^ v * n)) =
      ∫ t : ℝ, ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
        a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n)) := by
    rw [integral_finset_sum_E Pairs fun p hp => integrable_finset_sum_E S_m fun m hm =>
      integrable_finset_sum_E S_n fun n hn => hterm_int p hp m hm n hn]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_finset_sum_E S_m fun m hm => integrable_finset_sum_E S_n fun n hn => hterm_int p hp m hm n hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum_E S_n fun n hn => hterm_int p hp m hm n hn]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, ← bfi_kuz_geom_eq_integral (hrp_odd p).pos (hsp_odd p).pos hC hM₀ hNtot1
      (hSm_rng m hm).1 (hSm_rng m hm).2 (hSn_rng n hn).1 (hSn_rng n hn).2]
  have hTR_nn : 0 ≤ T_R := by
    unfold T_R
    have hmin : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
    positivity
  have hPairs_card : (Pairs.card : ℝ) ≤ 16 * (U₀ : ℝ) ^ 2 := by
    have hsub : Pairs ⊆ Finset.Icc U₀ (4 * U₀) ×ˢ Finset.Icc U₀ (4 * U₀) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hPairs p hp).1, (hPairs p hp).2.1⟩,
        Finset.mem_Icc.mpr ⟨(hPairs p hp).2.2.1, (hPairs p hp).2.2.2.1⟩⟩
    have hc : Pairs.card ≤ (3 * U₀ + 1) * (3 * U₀ + 1) := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, show 4 * U₀ + 1 - U₀ = 3 * U₀ + 1 by omega]
    have hcR : (Pairs.card : ℝ) ≤ (3 * (U₀ : ℝ) + 1) * (3 * (U₀ : ℝ) + 1) := by exact_mod_cast hc
    nlinarith only [hcR, hU1]
  set Z_rat : ℝ := (max 1 (Z_ref / Y₂)) ^ ((1 : ℝ) / 4)
  set B_core : ℝ := (1 + |ξ|) ^ 6 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
    (Z_rat + (1 + 4 * N₀ / Q_lev)) *
    ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    (1 + 4 * M₀ / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
    Kχ * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
    (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * (U₀ : ℝ) * Real.sqrt A_sq * Real.sqrt T_R
  have hBcore_nn : 0 ≤ B_core := by unfold B_core Z_rat; positivity
  have hQ_arg1 : 1 ≤ Q_lev * B * (scale : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQlev1 hB1) hsc1
  -- Pointwise bound at every `t : ℝ`.
  have hpt (t : ℝ) :
      ‖∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
          a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n))‖ ≤
        (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) / (1 + t ^ 2) := by
    let a_t (p : ℕ × ℕ) (m : ℕ) : ℂ := a_c p m * crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀))
    let χ_t (x : ℝ) : ℂ := if 0 < x then χ x * crossCuspExp (-(t + ξ) / 2 * Real.log (x / 1)) else 0
    let b_t (p : ℕ × ℕ) (n : ℕ) : ℂ := bilDiffCoeff χ_t W₁ W₂ B N₀ α β scale p.1 p.2 n
    have hcsq_at (p : ℕ × ℕ) : coeffSq S_m (a_t p) = coeffSq S_m (a_c p) := by
      unfold coeffSq; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [a_t]; rw [norm_mul, crossCuspExp_norm, mul_one]
    obtain ⟨hχt_sm, _, hχt_bd0⟩ := smooth_mul_logExp_deriv_bound_C2 (M := 1) le_rfl hKχ hχ_sm
      (by simpa using hχ_supp) (fun j hj x => by simpa [one_zpow] using hχ_bd j hj x) (-(t + ξ) / 2)
    have hχt_supp : ∀ x ∉ Set.Icc (1 / 2 : ℝ) 2, χ_t x = 0 := fun x hx => by
      dsimp only [χ_t]; split_ifs
      · rw [hχ_supp x hx, zero_mul]
      · rfl
    have hχt_bd : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k χ_t x‖ ≤ 1000 * Kχ * (1 + |-(t + ξ) / 2|) ^ 2 := fun k hk x => by
      have h1 := hχt_bd0 k hk x; rwa [one_zpow, mul_one] at h1
    have habs_half : 1 + |-(t + ξ) / 2| ≤ 1 + |t + ξ| := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [abs_nonneg (t + ξ)]
    -- Factor `𝓕 dispLogS t` out of the sum.
    have hpull :
        (∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
          a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n))) =
        𝓕 (dispLogS : ℝ → ℂ) t *
          ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
            a_t p m * b_t p n *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) / N₀ := div_pos (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1) (by linarith only [hN1])
      have hrat : ((2 ^ v * n : ℕ) : ℝ) / N_tot = (n : ℝ) / N₀ := by
        unfold N_tot; push_cast; field_simp [show (2 : ℝ) ^ v ≠ 0 by positivity, show N₀ ≠ 0 by linarith only [hN1]]
      dsimp only [a_t, b_t]; unfold bilDiffCoeff; dsimp only [χ_t]
      rw [hrat, ite_eq_left hn_pos, div_one]; ring
    have hpkt_R_eq (p : ℕ × ℕ) (i : (Pp p).Ω) :
        packet (Pp p).B' S_n (star ∘ b_t p) v i =
          packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i := by
      unfold packet
      refine Finset.sum_subset hSn_sub fun n hn hnot => ?_
      have hlt : (n : ℝ) < N₀ / 2 := by
        by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hn, hge⟩)
      have hdiv : (n : ℝ) / N₀ < 1 / 2 := (div_lt_iff₀ (by linarith only [hN1])).mpr (by linarith only [hlt])
      dsimp only [Function.comp_apply, b_t]; unfold bilDiffCoeff
      rw [hχt_supp _ (fun h => by linarith only [h.1, hdiv]), zero_mul, star_zero, zero_mul]
    set K_ref : ℝ := 6 * r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4
    have hKref_nn : 0 ≤ K_ref := by unfold K_ref; positivity
    have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
        ‖∑ m ∈ S_m, ∑ n ∈ S_n, a_t p m * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n)‖ ≤
          K_ref * (8 * Z_rat) *
            (let _ := (Pp p).mΩ
             Real.sqrt (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) *
             Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
               ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) +
          K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
            Real.sqrt A_sq * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) := by
      let _ := (Pp p).mΩ
      have hPs := hPp p
      have hcmp := hXp_cmp p hp
      have hXp_pos : 0 < Xp p := by linarith only [hcmp.1, hXref_pos]
      have hsc := scale_comparison_64 hXref_pos hcmp.1 hcmp.2 hY₂
      obtain ⟨hint_d0, hdec⟩ := r7_bilinear_geom_band_decomp (Pp p) (hrp_odd p) (hsp_odd p) hA_nn hCphi1 hCphi
        hPs.1 hPs.2.1 hPs.2.2.2.1 hPs.2.2.2.2.1 hXp_pos (t + ξ) hMmax1 hNmax1 hSm_sub hSn_sub (a_t p) (b_t p) v
      have hK_le : r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 *
          (1 + |Real.log (Xp p)|) * (1 + Xp p) ^ 4 ≤ K_ref := by
        unfold K_ref
        have h1 := mul_le_mul hsc.1 hsc.2.1 (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 by positivity)
        rw [mul_assoc (r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4)]
        exact h2.trans_eq (by ac_rfl)
      have hlev_eq : r_p p * s_p p = g_tot * p.1 * p.2 := by
        rw [show r_p p = r_f p from ite_eq_left hp, show s_p p = s_f p from ite_eq_left hp]
        exact (hPairs p hp).2.2.2.2.2.2.2.2.1
      have hlev_ge : Q_lev ≤ ((r_p p * s_p p : ℕ) : ℝ) := by
        rw [hlev_eq]; unfold Q_lev; push_cast
        have h1 : (U₀ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (hPairs p hp).1
        have h2 : (U₀ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (hPairs p hp).2.2.1
        have h12 : (U₀ : ℝ) ^ 2 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
          rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc (g_tot : ℝ) * (U₀ : ℝ) ^ 2 ≤ (g_tot : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = (g_tot : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) := by ring
      have hMfac : 1 + (⌊4 * M₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 1 + 4 * M₀ / Q_lev := by
        have h1 : (⌊4 * M₀⌋₊ : ℝ) ≤ 4 * M₀ := Nat.floor_le (by linarith only [hM₀])
        have h2 : (⌊4 * M₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 4 * M₀ / Q_lev :=
          div_le_div₀ (by positivity) h1 (by linarith only [hQlev1]) hlev_ge
        linarith only [h2]
      have hNfac : 1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 1 + 4 * N₀ / Q_lev := by
        have h1 : 2 * (⌊2 * N₀⌋₊ : ℝ) ≤ 4 * N₀ := by
          have := Nat.floor_le (by linarith only [hN1] : (0 : ℝ) ≤ 2 * N₀); linarith only [this]
        have h2 : 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 4 * N₀ / Q_lev :=
          div_le_div₀ (by positivity) h1 (by linarith only [hQlev1]) hlev_ge
        linarith only [h2]
      -- `μd 0` integral: `Y₁ = 1` on Left (`r7_band_packet_sieve_left`) + `Y₂` on Right!
      have hd0_le :
          (∫ i, (max 1 ((4 * Real.pi / Xp p) ^ 2)) ^ ((Pp p).a i) *
              (‖packet (Pp p).B S_m (a_t p) 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0)) ≤
          (8 * Z_rat) *
            (Real.sqrt (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) *
             Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
               ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) := by
        set Zp : ℝ := max 1 ((4 * Real.pi / Xp p) ^ 2)
        have hL_sieve := r7_band_packet_sieve_left (Pp p) 0 hMmax1 hSm_sub (a_t p)
        have hL_mem_d0 : Integrable (fun i => ‖packet (Pp p).B S_m (a_t p) 0 i‖ ^ 2) ((Pp p).μd 0) :=
          ((memLp_two_iff_integrable_sq_norm hL_sieve.1.aestronglyMeasurable).mp hL_sieve.1).mono_measure
            (Measure.le_add_right le_rfl)
        have hL_int_bd : (∫ i, ‖packet (Pp p).B S_m (a_t p) 0 i‖ ^ 2 ∂((Pp p).μd 0)) ≤
            bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq := by
          have hm := integral_mono_measure (Measure.le_add_right le_rfl)
            (Eventually.of_forall fun _ => sq_nonneg _)
            ((memLp_two_iff_integrable_sq_norm hL_sieve.1.aestronglyMeasurable).mp hL_sieve.1)
          have h0 := hm.trans hL_sieve.2
          simp only [mul_zero, pow_zero, mul_one] at h0
          rw [hcsq_at p] at h0
          refine h0.trans ?_
          have ha_le := ha_sq p hp
          have hcsq_nn := coeffSq_nonneg S_m (a_c p)
          have hfac2 : (1 + (⌊4 * M₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) ^ 2 ≤ (1 + 4 * M₀ / Q_lev) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hMfac 2
          gcongr
        have hR_w := hPs.2.2.2.2.2.2.2.1 Y₂ hY₂ 0 (Finset.Icc 1 ⌊2 * N₀⌋₊ |>.image (fun n => 2 ^ v * n))
          (fun n' hn' => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'; exact Nat.mul_pos (by positivity) (Finset.mem_Icc.mp hn).1)
          (fun n' => (star ∘ b_t p) (n' / 2 ^ v))
        have hR_int : Integrable (fun i => Y₂ ^ (2 * (Pp p).a i) *
            ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2) ((Pp p).μd 0) := by
          have h1 := hR_w.1.mono_measure (Measure.le_add_right le_rfl)
          convert h1 using 1; funext i; congr 3; unfold packet
          rw [pow_zero, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
          refine Finset.sum_congr rfl fun n _ => by dsimp only; rw [one_mul, Nat.mul_div_cancel_left _ (by positivity)]
        have hR_int' : Integrable (fun i => (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ^ 2) ((Pp p).μd 0) := by
          convert hR_int using 1; funext i; rw [hpkt_R_eq p i, mul_pow, ← Real.rpow_natCast (Y₂ ^ ((Pp p).a i)) 2,
            ← Real.rpow_mul (by linarith only [hY₂])]; ring_nf
        have hmeasL : AEStronglyMeasurable (fun i => ‖packet (Pp p).B S_m (a_t p) 0 i‖) ((Pp p).μd 0) :=
          (hL_sieve.1.aestronglyMeasurable.mono_measure (Measure.le_add_right le_rfl)).norm
        have hmeasR : AEStronglyMeasurable (fun i => Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ((Pp p).μd 0) := by
          have hR_m := (r7_band_packet_sieve_right_shift (Pp p) (hrp_odd p) (hsp_odd p) 0 hNmax1 hSn_sub (star ∘ b_t p) v).1
          exact (measurable_const.pow hPs.1).aestronglyMeasurable.mul
            ((hR_m.aestronglyMeasurable.mono_measure (Measure.le_add_right le_rfl)).norm)
        obtain ⟨hfg_int, hfg_cs⟩ := integral_mul_le_sqrt_mul_sqrt
          (fun _ => norm_nonneg _)
          (fun _ => mul_nonneg (Real.rpow_nonneg (by linarith only [hY₂]) _) (norm_nonneg _))
          hmeasL hmeasR hL_mem_d0 hR_int'
        have ha_d0_nn : ∀ᵐ i ∂((Pp p).μd 0), 0 ≤ (Pp p).a i :=
          (ae_add_measure_iff.mp (hPs.2.2.1 0)).1
        have hae_le : ∀ᵐ i ∂((Pp p).μd 0),
            Zp ^ ((Pp p).a i) * (‖packet (Pp p).B S_m (a_t p) 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ≤
            (8 * Z_rat) * (‖packet (Pp p).B S_m (a_t p) 0 i‖ *
              (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖)) := by
          filter_upwards [ha_d0_nn] with i hai
          have hZ := hsc.2.2 ((Pp p).a i) hai (hPs.2.1 i)
          have h1 := mul_le_mul_of_nonneg_right hZ (mul_nonneg (norm_nonneg (packet (Pp p).B S_m (a_t p) 0 i))
            (norm_nonneg (packet (Pp p).B' S_n (star ∘ b_t p) v i)))
          exact h1.trans_eq (by ring)
        have hReq : (∫ i, (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ^ 2 ∂((Pp p).μd 0)) =
            ∫ i, Y₂ ^ (2 * (Pp p).a i) * ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0) := by
          refine integral_congr_ae (Eventually.of_forall fun i => ?_)
          dsimp only
          rw [hpkt_R_eq p i, mul_pow, ← Real.rpow_natCast (Y₂ ^ ((Pp p).a i)) 2, ← Real.rpow_mul (by linarith only [hY₂])]
          have hexp : (Pp p).a i * ((2 : ℕ) : ℝ) = 2 * (Pp p).a i := by push_cast; ring
          rw [hexp]
        calc (∫ i, Zp ^ ((Pp p).a i) * (‖packet (Pp p).B S_m (a_t p) 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0))
            ≤ ∫ i, (8 * Z_rat) * (‖packet (Pp p).B S_m (a_t p) 0 i‖ *
                (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖)) ∂((Pp p).μd 0) :=
              integral_mono_ae hint_d0 (hfg_int.const_mul _) hae_le
          _ = (8 * Z_rat) * (∫ i, ‖packet (Pp p).B S_m (a_t p) 0 i‖ *
                (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0)) := integral_const_mul _ _
          _ ≤ (8 * Z_rat) * (Real.sqrt (∫ i, ‖packet (Pp p).B S_m (a_t p) 0 i‖ ^ 2 ∂((Pp p).μd 0)) *
                Real.sqrt (∫ i, (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ^ 2 ∂((Pp p).μd 0))) :=
              mul_le_mul_of_nonneg_left hfg_cs (by unfold Z_rat; positivity)
          _ ≤ _ := by
              rw [hReq]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hL_int_bd) (Real.sqrt_nonneg _))
                (by unfold Z_rat; positivity)
      have hcsq_Sn_le : coeffSq S_n (b_t p) ≤ coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun _ _ _ => sq_nonneg _
      have hcsq_a_le : coeffSq S_m (a_t p) ≤ A_sq := by rw [hcsq_at p]; exact ha_sq p hp
      refine hdec.trans (add_le_add ?_ ?_)
      · rw [mul_assoc K_ref (8 * Z_rat)]
        exact mul_le_mul hK_le hd0_le (integral_nonneg fun _ => by positivity) hKref_nn
      · have hdi := hdi_pos.le
        have hfac_prod : (1 + (⌊4 * M₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) *
            (1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) ≤
            (1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev) :=
          mul_le_mul hMfac hNfac (by positivity) (by positivity)
        have hsqA := Real.sqrt_le_sqrt hcsq_a_le
        have hsqB := Real.sqrt_le_sqrt hcsq_Sn_le
        calc _ = (r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 * (1 + |Real.log (Xp p)|) * (1 + Xp p) ^ 4) *
              (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                ((1 + (⌊4 * M₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) *
                  (1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ))) *
                Real.sqrt (coeffSq S_m (a_t p)) * Real.sqrt (coeffSq S_n (b_t p))) := by ring
          _ ≤ _ := by gcongr
    -- Sum `hper_p` over `p ∈ Pairs`!
    have hsum_p :
        ‖∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n, a_t p m * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n)‖ ≤
          (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * (1 + |t|) ^ 6 * B_core := by
      have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hper_p)
      rw [Finset.sum_add_distrib] at h1
      have hpull_lhs :
          (∑ p ∈ Pairs, K_ref * (8 * Z_rat) *
            (let _ := (Pp p).mΩ
             Real.sqrt (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) *
             Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
               ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0)))) +
          (∑ p ∈ Pairs, K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
            Real.sqrt A_sq * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)))) =
          K_ref * (8 * Z_rat) *
            (∑ p ∈ Pairs, let _ := (Pp p).mΩ
             Real.sqrt (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) *
             Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
               ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) +
          K_ref * (∑ p ∈ Pairs, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
            Real.sqrt A_sq * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) := by
        congr 1
        · rw [← Finset.mul_sum]
        · rw [← Finset.mul_sum]
      rw [hpull_lhs] at h1
      have htri6 : (1 + |t + ξ|) ^ 6 ≤ (1 + |t|) ^ 6 * (1 + |ξ|) ^ 6 := by
        have h0 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
          have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
        exact (pow_le_pow_left₀ (by positivity) h0 6).trans_eq (mul_pow _ _ _)
      have htri4 : (1 + |t + ξ|) ^ 4 ≤ (1 + |t|) ^ 6 * (1 + |ξ|) ^ 6 := by
        have hge : (1 : ℝ) ≤ 1 + |t + ξ| := by linarith only [abs_nonneg (t + ξ)]
        exact (pow_le_pow_right₀ hge (by decide : 4 ≤ 6)).trans htri6
      have hR_app :
          (∑ p ∈ Pairs, let _ := (Pp p).mΩ
            ∫ i, Y₂ ^ (2 * (Pp p).a i) *
              ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0)) ≤
          C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R := by
        let : ∀ p, MeasurableSpace (Pp p).Ω := fun p => (Pp p).mΩ
        have h0 := hCR U₀ scale g_tot v B N₀ Y₂ (1000 * Kχ * (1 + |-(t + ξ) / 2|) ^ 2) Kw α β χ_t W₁ W₂
          hU₀ hscale hg_tot hB1 hN1 hN2 hY₂ hYQ (by positivity) hKw
          hχt_sm hχt_supp hχt_bd
          hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
          Pairs (fun p hp => ⟨(hPairs p hp).1, (hPairs p hp).2.1, (hPairs p hp).2.2.1,
            (hPairs p hp).2.2.2.1, (hPairs p hp).2.2.2.2.1⟩)
          (fun p => (Pp p).Ω) (fun p => (Pp p).μd) (fun p => (Pp p).μc)
          (fun p => (Pp p).B') (fun p => (Pp p).t) (fun p => (Pp p).a) e_p (fun p _ => hep_one p)
          (fun p _ i n hn k => (((Pp p).modeR i).out_quarter ((hrp_odd p).mul (hsp_odd p))).2 n hn k)
          (fun p _ i => (((Pp p).modeR i).out_quarter ((hrp_odd p).mul (hsp_odd p))).1)
          (fun p hp => by
            have hlev : g_tot * p.1 * p.2 = r_p p * s_p p := by
              rw [show r_p p = r_f p from ite_eq_left hp, show s_p p = s_f p from ite_eq_left hp]
              exact (hPairs p hp).2.2.2.2.2.2.2.2.1.symm
            rw [hlev]; exact (hPp p).2.2.2.2.2.2.2.1)
        refine h0.trans ?_; gcongr
      -- Part 1 (`μd 0`): CS over `p ∈ Pairs` + `hR_app`!
      set B_tail : ℝ := (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
        (Z_rat + (1 + 4 * N₀ / Q_lev)) *
        ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
        (1 + 4 * M₀ / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
        Kχ * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
        (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * (U₀ : ℝ) * Real.sqrt A_sq * Real.sqrt T_R
      have hBtail_nn : 0 ≤ B_tail := by unfold B_tail Z_rat; positivity
      have hBc_eq : B_core = (1 + |ξ|) ^ 6 * B_tail := by
        unfold B_core B_tail; simp only [mul_assoc]
      have hterm1 :
          K_ref * (8 * Z_rat) *
            (∑ p ∈ Pairs, let _ := (Pp p).mΩ
              Real.sqrt (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) *
              Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
                ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) ≤
          (6 * r7KernelConstant * C_phi * A) * C_p1 * (1 + |t|) ^ 6 * B_core := by
        have hcs := sum_sqrt_mul_sqrt_le Pairs
          (a := fun _ => bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq)
          (b := fun p => let _ := (Pp p).mΩ
            ∫ i, Y₂ ^ (2 * (Pp p).a i) *
              ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))
          (fun _ _ => by positivity)
          (fun p _ => integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith only [hY₂]) _) (sq_nonneg _))
        rw [Finset.sum_const, nsmul_eq_mul] at hcs
        have hsqL : Real.sqrt ((Pairs.card : ℝ) * (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
              (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq)) ≤
            (4 * Real.sqrt bfiDiConst) * (U₀ : ℝ) * (1 + 4 * M₀ / Q_lev) *
              Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * Real.sqrt A_sq := by
          have hle : (Pairs.card : ℝ) * (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) ≤
              (4 * Real.sqrt bfiDiConst * (U₀ : ℝ) * (1 + 4 * M₀ / Q_lev)) ^ 2 *
                (((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * A_sq) := by
            have hdisq : Real.sqrt bfiDiConst ^ 2 = bfiDiConst := Real.sq_sqrt hdi_pos.le
            calc _ ≤ (16 * (U₀ : ℝ) ^ 2) * (bfiDiConst * ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                  (1 + 4 * M₀ / Q_lev) ^ 2 * A_sq) := by gcongr
              _ = _ := by simp only [mul_pow, hdisq]; ring
          exact (Real.sqrt_le_sqrt hle).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
              Real.sqrt_mul (by positivity)]; ring)
        have hsqR :
            Real.sqrt (C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R) ≤
            (1000 * Real.sqrt C_R) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 *
              (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
              (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * Real.sqrt T_R := by
          have hsc34 : (scale : ℝ) ^ 3 ≤ ((scale : ℝ) ^ 2) ^ 2 :=
            (pow_le_pow_right₀ hsc1 (by decide : 3 ≤ 4)).trans_eq (by ring)
          have hQ12 : (Q_lev * B * (scale : ℝ)) ^ δ ≤ ((Q_lev * B * (scale : ℝ)) ^ δ) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ_arg1 hδ.le)
          have hle : C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R ≤
              (1000 * Real.sqrt C_R * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 *
                (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
                (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2) ^ 2 * T_R := by
            have hCRsq : Real.sqrt C_R ^ 2 = C_R := Real.sq_sqrt hCR_pos.le
            have h2vsq : (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)) ^ 2 = ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            calc _ ≤ C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                  (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                  (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                  ((Q_lev * B * (scale : ℝ)) ^ δ) ^ 2 * ((scale : ℝ) ^ 2) ^ 2 * T_R := by gcongr
              _ = _ := by simp only [mul_pow, hCRsq, h2vsq]; ring
          exact (Real.sqrt_le_sqrt hle).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        have hcs2 := hcs.trans (mul_le_mul hsqL ((Real.sqrt_le_sqrt hR_app).trans hsqR) (Real.sqrt_nonneg _) (by positivity))
        have hZ_le_sum : Z_rat ≤ Z_rat + (1 + 4 * N₀ / Q_lev) := le_add_of_nonneg_right (by positivity)
        have hpow6 : (1 + |t + ξ|) ^ 4 * (1 + |t + ξ|) ^ 2 = (1 + |t + ξ|) ^ 6 := by ring
        refine (mul_le_mul_of_nonneg_left hcs2 (by unfold Z_rat; positivity)).trans ?_
        have hstep_eq :
            K_ref * (8 * Z_rat) *
              ((4 * Real.sqrt bfiDiConst * (U₀ : ℝ) * (1 + 4 * M₀ / Q_lev) *
                  Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * Real.sqrt A_sq) *
               (1000 * Real.sqrt C_R * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 *
                  (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (Q_lev * B * (scale : ℝ)) ^ δ *
                  (scale : ℝ) ^ 2 * Real.sqrt T_R)) ≤
            (6 * r7KernelConstant * C_phi * A) * C_p1 * (1 + |t + ξ|) ^ 6 * B_tail := by
          have heq1 :
              K_ref * (8 * Z_rat) *
                ((4 * Real.sqrt bfiDiConst * (U₀ : ℝ) * (1 + 4 * M₀ / Q_lev) *
                    Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) * Real.sqrt A_sq) *
                 (1000 * Real.sqrt C_R * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                    Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 *
                    (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (Q_lev * B * (scale : ℝ)) ^ δ *
                    (scale : ℝ) ^ 2 * Real.sqrt T_R)) =
              (6 * r7KernelConstant * C_phi * A) * C_p1 * (1 + |t + ξ|) ^ 6 *
                ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * Z_rat *
                  ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  (1 + 4 * M₀ / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                  Kχ * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
                  (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 * (U₀ : ℝ) * Real.sqrt A_sq * Real.sqrt T_R) := by
            rw [← hpow6]; unfold K_ref C_p1; ac_rfl
          rw [heq1]; unfold B_tail
          have hCp1 : 0 ≤ C_p1 := by unfold C_p1; positivity
          gcongr
        refine hstep_eq.trans ?_
        rw [hBc_eq]
        have hCp1 : 0 ≤ C_p1 := by unfold C_p1; positivity
        have hle1 : (6 * r7KernelConstant * C_phi * A) * C_p1 * (1 + |t + ξ|) ^ 6 * B_tail ≤
            (6 * r7KernelConstant * C_phi * A) * C_p1 * ((1 + |t|) ^ 6 * (1 + |ξ|) ^ 6) * B_tail := by gcongr
        exact hle1.trans_eq (by ac_rfl)
      -- Part 2 (`μc 0 + j ≥ 1`): CS over `p ∈ Pairs` + `bilDiff_diag_pairs_le`!
      have hterm2 :
          K_ref * (∑ p ∈ Pairs, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
            Real.sqrt A_sq * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
          (6 * r7KernelConstant * C_phi * A) * C_p2 * (1 + |t|) ^ 6 * B_core := by
        have hdiag := bilDiff_diag_pairs_le (χ := χ_t) (W₁ := W₁) (W₂ := W₂) (B := B) (N₀ := N₀)
          (Kχ := Kχ) (Kw := Kw) (α := α) (β := β) (U₀ := U₀) (scale := scale)
          hU₀ hscale hB1 hN1 hKχ hKw
          (fun x => by
            dsimp only [χ_t]; split_ifs
            · rw [norm_mul, crossCuspExp_norm, mul_one]
              simpa [iteratedDeriv_zero] using hχ_bd 0 (by decide) x
            · rw [norm_zero]; exact hKχ)
          hW₁_supp (fun x => by simpa [iteratedDeriv_zero] using hW₁_bd 0 (by decide) x)
          hW₂_supp (fun x => by simpa [iteratedDeriv_zero] using hW₂_bd 0 (by decide) x)
          Pairs (fun p hp => ⟨(hPairs p hp).1, (hPairs p hp).2.1, (hPairs p hp).2.2.1,
            (hPairs p hp).2.2.2.1, (hPairs p hp).2.2.2.2.1⟩)
        have hlogB : 1 + Real.log (2 * B) ≤ (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) := by
          have h1 := one_add_log_le_rpow (η := δ / 2) (x := 2 * B) (by positivity) (by linarith only [hB1])
          have h2 : (2 * B) ^ (δ / 2) ≤ (2 : ℝ) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) := by
            rw [Real.mul_rpow (by norm_num) (by linarith only [hB1])]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith only [hB1])
                ((le_mul_of_one_le_left (by linarith only [hB1]) hQlev1).trans (le_mul_of_one_le_right (by positivity) hsc1)) (by positivity))
              (by positivity)
          calc 1 + Real.log (2 * B) ≤ (1 + (δ / 2)⁻¹) * (2 * B) ^ (δ / 2) := h1
            _ ≤ (1 + (δ / 2)⁻¹) * ((2 : ℝ) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        have hdiag_T :
            (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)) ≤
              864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * Kχ ^ 2 * Kw ^ 4 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * T_R := by
          have hT1 : (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ T_R := by
            unfold T_R; exact le_add_of_nonneg_right (by positivity)
          have hmin_nn : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
          calc (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))
              ≤ 864 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) *
                  ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) :=
                hdiag.trans_eq (by ring)
            _ ≤ 864 * Kχ ^ 2 * Kw ^ 4 * ((1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) * T_R := by
                gcongr
            _ = _ := by ring
        have hcs_p :
            (∑ p ∈ Pairs, Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
              4 * Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (U₀ : ℝ) * Real.sqrt T_R := by
          have h0 := sum_sqrt_mul_sqrt_le Pairs
            (a := fun _ => (1 : ℝ)) (b := fun p => coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))
            (fun _ _ => zero_le_one) (fun p _ => coeffSq_nonneg _ _)
          simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h0
          have hQ2 : (Q_lev * B * (scale : ℝ)) ^ (δ / 2) ≤ ((Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hQ_arg1 (by positivity))
          have hle1 : (Pairs.card : ℝ) ≤ (4 * (U₀ : ℝ)) ^ 2 :=
            hPairs_card.trans_eq (by ring)
          have hsq1 : Real.sqrt (Pairs.card : ℝ) ≤ 4 * (U₀ : ℝ) :=
            (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq (by positivity))
          have hle2 : 864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * Kχ ^ 2 * Kw ^ 4 *
                (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * T_R ≤
              (Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 * T_R := by
            have hc_sq : Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) ^ 2 =
                864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) := Real.sq_sqrt (by positivity)
            calc _ ≤ 864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * Kχ ^ 2 * Kw ^ 4 *
                  ((Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 * T_R := by gcongr
              _ = _ := by simp only [mul_pow, hc_sq]; ring
          have hsq2 := (Real.sqrt_le_sqrt (hdiag_T.trans hle2)).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
          exact (h0.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring)
        have hlogN : Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) ≤
            C_logR * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) := by
          have hN_le : ((2 * ⌊2 * N₀⌋₊ : ℕ) : ℝ) ≤ 128 * (Q_lev * B * (scale : ℝ)) := by
            have hfl : (⌊2 * N₀⌋₊ : ℝ) ≤ 2 * N₀ := Nat.floor_le (by linarith only [hN1])
            have hU_le_Q : (U₀ : ℝ) ≤ Q_lev := by
              unfold Q_lev
              exact (by rw [sq]; exact le_mul_of_one_le_right hUpos.le hU1 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2).trans
                (le_mul_of_one_le_left (sq_nonneg _) hg1)
            push_cast
            calc (2 : ℝ) * (⌊2 * N₀⌋₊ : ℝ) ≤ 4 * N₀ := by linarith only [hfl]
              _ ≤ 4 * (16 * (scale : ℝ) * B * (U₀ : ℝ)) := by gcongr
              _ = 64 * (scale : ℝ) * B * (U₀ : ℝ) := by ring
              _ ≤ 64 * (scale : ℝ) * B * Q_lev := by gcongr
              _ = 64 * (Q_lev * B * (scale : ℝ)) := by ring
              _ ≤ 128 * (Q_lev * B * (scale : ℝ)) := by linarith only [hQ_arg1]
          have hnat : ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (128 * (Q_lev * B * (scale : ℝ)))) := by
            have hlog2 : (Nat.log 2 (2 * ⌊2 * N₀⌋₊) : ℝ) ≤ 2 * Real.log ((2 * ⌊2 * N₀⌋₊ : ℕ) : ℝ) := by
              have h1 : (2 : ℝ) ^ Nat.log 2 (2 * ⌊2 * N₀⌋₊) ≤ ((2 * ⌊2 * N₀⌋₊ : ℕ) : ℝ) := by
                exact_mod_cast Nat.pow_log_le_self 2 (by omega)
              have h2 := Real.log_le_log (by positivity) h1
              rw [Real.log_pow] at h2
              have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
              nlinarith only [h2, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2 * ⌊2 * N₀⌋₊))]
            have h3 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * ⌊2 * N₀⌋₊)) hN_le
            push_cast; linarith only [hlog2, h3]
          have h1 := one_add_log_le_rpow (η := δ / 2) (x := 128 * (Q_lev * B * (scale : ℝ))) (by positivity) (by linarith only [hQ_arg1])
          rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
          have hsq : Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) := by
            have hge1 : (1 : ℝ) ≤ ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2)
            exact (Real.sqrt_le_sqrt (by rw [sq]; nlinarith only [hge1])).trans_eq (Real.sqrt_sq (by linarith only [hge1]))
          refine (hsq.trans hnat).trans ?_
          unfold C_logR; nlinarith only [h1]
        have hpull2 :
            (∑ p ∈ Pairs, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
              Real.sqrt A_sq * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) =
            4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
              Real.sqrt A_sq * ∑ p ∈ Pairs, Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)) := by
          rw [← Finset.mul_sum]
        rw [hpull2]
        have h1_α : (1 : ℝ) ≤ (1 + 7 * |α| * N₀) ^ 2 := one_le_pow₀ (by linarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) (abs_nonneg α)) (by linarith only [hN1] : 0 ≤ N₀)])
        have h1_β : (1 : ℝ) ≤ (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 := one_le_pow₀ (by
          have hnn : 0 ≤ 28 * B * (U₀ : ℝ) * |α - β| := by positivity
          linarith only [hnn])
        have h1_sc : (1 : ℝ) ≤ (scale : ℝ) ^ 2 := one_le_pow₀ hsc1
        have hN_le_sum : 1 + 4 * N₀ / Q_lev ≤ Z_rat + (1 + 4 * N₀ / Q_lev) := le_add_of_nonneg_left (by unfold Z_rat; positivity)
        have hQB_add : (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) =
            (Q_lev * B * (scale : ℝ)) ^ δ := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
        have hdi := hdi_pos.le
        have hCp2_nn : 0 ≤ C_p2 := by unfold C_p2 C_logR; positivity
        have hstep2 :
            K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
              Real.sqrt A_sq * ∑ p ∈ Pairs, Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
            (6 * r7KernelConstant * C_phi * A) * C_p2 * (1 + |t + ξ|) ^ 4 * B_tail := by
          have hle_in :
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                ((1 + 4 * M₀ / Q_lev) * (1 + 4 * N₀ / Q_lev)) *
                Real.sqrt A_sq * ∑ p ∈ Pairs, Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                (C_logR * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) *
                ((1 + 4 * M₀ / Q_lev) * (Z_rat + (1 + 4 * N₀ / Q_lev))) *
                Real.sqrt A_sq *
                (4 * Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                  Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (U₀ : ℝ) * Real.sqrt T_R)) := by
            gcongr
          refine hle_in.trans ?_
          have heq2 :
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                (C_logR * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) *
                ((1 + 4 * M₀ / Q_lev) * (Z_rat + (1 + 4 * N₀ / Q_lev))) *
                Real.sqrt A_sq *
                (4 * Real.sqrt (864 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                  Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (U₀ : ℝ) * Real.sqrt T_R)) =
              (6 * r7KernelConstant * C_phi * A) * C_p2 * (1 + |t + ξ|) ^ 4 *
                ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * (Z_rat + (1 + 4 * N₀ / Q_lev)) *
                  ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  (1 + 4 * M₀ / Q_lev) * Real.sqrt ((Nat.log 2 ⌊4 * M₀⌋₊ + 2 : ℕ) : ℝ) *
                  Kχ * Kw ^ 2 * 1 * 1 * (Q_lev * B * (scale : ℝ)) ^ δ * 1 * (U₀ : ℝ) * Real.sqrt A_sq * Real.sqrt T_R) := by
            unfold K_ref C_p2
            rw [← hQB_add]; simp only [mul_one]; ac_rfl
          rw [heq2]; unfold B_tail
          have h12 : (1 : ℝ) * 1 ≤ (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 :=
            mul_le_mul h1_α h1_β zero_le_one (by positivity)
          gcongr
        refine hstep2.trans ?_
        rw [hBc_eq]
        have hle2 : (6 * r7KernelConstant * C_phi * A) * C_p2 * (1 + |t + ξ|) ^ 4 * B_tail ≤
            (6 * r7KernelConstant * C_phi * A) * C_p2 * ((1 + |t|) ^ 6 * (1 + |ξ|) ^ 6) * B_tail := by gcongr
        exact hle2.trans_eq (by ac_rfl)
      exact h1.trans ((add_le_add hterm1 hterm2).trans_eq (by rw [← add_mul, ← add_mul, ← mul_add]))
    -- Multiply by `‖𝓕 dispLogS t‖ ≤ C_dl / (1 + |t|)^8` and use `(1 + |t|)^6 / (1 + |t|)^8 ≤ 1 / (1 + t^2)`!
    rw [hpull, norm_mul]
    have hdl := hCdl t
    have h1t_pos : 0 < 1 + |t| := by linarith only [abs_nonneg t]
    have hrat_t : (1 + |t|) ^ 6 / (1 + |t|) ^ 8 ≤ 1 / (1 + t ^ 2) := by
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        have h1 : (1 + |t|) ^ 2 = 1 + 2 * |t| + t ^ 2 := by rw [add_sq, sq_abs]; ring
        linarith only [h1, abs_nonneg t]
      have hdiv : (1 + |t|) ^ 6 / (1 + |t|) ^ 8 = 1 / (1 + |t|) ^ 2 := by
        field_simp [h1t_pos.ne']
      rw [hdiv]
      exact one_div_le_one_div_of_le (by positivity) hsq
    have hCp12 : 0 ≤ C_p1 + C_p2 := by unfold C_p1 C_p2 C_logR; positivity
    calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * ‖∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n, a_t p m * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n)‖
        ≤ (C_dl / (1 + |t|) ^ 8) * ((6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * (1 + |t|) ^ 6 * B_core) :=
          mul_le_mul hdl hsum_p (norm_nonneg _) (by positivity)
      _ = (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) * ((1 + |t|) ^ 6 / (1 + |t|) ^ 8) := by
          simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) * (1 / (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hrat_t (mul_nonneg (mul_nonneg (by positivity) hCp12) hBcore_nn)
      _ = _ := by rw [mul_one_div]
  -- Integrate `hpt` over `t : ℝ` (`∫ 1 / (1 + t^2) = π`).
  have hpi_int : Integrable (fun t : ℝ => (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) / (1 + t ^ 2)) := by
    have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    simpa [div_eq_mul_inv] using h1.const_mul (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core)
  have hpi_val : (∫ t : ℝ, (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) / (1 + t ^ 2)) =
      Real.pi * (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) := by
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  rw [hsum_restrict, hsum_int]
  have hbound1 :
      ‖∫ t : ℝ, ∑ p ∈ Pairs, ∑ m ∈ S_m, ∑ n ∈ S_n,
          a_c p m * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M₀)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) m (2 ^ v * n))‖ ≤
        Real.pi * (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) * B_core) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono hint_tot.norm hpi_int hpt).trans_eq hpi_val)
  have hA_le : A ≤ A + 1 := le_add_of_nonneg_right zero_le_one
  have hCp_nn : 0 ≤ C_p1 + C_p2 := by unfold C_p1 C_p2 C_logR; positivity
  have hCrb_le : Real.pi * C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) ≤ max 1 C_rb_val := by
    have h1 : Real.pi * C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2) ≤ C_rb_val := by
      unfold C_rb_val
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le (by positivity)) (by positivity)) hCp_nn
    exact h1.trans (le_max_right _ _)
  calc _ ≤ (Real.pi * C_dl * (6 * r7KernelConstant * C_phi * A) * (C_p1 + C_p2)) * B_core := hbound1.trans_eq (by ac_rfl)
    _ ≤ max 1 C_rb_val * B_core := mul_le_mul_of_nonneg_right hCrb_le hBcore_nn
    _ = _ := by unfold B_core Z_rat; simp only [mul_assoc]

end
end Bfi47
