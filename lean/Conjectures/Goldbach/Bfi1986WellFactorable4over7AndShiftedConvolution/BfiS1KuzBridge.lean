import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1KuzRight

/-!
Layer 2D Part 2D (`BfiS1KuzBridge`):
Proves Engine 3 (`bfi_kuz_bilateral_avg_factored_bound` for Case 2A + arbitrary factored levels
`r_f p * s_f p = c_r * d_f * p.1 * p.2`) and its Case 1 specialization `bfi_kuz_bilateral_avg_bound`!
-/

namespace Bfi47

open Finset MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Bfi47Spec.Exc Bfi47Spec.Weighted Bfi47Spec.Watt Bfi47Spec.Sparse Bfi47Spec.Bilinear

noncomputable section

private theorem pairs_card_dvd_bound {U₀ g_tot d_f : ℕ} {δ C_τ : ℝ}
    (hU₀ : 1 ≤ U₀) (hg_pos : 1 ≤ g_tot) (hd_f : 1 ≤ d_f)
    (hδ : 0 < δ) (hCτ_pos : 0 < C_τ)
    (hCτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ (δ / 4))
    (hdf_le_Q : (d_f : ℝ) ≤ (g_tot : ℝ) * (U₀ : ℝ) ^ 2)
    (Pairs : Finset (ℕ × ℕ))
    (hPairs_rng : ∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀)
    (hdvd : ∀ p ∈ Pairs, d_f ∣ g_tot * p.1 * p.2) :
    (Pairs.card : ℝ) ≤ 16 * C_τ * ((g_tot : ℝ) * (U₀ : ℝ) ^ 2) ^ (δ / 4) *
      (((g_tot : ℝ) * (U₀ : ℝ) ^ 2) / (d_f : ℝ)) := by
  let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
  let g_d : ℕ := Nat.gcd d_f g_tot
  let d' : ℕ := d_f / g_d
  have hgd_pos : 1 ≤ g_d := Nat.gcd_pos_of_pos_left g_tot hd_f
  have hgd_dvd_df : g_d ∣ d_f := Nat.gcd_dvd_left d_f g_tot
  have hgd_dvd_gtot : g_d ∣ g_tot := Nat.gcd_dvd_right d_f g_tot
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_f hgd_dvd_df) hgd_pos
  have hd'_mul : g_d * d' = d_f := Nat.mul_div_cancel' hgd_dvd_df
  have hd'_dvd_p (p : ℕ × ℕ) (hp : p ∈ Pairs) : d' ∣ p.1 * p.2 := by
    have h1 : d_f ∣ g_tot * (p.1 * p.2) := by simpa [mul_assoc] using hdvd p hp
    have h2 : g_d * d' ∣ g_d * ((g_tot / g_d) * (p.1 * p.2)) := by
      rw [hd'_mul, ← mul_assoc, Nat.mul_div_cancel' hgd_dvd_gtot]; exact h1
    have h3 : d' ∣ (g_tot / g_d) * (p.1 * p.2) := (mul_dvd_mul_iff_left (by omega : g_d ≠ 0)).mp h2
    have hcop : d'.Coprime (g_tot / g_d) := Nat.coprime_div_gcd_div_gcd hgd_pos
    exact hcop.dvd_of_dvd_mul_left h3
  have hsub : Pairs ⊆ d'.divisors.biUnion (fun a =>
      ((Finset.Icc 1 (4 * U₀)).filter (a ∣ ·)) ×ˢ ((Finset.Icc 1 (4 * U₀)).filter ((d' / a) ∣ ·))) := by
    intro p hp
    let a := Nat.gcd d' p.1
    have ha_dvd_d' : a ∣ d' := Nat.gcd_dvd_left d' p.1
    have ha_dvd_p1 : a ∣ p.1 := Nat.gcd_dvd_right d' p.1
    have ha_pos : 1 ≤ a := Nat.gcd_pos_of_pos_left p.1 hd'_pos
    have hdiv_dvd_p2 : d' / a ∣ p.2 := by
      have h1 : a * (d' / a) ∣ a * ((p.1 / a) * p.2) := by
        rw [Nat.mul_div_cancel' ha_dvd_d', ← mul_assoc, Nat.mul_div_cancel' ha_dvd_p1]; exact hd'_dvd_p p hp
      have h2 : d' / a ∣ (p.1 / a) * p.2 := (mul_dvd_mul_iff_left (by omega : a ≠ 0)).mp h1
      have hcop : (d' / a).Coprime (p.1 / a) := Nat.coprime_div_gcd_div_gcd ha_pos
      exact hcop.dvd_of_dvd_mul_left h2
    have hpr := hPairs_rng p hp
    exact Finset.mem_biUnion.mpr ⟨a, Nat.mem_divisors.mpr ⟨ha_dvd_d', by omega⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hU₀ hpr.1, hpr.2.1⟩, ha_dvd_p1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hU₀ hpr.2.2.1, hpr.2.2.2⟩, hdiv_dvd_p2⟩⟩⟩
  have hmult_card (m : ℕ) (hm : 1 ≤ m) :
      (((Finset.Icc 1 (4 * U₀)).filter (m ∣ ·)).card : ℝ) ≤ 4 * (U₀ : ℝ) / (m : ℝ) := by
    have hinj : ((Finset.Icc 1 (4 * U₀)).filter (m ∣ ·)) ⊆ (Finset.Icc 1 (4 * U₀ / m)).image (fun k => m * k) := by
      intro x hx
      obtain ⟨hxI, k, rfl⟩ := Finset.mem_filter.mp hx
      have hk1 : 1 ≤ k := by
        by_contra h; push Not at h
        have hk0 : k = 0 := by omega
        have hlo := (Finset.mem_Icc.mp hxI).1
        rw [hk0, mul_zero] at hlo; omega
      have hk2 : k ≤ 4 * U₀ / m := (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact (Finset.mem_Icc.mp hxI).2)
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
    have h1 : ((Finset.Icc 1 (4 * U₀)).filter (m ∣ ·)).card ≤ 4 * U₀ / m :=
      (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
    have h2 : ((4 * U₀ / m : ℕ) : ℝ) ≤ (4 * (U₀ : ℝ)) / (m : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 4 * U₀) (n := m))
    exact (Nat.cast_le.mpr h1).trans h2
  have hcard_nat : (Pairs.card : ℝ) ≤ ∑ a ∈ d'.divisors, (16 * (U₀ : ℝ) ^ 2 / (d' : ℝ)) := by
    have h1 : (Pairs.card : ℝ) ≤ ∑ a ∈ d'.divisors,
        ((((Finset.Icc 1 (4 * U₀)).filter (a ∣ ·)) ×ˢ ((Finset.Icc 1 (4 * U₀)).filter ((d' / a) ∣ ·))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine h1.trans (Finset.sum_le_sum fun a ha => ?_)
    have ha_dvd : a ∣ d' := (Nat.mem_divisors.mp ha).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd hd'_pos
    have hda_pos : 1 ≤ d' / a := Nat.div_pos (Nat.le_of_dvd hd'_pos ha_dvd) ha_pos
    rw [Finset.card_product, Nat.cast_mul]
    calc (((Finset.Icc 1 (4 * U₀)).filter (a ∣ ·)).card : ℝ) *
          (((Finset.Icc 1 (4 * U₀)).filter ((d' / a) ∣ ·)).card : ℝ)
        ≤ (4 * (U₀ : ℝ) / (a : ℝ)) * (4 * (U₀ : ℝ) / ((d' / a : ℕ) : ℝ)) :=
          mul_le_mul (hmult_card a ha_pos) (hmult_card (d' / a) hda_pos) (Nat.cast_nonneg _) (by positivity)
      _ = 16 * (U₀ : ℝ) ^ 2 / (((a * (d' / a) : ℕ) : ℝ)) := by push_cast; ring
      _ = 16 * (U₀ : ℝ) ^ 2 / (d' : ℝ) := by rw [Nat.mul_div_cancel' ha_dvd]
  have hd'_le_Q : (d' : ℝ) ≤ Q_lev := (by exact_mod_cast Nat.div_le_self d_f g_d : (d' : ℝ) ≤ (d_f : ℝ)).trans hdf_le_Q
  have hdiv_d' : (d'.divisors.card : ℝ) ≤ C_τ * Q_lev ^ (δ / 4) :=
    (hCτ d' hd'_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd'_le_Q (by positivity)) hCτ_pos.le)
  have hU2_le : (U₀ : ℝ) ^ 2 / (d' : ℝ) ≤ Q_lev / (d_f : ℝ) := by
    have hgd_le : (g_d : ℝ) ≤ (g_tot : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos hgd_dvd_gtot
    have hmulR : (g_d : ℝ) * (d' : ℝ) = (d_f : ℝ) := by exact_mod_cast hd'_mul
    dsimp only [Q_lev]
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← hmulR]
    have hU2_nn : 0 ≤ (U₀ : ℝ) ^ 2 * (d' : ℝ) := by positivity
    nlinarith only [hgd_le, hU2_nn]
  calc (Pairs.card : ℝ) ≤ ∑ _a ∈ d'.divisors, (16 * (U₀ : ℝ) ^ 2 / (d' : ℝ)) := hcard_nat
    _ = (d'.divisors.card : ℝ) * (16 * ((U₀ : ℝ) ^ 2 / (d' : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_τ * Q_lev ^ (δ / 4)) * (16 * (Q_lev / (d_f : ℝ))) :=
        mul_le_mul hdiv_d' (mul_le_mul_of_nonneg_left hU2_le (by norm_num)) (by positivity) (by positivity)
    _ = 16 * C_τ * Q_lev ^ (δ / 4) * (Q_lev / (d_f : ℝ)) := by ring

set_option maxHeartbeats 2400000 in
/-- Engine 3 (`bfi_kuz_bilateral_avg_factored_dvd_bound`): bilateral exceptional-averaged Kuznetsov bound
for arbitrary factored levels `r_f p * s_f p = g_tot * p.1 * p.2` with `d_f ∣ g_tot * p.1 * p.2`
(`R₀ ≤ r_f p ≤ 16 R₀`, `S₀ ≤ s_f p ≤ 16 S₀`) — serves BOTH Case 1 and Case 2A! -/
theorem bfi_kuz_bilateral_avg_factored_dvd_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_bi : ℝ, 0 < C_bi ∧
      ∀ (U₀ scale g_tot d_f : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ g_tot → 1 ≤ d_f → Odd d_f →
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
        (∀ p ∈ Pairs, d_f ∣ g_tot * p.1 * p.2) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
      ∀ (v : ℕ) (C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ : ℝ),
        1 ≤ C → 1 ≤ F → 1 ≤ M →
        4 * (d_f : ℝ) * F ≤ Q_lev →
        (d_f : ℝ) * F * M ≤ Q_lev →
        ((d_f : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_f : ℝ) * F * Y₁ ≤ Q_lev →
        1 ≤ B → B ≤ 4 * (U₀ : ℝ) → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW → 0 ≤ Kχ → 0 ≤ Kw →
      ∀ (Φ W χ W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_tot : ℝ := (d_f : ℝ) * F * M
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        ‖∑ p ∈ Pairs, w_p p *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd,
            ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              Φ (f : ℝ) * W (m : ℝ) * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C ξ (d_f * f * m) (2 ^ v * n)‖ ≤
          C_bi * (1 + |ξ|) ^ 14 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            KΦ * KW * Kχ * Kw ^ 2 *
            (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) *
            Real.sqrt ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  obtain ⟨A, hA_nn, hres⟩ := weighted_resolution_bfi
  obtain ⟨C_phi, hCphi1, hCphi⟩ := exists_phiTest_C4_bound
  obtain ⟨C_dl, hCdl_pos, hCdl⟩ := exists_dispLogS_fourier_decay 16
  obtain ⟨C_L, hCL_pos, hCL⟩ := bfi_kuz_bilateral_left_sieve_dvd hδ
  obtain ⟨C_R, hCR_pos, hCR⟩ := bfi_kuz_bilateral_right_sieve hδ
  obtain ⟨C_τ, hCτ_pos, hCτ⟩ := nat_divisors_card_le_rpow (η := δ / 4) (by positivity)
  have hr7c_pos : 0 < r7KernelConstant := lt_of_lt_of_le (by norm_num) r7_kernel_constant
  set C_log : ℝ := 4 * (1 + (δ / 2)⁻¹) * (256 : ℝ) ^ (δ / 2)
  set C_part1 : ℝ := 8 * (2000000 : ℝ) * 2000000 * 4000 * Real.sqrt C_L * Real.sqrt C_R
  set C_part2 : ℝ := 4 * bfiDiConst * (5 * 257) * C_log *
    Real.sqrt (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2))
  set C_bi_val : ℝ := Real.pi * C_dl * (6 * r7KernelConstant * C_phi * (A + 1)) * (C_part1 + C_part2)
  refine ⟨max 1 C_bi_val, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro U₀ scale g_tot d_f hU₀ hscale hg_pos hd_f hd_odd Q_lev R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs hdvd εp hεp w_p hwp v C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ
    hC hF hM h4F hFM hcube hY₁ hFY₁ hB1 hB2 hN1 hN2 hY₂ hYQ hKΦ hKW hKχ hKw
    Φ W χ W₁ W₂ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hχ_sm hχ_supp hχ_bd
    hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd M_tot N_tot X_ref Z_ref
  have hsc1 : (1 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hscale
  have hscpos : (0 : ℝ) < (scale : ℝ) := lt_of_lt_of_le zero_lt_one hsc1
  have hQlev1 : 1 ≤ Q_lev := by
    unfold Q_lev
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg_pos) (one_le_pow₀ (by exact_mod_cast hU₀))
  have hMtot1 : 1 ≤ M_tot := by
    unfold M_tot
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd_f) hF) hM
  have hNtot1 : 1 ≤ N_tot := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hN1
  have hXref_pos : 0 < X_ref := by unfold X_ref; positivity
  have hMmax1 : 1 ≤ ⌊4 * M_tot⌋₊ := Nat.le_floor (by push_cast; linarith only [hMtot1])
  have hNmax1 : 1 ≤ ⌊2 * N₀⌋₊ := Nat.le_floor (by push_cast; linarith only [hN1])
  set S_L : Finset ℕ := (Finset.Icc 1 ⌊4 * M_tot⌋₊).filter (fun k => M_tot / 4 ≤ (k : ℝ))
  set S_n : Finset ℕ := (Finset.Icc 1 ⌊2 * N₀⌋₊).filter (fun n => N₀ / 2 ≤ (n : ℝ))
  have hSL_sub : S_L ⊆ Finset.Icc 1 ⌊4 * M_tot⌋₊ := Finset.filter_subset _ _
  have hSn_sub : S_n ⊆ Finset.Icc 1 ⌊2 * N₀⌋₊ := Finset.filter_subset _ _
  have hSL_rng (k : ℕ) (hk : k ∈ S_L) : M_tot / 4 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 4 * M_tot := by
    have hf := Finset.mem_filter.mp hk
    exact ⟨hf.2, (Nat.cast_le.mpr (Finset.mem_Icc.mp hf.1).2).trans (Nat.floor_le (by linarith only [hMtot1]))⟩
  have hSn_rng (n : ℕ) (hn : n ∈ S_n) : N_tot / 4 ≤ ((2 ^ v * n : ℕ) : ℝ) ∧ ((2 ^ v * n : ℕ) : ℝ) ≤ 4 * N_tot := by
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
  let Xp (p : ℕ × ℕ) : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / ((s_p p : ℝ) * C * Real.sqrt (r_p p : ℝ))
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
    have hnum_nn : 0 ≤ 4 * Real.pi * Real.sqrt (M_tot * N_tot) := by positivity
    have hden_pos : 0 < (s_f p : ℝ) * C * Real.sqrt (r_f p : ℝ) := lt_of_lt_of_le (by positivity) hden_lo
    constructor
    · rw [div_div, mul_comm _ (64 : ℝ)]
      exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_hi
    · exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden_lo
  -- Group `(f, m)` into `k = d_f * f * m ∈ S_L` and filter `n ∈ S_n` (outside support `Φ = 0`, `W = 0`, or `χ = 0`)!
  let c_L0 (k : ℕ) : ℂ := ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
    if d_f * f * m = k then Φ (f : ℝ) * W (m : ℝ) else 0
  have hgroup :
      (∑ p ∈ Pairs, w_p p *
        ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd,
        ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          Φ (f : ℝ) * W (m : ℝ) * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ (d_f * f * m) (2 ^ v * n)) =
      ∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
        c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          geomDisp (r_p p) (s_p p) (e_p p) C ξ k (2 ^ v * n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [show r_p p = r_f p from ite_eq_left hp, show s_p p = s_f p from ite_eq_left hp,
      show e_p p = εp p from ite_eq_left hp]
    -- First drop `n ∉ S_n` (since `n < N₀ / 2 ⇒ χ (n / N₀) = 0 ⇒ bilDiffCoeff = 0`).
    have hdrop_n (k : ℕ) :
        (∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * geomDisp (r_f p) (s_f p) (εp p) C ξ k (2 ^ v * n)) =
        ∑ n ∈ S_n,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * geomDisp (r_f p) (s_f p) (εp p) C ξ k (2 ^ v * n) := by
      symm
      refine Finset.sum_subset hSn_sub fun n hn hnot => ?_
      have hlt : (n : ℝ) < N₀ / 2 := by
        by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hn, hge⟩)
      have hdiv : (n : ℝ) / N₀ < 1 / 2 := (div_lt_iff₀ (by linarith only [hN1])).mpr (by linarith only [hlt])
      unfold bilDiffCoeff
      rw [hχ_supp _ (fun h => by linarith only [h.1, hdiv]), zero_mul, zero_mul]
    have hL_drop (f m : ℕ) :
        ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
          Φ (f : ℝ) * W (m : ℝ) * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ (d_f * f * m) (2 ^ v * n) =
        Φ (f : ℝ) * W (m : ℝ) * ∑ n ∈ S_n,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ (d_f * f * m) (2 ^ v * n) := by
      simp_rw [mul_assoc (Φ (f : ℝ) * W (m : ℝ)), ← Finset.mul_sum, hdrop_n]
    have hR_drop (k : ℕ) :
        ∑ n ∈ S_n,
          c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ k (2 ^ v * n) =
        c_L0 k * ∑ n ∈ S_n,
          bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            geomDisp (r_f p) (s_f p) (εp p) C ξ k (2 ^ v * n) := by
      simp_rw [mul_assoc (c_L0 k), ← Finset.mul_sum]
    simp_rw [hL_drop, hR_drop]
    -- Now reindex `(f, m)` by `k = d_f * f * m ∈ S_L`!
    dsimp only [c_L0]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
    by_cases hFW : Φ (f : ℝ) * W (m : ℝ) = 0
    · rw [hFW, zero_mul]
      refine Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
    · have hf_mem : (f : ℝ) ∈ Set.Icc (F / 2) (2 * F) := by
        by_contra hnot; exact hFW (by rw [hΦ_supp _ hnot, zero_mul])
      have hm_mem : (m : ℝ) ∈ Set.Icc (M / 2) (2 * M) := by
        by_contra hnot; exact hFW (by rw [hW_supp _ hnot, mul_zero])
      have hkm : d_f * f * m ∈ S_L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos (Nat.mul_pos hd_f (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1) (Finset.mem_Icc.mp hm).1,
           Nat.le_floor ?_⟩, ?_⟩
        · push_cast; unfold M_tot
          calc (d_f : ℝ) * (f : ℝ) * (m : ℝ) ≤ (d_f : ℝ) * (2 * F) * (2 * M) := by
                have hf0 : 0 ≤ (f : ℝ) := Nat.cast_nonneg _
                gcongr; exact hf_mem.2; exact hm_mem.2
            _ = 4 * ((d_f : ℝ) * F * M) := by ring
        · push_cast; unfold M_tot
          calc (d_f : ℝ) * F * M / 4 = (d_f : ℝ) * (F / 2) * (M / 2) := by ring
            _ ≤ (d_f : ℝ) * (f : ℝ) * (m : ℝ) := by
                have hF0 : 0 ≤ F / 2 := by linarith only [hF]
                gcongr; exact hf_mem.1; exact hm_mem.1
      rw [Finset.sum_eq_single (d_f * f * m)]
      · rw [ite_eq_left rfl]
      · intro k _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro hnot; exact absurd hkm hnot
  -- Pull `geomDisp` to `t`-integral via `bfi_kuz_geom_eq_integral` + `bfi_kuz_geom_integrable`!
  have hterm_int (p : ℕ × ℕ) (hp : p ∈ Pairs) (k : ℕ) (hk : k ∈ S_L) (n : ℕ) (hn : n ∈ S_n) :
      Integrable (fun t : ℝ => c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
        (𝓕 (dispLogS : ℝ → ℂ) t *
          crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
          geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))) :=
    (bfi_kuz_geom_integrable (ε := e_p p) (ξ := ξ) (hrp_odd p).pos (hsp_odd p).pos hC hMtot1 hNtot1
      (hSL_rng k hk).1 (hSL_rng k hk).2 (hSn_rng n hn).1 (hSn_rng n hn).2).const_mul _
  have hint_tot :
      Integrable (fun t : ℝ => ∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
        c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))) :=
    integrable_finset_sum_E Pairs fun p hp =>
      (integrable_finset_sum_E S_L fun k hk =>
        integrable_finset_sum_E S_n fun n hn => hterm_int p hp k hk n hn).const_mul (w_p p)
  have hsum_int :
      (∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
        c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n * geomDisp (r_p p) (s_p p) (e_p p) C ξ k (2 ^ v * n)) =
      ∫ t : ℝ, ∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
        c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n)) := by
    rw [integral_finset_sum_E Pairs fun p hp =>
      (integrable_finset_sum_E S_L fun k hk =>
        integrable_finset_sum_E S_n fun n hn => hterm_int p hp k hk n hn).const_mul (w_p p)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [integral_const_mul]; congr 1
    rw [integral_finset_sum_E S_L fun k hk => integrable_finset_sum_E S_n fun n hn => hterm_int p hp k hk n hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum_E S_n fun n hn => hterm_int p hp k hk n hn]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, ← bfi_kuz_geom_eq_integral (ε := e_p p) (ξ := ξ) (hrp_odd p).pos (hsp_odd p).pos hC hMtot1 hNtot1
      (hSL_rng k hk).1 (hSL_rng k hk).2 (hSn_rng n hn).1 (hSn_rng n hn).2]
  -- Core target factor `B_core`.
  set T_R : ℝ := (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
    B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev
  have hTR_nn : 0 ≤ T_R := by
    have hmin : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
    unfold T_R; positivity
  set B_core : ℝ := (1 + |ξ|) ^ 14 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
    (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
    KΦ * KW * Kχ * Kw ^ 2 *
    (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
    (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
    Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R
  have hBcore_nn : 0 ≤ B_core := by unfold B_core; positivity
  have hPairs_card : (Pairs.card : ℝ) ≤ 16 * C_τ * Q_lev ^ (δ / 4) * (Q_lev / (d_f : ℝ)) :=
    pairs_card_dvd_bound hU₀ hg_pos hd_f hδ hCτ_pos hCτ
      (by have hdf1 : (1 : ℝ) ≤ (d_f : ℝ) := (by exact_mod_cast hd_f); nlinarith only [h4F, hF, hdf1])
      Pairs (fun p hp => ⟨(hPairs p hp).1, (hPairs p hp).2.1, (hPairs p hp).2.2.1, (hPairs p hp).2.2.2.1⟩) hdvd
  -- Pointwise bound in `t`!
  have hpt_t (t : ℝ) :
      ‖∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
        c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          (𝓕 (dispLogS : ℝ → ℂ) t *
            crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
            crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))‖ ≤
        (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * B_core) * (1 + t ^ 2)⁻¹ := by
    let Φ_t : ℝ → ℂ := fun x => if 0 < x then Φ x * crossCuspExp (-(t + ξ) / 2 * Real.log (x / F)) else 0
    let W_t : ℝ → ℂ := fun x => if 0 < x then W x * crossCuspExp (-(t + ξ) / 2 * Real.log (x / M)) else 0
    let χ_t : ℝ → ℂ := fun x => if 0 < x then χ x * crossCuspExp (-(t + ξ) / 2 * Real.log (x / 1)) else 0
    obtain ⟨hΦt_sm, hΦt_supp, hΦt_bd⟩ := smooth_mul_logExp_deriv_bound_C4 hF hKΦ hΦ_sm hΦ_supp hΦ_bd (-(t + ξ) / 2)
    obtain ⟨hWt_sm, hWt_supp, hWt_bd⟩ := smooth_mul_logExp_deriv_bound_C4 hM hKW hW_sm hW_supp hW_bd (-(t + ξ) / 2)
    obtain ⟨hχt_sm, hχt_supp, hχt_bd⟩ := smooth_mul_logExp_deriv_bound_C2 (M := 1) le_rfl hKχ hχ_sm (by simpa using hχ_supp)
      (fun j hj x => by simpa [one_zpow] using hχ_bd j hj x) (-(t + ξ) / 2)
    have hhalf : |-(t + ξ) / 2| ≤ |t + ξ| := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [abs_nonneg (t + ξ)]
    let a_t (k : ℕ) : ℂ := c_L0 k * crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot))
    let b_t (p : ℕ × ℕ) (n : ℕ) : ℂ := bilDiffCoeff χ_t W₁ W₂ B N₀ α β scale p.1 p.2 n
    -- Check `b_t p n = bilDiffCoeff χ ... n * crossCuspExp (-(t+ξ)/2 * log((2^v n) / N_tot))` for `n ∈ S_n`!
    have hbt_eq (p : ℕ × ℕ) (n : ℕ) (hn : n ∈ S_n) :
        bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
          crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) = b_t p n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hSn_sub hn)).1
      have hdiv_pos : 0 < (n : ℝ) / N₀ := div_pos hn_pos (by linarith only [hN1])
      have hdiv_eq : ((2 ^ v * n : ℕ) : ℝ) / N_tot = (n : ℝ) / N₀ := by
        unfold N_tot; push_cast; field_simp [show (2 : ℝ) ^ v ≠ 0 by positivity, show N₀ ≠ 0 by linarith only [hN1]]
      dsimp only [b_t]; unfold bilDiffCoeff; dsimp only [χ_t]
      rw [hdiv_eq, ite_eq_left hdiv_pos, div_one]; ring
    -- Check `packet (Pp p).B S_L a_t 0 i = ∑ f odd, ∑ m, Φ_t(f) * W_t(m) * (Pp p).B i (d_f * f * m)`!
    have hpkt_L_eq (p : ℕ × ℕ) (i : (Pp p).Ω) :
        packet (Pp p).B S_L a_t 0 i =
          ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m) := by
      unfold packet a_t c_L0; simp only [pow_zero, one_mul, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f hf => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hFW : Φ (f : ℝ) * W (m : ℝ) = 0
      · have hFWt : Φ_t (f : ℝ) * W_t (m : ℝ) = 0 := by
          dsimp only [Φ_t, W_t]
          rcases mul_eq_zero.mp hFW with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [hFWt, zero_mul]
        refine Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [hFW]
      · have hf_mem : (f : ℝ) ∈ Set.Icc (F / 2) (2 * F) := by
          by_contra hnot; exact hFW (by rw [hΦ_supp _ hnot, zero_mul])
        have hm_mem : (m : ℝ) ∈ Set.Icc (M / 2) (2 * M) := by
          by_contra hnot; exact hFW (by rw [hW_supp _ hnot, mul_zero])
        have hfpos : (0 : ℝ) < (f : ℝ) := by linarith only [hf_mem.1, hF]
        have hmpos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_mem.1, hM]
        have hkm : d_f * f * m ∈ S_L := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.mul_pos (Nat.mul_pos hd_f (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1) (Finset.mem_Icc.mp hm).1,
             Nat.le_floor ?_⟩, ?_⟩
          · push_cast; unfold M_tot
            calc (d_f : ℝ) * (f : ℝ) * (m : ℝ) ≤ (d_f : ℝ) * (2 * F) * (2 * M) := by
                  gcongr; exact hf_mem.2; exact hm_mem.2
              _ = 4 * ((d_f : ℝ) * F * M) := by ring
          · push_cast; unfold M_tot
            calc (d_f : ℝ) * F * M / 4 = (d_f : ℝ) * (F / 2) * (M / 2) := by ring
              _ ≤ (d_f : ℝ) * (f : ℝ) * (m : ℝ) := by
                  have hF0 : 0 ≤ F / 2 := by linarith only [hF]
                  gcongr; exact hf_mem.1; exact hm_mem.1
        rw [Finset.sum_eq_single (d_f * f * m)]
        · rw [ite_eq_left rfl]
          dsimp only [Φ_t, W_t]; rw [ite_eq_left hfpos, ite_eq_left hmpos]
          have hlog_split : Real.log (((d_f * f * m : ℕ) : ℝ) / M_tot) =
              Real.log ((f : ℝ) / F) + Real.log ((m : ℝ) / M) := by
            have hrat : ((d_f * f * m : ℕ) : ℝ) / M_tot = ((f : ℝ) / F) * ((m : ℝ) / M) := by
              unfold M_tot; push_cast
              field_simp [show (d_f : ℝ) ≠ 0 by positivity, show F ≠ 0 by linarith only [hF], show M ≠ 0 by linarith only [hM]]
            rw [hrat, Real.log_mul (div_pos hfpos (by linarith only [hF])).ne' (div_pos hmpos (by linarith only [hM])).ne']
          have hexp_split :
              crossCuspExp (-(t + ξ) / 2 * Real.log (((d_f * f * m : ℕ) : ℝ) / M_tot)) =
                crossCuspExp (-(t + ξ) / 2 * Real.log ((f : ℝ) / F)) *
                crossCuspExp (-(t + ξ) / 2 * Real.log ((m : ℝ) / M)) := by
            rw [hlog_split, mul_add]
            unfold crossCuspExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp_split]; ring
        · intro k _ hne; rw [ite_eq_right (Ne.symm hne)]
        · intro hnot; exact absurd hkm hnot
    -- Check `packet (Pp p).B' S_n (star ∘ b_t p) v i = packet (Pp p).B' (Icc 1 ⌊2 N₀⌋₊) (star ∘ b_t p) v i`!
    have hpkt_R_eq (p : ℕ × ℕ) (i : (Pp p).Ω) :
        packet (Pp p).B' S_n (star ∘ b_t p) v i =
          packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i := by
      unfold packet
      refine Finset.sum_subset hSn_sub fun n hn hnot => ?_
      have hlt : (n : ℝ) < N₀ / 2 := by
        by_contra hge; push Not at hge; exact hnot (Finset.mem_filter.mpr ⟨hn, hge⟩)
      have hdiv : (n : ℝ) / N₀ < 1 / 2 := (div_lt_iff₀ (by linarith only [hN1])).mpr (by linarith only [hlt])
      dsimp only [Function.comp_apply, b_t]; unfold bilDiffCoeff
      have hχ0 : χ_t ((n : ℝ) / N₀) = 0 := by
        dsimp only [χ_t]; split_ifs
        · rw [hχ_supp _ (fun h => by linarith only [h.1, hdiv]), zero_mul]
        · rfl
      rw [hχ0, zero_mul, star_zero, zero_mul]
    have hrew :
        (∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
          c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))) =
        𝓕 (dispLogS : ℝ → ℂ) t *
          ∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
            a_t k * b_t p n *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
      rw [← hbt_eq p n hn]; dsimp only [a_t]; ring
    rw [hrew, norm_mul]
    -- Bound `coeffSq S_L a_t` once for the `μc 0 + j ≥ 1` term!
    have hcsq_aL : coeffSq S_L a_t ≤ 4 * C_τ * (4 * Q_lev) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * F * M := by
      have hcsq_eq : coeffSq S_L a_t = coeffSq S_L c_L0 := by
        unfold coeffSq a_t; refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, crossCuspExp_norm, mul_one]
      rw [hcsq_eq]; unfold coeffSq
      have hper_k (k : ℕ) (hk : k ∈ S_L) :
          ‖c_L0 k‖ ^ 2 ≤ (C_τ * (4 * Q_lev) ^ (δ / 4)) *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if d_f * f * m = k then ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 else 0 := by
        have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (hSL_sub hk)).1
        have hk_le : (k : ℝ) ≤ 4 * Q_lev := (hSL_rng k hk).2.trans (by unfold M_tot; linarith only [hFM])
        -- Active pairs `(f, m)` with `d_f * f * m = k` inject into `k.divisors` via `f ↦ f`!
        let Act := (((Finset.Icc 1 ⌊2 * F⌋₊).filter Odd) ×ˢ Finset.Icc 1 ⌊2 * M⌋₊).filter (fun fm => d_f * fm.1 * fm.2 = k)
        have hAct_card : (Act.card : ℝ) ≤ C_τ * (4 * Q_lev) ^ (δ / 4) := by
          have hinj : Set.InjOn (fun fm : ℕ × ℕ => fm.1) (Act : Set (ℕ × ℕ)) := fun x hx y hy hxy => by
            have hx' := (Finset.mem_filter.mp hx).2
            have hy' := (Finset.mem_filter.mp hy).2
            have h1 : x.1 = y.1 := hxy
            have hdx_pos : 0 < d_f * x.1 := Nat.mul_pos hd_f (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1).1).1
            rw [← h1] at hy'
            exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hdx_pos (hx'.trans hy'.symm))
          have himg : Act.image (fun fm : ℕ × ℕ => fm.1) ⊆ k.divisors := fun d hd => by
            obtain ⟨fm, hfm, rfl⟩ := Finset.mem_image.mp hd
            have heq := (Finset.mem_filter.mp hfm).2
            exact Nat.mem_divisors.mpr ⟨⟨d_f * fm.2, by rw [← heq]; ring⟩, by omega⟩
          have hc1 : Act.card ≤ k.divisors.card := by
            rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
          calc (Act.card : ℝ) ≤ (k.divisors.card : ℝ) := by exact_mod_cast hc1
            _ ≤ C_τ * (k : ℝ) ^ (δ / 4) := hCτ k hk_pos
            _ ≤ C_τ * (4 * Q_lev) ^ (δ / 4) := by gcongr
        have hcL_eq : c_L0 k = ∑ fm ∈ Act, Φ (fm.1 : ℝ) * W (fm.2 : ℝ) := by
          unfold c_L0 Act; rw [← Finset.sum_product', Finset.sum_filter]
        have hsq_eq : (∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
              if d_f * f * m = k then ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 else 0) =
            ∑ fm ∈ Act, ‖Φ (fm.1 : ℝ) * W (fm.2 : ℝ)‖ ^ 2 := by
          unfold Act; rw [← Finset.sum_product', Finset.sum_filter]
        rw [hcL_eq, hsq_eq]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Act (fun fm => Φ (fm.1 : ℝ) * W (fm.2 : ℝ))) 2
        have h2 := sq_sum_le_card_mul_sum_sq (s := Act) (f := fun fm => ‖Φ (fm.1 : ℝ) * W (fm.2 : ℝ)‖)
        exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hAct_card (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      calc (∑ k ∈ S_L, ‖c_L0 k‖ ^ 2)
          ≤ ∑ k ∈ S_L, (C_τ * (4 * Q_lev) ^ (δ / 4)) *
              ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                if d_f * f * m = k then ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 else 0 := Finset.sum_le_sum hper_k
        _ = (C_τ * (4 * Q_lev) ^ (δ / 4)) *
              ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                ∑ k ∈ S_L, if d_f * f * m = k then ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 else 0 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ (C_τ * (4 * Q_lev) ^ (δ / 4)) *
              ∑ _f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ _m ∈ Finset.Icc 1 ⌊2 * M⌋₊, KΦ ^ 2 * KW ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun m _ => ?_) (by positivity)
              have hle1 : (∑ k ∈ S_L, if d_f * f * m = k then ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 else 0) ≤
                  ‖Φ (f : ℝ) * W (m : ℝ)‖ ^ 2 := by
                by_cases hmem : d_f * f * m ∈ S_L
                · rw [Finset.sum_eq_single (d_f * f * m)]
                  · rw [ite_eq_left rfl]
                  · intro k _ hne; rw [ite_eq_right (Ne.symm hne)]
                  · intro hnot; exact absurd hmem hnot
                · rw [Finset.sum_eq_zero fun k hk => ite_eq_right (fun h : d_f * f * m = k => hmem (h ▸ hk))]; exact sq_nonneg _
              refine hle1.trans ?_
              rw [norm_mul, mul_pow]
              have h1 : ‖Φ (f : ℝ)‖ ≤ KΦ := by simpa [iteratedDeriv_zero] using hΦ_bd 0 (by decide) (f : ℝ)
              have h2 : ‖W (m : ℝ)‖ ≤ KW := by simpa [iteratedDeriv_zero] using hW_bd 0 (by decide) (m : ℝ)
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
                (sq_nonneg _) (sq_nonneg _)
        _ ≤ 4 * C_τ * (4 * Q_lev) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * F * M := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hcF : (((Finset.Icc 1 ⌊2 * F⌋₊).filter Odd).card : ℝ) ≤ 2 * F := by
                have h1 : ((Finset.Icc 1 ⌊2 * F⌋₊).filter Odd).card ≤ ⌊2 * F⌋₊ := by
                  have := Finset.card_le_card (Finset.filter_subset Odd (Finset.Icc 1 ⌊2 * F⌋₊))
                  rw [Nat.card_Icc] at this; omega
                exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hF]))
              have hcM : ((Finset.Icc 1 ⌊2 * M⌋₊).card : ℝ) ≤ 2 * M := by
                have h1 : (Finset.Icc 1 ⌊2 * M⌋₊).card ≤ ⌊2 * M⌋₊ := by rw [Nat.card_Icc]; omega
                exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith only [hM]))
              calc (C_τ * (4 * Q_lev) ^ (δ / 4)) *
                    ((((Finset.Icc 1 ⌊2 * F⌋₊).filter Odd).card : ℝ) * (((Finset.Icc 1 ⌊2 * M⌋₊).card : ℝ) * (KΦ ^ 2 * KW ^ 2)))
                  ≤ (C_τ * (4 * Q_lev) ^ (δ / 4)) * ((2 * F) * ((2 * M) * (KΦ ^ 2 * KW ^ 2))) := by gcongr
                _ = 4 * C_τ * (4 * Q_lev) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * F * M := by ring
    -- Apply `r7_bilinear_geom_band_decomp` per `p ∈ Pairs`!
    set K_ref : ℝ := 6 * r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4
    set Z_rat : ℝ := (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4)
    have hKref_nn : 0 ≤ K_ref := by unfold K_ref; positivity
    have hZrat_nn : 0 ≤ Z_rat := by unfold Z_rat; positivity
    have hZrat1 : 1 ≤ Z_rat := Real.one_le_rpow (le_max_left _ _) (by norm_num)
    have hper_p (p : ℕ × ℕ) (hp : p ∈ Pairs) :
        ‖∑ k ∈ S_L, ∑ n ∈ S_n, a_t k * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n)‖ ≤
          K_ref * (8 * Z_rat) *
            (let _ := (Pp p).mΩ
             Real.sqrt (∫ i, Y₁ ^ (2 * (Pp p).a i) *
               ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                   Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0)) *
             Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
               ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) +
          K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            (5 * 257 * (scale : ℝ)) * Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) := by
      let _ := (Pp p).mΩ
      have hPs := hPp p
      have hcmp := hXp_cmp p hp
      have hXp_pos : 0 < Xp p := by linarith only [hcmp.1, hXref_pos]
      have hY12 : 1 ≤ Y₁ * Y₂ := one_le_mul_of_one_le_of_one_le hY₁ hY₂
      have hsc := scale_comparison_64 hXref_pos hcmp.1 hcmp.2 hY12
      obtain ⟨hint_d0, hdec⟩ := r7_bilinear_geom_band_decomp (Pp p) (hrp_odd p) (hsp_odd p) hA_nn hCphi1 hCphi
        hPs.1 hPs.2.1 hPs.2.2.2.1 hPs.2.2.2.2.1 hXp_pos (t + ξ) hMmax1 hNmax1 hSL_sub hSn_sub a_t (b_t p) v
      have hK_le : r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 *
          (1 + |Real.log (Xp p)|) * (1 + Xp p) ^ 4 ≤ K_ref := by
        unfold K_ref
        have h1 := mul_le_mul hsc.1 hsc.2.1 (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 by positivity)
        rw [mul_assoc (r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4)]
        exact h2.trans_eq (by ac_rfl)
      -- Split `Z_X(p)^(a i) ≤ (8 Z_rat) * Y₁^(a i) * Y₂^(a i)` and apply `L²` CS on `(Pp p).μd 0`!
      have hd0_le :
          (∫ i, (max 1 ((4 * Real.pi / Xp p) ^ 2)) ^ ((Pp p).a i) *
              (‖packet (Pp p).B S_L a_t 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0)) ≤
            (8 * Z_rat) *
              (Real.sqrt (∫ i, Y₁ ^ (2 * (Pp p).a i) *
                ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                    Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0)) *
              Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
                ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) := by
        set Zp : ℝ := max 1 ((4 * Real.pi / Xp p) ^ 2)
        have hY1pos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY₁
        have hY2pos : 0 < Y₂ := lt_of_lt_of_le zero_lt_one hY₂
        have hpt_a (i : (Pp p).Ω) (hai : 0 ≤ (Pp p).a i) :
            Zp ^ ((Pp p).a i) ≤ (8 * Z_rat) * (Y₁ ^ ((Pp p).a i) * Y₂ ^ ((Pp p).a i)) := by
          have hZ := hsc.2.2 ((Pp p).a i) hai (hPs.2.1 i)
          rw [Real.mul_rpow hY1pos.le hY2pos.le] at hZ
          exact hZ
        obtain ⟨hL0_mem, _⟩ := r7_band_packet_sieve_left (Pp p) 0 hMmax1 hSL_sub a_t
        obtain ⟨hR0_mem, _⟩ := r7_band_packet_sieve_right_shift (Pp p) (hrp_odd p) (hsp_odd p) 0 hNmax1 hSn_sub (star ∘ b_t p) v
        have hf2 : Integrable (fun i => (Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) ^ 2) ((Pp p).μd 0) := by
          have hW := (hPs.2.2.2.2.2.2.1 Y₁ hY₁ 0 S_L (fun k hk => (Finset.mem_Icc.mp (hSL_sub hk)).1) a_t).1.mono_measure
            (Measure.le_add_right le_rfl)
          convert hW using 1; funext i
          rw [mul_pow, ← Real.rpow_natCast (Y₁ ^ ((Pp p).a i)) 2, ← Real.rpow_mul hY1pos.le]
          have hexp : (Pp p).a i * ((2 : ℕ) : ℝ) = 2 * (Pp p).a i := by push_cast; ring
          rw [hexp]
        have hg2 : Integrable (fun i => (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ^ 2) ((Pp p).μd 0) := by
          set Sv := S_n.image (fun n => 2 ^ v * n)
          have hW := (hPs.2.2.2.2.2.2.2.1 Y₂ hY₂ 0 Sv
            (fun n' hn' => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hn'; exact Nat.mul_pos (by positivity) (Finset.mem_Icc.mp (hSn_sub hn)).1)
            (fun n' => (star ∘ b_t p) (n' / 2 ^ v))).1.mono_measure (Measure.le_add_right le_rfl)
          convert hW using 1; funext i
          rw [mul_pow, ← Real.rpow_natCast (Y₂ ^ ((Pp p).a i)) 2, ← Real.rpow_mul hY2pos.le]
          have hexp : (Pp p).a i * ((2 : ℕ) : ℝ) = 2 * (Pp p).a i := by push_cast; ring
          rw [hexp]; congr 3; unfold packet Sv
          rw [pow_zero, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
          refine Finset.sum_congr rfl fun n _ => by dsimp only; rw [Nat.mul_div_cancel_left _ (by positivity), one_mul]
        have hfm : AEStronglyMeasurable (fun i => Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) ((Pp p).μd 0) :=
          (measurable_const.pow hPs.1).aestronglyMeasurable.mul
            (hL0_mem.aestronglyMeasurable.norm.mono_measure (Measure.le_add_right le_rfl))
        have hgm : AEStronglyMeasurable (fun i => Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ((Pp p).μd 0) :=
          (measurable_const.pow hPs.1).aestronglyMeasurable.mul
            (hR0_mem.aestronglyMeasurable.norm.mono_measure (Measure.le_add_right le_rfl))
        obtain ⟨hfg_int, hfg_cs⟩ := integral_mul_le_sqrt_mul_sqrt
          (fun i => mul_nonneg (Real.rpow_nonneg hY1pos.le _) (norm_nonneg _))
          (fun i => mul_nonneg (Real.rpow_nonneg hY2pos.le _) (norm_nonneg _)) hfm hgm hf2 hg2
        have hae_le : ∀ᵐ i ∂((Pp p).μd 0),
            Zp ^ ((Pp p).a i) * (‖packet (Pp p).B S_L a_t 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ≤
              (8 * Z_rat) * ((Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) *
                (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖)) := by
          filter_upwards [ae_mono (Measure.le_add_right le_rfl) (hPs.2.2.1 0)] with i hai
          calc Zp ^ ((Pp p).a i) * (‖packet (Pp p).B S_L a_t 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖)
              ≤ ((8 * Z_rat) * (Y₁ ^ ((Pp p).a i) * Y₂ ^ ((Pp p).a i))) *
                  (‖packet (Pp p).B S_L a_t 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) :=
                mul_le_mul_of_nonneg_right (hpt_a i hai) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = _ := by ring
        have hLeq : (∫ i, (Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) ^ 2 ∂((Pp p).μd 0)) =
            ∫ i, Y₁ ^ (2 * (Pp p).a i) *
              ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                  Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0) := by
          refine integral_congr_ae (Eventually.of_forall fun i => ?_)
          dsimp only
          rw [hpkt_L_eq p i, mul_pow, ← Real.rpow_natCast (Y₁ ^ ((Pp p).a i)) 2, ← Real.rpow_mul hY1pos.le]
          have hexp : (Pp p).a i * ((2 : ℕ) : ℝ) = 2 * (Pp p).a i := by push_cast; ring
          rw [hexp]
        have hReq : (∫ i, (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ^ 2 ∂((Pp p).μd 0)) =
            ∫ i, Y₂ ^ (2 * (Pp p).a i) *
              ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0) := by
          refine integral_congr_ae (Eventually.of_forall fun i => ?_)
          dsimp only
          rw [hpkt_R_eq p i, mul_pow, ← Real.rpow_natCast (Y₂ ^ ((Pp p).a i)) 2, ← Real.rpow_mul hY2pos.le]
          have hexp : (Pp p).a i * ((2 : ℕ) : ℝ) = 2 * (Pp p).a i := by push_cast; ring
          rw [hexp]
        calc (∫ i, Zp ^ ((Pp p).a i) * (‖packet (Pp p).B S_L a_t 0 i‖ * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0))
            ≤ ∫ i, (8 * Z_rat) * ((Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) *
                (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖)) ∂((Pp p).μd 0) :=
              integral_mono_ae hint_d0 (hfg_int.const_mul _) hae_le
          _ = (8 * Z_rat) * (∫ i, (Y₁ ^ ((Pp p).a i) * ‖packet (Pp p).B S_L a_t 0 i‖) *
                (Y₂ ^ ((Pp p).a i) * ‖packet (Pp p).B' S_n (star ∘ b_t p) v i‖) ∂((Pp p).μd 0)) := integral_const_mul _ _
          _ ≤ _ := by rw [← hLeq, ← hReq]; exact mul_le_mul_of_nonneg_left hfg_cs (by positivity)
      -- Level comparison for the `μc 0 + j ≥ 1` term: `Q_lev ≤ r_p p * s_p p`!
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
      have hMfac : 1 + (⌊4 * M_tot⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 5 := by
        have h1 : (⌊4 * M_tot⌋₊ : ℝ) ≤ 4 * Q_lev := (Nat.floor_le (by linarith only [hMtot1])).trans (by unfold M_tot; linarith only [hFM])
        have h2 : (⌊4 * M_tot⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 4 :=
          (div_le_iff₀ (by linarith only [hQlev1, hlev_ge])).mpr (by linarith only [h1, hlev_ge])
        linarith only [h2]
      have hNfac : 1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 257 * (scale : ℝ) := by
        have hN64 : N₀ ≤ 64 * (scale : ℝ) * Q_lev := by
          have h1 : 16 * (scale : ℝ) * B * (U₀ : ℝ) ≤ 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 := by
            calc 16 * (scale : ℝ) * B * (U₀ : ℝ) ≤ 16 * (scale : ℝ) * (4 * (U₀ : ℝ)) * (U₀ : ℝ) := by gcongr
              _ = 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 := by ring
          have h2 : (U₀ : ℝ) ^ 2 ≤ Q_lev := by
            unfold Q_lev; exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hg_pos)
          have h3 : 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 ≤ 64 * (scale : ℝ) * Q_lev :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith only [hN2, h1, h3]
        have h1 : 2 * (⌊2 * N₀⌋₊ : ℝ) ≤ 256 * (scale : ℝ) * Q_lev := by
          have hfl := Nat.floor_le (by linarith only [hN1] : (0 : ℝ) ≤ 2 * N₀)
          linarith only [hfl, hN64]
        have h2 : 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ) ≤ 256 * (scale : ℝ) := by
          refine (div_le_iff₀ (by linarith only [hQlev1, hlev_ge])).mpr ?_
          exact h1.trans (mul_le_mul_of_nonneg_left hlev_ge (by positivity))
        linarith only [h2, hsc1]
      have hcsq_Sn_le : coeffSq S_n (b_t p) ≤ coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSn_sub fun _ _ _ => sq_nonneg _
      refine hdec.trans (add_le_add ?_ ?_)
      · rw [mul_assoc K_ref (8 * Z_rat)]
        exact mul_le_mul hK_le hd0_le (integral_nonneg fun _ => by positivity) hKref_nn
      · have hdi := bfiDiConst_pos.le
        have h1 : (1 + (⌊4 * M_tot⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) *
            (1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) ≤ 5 * 257 * (scale : ℝ) := by
          calc _ ≤ 5 * (257 * (scale : ℝ)) := mul_le_mul hMfac hNfac (by positivity) (by norm_num)
            _ = _ := by ring
        have h2 := Real.sqrt_le_sqrt hcsq_Sn_le
        calc _ = (r7KernelConstant * C_phi * A * (1 + |t + ξ|) ^ 4 * (1 + |Real.log (Xp p)|) * (1 + Xp p) ^ 4) *
              (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                ((1 + (⌊4 * M_tot⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ)) *
                  (1 + 2 * (⌊2 * N₀⌋₊ : ℝ) / ((r_p p * s_p p : ℕ) : ℝ))) *
                Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq S_n (b_t p))) := by ring
          _ ≤ K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                (5 * 257 * (scale : ℝ)) * Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) := by
              gcongr
    -- Sum `hper_p` over `p ∈ Pairs` and apply discrete CS + `bfi_kuz_bilateral_left_sieve` + `bfi_kuz_bilateral_right_sieve` + `bilDiff_diag_pairs_le`!
    have hsum_p :
        ‖∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n, a_t k * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n)‖ ≤
          (6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * (1 + |t|) ^ 14 * B_core := by
      have h1 :
          ‖∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n, a_t k * b_t p n *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n)‖ ≤
            ∑ p ∈ Pairs,
              (K_ref * (8 * Z_rat) *
                (let _ := (Pp p).mΩ
                 Real.sqrt (∫ i, Y₁ ^ (2 * (Pp p).a i) *
                   ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                       Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0)) *
                 Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
                   ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))) +
              K_ref * (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
                (5 * 257 * (scale : ℝ)) * Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)))) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hwp p hp) (norm_nonneg _)).trans (by rw [one_mul]; exact hper_p p hp)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have htri14 : (1 + |t + ξ|) ^ 14 ≤ (1 + |t|) ^ 14 * (1 + |ξ|) ^ 14 := by
        have h0 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
          have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
        exact (pow_le_pow_left₀ (by positivity) h0 14).trans_eq (mul_pow _ _ _)
      -- Part 1 (`μd 0`): discrete CS + `hCL` + `hCR`!
      have hL_app :
          (∑ p ∈ Pairs, let _ := (Pp p).mΩ
            ∫ i, Y₁ ^ (2 * (Pp p).a i) *
              ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                  Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0)) ≤
          C_L * (2000000 * KΦ * (1 + |t + ξ|) ^ 4) ^ 2 * (2000000 * KW * (1 + |t + ξ|) ^ 4) ^ 2 *
            Q_lev ^ δ * (Q_lev / (d_f : ℝ)) * F * M := by
        let : ∀ p, MeasurableSpace (Pp p).Ω := fun p => (Pp p).mΩ
        have h0 := hCL U₀ g_tot d_f F M Y₁
          (2000000 * KΦ * (1 + |-(t + ξ) / 2|) ^ 4) (2000000 * KW * (1 + |-(t + ξ) / 2|) ^ 4)
          Φ_t W_t hU₀ hg_pos hd_f hd_odd hF hM h4F hFM hcube hY₁ hFY₁ (by positivity) (by positivity)
          hΦt_sm hΦt_supp hΦt_bd hWt_sm hWt_supp hWt_bd
          Pairs (fun p hp => ⟨(hPairs p hp).1, (hPairs p hp).2.1, (hPairs p hp).2.2.1, (hPairs p hp).2.2.2.1⟩)
          hdvd
          (fun p => (Pp p).Ω) (fun p => (Pp p).μd) (fun p => (Pp p).μc)
          (fun p => (Pp p).B) (fun p => (Pp p).t) (fun p => (Pp p).a)
          (fun p _ i n hn k => (((Pp p).modeL i).out_quarter ((hrp_odd p).mul (hsp_odd p))).2 n hn k)
          (fun p _ i => (((Pp p).modeL i).out_quarter ((hrp_odd p).mul (hsp_odd p))).1)
          (fun p hp => by
            have hlev : g_tot * p.1 * p.2 = r_p p * s_p p := by
              rw [show r_p p = r_f p from ite_eq_left hp, show s_p p = s_f p from ite_eq_left hp]
              exact (hPairs p hp).2.2.2.2.2.2.2.2.1.symm
            rw [hlev]; exact (hPp p).2.2.2.2.2.2.1)
        refine h0.trans ?_; gcongr
      have hMB16 : (max 1 (B / (U₀ : ℝ))) ^ 2 ≤ 16 := by
        have hUpos : (0 : ℝ) < (U₀ : ℝ) := by exact_mod_cast hU₀
        have hdiv : B / (U₀ : ℝ) ≤ 4 := (div_le_iff₀ hUpos).mpr (by linarith only [hB2])
        have hle4 : max 1 (B / (U₀ : ℝ)) ≤ 4 := max_le (by norm_num) hdiv
        have hnn : 0 ≤ max 1 (B / (U₀ : ℝ)) := le_trans zero_le_one (le_max_left _ _)
        exact (pow_le_pow_left₀ hnn hle4 2).trans_eq (by norm_num)
      have hR_app :
          (∑ p ∈ Pairs, let _ := (Pp p).mΩ
            ∫ i, Y₂ ^ (2 * (Pp p).a i) *
              ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0)) ≤
          (16 * C_R) * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R := by
        let : ∀ p, MeasurableSpace (Pp p).Ω := fun p => (Pp p).mΩ
        have hχt_supp' : ∀ x ∉ Set.Icc (1 / 2 : ℝ) 2, χ_t x = 0 := fun x hx => by
          dsimp only [χ_t]; split_ifs
          · rw [hχ_supp x hx, zero_mul]
          · rfl
        have hχt_bd' : ∀ k ≤ 2, ∀ x, ‖iteratedDeriv k χ_t x‖ ≤ 1000 * Kχ * (1 + |-(t + ξ) / 2|) ^ 2 := fun k hk x => by
          have h1 := hχt_bd k hk x
          rwa [one_zpow, mul_one] at h1
        have h0 := hCR U₀ scale g_tot v B N₀ Y₂ (1000 * Kχ * (1 + |-(t + ξ) / 2|) ^ 2) Kw α β χ_t W₁ W₂
          hU₀ hscale hg_pos hB1 hN1 hN2 hY₂ hYQ (by positivity) hKw
          hχt_sm hχt_supp' hχt_bd'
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
        have hTR16 : (max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
            B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev ≤ 16 * T_R := by
          unfold T_R
          have hmin_nn : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
          have h1 : (max 1 (B / (U₀ : ℝ))) ^ 2 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) ≤
              16 * ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_right hMB16 (by positivity)
          have h2 : B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev ≤
              16 * (B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
            have : 0 ≤ B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev := by positivity
            linarith only [this]
          linarith only [h1, h2]
        have h1 : C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            (1000 * Kχ * (1 + |-(t + ξ) / 2|) ^ 2) ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 *
            ((max 1 (B / (U₀ : ℝ))) ^ 2 * (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) ≤
          C_R * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
            (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
            (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * (16 * T_R) := by gcongr
        exact (h0.trans h1).trans_eq (by ring)
      have hterm1 :
          K_ref * (8 * Z_rat) *
            (∑ p ∈ Pairs,
              (let _ := (Pp p).mΩ
               Real.sqrt (∫ i, Y₁ ^ (2 * (Pp p).a i) *
                 ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                     Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0)) *
               Real.sqrt (∫ i, Y₂ ^ (2 * (Pp p).a i) *
                 ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0)))) ≤
          (6 * r7KernelConstant * C_phi * A) * C_part1 * (1 + |t|) ^ 14 * B_core := by
        have hcs := sum_sqrt_mul_sqrt_le Pairs
          (a := fun p => let _ := (Pp p).mΩ; ∫ i, Y₁ ^ (2 * (Pp p).a i) *
            ‖∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd, ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
                Φ_t (f : ℝ) * W_t (m : ℝ) * (Pp p).B i (d_f * f * m)‖ ^ 2 ∂((Pp p).μd 0))
          (b := fun p => let _ := (Pp p).mΩ; ∫ i, Y₂ ^ (2 * (Pp p).a i) *
            ‖packet (Pp p).B' (Finset.Icc 1 ⌊2 * N₀⌋₊) (star ∘ b_t p) v i‖ ^ 2 ∂((Pp p).μd 0))
          (fun p _ => integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith only [hY₁]) _) (sq_nonneg _))
          (fun p _ => integral_nonneg fun _ => mul_nonneg (Real.rpow_nonneg (by linarith only [hY₂]) _) (sq_nonneg _))
        have hcs2 := hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hL_app) (Real.sqrt_le_sqrt hR_app)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hsqL :
            Real.sqrt (C_L * (2000000 * KΦ * (1 + |t + ξ|) ^ 4) ^ 2 * (2000000 * KW * (1 + |t + ξ|) ^ 4) ^ 2 *
                Q_lev ^ δ * (Q_lev / (d_f : ℝ)) * F * M) ≤
            (2000000 * 2000000 * Real.sqrt C_L) * KΦ * KW * (1 + |t + ξ|) ^ 8 *
              (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) := by
          have hQB : Q_lev ^ δ ≤ (Q_lev * B * (scale : ℝ)) ^ δ :=
            Real.rpow_le_rpow (by linarith only [hQlev1])
              ((le_mul_of_one_le_right (by linarith only [hQlev1]) hB1).trans (le_mul_of_one_le_right (by positivity) hsc1)) hδ.le
          have hle : C_L * (2000000 * KΦ * (1 + |t + ξ|) ^ 4) ^ 2 * (2000000 * KW * (1 + |t + ξ|) ^ 4) ^ 2 *
                Q_lev ^ δ * (Q_lev / (d_f : ℝ)) * F * M ≤
              (2000000 * 2000000 * Real.sqrt C_L * KΦ * KW * (1 + |t + ξ|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 *
                ((Q_lev / (d_f : ℝ)) * F * M) := by
            have hCLsq : Real.sqrt C_L ^ 2 = C_L := Real.sq_sqrt hCL_pos.le
            have hQBsq : ((Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 = (Q_lev * B * (scale : ℝ)) ^ δ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
            calc _ ≤ C_L * (2000000 * KΦ * (1 + |t + ξ|) ^ 4) ^ 2 * (2000000 * KW * (1 + |t + ξ|) ^ 4) ^ 2 *
                  (Q_lev * B * (scale : ℝ)) ^ δ * (Q_lev / (d_f : ℝ)) * F * M := by gcongr
              _ = _ := by simp only [mul_pow, hCLsq, hQBsq]; ring
          exact (Real.sqrt_le_sqrt hle).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        have hsqR :
            Real.sqrt ((16 * C_R) * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R) ≤
            (4000 * Real.sqrt C_R) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 *
              (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
              (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (scale : ℝ) ^ 2 * Real.sqrt T_R := by
          have hsc34 : (scale : ℝ) ^ 3 ≤ ((scale : ℝ) ^ 2) ^ 2 := by
            have h1 : (scale : ℝ) ^ 3 ≤ (scale : ℝ) ^ 4 := pow_le_pow_right₀ hsc1 (by decide)
            exact h1.trans_eq (by ring)
          have hle : (16 * C_R) * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 3 * T_R ≤
              (4000 * Real.sqrt C_R * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                Kχ * (1 + |t + ξ|) ^ 2 * Kw ^ 2 *
                (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
                (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (scale : ℝ) ^ 2) ^ 2 * T_R := by
            have hCRsq : Real.sqrt C_R ^ 2 = C_R := Real.sq_sqrt hCR_pos.le
            have h2vsq : (((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4)) ^ 2 = ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            have hQBsq : ((Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 = (Q_lev * B * (scale : ℝ)) ^ δ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
            calc _ ≤ (16 * C_R) * ((v : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 2) *
                  (1000 * Kχ * (1 + |t + ξ|) ^ 2) ^ 2 * Kw ^ 4 *
                  (1 + 7 * |α| * N₀) ^ 4 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 8 *
                  (Q_lev * B * (scale : ℝ)) ^ δ * ((scale : ℝ) ^ 2) ^ 2 * T_R := by gcongr
              _ = _ := by simp only [mul_pow, hCRsq, h2vsq, hQBsq]; ring
          exact (Real.sqrt_le_sqrt hle).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
        have hQB_add : (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) =
            (Q_lev * B * (scale : ℝ)) ^ δ := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
        refine (mul_le_mul_of_nonneg_left (hcs2.trans (mul_le_mul hsqL hsqR (Real.sqrt_nonneg _) (by positivity)))
          (by positivity)).trans ?_
        have hpow14 : (1 + |t + ξ|) ^ 4 * (1 + |t + ξ|) ^ 8 * (1 + |t + ξ|) ^ 2 = (1 + |t + ξ|) ^ 14 := by ring
        set B_tail : ℝ := (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * Z_rat * ((v : ℝ) + 1) *
          ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * KΦ * KW * Kχ * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 *
          (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
          Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R
        have hBc_eq : B_core = (1 + |ξ|) ^ 14 * B_tail := by
          change (1 + |ξ|) ^ 14 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 * Z_rat * ((v : ℝ) + 1) *
            ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * KΦ * KW * Kχ * Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 *
            (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R = (1 + |ξ|) ^ 14 * B_tail
          unfold B_tail; simp only [mul_assoc]
        have hstep_eq :
            K_ref * (8 * Z_rat) *
              ((2000000 * 2000000 * Real.sqrt C_L * KΦ * KW * (1 + |t + ξ|) ^ 8 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) *
                Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M)) *
              (4000 * Real.sqrt C_R * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * Kχ * (1 + |t + ξ|) ^ 2 *
                Kw ^ 2 * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
                (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (scale : ℝ) ^ 2 * Real.sqrt T_R)) =
            (6 * r7KernelConstant * C_phi * A) * C_part1 * (1 + |t + ξ|) ^ 14 * B_tail := by
          rw [← hpow14]; unfold K_ref C_part1 B_tail; rw [← hQB_add]
          ac_rfl
        rw [hstep_eq, hBc_eq]
        have hCp1 : 0 ≤ C_part1 := by unfold C_part1; positivity
        have hBtail_nn : 0 ≤ B_tail := by unfold B_tail; positivity
        have hle1 : (6 * r7KernelConstant * C_phi * A) * C_part1 * (1 + |t + ξ|) ^ 14 * B_tail ≤
            (6 * r7KernelConstant * C_phi * A) * C_part1 * ((1 + |t|) ^ 14 * (1 + |ξ|) ^ 14) * B_tail := by gcongr
        exact hle1.trans_eq (by ac_rfl)
      -- Part 2 (`μc 0 + j ≥ 1`): CS over `p ∈ Pairs` + `bilDiff_diag_pairs_le`!
      have hterm2 :
          K_ref * (∑ p ∈ Pairs, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
            Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
            (5 * 257 * (scale : ℝ)) * Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
          (6 * r7KernelConstant * C_phi * A) * C_part2 * (1 + |t|) ^ 14 * B_core := by
        have hdi := bfiDiConst_pos.le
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
              13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * Kχ ^ 2 * Kw ^ 4 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * T_R := by
          have hT1 : (U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) ≤ T_R := by
            unfold T_R; exact le_add_of_nonneg_right (by positivity)
          have hmin_nn : 0 ≤ min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) := le_min zero_le_one (by positivity)
          calc (∑ p ∈ Pairs, coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))
              ≤ 864 * Kχ ^ 2 * Kw ^ 4 * (1 + Real.log (2 * B)) * (max 1 (B / (U₀ : ℝ))) ^ 2 *
                  ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ)))) := by
                refine hdiag.trans_eq (by ring)
            _ ≤ 864 * Kχ ^ 2 * Kw ^ 4 * ((1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) * 16 * T_R := by
                gcongr
            _ = _ := by ring
        have hcs_p :
            (∑ p ∈ Pairs, Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) ≤
              Real.sqrt (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) *
                Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R := by
          have h0 := sum_sqrt_mul_sqrt_le Pairs
            (a := fun _ => coeffSq S_L a_t) (b := fun p => coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))
            (fun _ _ => coeffSq_nonneg _ _) (fun p _ => coeffSq_nonneg _ _)
          rw [Finset.sum_const, nsmul_eq_mul] at h0
          have hL_tot : (Pairs.card : ℝ) * coeffSq S_L a_t ≤
              64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * ((Q_lev / (d_f : ℝ)) * F * M) := by
            have hQB : Q_lev ^ (δ / 2) ≤ (Q_lev * B * (scale : ℝ)) ^ (δ / 2) :=
              Real.rpow_le_rpow (by linarith only [hQlev1])
                ((le_mul_of_one_le_right (by linarith only [hQlev1]) hB1).trans (le_mul_of_one_le_right (by positivity) hsc1)) (by positivity)
            have h4Q : (4 * Q_lev) ^ (δ / 4) = (4 : ℝ) ^ (δ / 4) * Q_lev ^ (δ / 4) :=
              Real.mul_rpow (by norm_num) (by linarith only [hQlev1])
            have hQ2 : Q_lev ^ (δ / 4) * Q_lev ^ (δ / 4) = Q_lev ^ (δ / 2) := by
              rw [← Real.rpow_add (by linarith only [hQlev1])]; congr 1; ring
            calc (Pairs.card : ℝ) * coeffSq S_L a_t
                ≤ (16 * C_τ * Q_lev ^ (δ / 4) * (Q_lev / (d_f : ℝ))) *
                    (4 * C_τ * (4 * Q_lev) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * F * M) :=
                  mul_le_mul hPairs_card hcsq_aL (coeffSq_nonneg _ _) (by positivity)
              _ = 64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 *
                    (Q_lev ^ (δ / 4) * Q_lev ^ (δ / 4)) * ((Q_lev / (d_f : ℝ)) * F * M) := by
                  rw [h4Q]; ring
              _ = 64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * Q_lev ^ (δ / 2) * ((Q_lev / (d_f : ℝ)) * F * M) := by
                  rw [hQ2]
              _ ≤ _ := by gcongr
          refine (h0.trans (mul_le_mul (Real.sqrt_le_sqrt hL_tot) (Real.sqrt_le_sqrt hdiag_T)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
          rw [← Real.sqrt_mul (by positivity)]
          have heq :
              (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * KΦ ^ 2 * KW ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * ((Q_lev / (d_f : ℝ)) * F * M)) *
                (13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2) * Kχ ^ 2 * Kw ^ 4 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * T_R) =
              (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                (KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2 * (((Q_lev / (d_f : ℝ)) * F * M) * T_R) := by
            ring
          have hsq1 : Real.sqrt (((64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                (KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) ^ 2) * (((Q_lev / (d_f : ℝ)) * F * M) * T_R)) =
              Real.sqrt (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                (KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)) *
                (Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity : 0 ≤ KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2)),
              Real.sqrt_mul (by positivity : 0 ≤ (Q_lev / (d_f : ℝ)) * F * M)]
          rw [heq, hsq1]; ring
        have hlogs :
            Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) ≤ C_log * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) := by
          have hQBS1 : 1 ≤ Q_lev * B * (scale : ℝ) :=
            one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQlev1 hB1) hsc1
          have hMle : (⌊4 * M_tot⌋₊ : ℝ) ≤ 256 * (Q_lev * B * (scale : ℝ)) := by
            have h1 : (⌊4 * M_tot⌋₊ : ℝ) ≤ 4 * Q_lev := (Nat.floor_le (by linarith only [hMtot1])).trans (by unfold M_tot; linarith only [hFM])
            have h2 : Q_lev ≤ Q_lev * B * (scale : ℝ) :=
              (le_mul_of_one_le_right (by linarith only [hQlev1]) hB1).trans (le_mul_of_one_le_right (by positivity) hsc1)
            linarith only [h1, h2, hQlev1]
          have hNle : ((2 * ⌊2 * N₀⌋₊ : ℕ) : ℝ) ≤ 256 * (Q_lev * B * (scale : ℝ)) := by
            have hN64 : N₀ ≤ 64 * (scale : ℝ) * Q_lev := by
              have h1 : 16 * (scale : ℝ) * B * (U₀ : ℝ) ≤ 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 := by
                calc 16 * (scale : ℝ) * B * (U₀ : ℝ) ≤ 16 * (scale : ℝ) * (4 * (U₀ : ℝ)) * (U₀ : ℝ) := by gcongr
                  _ = 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 := by ring
              have h2 : (U₀ : ℝ) ^ 2 ≤ Q_lev := by
                unfold Q_lev; exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hg_pos)
              have h3 : 64 * (scale : ℝ) * (U₀ : ℝ) ^ 2 ≤ 64 * (scale : ℝ) * Q_lev :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
              linarith only [hN2, h1, h3]
            push_cast
            have h1 : 2 * (⌊2 * N₀⌋₊ : ℝ) ≤ 256 * (scale : ℝ) * Q_lev := by
              have hfl := Nat.floor_le (by linarith only [hN1] : (0 : ℝ) ≤ 2 * N₀)
              linarith only [hfl, hN64]
            have h2 : (scale : ℝ) * Q_lev ≤ Q_lev * B * (scale : ℝ) := by
              calc (scale : ℝ) * Q_lev = Q_lev * (scale : ℝ) := mul_comm _ _
                _ ≤ (Q_lev * B) * (scale : ℝ) := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith only [hQlev1]) hB1) hscpos.le
            linarith only [h1, h2]
          have h1 := nat_log2_add_two_le_rpow (η := δ / 2) (x := 256 * (Q_lev * B * (scale : ℝ))) (n := ⌊4 * M_tot⌋₊)
            (by positivity) (by linarith only [hQBS1]) hMle
          have h2 := nat_log2_add_two_le_rpow (η := δ / 2) (x := 256 * (Q_lev * B * (scale : ℝ))) (n := 2 * ⌊2 * N₀⌋₊)
            (by positivity) (by linarith only [hQBS1]) hNle
          have hmul := mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt (by positivity)] at hmul
          refine hmul.trans_eq ?_
          unfold C_log; rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
        have htri4 : (1 + |t + ξ|) ^ 4 ≤ (1 + |t|) ^ 14 * (1 + |ξ|) ^ 14 := by
          have h0 : 1 + |t + ξ| ≤ (1 + |t|) * (1 + |ξ|) := by
            have := abs_add_le t ξ; nlinarith only [this, abs_nonneg t, abs_nonneg ξ]
          have h4 := (pow_le_pow_left₀ (by positivity) h0 4).trans_eq (mul_pow _ _ _)
          have h14t : (1 + |t|) ^ 4 ≤ (1 + |t|) ^ 14 := pow_le_pow_right₀ (by linarith only [abs_nonneg t]) (by decide)
          have h14x : (1 + |ξ|) ^ 4 ≤ (1 + |ξ|) ^ 14 := pow_le_pow_right₀ (by linarith only [abs_nonneg ξ]) (by decide)
          exact h4.trans (mul_le_mul h14t h14x (by positivity) (by positivity))
        have hge1_fac : (1 : ℝ) ≤ Z_rat * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (scale : ℝ) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hZrat1 (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
              (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))) hsc1
        have hQB_add : (Q_lev * B * (scale : ℝ)) ^ (δ / 2) * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) =
            (Q_lev * B * (scale : ℝ)) ^ δ := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
        have hsum_rew :
            (∑ p ∈ Pairs, 4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
              Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
              Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ) *
              (5 * 257 * (scale : ℝ)) * Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p))) =
            (4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * (5 * 257 * (scale : ℝ)) *
              (Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ))) *
            ∑ p ∈ Pairs, Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hsum_rew]
        have hClog_nn : 0 ≤ C_log := by unfold C_log; positivity
        have hCp2_nn : 0 ≤ C_part2 := by unfold C_part2; positivity
        calc K_ref * ((4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * (5 * 257 * (scale : ℝ)) *
                (Real.sqrt ((Nat.log 2 ⌊4 * M_tot⌋₊ + 2 : ℕ) : ℝ) *
                  Real.sqrt ((Nat.log 2 (2 * ⌊2 * N₀⌋₊) + 2 : ℕ) : ℝ))) *
              ∑ p ∈ Pairs, Real.sqrt (coeffSq S_L a_t) * Real.sqrt (coeffSq (Finset.Icc 1 ⌊2 * N₀⌋₊) (b_t p)))
            ≤ K_ref * ((4 * bfiDiConst * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) * (5 * 257 * (scale : ℝ)) *
                (C_log * (Q_lev * B * (scale : ℝ)) ^ (δ / 2))) *
              (Real.sqrt (64 * C_τ ^ 2 * (4 : ℝ) ^ (δ / 4) * 13824 * (1 + (δ / 2)⁻¹) * (2 : ℝ) ^ (δ / 2)) *
                KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ (δ / 2) *
                Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hcs_p (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hKref_nn
              gcongr
          _ = (6 * r7KernelConstant * C_phi * A) * C_part2 * (1 + |t + ξ|) ^ 4 *
                (((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ *
                  (scale : ℝ) * Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R) := by
              unfold K_ref C_part2; rw [← hQB_add]
              ac_rfl
          _ ≤ (6 * r7KernelConstant * C_phi * A) * C_part2 * ((1 + |t|) ^ 14 * (1 + |ξ|) ^ 14) *
                (((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
                  (Z_rat * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (scale : ℝ))) *
                  ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
                  Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R) := by
              have h1x : (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 ≤ (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
                  (Z_rat * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (scale : ℝ)) :=
                le_mul_of_one_le_right (by positivity) hge1_fac
              have htail_nn : 0 ≤ ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
                  Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R := by positivity
              have hleft : (6 * r7KernelConstant * C_phi * A) * C_part2 * (1 + |t + ξ|) ^ 4 ≤
                  (6 * r7KernelConstant * C_phi * A) * C_part2 * ((1 + |t|) ^ 14 * (1 + |ξ|) ^ 14) :=
                mul_le_mul_of_nonneg_left htri4 (by positivity)
              have hright : ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
                  Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R ≤
                  ((1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
                    (Z_rat * (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 * (scale : ℝ))) *
                  ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
                  KΦ * KW * Kχ * Kw ^ 2 * (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) *
                  Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) * Real.sqrt T_R := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1x htail_nn
              exact mul_le_mul hleft hright (by positivity) (by positivity)
          _ = _ := by
              unfold B_core Z_rat; rw [sq (scale : ℝ)]; ac_rfl
      exact h1.trans ((add_le_add hterm1 hterm2).trans_eq (by rw [← add_mul, ← add_mul, ← mul_add]))
    have hF_t : ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 14 ≤ C_dl * (1 + t ^ 2)⁻¹ := by
      have h1 := hCdl t
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by have := sq_abs t; nlinarith only [this, abs_nonneg t]
      calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 14
          ≤ (C_dl / (1 + |t|) ^ 16) * (1 + |t|) ^ 14 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C_dl / (1 + |t|) ^ 2 := by
            rw [show (1 + |t|) ^ 16 = (1 + |t|) ^ 2 * (1 + |t|) ^ 14 by ring]
            field_simp [show (1 + |t|) ^ 2 ≠ 0 by positivity, show (1 + |t|) ^ 14 ≠ 0 by positivity]
        _ ≤ C_dl / (1 + t ^ 2) := div_le_div_of_nonneg_left hCdl_pos.le (by positivity) hsq
        _ = C_dl * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _
    have hCp12 : 0 ≤ C_part1 + C_part2 := by
      have := bfiDiConst_pos.le; unfold C_part1 C_part2 C_log; positivity
    calc ‖𝓕 (dispLogS : ℝ → ℂ) t‖ *
          ‖∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n, a_t k * b_t p n *
            geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n)‖
        ≤ ‖𝓕 (dispLogS : ℝ → ℂ) t‖ *
            ((6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * (1 + |t|) ^ 14 * B_core) :=
          mul_le_mul_of_nonneg_left hsum_p (norm_nonneg _)
      _ = ((6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * B_core) *
            (‖𝓕 (dispLogS : ℝ → ℂ) t‖ * (1 + |t|) ^ 14) := by ac_rfl
      _ ≤ ((6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * B_core) * (C_dl * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hF_t (mul_nonneg (mul_nonneg (by positivity) hCp12) hBcore_nn)
      _ = _ := by ac_rfl
  rw [hgroup, hsum_int]
  calc ‖∫ t : ℝ, ∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
          c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))‖
      ≤ ∫ t : ℝ, ‖∑ p ∈ Pairs, w_p p * ∑ k ∈ S_L, ∑ n ∈ S_n,
          c_L0 k * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
            (𝓕 (dispLogS : ℝ → ℂ) t *
              crossCuspExp (-(t + ξ) / 2 * Real.log ((k : ℝ) / M_tot)) *
              crossCuspExp (-(t + ξ) / 2 * Real.log (((2 ^ v * n : ℕ) : ℝ) / N_tot)) *
              geom (r_p p) (s_p p) (e_p p) (fun w => phiTest (t + ξ) (Real.log (w / Xp p))) k (2 ^ v * n))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (C_dl * (6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2) * B_core) * (1 + t ^ 2)⁻¹ :=
        integral_mono hint_tot.norm (integrable_inv_one_add_sq.const_mul _) hpt_t
    _ = (Real.pi * C_dl * (6 * r7KernelConstant * C_phi * A) * (C_part1 + C_part2)) * B_core := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq]; ac_rfl
    _ ≤ max 1 C_bi_val * B_core := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hBcore_nn
        unfold C_bi_val
        have hCp12 : 0 ≤ C_part1 + C_part2 := by
          have := bfiDiConst_pos.le; unfold C_part1 C_part2 C_log; positivity
        have hA1 : A ≤ A + 1 := le_add_of_nonneg_right zero_le_one
        gcongr
    _ = _ := by unfold B_core T_R; simp only [mul_assoc]

/-- Engine 3 (`bfi_kuz_bilateral_avg_factored_bound`): specialization when `g_tot = c_r * d_f`. -/
theorem bfi_kuz_bilateral_avg_factored_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_bi : ℝ, 0 < C_bi ∧
      ∀ (U₀ scale c_r d_f : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ c_r → 1 ≤ d_f → Odd d_f →
      let g_tot : ℕ := c_r * d_f
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (R₀ S₀ : ℝ), 1 ≤ R₀ → 1 ≤ S₀ →
      ∀ (Pairs : Finset (ℕ × ℕ)) (r_f s_f : (ℕ × ℕ) → ℕ),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
          Odd (r_f p) ∧ Odd (s_f p) ∧ (r_f p).Coprime (s_f p) ∧
          r_f p * s_f p = g_tot * p.1 * p.2 ∧
          R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
          S₀ ≤ (s_f p : ℝ) ∧ (s_f p : ℝ) ≤ 16 * S₀) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
      ∀ (v : ℕ) (C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ : ℝ),
        1 ≤ C → 1 ≤ F → 1 ≤ M →
        4 * (d_f : ℝ) * F ≤ Q_lev →
        (d_f : ℝ) * F * M ≤ Q_lev →
        ((d_f : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_f : ℝ) * F * Y₁ ≤ Q_lev →
        1 ≤ B → B ≤ 4 * (U₀ : ℝ) → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW → 0 ≤ Kχ → 0 ≤ Kw →
      ∀ (Φ W χ W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_tot : ℝ := (d_f : ℝ) * F * M
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / (S₀ * C * Real.sqrt R₀)
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        ‖∑ p ∈ Pairs, w_p p *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd,
            ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              Φ (f : ℝ) * W (m : ℝ) * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
                geomDisp (r_f p) (s_f p) (εp p) C ξ (d_f * f * m) (2 ^ v * n)‖ ≤
          C_bi * (1 + |ξ|) ^ 14 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            KΦ * KW * Kχ * Kw ^ 2 *
            (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) *
            Real.sqrt ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  obtain ⟨C_bi, hCbi_pos, hFac⟩ := bfi_kuz_bilateral_avg_factored_dvd_bound hδ
  refine ⟨C_bi, hCbi_pos, ?_⟩
  intro U₀ scale c_r d_f hU₀ hscale hc_r hd_f hd_odd g_tot Q_lev R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs εp hεp w_p hwp v C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ
    hC hF hM h4F hFM hcube hY₁ hFY₁ hB1 hB2 hN1 hN2 hY₂ hYQ hKΦ hKW hKχ hKw
    Φ W χ W₁ W₂ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hχ_sm hχ_supp hχ_bd
    hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  exact hFac U₀ scale (c_r * d_f) d_f hU₀ hscale (Nat.mul_pos hc_r hd_f) hd_f hd_odd R₀ S₀ hR₀ hS₀
    Pairs r_f s_f hPairs (fun p _ => ⟨c_r * p.1 * p.2, by ring⟩) εp hεp w_p hwp
    v C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ hC hF hM h4F hFM hcube hY₁ hFY₁ hB1 hB2 hN1 hN2 hY₂ hYQ
    hKΦ hKW hKχ hKw Φ W χ W₁ W₂ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hχ_sm hχ_supp hχ_bd
    hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd

/-- Engine 3 Case 1 specialization (`bfi_kuz_bilateral_avg_bound`): immediate 15-line corollary of
`bfi_kuz_bilateral_avg_factored_bound` at `r_f p = c_r * p.1 * p.2`, `s_f p = d_f`! -/
theorem bfi_kuz_bilateral_avg_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_bi : ℝ, 0 < C_bi ∧
      ∀ (U₀ scale c_r d_f : ℕ), 1 ≤ U₀ → 1 ≤ scale → 1 ≤ c_r → 1 ≤ d_f → Odd c_r → Odd d_f → c_r.Coprime d_f →
      let g_tot : ℕ := c_r * d_f
      let Q_lev : ℝ := (g_tot : ℝ) * (U₀ : ℝ) ^ 2
      ∀ (Pairs : Finset (ℕ × ℕ)),
        (∀ p ∈ Pairs, U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧
          Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 ∧ (p.1 * p.2).Coprime d_f) →
      ∀ (εp : (ℕ × ℕ) → ℤ), (∀ p ∈ Pairs, |εp p| = 1) →
      ∀ (w_p : (ℕ × ℕ) → ℂ), (∀ p ∈ Pairs, ‖w_p p‖ ≤ 1) →
      ∀ (v : ℕ) (C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ : ℝ),
        1 ≤ C → 1 ≤ F → 1 ≤ M →
        4 * (d_f : ℝ) * F ≤ Q_lev →
        (d_f : ℝ) * F * M ≤ Q_lev →
        ((d_f : ℝ) * F) ^ 3 * M ≤ Q_lev ^ (2 - δ) →
        1 ≤ Y₁ → (d_f : ℝ) * F * Y₁ ≤ Q_lev →
        1 ≤ B → B ≤ 4 * (U₀ : ℝ) → 1 ≤ N₀ → N₀ ≤ 16 * (scale : ℝ) * B * (U₀ : ℝ) →
        1 ≤ Y₂ → Y₂ ≤ Q_lev →
        0 ≤ KΦ → 0 ≤ KW → 0 ≤ Kχ → 0 ≤ Kw →
      ∀ (Φ W χ W₁ W₂ : ℝ → ℂ),
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ 2 χ → (∀ t ∉ Set.Icc (1 / 2 : ℝ) 2, χ t = 0) →
        (∀ k ≤ 2, ∀ t, ‖iteratedDeriv k χ t‖ ≤ Kχ) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        let M_tot : ℝ := (d_f : ℝ) * F * M
        let N_tot : ℝ := (2 : ℝ) ^ v * N₀
        let X_ref : ℝ := 4 * Real.pi * Real.sqrt (M_tot * N_tot) / ((d_f : ℝ) * C * Real.sqrt ((c_r : ℝ) * (U₀ : ℝ) ^ 2))
        let Z_ref : ℝ := max 1 ((4 * Real.pi / X_ref) ^ 2)
        ‖∑ p ∈ Pairs, w_p p *
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F⌋₊).filter Odd,
            ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊2 * N₀⌋₊,
              Φ (f : ℝ) * W (m : ℝ) * bilDiffCoeff χ W₁ W₂ B N₀ α β scale p.1 p.2 n *
                geomDisp (c_r * p.1 * p.2) d_f (εp p) C ξ (d_f * f * m) (2 ^ v * n)‖ ≤
          C_bi * (1 + |ξ|) ^ 14 * (1 + |Real.log X_ref|) * (1 + X_ref) ^ 4 *
            (max 1 (Z_ref / (Y₁ * Y₂))) ^ ((1 : ℝ) / 4) * ((v : ℝ) + 1) * ((2 : ℝ) ^ v) ^ ((1 : ℝ) / 4) *
            KΦ * KW * Kχ * Kw ^ 2 *
            (1 + 7 * |α| * N₀) ^ 2 * (1 + 28 * B * (U₀ : ℝ) * |α - β|) ^ 4 *
            (Q_lev * B * (scale : ℝ)) ^ δ * (scale : ℝ) ^ 2 *
            Real.sqrt ((Q_lev / (d_f : ℝ)) * F * M) *
            Real.sqrt ((U₀ : ℝ) ^ 2 * B ^ 2 * min 1 (N₀ / ((scale : ℝ) * B * (U₀ : ℝ))) +
              B ^ 2 * (max 1 ((U₀ : ℝ) / B)) ^ 2 * (N₀ * Y₂) / Q_lev) := by
  obtain ⟨C_bi, hCbi_pos, hFac⟩ := bfi_kuz_bilateral_avg_factored_bound hδ
  refine ⟨C_bi, hCbi_pos, ?_⟩
  intro U₀ scale c_r d_f hU₀ hscale hc_r hd_f hc_odd hd_odd hcop_cd g_tot Q_lev Pairs hPairs εp hεp w_p hwp
    v C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ hC hF hM h4F hFM hcube hY₁ hFY₁ hB1 hB2 hN1 hN2 hY₂ hYQ
    hKΦ hKW hKχ hKw Φ W χ W₁ W₂ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hχ_sm hχ_supp hχ_bd
    hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd
  have hR₀ : 1 ≤ (c_r : ℝ) * (U₀ : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hc_r) (one_le_pow₀ (by exact_mod_cast hU₀))
  have hS₀ : 1 ≤ (d_f : ℝ) := by exact_mod_cast hd_f
  exact hFac U₀ scale c_r d_f hU₀ hscale hc_r hd_f hd_odd ((c_r : ℝ) * (U₀ : ℝ) ^ 2) (d_f : ℝ) hR₀ hS₀
    Pairs (fun p => c_r * p.1 * p.2) (fun _ => d_f)
    (fun p hp => by
      have hpr := hPairs p hp
      refine ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.2.2.1,
        (hc_odd.mul hpr.2.2.2.2.1).mul hpr.2.2.2.2.2.1, hd_odd, ?_, ?_, ?_, ?_, le_rfl, by linarith only [hS₀]⟩
      · rw [mul_assoc]; exact hcop_cd.mul_left hpr.2.2.2.2.2.2.2
      · ring
      · push_cast; rw [sq]
        have h1 : (U₀ : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpr.1
        have h2 : (U₀ : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hpr.2.2.1
        have h12 : (U₀ : ℝ) * (U₀ : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc (c_r : ℝ) * ((U₀ : ℝ) * (U₀ : ℝ)) ≤ (c_r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
          _ = (c_r : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) := by ring
      · push_cast
        have h1 : (p.1 : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hpr.2.1
        have h2 : (p.2 : ℝ) ≤ 4 * (U₀ : ℝ) := by exact_mod_cast hpr.2.2.2.1
        have h12 : (p.1 : ℝ) * (p.2 : ℝ) ≤ 16 * (U₀ : ℝ) ^ 2 :=
          (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        calc (c_r : ℝ) * (p.1 : ℝ) * (p.2 : ℝ) = (c_r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)) := by ring
          _ ≤ (c_r : ℝ) * (16 * (U₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
          _ = 16 * ((c_r : ℝ) * (U₀ : ℝ) ^ 2) := by ring)
    εp hεp w_p hwp v C F M B N₀ Y₁ Y₂ KΦ KW Kχ Kw α β ξ hC hF hM h4F hFM hcube hY₁ hFY₁ hB1 hB2 hN1 hN2 hY₂ hYQ
    hKΦ hKW hKχ hKw Φ W χ W₁ W₂ hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hχ_sm hχ_supp hχ_bd
    hW₁_sm hW₁_supp hW₁_bd hW₂_sm hW₂_supp hW₂_bd

end
end Bfi47
