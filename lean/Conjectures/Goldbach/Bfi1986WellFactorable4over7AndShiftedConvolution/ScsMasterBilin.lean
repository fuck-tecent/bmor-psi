import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMasterBilinLow

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Unified master high-oscillation bilinear Kuznetsov bound (`ScsMasterBilin`).

Re-exports `ScsMasterBilinLow` (`scs_canon_bilin_low_osc_le`) and proves
`scs_canon_bilin_high_osc_le` (`ε = -1`, `0 < X ≤ Real.exp (-8)`, `1 ≤ B_ψ ≤ |lam|`),
taking `min(No-Prime-Avg, Prime-Avg+Watt)` automatically in terms of `F_min = min F M`, `M_max = max F M`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped ComplexConjugate BigOperators ContDiff
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson
open Goldbach.Dyadic2k.HighModulus.BilateralLocal.Petersson.Window
open Bfi47Spec.Watt

/-! ### 3. Master High-Oscillation Bilinear Bound (`ε = -1`, `1 ≤ B_ψ ≤ |lam|`) -/

set_option maxHeartbeats 4000000 in
private theorem scs_canon_bilin_high_osc_ordered {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ {A_set : Finset ℕ} {m₀ h₁ A_lo : ℕ} {X M_wa M_ψ B_ψ lam F M KΦ KW : ℝ}
        {Φ W ψ : ℝ → ℂ} {W_a : ℕ → ℂ},
        0 < m₀ → 0 < h₁ → 1 ≤ A_lo →
        0 < X → X ≤ Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_ψ → 1 ≤ B_ψ → B_ψ ≤ |lam| →
        1 ≤ F → F ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ M_ψ * B_ψ ^ k) →
        let φ : ℝ → ℂ := fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ))
        let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
        let A_c : ℝ := (A_set.card : ℝ)
        let T_aux : ℝ := max 16 (Q₀ * F * M)
        let Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need : ℝ := max 1 (max (4 * F / Q₀) (max (F * M / Q₀) ((F ^ 3 * M) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
        let Q_w : ℝ := Q₀ * P_need
        let Y_L_w : ℝ := max 1 (Y_tot * F / Q_w)
        let B_np : ℝ :=
          Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
            (|lam| + Real.sqrt (1 + F * M / Q₀)) +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))
        let B_pa : ℝ :=
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (F * M)) * |lam| +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (Q_w * F * M)
        ‖scsCanonBilin A_set m₀ 1 h₁ (-1) X Φ W F M W_a φ‖ ≤
          C_hi * M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ) * T_aux ^ (24 * δ) *
            min B_np B_pa := by
  intro m
  obtain ⟨A_res, hAres1, hres⟩ := scs_any_resolution
  obtain ⟨C_rh, hCrh_pos, hreg⟩ := scs_reg_channel_high_osc_le hδ hδ10
  obtain ⟨C_e4, hCe4_pos, hexc_k4⟩ := scs_exc_kernel_ibp4_le
  obtain ⟨C_np, hCnp_pos, hexc_np⟩ := scs_exc_channel_no_prime_le hδ
  obtain ⟨C_w2, hCw2_pos, hexc_w2⟩ := scs_exc_watt_2d_le hδ
  obtain ⟨C_cs, hCcs_pos, hcs⟩ := coeffSq_prodCoeff_rpow_le hδ
  obtain ⟨C_p, hCp1, hchoose⟩ := scs_choose_prime_scale hδ hδ10
  have hAres_pos : 0 < A_res := by linarith
  have hCp_pos : 0 < C_p := by linarith
  let C_log : ℝ := Real.sqrt (10 / δ)
  let C_base : ℝ := 10 ^ 5 * (C_rh + C_np * C_e4 + C_w2 * C_e4) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) * C_p ^ 3
  refine ⟨C_base, by positivity, ?_⟩
  intro A_set m₀ h₁ A_lo X M_wa M_ψ B_ψ lam F M KΦ KW Φ W ψ W_a
    hm₀ hh₁ hAlo hX hX8 hMwa hMψ hBψ hBlam hF hFM hKΦ hKW hA_rng hWa
    hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hψ hsupp hψ_bd
    φ Q₀ A_c T_aux Y_tot P_need Q_w Y_L_w B_np B_pa
  have hε : |(-1 : ℤ)| = 1 := by decide
  have hε_ne1 : (-1 : ℤ) ≠ 1 := by decide
  have hlam1 : 1 ≤ |lam| := hBψ.trans hBlam
  have hlam_pos : 0 < |lam| := by linarith
  have hM : 1 ≤ M := hF.trans hFM
  have hFM1 : 1 ≤ F * M := one_le_mul_of_one_le_of_one_le hF hM
  have hQ0_ge1 : 1 ≤ Q₀ := by dsimp only [Q₀]; exact_mod_cast Nat.mul_pos hAlo hm₀
  have hQ0_pos : 0 < Q₀ := by linarith
  have hT_ge16 : 16 ≤ T_aux := le_max_left _ _
  have hT_geQFM : Q₀ * F * M ≤ T_aux := le_max_right _ _
  have hFM_T : F * M ≤ T_aux :=
    (le_mul_of_one_le_left (by positivity) hQ0_ge1).trans (by rw [← mul_assoc]; exact hT_geQFM)
  have hT_pos : 0 < T_aux := by linarith
  have hX2 : X ≤ 2 * Real.exp (-8) := by linarith [Real.exp_pos (-8 : ℝ)]
  have hX1 : X ≤ 1 := hX8.trans (scs_exp_neg8_le_half.trans (by norm_num))
  have hBψ_4 : B_ψ ≤ B_ψ ^ 4 := le_self_pow₀ hBψ (by norm_num)
  have hlam_4d : 1 ≤ |lam| ^ (4 * δ) := Real.one_le_rpow hlam1 (by positivity)
  have hAres_add : A_res + 1 ≤ 2 * A_res := by linarith
  have hA_pos : ∀ a ∈ A_set, 0 < a := fun a ha => by have := (hA_rng a ha).1; omega
  have hψ_4 : ∀ k ≤ 4, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ M_ψ * B_ψ ^ k := fun k hk =>
    hψ_bd k (hk.trans (by dsimp only [m]; omega))
  have hφ_sm : ContDiff ℝ ∞ φ :=
    hψ.mul (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Real.contDiff_exp).neg))))
  have hφ_supp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 := fun u hu => by
    apply hsupp; intro h0; exact hu (by dsimp only [φ]; rw [h0, zero_mul])
  set N : ℕ := ⌊4 * F * M⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by push_cast; nlinarith only [hFM1])
  have hN_le : (N : ℝ) ≤ 4 * F * M := Nat.floor_le (by positivity)
  have hlogN_sq : Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ C_log * T_aux ^ (δ / 2) := by
    have h1 := scs_log_N_le_rpow hδ (by linarith) hF hM
    have h2 : (F * M) ^ δ ≤ T_aux ^ δ := Real.rpow_le_rpow (by positivity) hFM_T hδ.le
    calc Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ)
        ≤ Real.sqrt ((10 / δ) * T_aux ^ δ) := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = C_log * T_aux ^ (δ / 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le]; congr 2; ring
  have hΦ_0 : ∀ x, ‖Φ x‖ ≤ KΦ := fun x => by
    have h0 := hΦ_bd 0 (by omega) x
    simpa only [iteratedDeriv_zero, Int.ofNat_zero, neg_zero, zpow_zero, mul_one] using h0
  have hW_0 : ∀ x, ‖W x‖ ≤ KW := fun x => by
    have h0 := hW_bd 0 (by omega) x
    simpa only [iteratedDeriv_zero, Int.ofNat_zero, neg_zero, zpow_zero, mul_one] using h0
  set cR : ℕ → ℂ := prodCoeff 1 Φ W F M
  have hcs_sq : Real.sqrt (coeffSq (Finset.Icc 1 N) cR) ≤ Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M) := by
    have h1 := hcs hF hM hKΦ hKW hΦ_supp hΦ_0 hW_supp hW_0
    have h2 : (F * M) ^ δ ≤ T_aux ^ δ := Real.rpow_le_rpow (by positivity) hFM_T hδ.le
    have hbd : coeffSq (Finset.Icc 1 N) cR ≤ C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) := by
      calc coeffSq (Finset.Icc 1 N) cR ≤ C_cs * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2 * F * M := h1
        _ ≤ C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) := by
            rw [mul_assoc (C_cs * (F * M) ^ δ * KΦ ^ 2 * KW ^ 2) F M]; gcongr
    refine (Real.sqrt_le_sqrt hbd).trans_eq ?_
    have hrew : C_cs * T_aux ^ δ * KΦ ^ 2 * KW ^ 2 * (F * M) =
        C_cs * ((T_aux ^ (δ / 2) * KΦ * KW) ^ 2 * (F * M)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (T_aux ^ (δ / 2)) 2, ← Real.rpow_mul hT_pos.le]
      have : δ / 2 * ((2 : ℕ) : ℝ) = δ := by push_cast; ring
      rw [this]; ring
    rw [hrew, Real.sqrt_mul hCcs_pos.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  have hT_mono : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → T_aux ^ α ≤ T_aux ^ β := fun _ hab =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) hab
  set Pre : ℝ := M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ) * T_aux ^ (24 * δ)
  have hPre_nn : 0 ≤ Pre := by dsimp only [Pre]; positivity
  set K_fac : ℝ := C_e4 * M_ψ * B_ψ ^ 4 * A_res * (1 + |Real.log X|) / |lam| ^ 4
  have hKfac_nn : 0 ≤ K_fac := by dsimp only [K_fac]; positivity
  have hle_min : ‖scsCanonBilin A_set m₀ 1 h₁ (-1) X Φ W F M W_a φ‖ ≤ C_base * Pre * B_np ∧
      ‖scsCanonBilin A_set m₀ 1 h₁ (-1) X Φ W F M W_a φ‖ ≤ C_base * Pre * B_pa := by
    constructor
    · -- === HIGH-OSC PATH 1: NO-PRIME-AVG (`B_np`) ===
      let P_np : ∀ (a : ℕ) (ha : a ∈ A_set),
          haveI : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
          ScsAnyRes (a * m₀) 1 (-1) A_res := fun a ha =>
        haveI : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
        Classical.choice (hres (a * m₀) 1 (Nat.mul_pos (hA_pos a ha) hm₀) one_pos (Nat.coprime_one_right _) (-1) hε)
      have hsp := scsCanonBilin_split_le (K_d := F) (L_d := M) (Φ := Φ) (W := W) (W_a := W_a) hm₀ one_pos hh₁ hX hA_pos hφ_sm hφ_supp P_np
      have hH0 : (∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
        have h0 : ∀ j, ∫ i, r7SpectralIntegral X φ ((P_np a.1 a.2).K i) *
            (conj (packet (P_np a.1 a.2).B {h₁} (fun _ => 1) 0 i) *
              packet (P_np a.1 a.2).B' (Finset.Icc 1 N) cR 0 i) ∂(P_np a.1 a.2).μ_hol j = 0 := fun j =>
          scs_hol_channel_neg_eq_zero (P_np a.1 a.2) j
        simp only [h0, norm_zero, tsum_zero, mul_zero]
      have hR : (∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            ‖W_a a.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
          (100 * C_rh * A_res * Real.sqrt C_cs * C_log) * Pre *
            (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
              (|lam| + Real.sqrt (1 + F * M / Q₀))) := by
        have hr := hreg (cR := cR) hm₀ one_pos hh₁ hN_ge1 hAlo hX hX2 hMwa hMψ hBψ hBlam hAres_pos.le hA_rng hWa hψ hsupp hψ_bd P_np
        have hN_mul : (|lam| * (N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (4 * δ) ≤ 8 * |lam| ^ (4 * δ) * T_aux ^ (4 * δ) := by
          have h1 : (N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ) ≤ 8 * T_aux := by
            have hcast : ((2 * A_lo * m₀ * 1 : ℕ) : ℝ) = 2 * Q₀ := by dsimp only [Q₀]; push_cast; ring
            rw [hcast]
            calc (N : ℝ) * (2 * Q₀) ≤ (4 * F * M) * (2 * Q₀) := mul_le_mul_of_nonneg_right hN_le (by positivity)
              _ = 8 * (Q₀ * F * M) := by ring
              _ ≤ 8 * T_aux := by linarith
          calc (|lam| * (N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (4 * δ)
              = |lam| ^ (4 * δ) * ((N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (4 * δ) := by
                rw [mul_assoc, Real.mul_rpow (abs_nonneg _) (by positivity)]
            _ ≤ |lam| ^ (4 * δ) * (8 * T_aux) ^ (4 * δ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by positivity)) (by positivity)
            _ = |lam| ^ (4 * δ) * ((8 : ℝ) ^ (4 * δ) * T_aux ^ (4 * δ)) := by rw [Real.mul_rpow (by norm_num) hT_pos.le]
            _ ≤ |lam| ^ (4 * δ) * (8 * T_aux ^ (4 * δ)) := by
                gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 4 * δ ≤ 1)).trans_eq (Real.rpow_one 8)
            _ = _ := by ring
        have h1N : |lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) ≤
            2 * (|lam| + Real.sqrt (1 + F * M / Q₀)) := by
          simp only [mul_one]
          have h1 : 1 + (N : ℝ) / Q₀ ≤ 4 * (1 + F * M / Q₀) := by
            have : (N : ℝ) / Q₀ ≤ 4 * (F * M / Q₀) := by
              rw [show 4 * (F * M / Q₀) = 4 * F * M / Q₀ by ring]; exact div_le_div_of_nonneg_right hN_le hQ0_pos.le
            linarith
          have h2 : Real.sqrt (1 + (N : ℝ) / Q₀) ≤ 2 * Real.sqrt (1 + F * M / Q₀) := by
            calc _ ≤ Real.sqrt (4 * (1 + F * M / Q₀)) := Real.sqrt_le_sqrt h1
              _ = 2 * Real.sqrt (1 + F * M / Q₀) := by
                  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith [hlam_pos]
        have hsqA : Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) ≤
            Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
          exact (mul_le_mul_of_nonneg_left hcs_sq (Real.sqrt_nonneg _)).trans_eq (by ring)
        have hT5 : T_aux ^ (4 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (24 * δ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
        refine hr.trans ?_
        have hstep : C_rh * M_wa * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ *
              (|lam| * (N : ℝ) * ((2 * A_lo * m₀ * 1 : ℕ) : ℝ)) ^ (4 * δ) *
              Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) *
              (|lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) ≤
            C_rh * M_wa * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
              (8 * |lam| ^ (4 * δ) * T_aux ^ (4 * δ)) * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) *
              (2 * (|lam| + Real.sqrt (1 + F * M / Q₀))) := by gcongr
        refine hstep.trans ?_
        have hrew : C_rh * M_wa * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
              (8 * |lam| ^ (4 * δ) * T_aux ^ (4 * δ)) * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) *
              (2 * (|lam| + Real.sqrt (1 + F * M / Q₀))) =
            (32 * C_rh * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ)) *
              (T_aux ^ (4 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
              (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
                (|lam| + Real.sqrt (1 + F * M / Q₀))) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [Pre]
        calc _ ≤ (100 * C_rh * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ)) * T_aux ^ (24 * δ) := by gcongr; norm_num
          _ = _ := by ring
      have hE : ‖∑ a ∈ A_set.attach,
            haveI : NeZero (a.1 * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a.1 a.2).ne' hm₀.ne') one_ne_zero⟩
            let Pa := P_np a.1 a.2
            let _ := Pa.mΩ
            W_a a.1 * ∫ i, r7SpectralIntegral X φ (Pa.K i) *
              (conj (packet Pa.B {h₁} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
          (10 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log) * Pre *
            ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by
        have he := hexc_np (cR := cR) (K_fac := K_fac) hε hm₀ one_pos hh₁ hN_ge1 hAlo hX hMwa hKfac_nn
          (fun a ha => (hA_rng a ha).1) hWa hφ_sm hφ_supp P_np
          (fun a ha => by
            have : NeZero (a * m₀ * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (hA_pos a ha).ne' hm₀.ne') one_ne_zero⟩
            have hk := hexc_k4 (P_np a ha) hX hX1 hMψ hBψ hlam1 hAres_pos.le hψ hsupp hψ_4
            filter_upwards [hk] with i hi
            refine hi.trans_eq ?_; dsimp only [K_fac]; ring)
        have hN_Q : 1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ) ≤ 4 * (1 + F * M / Q₀) := by
          simp only [mul_one]
          have : (N : ℝ) / Q₀ ≤ 4 * (F * M / Q₀) := by
            rw [show 4 * (F * M / Q₀) = 4 * F * M / Q₀ by ring]; exact div_le_div_of_nonneg_right hN_le hQ0_pos.le
          linarith
        have hsqR : Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
            2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M)) := by
          have h1 : Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) ≤
              2 * Real.sqrt (A_c * (1 + F * M / Q₀)) := by
            calc _ ≤ Real.sqrt (4 * (A_c * (1 + F * M / Q₀))) := Real.sqrt_le_sqrt (by nlinarith only [hN_Q, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
              _ = 2 * Real.sqrt (A_c * (1 + F * M / Q₀)) := by
                  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hnnL : 0 ≤ A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          have hnnR : 0 ≤ A_c * (1 + F * M / Q₀) :=
            mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by linarith) (by linarith)) hQ0_pos.le))
          calc Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR)
              = Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ))) * Real.sqrt (coeffSq (Finset.Icc 1 N) cR) :=
                Real.sqrt_mul hnnL _
            _ ≤ (2 * Real.sqrt (A_c * (1 + F * M / Q₀))) * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) :=
                mul_le_mul h1 hcs_sq (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
            _ = 2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * (Real.sqrt (A_c * (1 + F * M / Q₀)) * Real.sqrt (F * M)) := by ring
            _ = 2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M)) := by
                rw [← Real.sqrt_mul hnnR]
        have hT2 : T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (24 * δ) := by
          rw [← Real.rpow_add hT_pos]; exact hT_mono (by positivity) (by linarith)
        refine he.trans ?_
        have hstep : C_np * M_wa * K_fac * Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              Real.sqrt (A_c * (1 + (N : ℝ) / ((A_lo * m₀ * 1 : ℕ) : ℝ)) * coeffSq (Finset.Icc 1 N) cR) ≤
            C_np * M_wa * K_fac * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              (2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by gcongr
        refine hstep.trans ?_
        have hrew : C_np * M_wa * K_fac * (C_log * T_aux ^ (δ / 2)) *
              Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
              (2 * Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) =
            (2 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) *
              (T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
              ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
                Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := by
          dsimp only [K_fac]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [Pre]
        calc _ ≤ (10 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) * T_aux ^ (24 * δ) := by gcongr; norm_num
          _ ≤ (10 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log) *
              (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) * (|lam| ^ (4 * δ) * T_aux ^ (24 * δ)) := by
              gcongr; exact le_mul_of_one_le_left (by positivity) hlam_4d
          _ = _ := by ring
      have hcR : 100 * C_rh * A_res * Real.sqrt C_cs * C_log ≤ C_base := by
        dsimp only [C_base]
        have h1 : C_rh ≤ C_rh + C_np * C_e4 + C_w2 * C_e4 := by
          linarith [mul_pos hCnp_pos hCe4_pos, mul_pos hCw2_pos hCe4_pos]
        have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := by linarith
        have h3 : C_log ≤ C_log + 1 := by linarith
        have h4 : 1 ≤ C_p ^ 3 := one_le_pow₀ hCp1
        calc 100 * C_rh * A_res * Real.sqrt C_cs * C_log
            ≤ 10 ^ 5 * (C_rh + C_np * C_e4 + C_w2 * C_e4) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) := by gcongr; norm_num
          _ ≤ _ * C_p ^ 3 := le_mul_of_one_le_right (by positivity) h4
      have hcE : 10 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log ≤ C_base := by
        dsimp only [C_base]
        have h1 : C_np * C_e4 ≤ C_rh + C_np * C_e4 + C_w2 * C_e4 := by linarith [hCrh_pos, mul_pos hCw2_pos hCe4_pos]
        have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := by linarith
        have h3 : C_log ≤ C_log + 1 := by linarith
        have h4 : 1 ≤ C_p ^ 3 := one_le_pow₀ hCp1
        calc 10 * C_np * C_e4 * A_res * Real.sqrt C_cs * C_log
            = 10 * (C_np * C_e4) * A_res * Real.sqrt C_cs * C_log := by ring
          _ ≤ 10 ^ 5 * (C_rh + C_np * C_e4 + C_w2 * C_e4) * A_res * (Real.sqrt C_cs + 1) * (C_log + 1) := by gcongr; norm_num
          _ ≤ _ * C_p ^ 3 := le_mul_of_one_le_right (by positivity) h4
      refine hsp.trans ?_
      rw [hH0, zero_add]
      have htR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcR hPre_nn)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (A_c + (h₁ : ℝ) ^ (1 / 2 + δ))) (Real.sqrt_nonneg (A_c * (F * M)))) (add_nonneg (abs_nonneg lam) (Real.sqrt_nonneg (1 + F * M / Q₀))))
      have htE := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcE hPre_nn)
        (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pow_nonneg (abs_nonneg lam) 4)) (Real.sqrt_nonneg (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)))) (Real.sqrt_nonneg (A_c * (1 + F * M / Q₀) * (F * M))))
      calc _ ≤ C_base * Pre * (Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
                (|lam| + Real.sqrt (1 + F * M / Q₀))) +
              C_base * Pre * ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
                Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))) := add_le_add (hR.trans htR) (hE.trans htE)
        _ = C_base * Pre * B_np := by dsimp only [B_np]; ring
    · -- === HIGH-OSC PATH 2: PRIME-AVG + WATT (`B_pa`) ===
      obtain ⟨P₀, hP₀_ge2, hP₀_ge, hP₀_le, hlog_card, hsq_ratio⟩ := hchoose hAlo hm₀ hF hFM
      set P_set : Finset ℕ := (Finset.Icc P₀ (2 * P₀)).filter Nat.Prime
      have hP_prime : ∀ p ∈ P_set, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
      have hP_rng : ∀ p ∈ P_set, P₀ ≤ p ∧ p ≤ 2 * P₀ := fun p hp => Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hP_pos : ∀ p ∈ P_set, 0 < p := fun p hp => (hP_prime p hp).pos
      obtain ⟨hPcard2, hSa⟩ := scs_coprime_card_ge_half hAlo hm₀ hA_rng hlog_card
      obtain ⟨h4F, hFM_Q, hcube, hQw_le, hPneed_le⟩ := scs_pneed_watt_hyps hδ hδ10 hAlo hm₀ hF hFM hP₀_ge
      set Q_lev : ℝ := Q₀ * (P₀ : ℝ)
      have hQlev_pos : 0 < Q_lev := by dsimp only [Q_lev]; positivity
      have hQlev_le : Q_lev ≤ C_p * Q_w * T_aux ^ δ := by
        dsimp only [Q_lev, Q_w]
        calc Q₀ * (P₀ : ℝ) ≤ Q₀ * (C_p * P_need * T_aux ^ δ) := mul_le_mul_of_nonneg_left hP₀_le hQ0_pos.le
          _ = C_p * (Q₀ * P_need) * T_aux ^ δ := by ring
      have hQlev_T4 : Q_lev ≤ 4 * C_p * T_aux ^ 4 := by
        have hQ0_T : Q₀ ≤ T_aux := (le_mul_of_one_le_right hQ0_pos.le hFM1).trans (by rw [← mul_assoc]; exact hT_geQFM)
        have hTd_le : T_aux ^ δ ≤ T_aux := (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans_eq (Real.rpow_one _)
        calc Q_lev ≤ C_p * (Q₀ * P_need) * T_aux ^ δ := hQlev_le
          _ ≤ C_p * (T_aux * (4 * T_aux ^ 2)) * T_aux := by gcongr
          _ = 4 * C_p * T_aux ^ 4 := by ring
      have hQlev_2d : Q_lev ^ (2 * δ) ≤ 4 * C_p * T_aux ^ (8 * δ) := by
        calc Q_lev ^ (2 * δ) ≤ (4 * C_p * T_aux ^ 4) ^ (2 * δ) := Real.rpow_le_rpow hQlev_pos.le hQlev_T4 (by positivity)
          _ = (4 * C_p) ^ (2 * δ) * (T_aux ^ (4 : ℕ)) ^ (2 * δ) := Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (4 * C_p) * T_aux ^ (8 * δ) := by
              rw [← Real.rpow_natCast T_aux 4, ← Real.rpow_mul hT_pos.le,
                show ((4 : ℕ) : ℝ) * (2 * δ) = 8 * δ by push_cast; ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hCp1]) (by linarith only [hδ10] : 2 * δ ≤ 1)).trans_eq (Real.rpow_one _)
      have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
      have hPcard_pos : (0 : ℝ) < (P_set.card : ℝ) := by linarith
      set S_a : ℕ → Finset ℕ := fun a => P_set.filter (fun p => (a * m₀).Coprime p)
      let W_b1 : ℕ → ℕ → ℂ := fun a p => (Real.sqrt (p : ℝ) : ℂ) * W_a a / ((S_a a).card : ℂ)
      let W_b2 : ℕ → ℕ → ℂ := fun a _ => W_a a / ((S_a a).card : ℂ)
      set M_w1 : ℝ := 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa
      have hMw1_nn : 0 ≤ M_w1 := by dsimp only [M_w1]; positivity
      have hW_bd_both : ∀ (isB1 : Bool) (a : ℕ), a ∈ A_set → ∀ p ∈ P_set,
          ‖if isB1 then W_b1 a p else W_b2 a p‖ ≤ M_w1 := fun isB1 a ha p hp => by
        have hcard_lo := (hSa a ha).1
        have hp_le : (p : ℝ) ≤ 2 * (P₀ : ℝ) := by exact_mod_cast (hP_rng p hp).2
        have hsq_p : Real.sqrt (p : ℝ) ≤ Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := by
          calc Real.sqrt (p : ℝ) ≤ Real.sqrt (2 * (P₀ : ℝ)) := Real.sqrt_le_sqrt hp_le
            _ = Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := Real.sqrt_mul (by norm_num) _
        have h1_le : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt (P₀ : ℝ) := by
          have : (1 : ℝ) ≤ Real.sqrt (P₀ : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ P₀ by omega))
          have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        cases isB1
        · simp only [Bool.false_eq_true, ↓reduceIte, W_b2, norm_div, Complex.norm_natCast]
          calc ‖W_a a‖ / ((S_a a).card : ℝ) ≤ M_wa / ((P_set.card : ℝ) / 2) :=
                div_le_div₀ hMwa (hWa a ha) (by positivity) hcard_lo
            _ = 2 / (P_set.card : ℝ) * M_wa := by ring
            _ ≤ (2 * (Real.sqrt 2 * Real.sqrt (P₀ : ℝ))) / (P_set.card : ℝ) * M_wa := by gcongr; nlinarith
            _ = M_w1 := by dsimp only [M_w1]; ring
        · simp only [↓reduceIte, W_b1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast]
          calc Real.sqrt (p : ℝ) * ‖W_a a‖ / ((S_a a).card : ℝ)
              ≤ (Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa) / ((P_set.card : ℝ) / 2) :=
                div_le_div₀ (by positivity) (mul_le_mul hsq_p (hWa a ha) (norm_nonneg _) (by positivity))
                  (by positivity) hcard_lo
            _ = M_w1 := by dsimp only [M_w1]; ring
      have hbranch : ∀ isB1 : Bool,
          ‖∑ p ∈ P_set,
              scsCanonBilin (A_set.filter (fun a => (a * m₀).Coprime p))
                (if isB1 then p * m₀ else m₀) (if isB1 then 1 else p) (if isB1 then p * h₁ else h₁)
                (-1) X Φ W F M (fun a => if isB1 then W_b1 a p else W_b2 a p) φ‖ ≤
            (C_base / 2) * Pre * B_pa := fun isB1 => by
        set AP := (A_set ×ˢ P_set).filter (fun ap => (ap.1 * m₀).Coprime ap.2)
        have hnz : ∀ ap ∈ AP,
            NeZero ((if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀) * (if isB1 then 1 else ap.2)) := fun ap hap =>
          ⟨by
            have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
            have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
            cases isB1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'
            · exact Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
        let P_res : ∀ (ap : ℕ × ℕ) (hap : ap ∈ AP),
            let r_ap := if isB1 then ap.1 * (ap.2 * m₀) else ap.1 * m₀
            let s_ap := if isB1 then 1 else ap.2
            haveI : NeZero (r_ap * s_ap) := hnz ap hap
            ScsAnyRes r_ap s_ap (-1) A_res := fun ap hap => by
          have ha := hA_pos ap.1 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).1
          have hp := hP_pos ap.2 (Finset.mem_product.mp (Finset.mem_filter.mp hap).1).2
          have hcop : (ap.1 * m₀).Coprime ap.2 := (Finset.mem_filter.mp hap).2
          cases isB1
          · haveI : NeZero (ap.1 * m₀ * ap.2) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hm₀.ne') hp.ne'⟩
            exact Classical.choice (hres (ap.1 * m₀) ap.2 (Nat.mul_pos ha hm₀) hp hcop (-1) hε)
          · haveI : NeZero (ap.1 * (ap.2 * m₀) * 1) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' (Nat.mul_ne_zero hp.ne' hm₀.ne')) one_ne_zero⟩
            exact Classical.choice (hres (ap.1 * (ap.2 * m₀)) 1
              (Nat.mul_pos ha (Nat.mul_pos hp hm₀)) one_pos (Nat.coprime_one_right _) (-1) hε)
        have hsp := scs_branch_split_le (F := F) (M := M) (Φ := Φ) (W := W) (W_ap := fun a p => if isB1 then W_b1 a p else W_b2 a p)
          isB1 hm₀ hh₁ hX hA_pos hP_pos hφ_sm hφ_supp P_res
        have hcard_Mw1 : (P_set.card : ℝ) * M_w1 ≤ 2 * Real.sqrt 2 * Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt P_need * M_wa := by
          have heq : (P_set.card : ℝ) * M_w1 = 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa := by
            dsimp only [M_w1]
            calc (P_set.card : ℝ) * (2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa)
                = 2 * Real.sqrt 2 * ((P_set.card : ℝ) * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ))) * M_wa := by ring
              _ = 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa := by rw [mul_div_cancel₀ _ hPcard_pos.ne']
          rw [heq]
          have hsqP : Real.sqrt (P₀ : ℝ) ≤ Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2) := by
            calc Real.sqrt (P₀ : ℝ) ≤ Real.sqrt (C_p * P_need * T_aux ^ δ) := Real.sqrt_le_sqrt hP₀_le
              _ = Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCp_pos.le,
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          calc 2 * Real.sqrt 2 * Real.sqrt (P₀ : ℝ) * M_wa
              ≤ 2 * Real.sqrt 2 * (Real.sqrt C_p * Real.sqrt P_need * T_aux ^ (δ / 2)) * M_wa := by gcongr
            _ = _ := by ring
        have h2P0_pow : (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) ≤ 2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ) := by
          calc (2 * (P₀ : ℝ)) ^ (1 / 2 + δ)
              ≤ (2 * C_p * T_aux ^ δ * P_need) ^ (1 / 2 + δ) :=
                Real.rpow_le_rpow (by positivity) (by linarith only [hP₀_le, show 2 * (C_p * P_need * T_aux ^ δ) = 2 * C_p * T_aux ^ δ * P_need by ring]) (by positivity)
            _ = (2 * C_p * T_aux ^ δ) ^ (1 / 2 + δ) * P_need ^ (1 / 2 + δ) := Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (2 * C_p * T_aux ^ δ) * P_need ^ (1 / 2 + δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
                  have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
                  nlinarith only [hCp1, hTd1]
                exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 1 / 2 + δ ≤ 1)).trans_eq (Real.rpow_one _)
            _ = 2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ) := by ring
        -- Branch Hol = 0
        have hH0_b : (∑ p ∈ P_set.attach,
              ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_hol j‖) = 0 := by
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun a _ => ?_
          have hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
          have : NeZero ((if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀) * (if isB1 then 1 else p.1)) := hnz (a.1, p.1) hap
          have h0 : ∀ j, ∫ i, r7SpectralIntegral X φ ((P_res (a.1, p.1) hap).K i) *
              (conj (packet (P_res (a.1, p.1) hap).B {if isB1 then p.1 * h₁ else h₁} (fun _ => 1) 0 i) *
                packet (P_res (a.1, p.1) hap).B' (Finset.Icc 1 N) cR 0 i) ∂(P_res (a.1, p.1) hap).μ_hol j = 0 := fun j =>
            scs_hol_channel_neg_eq_zero (P_res (a.1, p.1) hap) j
          simp only [h0, norm_zero, tsum_zero, mul_zero]
        -- Branch Reg (High-Osc)
        have hR_b : (∑ p ∈ P_set.attach,
              ∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
            (5000 * C_rh * A_res * Real.sqrt C_cs * C_log * C_p ^ 2) * Pre *
              (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam|) := by
          have hper : ∀ p : {p // p ∈ P_set},
              (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                let s_ap := if isB1 then 1 else p.1
                let h_ap := if isB1 then p.1 * h₁ else h₁
                haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                let Pa := P_res (a.1, p.1) hap
                let _ := Pa.mΩ
                ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
              C_rh * M_w1 * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
                (64 * C_p * |lam| ^ (4 * δ) * T_aux ^ (20 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * (4 * |lam|) := fun p => by
            let m' := if isB1 then p.1 * m₀ else m₀
            let s' := if isB1 then 1 else p.1
            let h' := if isB1 then p.1 * h₁ else h₁
            have hm' : 0 < m' := by cases isB1 <;> simp only [m', Bool.false_eq_true, ↓reduceIte] <;> [exact hm₀; exact Nat.mul_pos (hP_pos p.1 p.2) hm₀]
            have hs' : 0 < s' := by cases isB1 <;> simp only [s', Bool.false_eq_true, ↓reduceIte] <;> [exact hP_pos p.1 p.2; exact one_pos]
            have hh' : 0 < h' := by cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte] <;> [exact hh₁; exact Nat.mul_pos (hP_pos p.1 p.2) hh₁]
            have hrp : (∑ a ∈ (A_set.filter (fun a => (a * m₀).Coprime p.1)).attach,
                  let hap : (a.1, p.1) ∈ AP := Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp a.2).1, p.2⟩, (Finset.mem_filter.mp a.2).2⟩
                  let r_ap := if isB1 then a.1 * (p.1 * m₀) else a.1 * m₀
                  let s_ap := if isB1 then 1 else p.1
                  let h_ap := if isB1 then p.1 * h₁ else h₁
                  haveI : NeZero (r_ap * s_ap) := hnz (a.1, p.1) hap
                  let Pa := P_res (a.1, p.1) hap
                  let _ := Pa.mΩ
                  ‖if isB1 then W_b1 a.1 p.1 else W_b2 a.1 p.1‖ * ∑' j : ℕ, ‖∫ i, r7SpectralIntegral X φ (Pa.K i) *
                    (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_reg j‖) ≤
                C_rh * M_w1 * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ *
                  (|lam| * (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (4 * δ) *
                  Real.sqrt ((Nat.log 2 N + 1 : ℕ) : ℝ) *
                  Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ)) *
                  Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) * coeffSq (Finset.Icc 1 N) cR) *
                  (|lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ))) := by
              cases isB1
              · exact hreg hm₀ (hP_pos p.1 p.2) hh₁ hN_ge1 hAlo hX hX2 hMw1_nn hMψ hBψ hBlam hAres_pos.le
                  (fun a ha => hA_rng a (Finset.mem_filter.mp ha).1)
                  (fun a ha => hW_bd_both false a (Finset.mem_filter.mp ha).1 p.1 p.2) hψ hsupp hψ_bd
                  (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
              · exact hreg (Nat.mul_pos (hP_pos p.1 p.2) hm₀) one_pos (Nat.mul_pos (hP_pos p.1 p.2) hh₁)
                  hN_ge1 hAlo hX hX2 hMw1_nn hMψ hBψ hBlam hAres_pos.le
                  (fun a ha => hA_rng a (Finset.mem_filter.mp ha).1)
                  (fun a ha => hW_bd_both true a (Finset.mem_filter.mp ha).1 p.1 p.2) hψ hsupp hψ_bd
                  (fun a ha => P_res (a, p.1) (Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, p.2⟩, (Finset.mem_filter.mp ha).2⟩))
            refine hrp.trans ?_
            have hcard_le : ((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) ≤ A_c := by
              dsimp only [A_c]; exact_mod_cast Finset.card_filter_le A_set _
            have hmod_eq : ((A_lo * m' * s' : ℕ) : ℝ) = Q₀ * (p.1 : ℝ) := by
              cases isB1 <;> simp only [m', s', Q₀, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
            have hmod_ge : Q_lev ≤ ((A_lo * m' * s' : ℕ) : ℝ) := by
              rw [hmod_eq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hP_rng p.1 p.2).1) hQ0_pos.le
            have hmod_hi : ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ 4 * Q_lev := by
              have hcast : ((2 * A_lo * m' * s' : ℕ) : ℝ) = 2 * Q₀ * (p.1 : ℝ) := by
                cases isB1 <;> simp only [m', s', Q₀, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
              rw [hcast]
              have hp_le : (p.1 : ℝ) ≤ 2 * (P₀ : ℝ) := by exact_mod_cast (hP_rng p.1 p.2).2
              dsimp only [Q_lev]; nlinarith only [hQ0_pos, hp_le]
            have hN_mul : (|lam| * (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (4 * δ) ≤
                64 * C_p * |lam| ^ (4 * δ) * T_aux ^ (20 * δ) := by
              have h1 : (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ 64 * C_p * T_aux ^ 5 := by
                calc (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ) ≤ (4 * F * M) * (4 * Q_lev) :=
                      mul_le_mul hN_le hmod_hi (Nat.cast_nonneg _) (by positivity)
                  _ = (4 * (F * M)) * (4 * Q_lev) := by ring
                  _ ≤ (4 * T_aux) * (4 * (4 * C_p * T_aux ^ 4)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hFM_T (by norm_num))
                        (mul_le_mul_of_nonneg_left hQlev_T4 (by norm_num)) (by positivity) (by positivity)
                  _ = 64 * C_p * T_aux ^ 5 := by ring
              calc (|lam| * (N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (4 * δ)
                  = |lam| ^ (4 * δ) * ((N : ℝ) * ((2 * A_lo * m' * s' : ℕ) : ℝ)) ^ (4 * δ) := by
                    rw [mul_assoc, Real.mul_rpow (abs_nonneg _) (by positivity)]
                _ ≤ |lam| ^ (4 * δ) * (64 * C_p * T_aux ^ 5) ^ (4 * δ) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by positivity)) (by positivity)
                _ = |lam| ^ (4 * δ) * ((64 * C_p) ^ (4 * δ) * (T_aux ^ (5 : ℕ)) ^ (4 * δ)) := by
                    rw [Real.mul_rpow (by positivity) (by positivity)]
                _ ≤ |lam| ^ (4 * δ) * ((64 * C_p) * T_aux ^ (20 * δ)) := by
                    rw [← Real.rpow_natCast T_aux 5, ← Real.rpow_mul hT_pos.le,
                      show ((5 : ℕ) : ℝ) * (4 * δ) = 20 * δ by push_cast; ring]
                    gcongr
                    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hCp1]) (by linarith only [hδ10] : 4 * δ ≤ 1)).trans_eq (Real.rpow_one _)
                _ = _ := by ring
            have hh'_le : (h' : ℝ) ≤ 2 * (P₀ : ℝ) * (h₁ : ℝ) := by
              cases isB1 <;> simp only [h', Bool.false_eq_true, ↓reduceIte]
              · have hP0_R : (2 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀_ge2
                have : (1 : ℝ) ≤ 2 * (P₀ : ℝ) := by linarith
                nlinarith only [this, show (0 : ℝ) ≤ (h₁ : ℝ) by positivity]
              · push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hP_rng p.1 p.2).2) (Nat.cast_nonneg _)
            have hsqL : Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ)) ≤
                Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
              have h1 : (h' : ℝ) ^ (1 / 2 + δ) ≤ (2 * C_p * T_aux ^ δ) * (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                calc (h' : ℝ) ^ (1 / 2 + δ) ≤ (2 * (P₀ : ℝ) * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                      Real.rpow_le_rpow (Nat.cast_nonneg _) hh'_le (by positivity)
                  _ = (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) * (h₁ : ℝ) ^ (1 / 2 + δ) := Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
                  _ ≤ (2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ)) * (h₁ : ℝ) ^ (1 / 2 + δ) :=
                      mul_le_mul_of_nonneg_right h2P0_pow (by positivity)
                  _ = (2 * C_p * T_aux ^ δ) * (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]; ring
              have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
                have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
                nlinarith only [hCp1, hTd1]
              calc Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) + (h' : ℝ) ^ (1 / 2 + δ))
                  ≤ Real.sqrt ((2 * C_p * T_aux ^ δ) * (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) :=
                    Real.sqrt_le_sqrt (by nlinarith only [hcard_le, h1, hge1, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
                _ = Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
                    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                      Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
            have hsqA : Real.sqrt (((A_set.filter (fun a => (a * m₀).Coprime p.1)).card : ℝ) * coeffSq (Finset.Icc 1 N) cR) ≤
                Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
              calc _ ≤ Real.sqrt (A_c * coeffSq (Finset.Icc 1 N) cR) :=
                    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                _ = Real.sqrt A_c * Real.sqrt (coeffSq (Finset.Icc 1 N) cR) := Real.sqrt_mul (Nat.cast_nonneg _) _
                _ ≤ Real.sqrt A_c * (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (F * M)) :=
                    mul_le_mul_of_nonneg_left hcs_sq (Real.sqrt_nonneg _)
                _ = Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M)) := by
                    rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
            have h1N : |lam| + Real.sqrt (1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ 4 * |lam| := by
              have h1 : (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ) ≤ 4 := by
                calc _ ≤ (4 * F * M) / Q_lev := div_le_div₀ (by positivity) hN_le hQlev_pos hmod_ge
                  _ ≤ 4 := (div_le_iff₀ hQlev_pos).mpr (by linarith only [hFM_Q])
              have h2 : Real.sqrt (1 + (N : ℝ) / ((A_lo * m' * s' : ℕ) : ℝ)) ≤ 3 := by
                calc _ ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by linarith)
                  _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              linarith
            have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
            have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
            have hT20_nn : 0 ≤ T_aux ^ (20 * δ) := Real.rpow_nonneg hT_pos.le _
            have hlogX_nn : 0 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
            have hB4_nn : 0 ≤ B_ψ ^ 4 := by positivity
            have hb0 : C_rh * M_w1 * M_ψ * (A_res + 1) * (1 + |Real.log X|) * B_ψ ≤
                C_rh * M_w1 * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hAres_add (mul_nonneg (mul_nonneg hCrh_pos.le hMw1_nn) hMψ)) hlogX_nn)
                hBψ_4 (by linarith) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCrh_pos.le hMw1_nn) hMψ) (by linarith)) hlogX_nn)
            have hb0_nn : 0 ≤ C_rh * M_w1 * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCrh_pos.le hMw1_nn) hMψ) (by linarith)) hlogX_nn) hB4_nn
            have hb1 := mul_le_mul hb0 hN_mul (Real.rpow_nonneg (by positivity) _) hb0_nn
            have hb1_nn := mul_nonneg hb0_nn (mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 64 by norm_num) hCp_pos.le) (Real.rpow_nonneg (abs_nonneg lam) (4 * δ))) hT20_nn)
            have hb2 := mul_le_mul hb1 hlogN_sq (Real.sqrt_nonneg _) hb1_nn
            have hb2_nn := mul_nonneg hb1_nn (mul_nonneg hClog_nn hT2_nn)
            have hb3 := mul_le_mul hb2 hsqL (Real.sqrt_nonneg _) hb2_nn
            have hb3_nn := mul_nonneg hb2_nn (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2 * C_p)) hT2_nn) (Real.sqrt_nonneg (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))))
            have hb4 := mul_le_mul hb3 hsqA (Real.sqrt_nonneg _) hb3_nn
            have hb4_nn := mul_nonneg hb3_nn (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C_cs) hT2_nn) hKΦ) hKW) (Real.sqrt_nonneg (A_c * (F * M))))
            exact mul_le_mul hb4 h1N (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hb4_nn
          refine (Finset.sum_le_sum fun p _ => hper p).trans ?_
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          have hT22 : T_aux ^ (δ / 2) * T_aux ^ (20 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (24 * δ) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
            exact hT_mono (by positivity) (by linarith)
          have hconst_le : 2 * Real.sqrt 2 * Real.sqrt C_p * 2 * (64 * C_p) * Real.sqrt (2 * C_p) * 4 ≤ 5000 * C_p ^ 2 := by
            have hsq : Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p = 2 * C_p := by
              rw [Real.sqrt_mul (by norm_num),
                show Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt C_p) * Real.sqrt C_p =
                  (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt C_p * Real.sqrt C_p) by ring,
                Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hCp_pos.le]
            calc 2 * Real.sqrt 2 * Real.sqrt C_p * 2 * (64 * C_p) * Real.sqrt (2 * C_p) * 4
                = 1024 * C_p * (Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p) := by ring
              _ = 2048 * C_p ^ 2 := by rw [hsq]; ring
              _ ≤ 5000 * C_p ^ 2 := by nlinarith only [hCp1]
          have hClog_nn : 0 ≤ C_log := Real.sqrt_nonneg _
          have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
          have hT20_nn : 0 ≤ T_aux ^ (20 * δ) := Real.rpow_nonneg hT_pos.le _
          have hlogX_nn : 0 ≤ 1 + |Real.log X| := by linarith [abs_nonneg (Real.log X)]
          have hB4_nn : 0 ≤ B_ψ ^ 4 := by positivity
          have hright_nn : 0 ≤ C_rh * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
              (64 * C_p * |lam| ^ (4 * δ) * T_aux ^ (20 * δ)) * (C_log * T_aux ^ (δ / 2)) *
              (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
              (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * (4 * |lam|) :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              hCrh_pos.le hMψ) (by linarith)) hlogX_nn) hB4_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp_pos.le) (by linarith)) hT20_nn))
              (mul_nonneg hClog_nn hT2_nn))
              (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT2_nn) (Real.sqrt_nonneg _)))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT2_nn) hKΦ) hKW) (Real.sqrt_nonneg _)))
              (mul_nonneg (by norm_num) (abs_nonneg _))
          have hrew : (P_set.card : ℝ) * (C_rh * M_w1 * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
                (64 * C_p * |lam| ^ (4 * δ) * T_aux ^ (20 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * (4 * |lam|)) =
              ((P_set.card : ℝ) * M_w1) * (C_rh * M_ψ * (2 * A_res) * (1 + |Real.log X|) * B_ψ ^ 4 *
                (64 * C_p * |lam| ^ (4 * δ) * T_aux ^ (20 * δ)) * (C_log * T_aux ^ (δ / 2)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_cs * T_aux ^ (δ / 2) * KΦ * KW * Real.sqrt (A_c * (F * M))) * (4 * |lam|)) := by ring
          rw [hrew]
          calc _ ≤ (2 * Real.sqrt 2 * Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt P_need * M_wa) * _ :=
                mul_le_mul_of_nonneg_right hcard_Mw1 hright_nn
            _ = (2 * Real.sqrt 2 * Real.sqrt C_p * 2 * (64 * C_p) * Real.sqrt (2 * C_p) * 4) *
                  (C_rh * A_res * Real.sqrt C_cs * C_log) *
                  (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ)) *
                  (T_aux ^ (δ / 2) * T_aux ^ (20 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                  (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam|) := by ring
            _ ≤ (5000 * C_p ^ 2) * (C_rh * A_res * Real.sqrt C_cs * C_log) *
                  (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ)) * T_aux ^ (24 * δ) *
                  (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam|) := by
                have hfac1 : 0 ≤ C_rh * A_res * Real.sqrt C_cs * C_log :=
                  mul_nonneg (mul_nonneg (mul_nonneg hCrh_pos.le hAres_pos.le) (Real.sqrt_nonneg _)) hClog_nn
                have hfac2 : 0 ≤ M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMwa hMψ) hKΦ) hKW) hlogX_nn) hB4_nn) (by linarith)
                have hfac3 : 0 ≤ T_aux ^ (δ / 2) * T_aux ^ (20 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT2_nn hT20_nn) hT2_nn) hT2_nn) hT2_nn
                have htail : 0 ≤ Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam| :=
                  mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (abs_nonneg _)
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hfac1) hfac2) hT22 hfac3
                    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_p)) hfac1) hfac2)) htail
            _ = _ := by dsimp only [Pre]; ring
        -- Branch Exc (High-Osc, Watt 2D + N=4 IBP!)
        have hE_b : ‖∑ ap ∈ AP.attach,
              let r_ap := if isB1 then ap.1.1 * (ap.1.2 * m₀) else ap.1.1 * m₀
              let s_ap := if isB1 then 1 else ap.1.2
              let h_ap := if isB1 then ap.1.2 * h₁ else h₁
              haveI : NeZero (r_ap * s_ap) := hnz ap.1 ap.2
              let Pa := P_res ap.1 ap.2
              let _ := Pa.mΩ
              (if isB1 then W_b1 ap.1.1 ap.1.2 else W_b2 ap.1.1 ap.1.2) *
                ∫ i, r7SpectralIntegral X φ (Pa.K i) *
                  (conj (packet Pa.B {h_ap} (fun _ => 1) 0 i) * packet Pa.B' (Finset.Icc 1 N) cR 0 i) ∂Pa.μ_exc 0‖ ≤
            (100 * C_w2 * C_e4 * A_res * C_p ^ 3) * Pre *
              ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) := by
          have hw := hexc_w2 (M_w := M_w1) (K_fac := K_fac) (W_ap := fun a p => if isB1 then W_b1 a p else W_b2 a p) isB1
            hε hm₀ hh₁ hAlo hP₀_ge2 hX hMw1_nn hKfac_nn hF hM hKΦ hKW
            hA_rng hP_rng (fun a ha p hp => hW_bd_both isB1 a ha p hp)
            h4F hFM_Q hcube hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hφ_sm hφ_supp P_res
            (fun ap hap => by
              have := hnz ap hap
              have hk := hexc_k4 (P_res ap hap) hX hX1 hMψ hBψ hlam1 hAres_pos.le hψ hsupp hψ_4
              filter_upwards [hk] with i hi
              refine hi.trans_eq ?_; dsimp only [K_fac]; ring)
          set Y_R : ℝ := min Y_tot (Q_lev / F)
          set Y_L : ℝ := Y_tot / Y_R
          set h_eff : ℝ := if isB1 then 2 * (P₀ : ℝ) * (h₁ : ℝ) else (h₁ : ℝ)
          have hYL_le : Y_L ≤ Y_L_w := scs_div_min_le_max (le_max_left _ _) (by dsimp only [Q_w]; positivity) hQw_le (by linarith)
          have hheff_le : h_eff ≤ 2 * (P₀ : ℝ) * (h₁ : ℝ) := by
            cases isB1 <;> simp only [h_eff, Bool.false_eq_true, ↓reduceIte]
            · have hP0_R : (2 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀_ge2
              have : (1 : ℝ) ≤ 2 * (P₀ : ℝ) := by linarith
              nlinarith only [this, show (0 : ℝ) ≤ (h₁ : ℝ) by positivity]
            · exact le_rfl
          have hMw1_sqP : M_w1 * Real.sqrt (P_set.card : ℝ) ≤ 2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa := by
            have heq : M_w1 * Real.sqrt (P_set.card : ℝ) =
                2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ)) * M_wa := by
              dsimp only [M_w1]
              have hsq : Real.sqrt (P_set.card : ℝ) * Real.sqrt (P_set.card : ℝ) = (P_set.card : ℝ) :=
                Real.mul_self_sqrt hPcard_pos.le
              have hsq_ne : Real.sqrt (P_set.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hPcard_pos).ne'
              have hdiv : (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ) =
                  Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ) := by
                calc (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ)
                    = Real.sqrt (P₀ : ℝ) / (Real.sqrt (P_set.card : ℝ) * Real.sqrt (P_set.card : ℝ)) *
                        Real.sqrt (P_set.card : ℝ) := by rw [hsq]
                  _ = Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ) := by rw [← div_div, div_mul_cancel₀ _ hsq_ne]
              calc 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * M_wa * Real.sqrt (P_set.card : ℝ)
                  = 2 * Real.sqrt 2 * ((Real.sqrt (P₀ : ℝ) / (P_set.card : ℝ)) * Real.sqrt (P_set.card : ℝ)) * M_wa := by ring
                _ = 2 * Real.sqrt 2 * (Real.sqrt (P₀ : ℝ) / Real.sqrt (P_set.card : ℝ)) * M_wa := by rw [hdiv]
            rw [heq]
            calc _ ≤ 2 * Real.sqrt 2 * (C_p * T_aux ^ δ) * M_wa := by gcongr
              _ = _ := by ring
          have hsqL : Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) ≤
              Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
            have h1 : (Y_L * h_eff) ^ (1 / 2 + δ) ≤ (2 * C_p * T_aux ^ δ) * (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
              calc (Y_L * h_eff) ^ (1 / 2 + δ)
                  ≤ (Y_L_w * (2 * (P₀ : ℝ) * (h₁ : ℝ))) ^ (1 / 2 + δ) :=
                    Real.rpow_le_rpow (by dsimp only [Y_L, Y_R, h_eff]; positivity)
                      (mul_le_mul hYL_le hheff_le (by dsimp only [h_eff]; positivity) (by dsimp only [Y_L_w]; positivity)) (by positivity)
                _ = (2 * (P₀ : ℝ)) ^ (1 / 2 + δ) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                    have hYLw_nn : 0 ≤ Y_L_w := le_trans zero_le_one (le_max_left _ _)
                    rw [show Y_L_w * (2 * (P₀ : ℝ) * (h₁ : ℝ)) = (2 * (P₀ : ℝ)) * (Y_L_w * (h₁ : ℝ)) by ring,
                      Real.mul_rpow (by positivity) (mul_nonneg hYLw_nn (Nat.cast_nonneg _))]
                _ ≤ (2 * C_p * T_aux ^ δ * P_need ^ (1 / 2 + δ)) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                    mul_le_mul_of_nonneg_right h2P0_pow (by positivity)
                _ = (2 * C_p * T_aux ^ δ) * (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ) := by
                    have hP_nn : 0 ≤ P_need := le_trans zero_le_one (le_max_left _ _)
                    have hYLw_nn : 0 ≤ Y_L_w := le_trans zero_le_one (le_max_left _ _)
                    have h1' : (P_need * (Y_L_w * (h₁ : ℝ))) ^ (1 / 2 + δ) =
                        P_need ^ (1 / 2 + δ) * (Y_L_w * (h₁ : ℝ)) ^ (1 / 2 + δ) :=
                      Real.mul_rpow hP_nn (mul_nonneg hYLw_nn (Nat.cast_nonneg _))
                    rw [show Y_L_w * P_need * (h₁ : ℝ) = P_need * (Y_L_w * (h₁ : ℝ)) by ring, h1']; ring
            have hge1 : 1 ≤ 2 * C_p * T_aux ^ δ := by
              have hTd1 : 1 ≤ T_aux ^ δ := Real.one_le_rpow (by linarith only [hT_ge16]) hδ.le
              nlinarith only [hCp1, hTd1]
            calc Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ))
                ≤ Real.sqrt ((2 * C_p * T_aux ^ δ) * (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) :=
                  Real.sqrt_le_sqrt (by nlinarith only [h1, hge1, (Nat.cast_nonneg (α := ℝ) A_set.card : 0 ≤ A_c)])
              _ = Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          have hsqQ : Real.sqrt (Q_lev * F * M) ≤ Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M) := by
            calc Real.sqrt (Q_lev * F * M) ≤ Real.sqrt ((C_p * T_aux ^ δ) * (Q_w * F * M)) :=
                  Real.sqrt_le_sqrt (by
                    calc Q_lev * F * M ≤ (C_p * Q_w * T_aux ^ δ) * F * M := by gcongr
                      _ = (C_p * T_aux ^ δ) * (Q_w * F * M) := by ring)
              _ = Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M) := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCp_pos.le,
                    Real.sqrt_eq_rpow (T_aux ^ δ), ← Real.rpow_mul hT_pos.le, show δ * (1 / 2 : ℝ) = δ / 2 by ring]
          have hT10 : T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) ≤ T_aux ^ (24 * δ) := by
            rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
            exact hT_mono (by positivity) (by linarith)
          refine hw.trans ?_
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          have hrew1 : C_w2 * M_w1 * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                (Real.sqrt (P_set.card : ℝ) * Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ))) * Real.sqrt (Q_lev * F * M) =
              C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) * Real.sqrt (Q_lev * F * M) := by ring
          rw [hrew1]
          have hstep : C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW * Q_lev ^ (2 * δ) *
                Real.sqrt (A_c + (Y_L * h_eff) ^ (1 / 2 + δ)) * Real.sqrt (Q_lev * F * M) ≤
              C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW * (4 * C_p * T_aux ^ (8 * δ)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M)) := by
            have hTd_nn : 0 ≤ T_aux ^ δ := Real.rpow_nonneg hT_pos.le _
            have hT8_nn : 0 ≤ T_aux ^ (8 * δ) := Real.rpow_nonneg hT_pos.le _
            have hT2_nn : 0 ≤ T_aux ^ (δ / 2) := Real.rpow_nonneg hT_pos.le _
            have ha1 : C_w2 * (M_w1 * Real.sqrt (P_set.card : ℝ)) * K_fac * KΦ * KW ≤
                C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hMw1_sqP hCw2_pos.le) hKfac_nn) hKΦ) hKW
            have ha1_nn : 0 ≤ C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCw2_pos.le
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hCp_pos.le) hTd_nn) hMwa))
                hKfac_nn) hKΦ) hKW
            have ha2 := mul_le_mul ha1 hQlev_2d (Real.rpow_nonneg hQlev_pos.le _) ha1_nn
            have ha2_nn := mul_nonneg ha1_nn (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hCp_pos.le) hT8_nn)
            have ha3 := mul_le_mul ha2 hsqL (Real.sqrt_nonneg _) ha2_nn
            have ha3_nn := mul_nonneg ha2_nn (mul_nonneg (mul_nonneg (Real.sqrt_nonneg (2 * C_p)) hT2_nn) (Real.sqrt_nonneg (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))))
            exact mul_le_mul ha3 hsqQ (Real.sqrt_nonneg _) ha3_nn
          refine hstep.trans ?_
          have hsqCp : Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p = 2 * C_p := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt C_p) * Real.sqrt C_p =
                (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt C_p * Real.sqrt C_p) by ring,
              Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hCp_pos.le]
          have hrew2 : C_w2 * (2 * Real.sqrt 2 * C_p * T_aux ^ δ * M_wa) * K_fac * KΦ * KW * (4 * C_p * T_aux ^ (8 * δ)) *
                (Real.sqrt (2 * C_p) * T_aux ^ (δ / 2) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ))) *
                (Real.sqrt C_p * T_aux ^ (δ / 2) * Real.sqrt (Q_w * F * M)) =
              (8 * C_w2 * C_e4 * A_res * C_p ^ 2 * (Real.sqrt 2 * Real.sqrt (2 * C_p) * Real.sqrt C_p)) *
                (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) *
                (T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2)) *
                ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) := by
            dsimp only [K_fac]; ring
          rw [hrew2, hsqCp]
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pow_nonneg (abs_nonneg _) 4)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
          dsimp only [Pre]
          have hC100_nn : 0 ≤ 100 * C_w2 * C_e4 * A_res * C_p ^ 3 := by positivity
          have h16 : 8 * C_w2 * C_e4 * A_res * C_p ^ 2 * (2 * C_p) ≤ 100 * C_w2 * C_e4 * A_res * C_p ^ 3 := by
            have h1 : 8 * C_w2 * C_e4 * A_res * C_p ^ 2 * (2 * C_p) = 16 * (C_w2 * C_e4 * A_res * C_p ^ 3) := by ring
            have h2 : 100 * C_w2 * C_e4 * A_res * C_p ^ 3 = 100 * (C_w2 * C_e4 * A_res * C_p ^ 3) := by ring
            have hpos : 0 ≤ C_w2 * C_e4 * A_res * C_p ^ 3 := by positivity
            linarith only [h1, h2, hpos]
          have hM_nn : 0 ≤ M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMwa hMψ) hKΦ) hKW) (by linarith [abs_nonneg (Real.log X)])) (by positivity)
          have hTprod_nn : 0 ≤ T_aux ^ δ * T_aux ^ (8 * δ) * T_aux ^ (δ / 2) * T_aux ^ (δ / 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg hT_pos.le _))
              (Real.rpow_nonneg hT_pos.le _)) (Real.rpow_nonneg hT_pos.le _)
          calc _ ≤ (100 * C_w2 * C_e4 * A_res * C_p ^ 3) * (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) * T_aux ^ (24 * δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h16 hM_nn) hT10 hTprod_nn (mul_nonneg hC100_nn hM_nn)
            _ ≤ (100 * C_w2 * C_e4 * A_res * C_p ^ 3) * (M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4) *
                  (|lam| ^ (4 * δ) * T_aux ^ (24 * δ)) :=
                mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg hT_pos.le _) hlam_4d)
                  (mul_nonneg hC100_nn hM_nn)
            _ = _ := by ring
        -- Combine Branch Reg + Exc into `(C_base / 2) * Pre * B_pa`!
        have hClog_nn' : 0 ≤ C_log := Real.sqrt_nonneg _
        have hCsum_nn : 0 ≤ C_rh + C_np * C_e4 + C_w2 * C_e4 := by
          have h1 : 0 ≤ C_np * C_e4 := mul_nonneg hCnp_pos.le hCe4_pos.le
          have h2 : 0 ≤ C_w2 * C_e4 := mul_nonneg hCw2_pos.le hCe4_pos.le
          linarith only [hCrh_pos, h1, h2]
        have hcs1_nn : 0 ≤ Real.sqrt C_cs + 1 := add_nonneg (Real.sqrt_nonneg _) zero_le_one
        have hcl1_nn : 0 ≤ C_log + 1 := add_nonneg hClog_nn' zero_le_one
        have hcRb : 5000 * C_rh * A_res * Real.sqrt C_cs * C_log * C_p ^ 2 ≤ C_base / 2 := by
          dsimp only [C_base]
          have h1 : 5000 * C_rh ≤ (10 ^ 5 / 2) * (C_rh + C_np * C_e4 + C_w2 * C_e4) := by
            linarith only [hCrh_pos, mul_pos hCnp_pos hCe4_pos, mul_pos hCw2_pos hCe4_pos]
          have h2 : Real.sqrt C_cs ≤ Real.sqrt C_cs + 1 := le_add_of_nonneg_right zero_le_one
          have h3 : C_log ≤ C_log + 1 := le_add_of_nonneg_right zero_le_one
          have h4 : C_p ^ 2 ≤ C_p ^ 3 := by nlinarith only [hCp1]
          have hm0 := mul_le_mul_of_nonneg_right h1 hAres_pos.le
          have hm1 := mul_le_mul hm0 h2 (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le)
          have hm2 := mul_le_mul hm1 h3 hClog_nn' (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) hcs1_nn)
          have hm3 := mul_le_mul hm2 h4 (sq_nonneg C_p) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) hcs1_nn) hcl1_nn)
          exact hm3.trans_eq (by ring)
        have hcEb : 100 * C_w2 * C_e4 * A_res * C_p ^ 3 ≤ C_base / 2 := by
          dsimp only [C_base]
          have h1 : 100 * (C_w2 * C_e4) ≤ (10 ^ 5 / 2) * (C_rh + C_np * C_e4 + C_w2 * C_e4) := by
            linarith only [hCrh_pos, mul_pos hCnp_pos hCe4_pos, mul_pos hCw2_pos hCe4_pos]
          have h2 : 1 ≤ (Real.sqrt C_cs + 1) * (C_log + 1) :=
            one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (le_add_of_nonneg_left hClog_nn')
          have hm0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hAres_pos.le) (pow_nonneg hCp_pos.le 3)
          calc 100 * C_w2 * C_e4 * A_res * C_p ^ 3
              = 100 * (C_w2 * C_e4) * A_res * C_p ^ 3 := by ring
            _ ≤ (10 ^ 5 / 2) * (C_rh + C_np * C_e4 + C_w2 * C_e4) * A_res * C_p ^ 3 := hm0
            _ ≤ ((10 ^ 5 / 2) * (C_rh + C_np * C_e4 + C_w2 * C_e4) * A_res * C_p ^ 3) * ((Real.sqrt C_cs + 1) * (C_log + 1)) :=
                le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsum_nn) hAres_pos.le) (pow_nonneg hCp_pos.le 3)) h2
            _ = _ := by ring
        refine hsp.trans ?_
        rw [hH0_b, zero_add]
        have htR := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcRb hPre_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg P_need) (Real.sqrt_nonneg (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)))) (Real.sqrt_nonneg (A_c * (F * M)))) (abs_nonneg lam))
        have htE := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcEb hPre_nn)
          (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pow_nonneg (abs_nonneg lam) 4)) (Real.sqrt_nonneg (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)))) (Real.sqrt_nonneg (Q_w * F * M)))
        calc _ ≤ (C_base / 2) * Pre * (Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) * |lam|) +
                (C_base / 2) * Pre * ((1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) * Real.sqrt (Q_w * F * M)) :=
              by exact add_le_add (hR_b.trans htR) (hE_b.trans htE)
          _ = (C_base / 2) * Pre * B_pa := by dsimp only [B_pa]; ring
      rw [scs_canon_bilin_prime_split hm₀ hh₁ hX hA_pos hP_prime hφ_supp (fun a ha => (hSa a ha).2)]
      refine (norm_add_le _ _).trans ?_
      have h1 := hbranch true
      have h2 := hbranch false
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      linarith only [h1, h2]
  have hmin := le_min hle_min.1 hle_min.2
  rw [← mul_min_of_nonneg _ _ (mul_nonneg (by positivity) hPre_nn)] at hmin
  exact hmin.trans_eq (by dsimp only [Pre]; ring)

/-- **Public Master High-Oscillation Bilinear Bound (`ε = -1`, `1 ≤ B_ψ ≤ |lam|`, arbitrary `1 ≤ F`, `1 ≤ M`)**:
takes `min(No-Prime-Avg, Prime-Avg+Watt)` automatically in terms of `F_min = min F M`, `M_max = max F M`! -/
theorem scs_canon_bilin_high_osc_le {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10) :
    let m : ℕ := Nat.ceil (3 / δ) + 2
    ∃ C_hi : ℝ, 0 < C_hi ∧
      ∀ {A_set : Finset ℕ} {m₀ h₁ A_lo : ℕ} {X M_wa M_ψ B_ψ lam F M KΦ KW : ℝ}
        {Φ W ψ : ℝ → ℂ} {W_a : ℕ → ℂ},
        0 < m₀ → 0 < h₁ → 1 ≤ A_lo →
        0 < X → X ≤ Real.exp (-8) → 0 ≤ M_wa → 0 ≤ M_ψ → 1 ≤ B_ψ → B_ψ ≤ |lam| →
        1 ≤ F → 1 ≤ M → 0 ≤ KΦ → 0 ≤ KW →
        (∀ a ∈ A_set, A_lo ≤ a ∧ a ≤ 2 * A_lo) →
        (∀ a ∈ A_set, ‖W_a a‖ ≤ M_wa) →
        ContDiff ℝ 4 Φ → (∀ x ∉ Set.Icc (F / 2) (2 * F), Φ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ KΦ * F ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W → (∀ x ∉ Set.Icc (M / 2) (2 * M), W x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W x‖ ≤ KW * M ^ (-(k : ℤ))) →
        ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-8 : ℝ) 8 →
        (∀ k ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8, ‖iteratedDeriv k ψ u‖ ≤ M_ψ * B_ψ ^ k) →
        let φ : ℝ → ℂ := fun u => ψ u * Complex.exp (Complex.I * ((-(lam * Real.exp u) : ℝ) : ℂ))
        let Q₀ : ℝ := ((A_lo * m₀ : ℕ) : ℝ)
        let A_c : ℝ := (A_set.card : ℝ)
        let F_min : ℝ := min F M
        let M_max : ℝ := max F M
        let T_aux : ℝ := max 16 (Q₀ * F * M)
        let Y_tot : ℝ := max 1 ((4 * Real.pi / X) ^ 2)
        let P_need : ℝ := max 1 (max (4 * F_min / Q₀) (max (F * M / Q₀) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q₀)))
        let Q_w : ℝ := Q₀ * P_need
        let Y_L_w : ℝ := max 1 (Y_tot * F_min / Q_w)
        let B_np : ℝ :=
          Real.sqrt (A_c + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_c * (F * M)) *
            (|lam| + Real.sqrt (1 + F * M / Q₀)) +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (1 + F * M / Q₀) * (F * M))
        let B_pa : ℝ :=
          Real.sqrt P_need * Real.sqrt (A_c + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (A_c * (F * M)) * |lam| +
          (1 / |lam| ^ 4) * Real.sqrt (A_c + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
            Real.sqrt (Q_w * F * M)
        ‖scsCanonBilin A_set m₀ 1 h₁ (-1) X Φ W F M W_a φ‖ ≤
          C_hi * M_wa * M_ψ * KΦ * KW * (1 + |Real.log X|) * B_ψ ^ 4 * |lam| ^ (4 * δ) * T_aux ^ (24 * δ) *
            min B_np B_pa := by
  intro m
  obtain ⟨C_hi, hChi_pos, hord⟩ := scs_canon_bilin_high_osc_ordered hδ hδ10
  refine ⟨C_hi, hChi_pos, ?_⟩
  intro A_set m₀ h₁ A_lo X M_wa M_ψ B_ψ lam F M KΦ KW Φ W ψ W_a
    hm₀ hh₁ hAlo hX hX8 hMwa hMψ hBψ hBlam hF hM hKΦ hKW hA_rng hWa
    hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hψ hsupp hψ_bd
    φ Q₀ A_c F_min M_max T_aux Y_tot P_need Q_w Y_L_w B_np B_pa
  rcases le_total F M with hFM | hMF
  · have hmin : min F M = F := min_eq_left hFM
    have hmax : max F M = M := max_eq_right hFM
    have hbd := hord hm₀ hh₁ hAlo hX hX8 hMwa hMψ hBψ hBlam hF hFM hKΦ hKW hA_rng hWa
      hΦ_sm hΦ_supp hΦ_bd hW_sm hW_supp hW_bd hψ hsupp hψ_bd
    dsimp only [φ, Q₀, A_c, F_min, M_max, T_aux, Y_tot, P_need, Q_w, Y_L_w, B_np, B_pa]
    rw [hmin, hmax]
    exact hbd
  · have hmin : min F M = M := min_eq_right hMF
    have hmax : max F M = F := max_eq_left hMF
    rw [scsCanonBilin_symm hF hM hΦ_supp hW_supp]
    have hbd := hord hm₀ hh₁ hAlo hX hX8 hMwa hMψ hBψ hBlam hM hMF hKW hKΦ hA_rng hWa
      hW_sm hW_supp hW_bd hΦ_sm hΦ_supp hΦ_bd hψ hsupp hψ_bd
    refine hbd.trans_eq ?_
    dsimp only [φ, Q₀, A_c, F_min, M_max, T_aux, Y_tot, P_need, Q_w, Y_L_w, B_np, B_pa]
    rw [hmin, hmax]
    have h1 : M * F = F * M := mul_comm M F
    have h2 : ((A_lo * m₀ : ℕ) : ℝ) * M * F = ((A_lo * m₀ : ℕ) : ℝ) * F * M := by ring
    have h3 : C_hi * M_wa * M_ψ * KW * KΦ = C_hi * M_wa * M_ψ * KΦ * KW := by ring
    have h4 : ∀ p : ℝ, ((A_lo * m₀ : ℕ) : ℝ) * p * M * F = ((A_lo * m₀ : ℕ) : ℝ) * p * F * M := fun p => by ring
    rw [h3, h2, h1, h4]

end Bfi47Scs
