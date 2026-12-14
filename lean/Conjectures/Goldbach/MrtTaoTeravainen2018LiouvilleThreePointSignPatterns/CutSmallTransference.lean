import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceMajorant
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceCube

/-!
# CutSmall3 Transference and Theorem 3.2 Comparison Assembly

Pure Mathlib module (zero `Main`, zero `P792`) connecting `Comparison3Prop` to:
- `GtNuLinearForms4Prop` (definitionally identical to `GreenTao.gtNu_linear_forms 4 (by omega)`),
- `U3InverseBohrProp` / `U3InverseBohrSharpProp` (matching `U3InverseBohr.u3_inverse_bohr`),
- `LambdaQU3SmallProp` (verbatim type of `GrhRoughModelU3.lambdaQ_U3_gowers_small`),
- `LambdaSubLambdaQOrthogProp` (matching `OneStepReduction.lambda_sub_lambdaQ_orthog_locQuad`).

Main exports in `namespace MrtTt2018`:
- `dyadicPrimeSupply_proved : DyadicPrimeSupplyProp` (from `CutSmallTransferenceBase`),
- `denseModel3_proved : DenseModel3Prop` (from `CutSmallTransferenceDenseModel`),
- `comparison_of_cutSmall3` (from `CutSmallTransferenceChangeVar`),
- `cutSmall3_of_inputs`, `comparison3_of_inputs`, `comparison3_of_inputs_sharp`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

/-- Exact type of `GrhRoughModelU3.lambdaQ_U3_gowers_small` (definitionally equal by `rfl`). -/
def LambdaQU3SmallProp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ → ℕ,
    ∀ (w b H : ℕ), 2 ≤ w → Nat.Coprime b (primorial w) → H₀ w ≤ H →
      u3GowersPow8 H (fun n => lambdaQW (roughQ H) w b n - 1) ≤
        C * ((w : ℝ)⁻¹ + Real.exp (-c * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)))

/-- Orthogonality of `Λ - Λ_Q` along `W * h + b` (`h ∈ [1, H]`) to regular Bohr-localized
locally quadratic phases (matching `OneStepReduction`). -/
def LambdaSubLambdaQOrthogProp : Prop :=
  ∀ (w : ℕ), 2 ≤ w →
    ∀ (M d : ℕ), 5 ≤ M →
      ∀ (ρ_min κ_min ε : ℝ), 0 < ρ_min → 0 < κ_min → κ_min ≤ 1 → 0 < ε →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ (H P : ℕ) [NeZero P], H₀ ≤ H → P.Prime → M * H < P → P ≤ 2 * M * H →
            ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
              ∀ (S : Finset (ZMod P)) (ρ ρ_c κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P),
                S.card ≤ d → ρ_min ≤ ρ → ρ ≤ 1 / 50 →
                ρ_min ≤ ρ_c → κ_min ≤ κ → κ ≤ 1 → ρ_c * (1 + κ) ≤ 2 * ρ →
                IsRegularBohr S (ρ_c * κ) → IsLocQuad S ρ φ →
                ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
                  ((ArithmeticFunction.vonMangoldt (primorialW w * h + b) -
                    lambdaQ (roughQ H) (primorialW w * h + b) : ℝ) : ℂ) *
                  (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) *
                  eR (φ ((h : ZMod P) - t))‖ ≤ ε

set_option maxHeartbeats 800000 in
/-- Main CutSmall3 transference theorem: given the 4-linear forms condition for the Selberg
majorant (`hGtLF`), the Bohr `U^3` inverse theorem (`hU3Inv`), `U^3` smallness of the rough
model (`hLambdaQU3`), and orthogonality of `Λ - Λ_Q` to Bohr-localized locally quadratic
phases (`hOrthog`), the W-tricked von Mangoldt discrepancy satisfies `CutSmall3`. -/
theorem cutSmall3_of_inputs
    (hGtLF : GtNuLinearForms4Prop)
    (hU3Inv : U3InverseBohrProp)
    (hLambdaQU3 : LambdaQU3SmallProp)
    (hOrthog : LambdaSubLambdaQOrthogProp) :
    ∀ η : ℝ, 0 < η → ∀ M : ℕ, 5 ≤ M →
      ∃ w : ℕ, 2 ≤ w ∧
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧
          ∀ H : ℕ, H₀ ≤ H →
            ∀ (P : ℕ) [NeZero P], P.Prime → M * H < P → P ≤ 2 * M * H →
              ∀ b : ℕ, b < primorialW w → Nat.Coprime b (primorialW w) →
                CutSmall3 P (wTrickedDiffOnZMod w b H P) η := by
  intro η hη M hM5
  set C0 : ℝ := 8 * (gtExpo4 : ℝ)
  have hC0_ge1 : 1 ≤ C0 := by dsimp only [C0, gtExpo4]; norm_num
  have hC0_pos : 0 < C0 := by linarith
  set δ₀ : ℝ := η / (2 * C0)
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨d, ρ_min, κ_min, c_inv, P_inv, hρ_min, hκ_min, hκ_min1, hc_inv, hInv⟩ := hU3Inv δ₀ hδ₀
  set ε₀ : ℝ := min (κ_min / (600 * ((d : ℝ) + 1))) (κ_min * c_inv / (28800 * ((d : ℝ) + 1) * C0))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  set α_B : ℝ := min 1 (ε₀ * ρ_min / 2)
  have hα_B_pos : 0 < α_B := lt_min zero_lt_one (by positivity)
  have hα_B_le1 : α_B ≤ 1 := min_le_left _ _
  set B_inv : ℝ := (α_B ^ d)⁻¹
  have hB_inv_pos : 0 < B_inv := inv_pos.mpr (pow_pos hα_B_pos d)
  set ε_tr : ℝ := min (min (η / 2) 1) (c_inv / (1024 * B_inv ^ 3))
  have hε_tr_pos : 0 < ε_tr := lt_min (lt_min (by linarith) zero_lt_one) (by positivity)
  obtain ⟨w_dm, hw_dm, hDM⟩ := primeDenseModel_of_gtNuLinearForms4 hGtLF ε_tr hε_tr_pos
  obtain ⟨c_Q, hc_Q, C_Q, hC_Q, H_Q, hU3Q⟩ := hLambdaQU3
  set τ_Q : ℝ := min 1 ((c_inv / (128 * B_inv ^ 3)) ^ (8 : ℕ))
  have hτ_Q_pos : 0 < τ_Q := lt_min zero_lt_one (by positivity)
  set w : ℕ := max w_dm (Nat.ceil (2 * C_Q / τ_Q) + 2)
  have hw2 : 2 ≤ w := le_trans hw_dm (le_max_left _ _)
  obtain ⟨P_dm, _, hDMw⟩ := hDM w (le_max_left _ _)
  obtain ⟨H_orth, hH_orth, hOrth⟩ := hOrthog w hw2 M d hM5 ρ_min κ_min (c_inv / 8)
    hρ_min hκ_min hκ_min1 (by linarith)
  set L_Q : ℝ := (max 1 (Real.log (2 * C_Q / τ_Q) / c_Q + 1)) ^ (10 : ℕ)
  set H_exp : ℕ := ⌈Real.exp L_Q⌉₊ + 1
  set H₀ : ℕ := max (max H_orth (H_Q w)) (max (max P_dm P_inv) (max H_exp 5))
  refine ⟨w, hw2, H₀, le_trans hH_orth (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun H hH P _ hPp hP_lo hP_hi b hb hbcop => ?_⟩
  set W : ℕ := primorialW w
  have hH_orth' : H_orth ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hH_Q' : H_Q w ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH1 : 1 ≤ H := le_trans hH_orth hH_orth'
  have hP_dm' : P_dm ≤ P := by
    have h1 : P_dm ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) hH)
    have h2 : H < P := lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega)) hP_lo
    omega
  have hP_inv' : P_inv ≤ P := by
    have h1 : P_inv ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) hH)
    have h2 : H < P := lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega)) hP_lo
    omega
  have hHP : H < P := lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega)) hP_lo
  have h4HP : 4 * H < P := lt_of_le_of_lt (Nat.mul_le_mul_right H (by omega : 4 ≤ M)) hP_lo
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨g, hg_b, hg_cut⟩ := hDMw P hPp hP_dm' H b hH1 hHP hb hbcop
  by_contra hnot
  have hnot_g : ¬ CutSmall3 P (fun x => g x - intervalIndReal H P x) (η / 2) := by
    intro hg_small
    apply hnot
    have hrew : wTrickedDiffOnZMod w b H P =
        fun x => (wTrickedLamOnZMod w b H P x - g x) + (g x - intervalIndReal H P x) := by
      ext x; unfold wTrickedDiffOnZMod; ring
    rw [hrew, show η = η / 2 + η / 2 by ring]
    exact cutSmall3_add (cutSmall3_mono hg_cut ((min_le_left _ _).trans (min_le_left _ _))) hg_small
  unfold CutSmall3 at hnot_g
  push Not at hnot_g
  obtain ⟨u, hu, hu_gt⟩ := hnot_g
  let F1 : ZMod P → ℝ := fun x => C0⁻¹ * (g x - intervalIndReal H P x)
  have hF1_b : ∀ x, ‖(F1 x : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [F1]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hC0_pos)]
    have h1b : 0 ≤ intervalIndReal H P x ∧ intervalIndReal H P x ≤ 1 := by
      unfold intervalIndReal; split_ifs <;> norm_num
    have hsub : |g x - intervalIndReal H P x| ≤ C0 := by
      rw [abs_le]; constructor <;> linarith [(hg_b x).1, (hg_b x).2, h1b.1, h1b.2, hC0_ge1]
    exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hC0_pos.le)).trans_eq (inv_mul_cancel₀ hC0_pos.ne')
  have hF1_u3 : δ₀ ^ 8 ≤ u3Pow8C (fun x => (F1 x : ℂ)) := by
    rw [u3Pow8C_ofReal]
    have hcorr_eq : cutCorr3 P F1 u = C0⁻¹ * cutCorr3 P (fun x => g x - intervalIndReal H P x) u := by
      unfold cutCorr3; dsimp only [F1]
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_div_assoc]
    have hcorr_ge : δ₀ ≤ |cutCorr3 P F1 u| := by
      rw [hcorr_eq, abs_mul, abs_of_pos (inv_pos.mpr hC0_pos)]
      dsimp only [δ₀]
      calc η / (2 * C0) = C0⁻¹ * (η / 2) := by field_simp [hC0_pos.ne']
        _ ≤ C0⁻¹ * |cutCorr3 P (fun x => g x - intervalIndReal H P x) u| :=
            mul_le_mul_of_nonneg_left hu_gt.le (inv_nonneg.mpr hC0_pos.le)
    have h8 := cutCorr3_pow8_le_u3Pow8Real F1 u
      (fun i x => abs_le.mpr ⟨by linarith [(hu.1 i x).1], (hu.1 i x).2⟩) hu.2
    have habs8 : |cutCorr3 P F1 u| ^ 8 = (cutCorr3 P F1 u) ^ 8 := by
      rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs, ← pow_mul]
    exact (pow_le_pow_left₀ hδ₀.le hcorr_ge 8).trans (habs8.symm ▸ h8)
  obtain ⟨S, ρ, ρ_c, κ, φ, t, hSd, hρ_lo, hρ_hi, hρc_lo, hκ_lo, hκ_hi, hρ'_le, hreg, hφ, hcorr_F1⟩ :=
    hInv P hPp hP_inv' (fun x => (F1 x : ℂ)) hF1_b hF1_u3
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ_min hρ_lo
  have hρc_pos : 0 < ρ_c := lt_of_lt_of_le hρ_min hρc_lo
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ_min hκ_lo
  have hSdR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hSd
  have hε₀_s : ε₀ ≤ κ / (600 * ((S.card : ℝ) + 1)) := by
    refine (min_le_left _ _).trans ?_
    exact div_le_div₀ hκ_pos.le hκ_lo (by positivity) (by nlinarith)
  have hL_le : 600 * ((S.card : ℝ) + 1) * (ε₀ / κ) ≤ c_inv / (48 * C0) := by
    have h1 : ε₀ ≤ κ * c_inv / (28800 * ((d : ℝ) + 1) * C0) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hκ_lo hc_inv.le) (by positivity))
    have h2 : ε₀ / κ ≤ c_inv / (28800 * ((d : ℝ) + 1) * C0) := by
      rw [div_le_iff₀ hκ_pos]
      calc ε₀ ≤ κ * c_inv / (28800 * ((d : ℝ) + 1) * C0) := h1
        _ = c_inv / (28800 * ((d : ℝ) + 1) * C0) * κ := by ring
    calc 600 * ((S.card : ℝ) + 1) * (ε₀ / κ)
        ≤ 600 * ((d : ℝ) + 1) * (c_inv / (28800 * ((d : ℝ) + 1) * C0)) :=
          mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _ = c_inv / (48 * C0) := by field_simp [(by positivity : ((d : ℝ) + 1) ≠ 0), hC0_pos.ne']; ring
  set ρ' : ℝ := ρ_c * (1 + κ)
  have hB_ratio : (P : ℝ) / ((BohrSet S (ε₀ * ρ')).card : ℝ) ≤ B_inv := by
    have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity))
    have hερ'_le2 : ε₀ * ρ' ≤ 2 := by have : ρ' ≤ 2 * ρ := hρ'_le; nlinarith
    have hlow := bohrSet_card_lower_bound S (mul_pos hε₀_pos (mul_pos hρc_pos (by linarith))) hερ'_le2
    have hρ'_ge : ρ_min ≤ ρ' := by dsimp only [ρ']; nlinarith
    have hα_le : α_B ≤ ε₀ * ρ' / 2 := (min_le_right _ _).trans (by nlinarith)
    have hpow_le : α_B ^ d ≤ (ε₀ * ρ' / 2) ^ S.card :=
      (pow_le_pow_of_le_one hα_B_pos.le hα_B_le1 hSd).trans
        (pow_le_pow_left₀ hα_B_pos.le hα_le S.card)
    have hBpos : (0 : ℝ) < ((BohrSet S (ε₀ * ρ')).card : ℝ) :=
      Nat.cast_pos.mpr (bohrSet_card_pos S (by positivity))
    rw [div_le_iff₀ hBpos]
    calc (P : ℝ) = B_inv * (α_B ^ d * (P : ℝ)) := by
          dsimp only [B_inv]; field_simp [(pow_pos hα_B_pos d).ne']
      _ ≤ B_inv * ((ε₀ * ρ' / 2) ^ S.card * (P : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hPpos.le) hB_inv_pos.le
      _ ≤ B_inv * ((BohrSet S (ε₀ * ρ')).card : ℝ) :=
          mul_le_mul_of_nonneg_left hlow hB_inv_pos.le
  let corr : (ZMod P → ℝ) → ℂ := fun F =>
    (P : ℂ)⁻¹ * ∑ x : ZMod P, (F (x + t) : ℂ) * (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x)
  have hcorr_g : c_inv ≤ ‖corr (fun x => g x - intervalIndReal H P x)‖ := by
    have hscale : corr F1 = (C0⁻¹ : ℂ) * corr (fun x => g x - intervalIndReal H P x) := by
      dsimp only [corr, F1]; push_cast
      rw [← mul_assoc, mul_comm (C0⁻¹ : ℂ), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    change c_inv ≤ ‖corr F1‖ at hcorr_F1
    rw [hscale, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC0_pos] at hcorr_F1
    have h1 : C0 * c_inv ≤ ‖corr (fun x => g x - intervalIndReal H P x)‖ := by
      have hm := mul_le_mul_of_nonneg_left hcorr_F1 hC0_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC0_pos.ne', one_mul] at hm
    nlinarith
  have hcorr_diff : ‖corr (fun x => wTrickedLamOnZMod w b H P x - g x)‖ ≤ c_inv / 8 := by
    have hloc := locQuad_corr_le_of_cutSmall3 hg_cut S hρ_pos hρc_pos hκ_pos hκ_hi hρ'_le hreg
      hε₀_pos hε₀_s φ hφ t
    have hl1_fg : (∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - g x|) / (P : ℝ) ≤ 3 * C0 := by
      have havg := (abs_le.mp (abs_avg_le_of_cutSmall3 hg_cut)).2
      have havg1 : (∑ x : ZMod P, (wTrickedLamOnZMod w b H P x - g x)) / (P : ℝ) ≤ 1 :=
        havg.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hpt : ∀ x : ZMod P, |wTrickedLamOnZMod w b H P x - g x| ≤
          (wTrickedLamOnZMod w b H P x - g x) + 2 * C0 := fun x => by
        rw [abs_le]
        constructor <;> linarith [wTrickedLamOnZMod_nonneg w b H P x, (hg_b x).1, (hg_b x).2]
      calc (∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - g x|) / (P : ℝ)
          ≤ (∑ x : ZMod P, ((wTrickedLamOnZMod w b H P x - g x) + 2 * C0)) / (P : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hPpos.le
        _ = (∑ x : ZMod P, (wTrickedLamOnZMod w b H P x - g x)) / (P : ℝ) + 2 * C0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
              nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hPpos.ne']
        _ ≤ 3 * C0 := by linarith
    have ht1 : (600 * ((S.card : ℝ) + 1) * (ε₀ / κ)) *
        ((∑ x : ZMod P, |wTrickedLamOnZMod w b H P x - g x|) / (P : ℝ)) ≤ c_inv / 16 := by
      calc _ ≤ (c_inv / (48 * C0)) * (3 * C0) :=
            mul_le_mul hL_le hl1_fg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hPpos.le)
              (by positivity)
        _ = c_inv / 16 := by field_simp [hC0_pos.ne']; ring
    have ht2 : ((P : ℝ) / ((BohrSet S (ε₀ * ρ')).card : ℝ)) ^ 3 * (64 * ε_tr) ≤ c_inv / 16 := by
      calc _ ≤ B_inv ^ 3 * (64 * (c_inv / (1024 * B_inv ^ 3))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hB_ratio 3)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) (by positivity) (by positivity)
        _ = c_inv / 16 := by field_simp [hB_inv_pos.ne']; ring
    exact hloc.trans (by linarith)
  let Λ_Q_full : ZMod P → ℝ := fun x =>
    if 1 ≤ x.val ∧ x.val ≤ H then lambdaQW (roughQ H) w b x.val else 0
  let D_Q : ZMod P → ℝ := fun x => Λ_Q_full x - intervalIndReal H P x
  have hDQ_eq : D_Q = fun x =>
      if 1 ≤ x.val ∧ x.val ≤ H then lambdaQW (roughQ H) w b x.val - 1 else 0 := by
    ext x; dsimp only [D_Q, Λ_Q_full]; unfold intervalIndReal; split_ifs <;> ring
  have hDQ_u3 : u3Pow8Real D_Q ≤ τ_Q := by
    rw [hDQ_eq, u3Pow8Real_interval_eq_u3GowersPow8 h4HP (fun n => lambdaQW (roughQ H) w b n - 1)]
    have hH_div_P : ((H : ℝ) / (P : ℝ)) ^ 4 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hPpos).mpr (by exact_mod_cast hHP.le))
    have hu3_Q := hU3Q w b H hw2 hbcop hH_Q'
    have hw_term : C_Q * (w : ℝ)⁻¹ ≤ τ_Q / 2 := by
      have hw_ge : 2 * C_Q / τ_Q ≤ (w : ℝ) := by
        have h1 : Nat.ceil (2 * C_Q / τ_Q) ≤ w :=
          le_trans (by omega : Nat.ceil (2 * C_Q / τ_Q) ≤ Nat.ceil (2 * C_Q / τ_Q) + 2)
            (le_max_right _ _)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      rw [← div_eq_mul_inv, div_le_iff₀ hw_pos]
      have hm := mul_le_mul_of_nonneg_left hw_ge (show 0 ≤ τ_Q / 2 by linarith)
      have hlhs : τ_Q / 2 * (2 * C_Q / τ_Q) = C_Q := by field_simp [hτ_Q_pos.ne']
      linarith
    have hexp_term : C_Q * Real.exp (-c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ τ_Q / 2 := by
      have hH_exp : H_exp ≤ H := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH))
      have hlogH_ge : L_Q ≤ Real.log (H : ℝ) := by
        have h1 : Real.exp L_Q ≤ (H : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hH_exp))
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      have h10 : max 1 (Real.log (2 * C_Q / τ_Q) / c_Q + 1) ≤ (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hlogH_ge (show (0 : ℝ) ≤ 1 / 10 by norm_num)
        dsimp only [L_Q] at h1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1; exact max_le h1.1 h1.2
      have hlog_ge : Real.log (2 * C_Q / τ_Q) ≤ c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) := by
        have h1 : Real.log (2 * C_Q / τ_Q) / c_Q ≤ (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) := by
          linarith [(le_max_right 1 _).trans h10]
        have hm := mul_le_mul_of_nonneg_left h1 hc_Q.le
        rwa [mul_div_cancel₀ _ hc_Q.ne'] at hm
      have hexp_le : Real.exp (-c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ τ_Q / (2 * C_Q) := by
        rw [show -c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) = -(c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) by ring,
          Real.exp_neg, inv_eq_one_div,
          show τ_Q / (2 * C_Q) = 1 / (2 * C_Q / τ_Q) by field_simp [hC_Q.ne', hτ_Q_pos.ne'],
          ← Real.exp_log (show 0 < 2 * C_Q / τ_Q by positivity)]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr hlog_ge)
      calc C_Q * Real.exp (-c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))
          ≤ C_Q * (τ_Q / (2 * C_Q)) := mul_le_mul_of_nonneg_left hexp_le hC_Q.le
        _ = τ_Q / 2 := by field_simp [hC_Q.ne']
    calc ((H : ℝ) / (P : ℝ)) ^ 4 * u3GowersPow8 H (fun n => lambdaQW (roughQ H) w b n - 1)
        ≤ 1 * u3GowersPow8 H (fun n => lambdaQW (roughQ H) w b n - 1) :=
          mul_le_mul_of_nonneg_right hH_div_P (u3GowersPow8_nonneg _ _)
      _ = u3GowersPow8 H (fun n => lambdaQW (roughQ H) w b n - 1) := one_mul _
      _ ≤ C_Q * ((w : ℝ)⁻¹ + Real.exp (-c_Q * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ))) := hu3_Q
      _ ≤ τ_Q := by rw [mul_add]; linarith
  have hcorr_DQ : ‖corr D_Q‖ ≤ c_inv / 8 := by
    have hloc := locQuad_corr_le_of_u3 D_Q S hρ_pos hρc_pos hκ_pos hκ_hi hρ'_le hreg
      hε₀_pos hε₀_s φ hφ t
    have hu3_rpow : (u3Pow8Real D_Q) ^ (1 / 8 : ℝ) ≤ c_inv / (128 * B_inv ^ 3) := by
      have h1 := Real.rpow_le_rpow (u3Pow8Real_nonneg D_Q)
        (hDQ_u3.trans (min_le_right _ _)) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hl1_DQ : (∑ x : ZMod P, |D_Q x|) / (P : ℝ) ≤ 3 := by
      have havg := (abs_le.mp (abs_avg_le_u3Pow8Real_rpow D_Q)).2
      have havg1 : (∑ x : ZMod P, D_Q x) / (P : ℝ) ≤ 1 := by
        refine havg.trans ?_
        have h1 := Real.rpow_le_rpow (u3Pow8Real_nonneg D_Q)
          (hDQ_u3.trans (min_le_left _ _)) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        simpa using h1
      have hpt : ∀ x : ZMod P, |D_Q x| ≤ D_Q x + 2 := fun x => by
        have hnn : 0 ≤ Λ_Q_full x := by
          dsimp only [Λ_Q_full]; split_ifs
          · unfold lambdaQW lambdaQ; split_ifs <;> positivity
          · exact le_rfl
        have h1b : intervalIndReal H P x ≤ 1 := by unfold intervalIndReal; split_ifs <;> norm_num
        dsimp only [D_Q]; rw [abs_le]; constructor <;> linarith
      calc (∑ x : ZMod P, |D_Q x|) / (P : ℝ)
          ≤ (∑ x : ZMod P, (D_Q x + 2)) / (P : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hPpos.le
        _ = (∑ x : ZMod P, D_Q x) / (P : ℝ) + 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
              nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hPpos.ne']
        _ ≤ 3 := by linarith
    have ht1 : (600 * ((S.card : ℝ) + 1) * (ε₀ / κ)) * ((∑ x : ZMod P, |D_Q x|) / (P : ℝ)) ≤ c_inv / 16 := by
      calc _ ≤ (c_inv / (48 * C0)) * 3 :=
            mul_le_mul hL_le hl1_DQ (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hPpos.le)
              (by positivity)
        _ ≤ (c_inv / 48) * 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact div_le_div_of_nonneg_left hc_inv.le (by norm_num) (by linarith)
        _ = c_inv / 16 := by ring
    have ht2 : ((P : ℝ) / ((BohrSet S (ε₀ * ρ')).card : ℝ)) ^ 3 * (8 * (u3Pow8Real D_Q) ^ (1 / 8 : ℝ)) ≤
        c_inv / 16 := by
      calc _ ≤ B_inv ^ 3 * (8 * (c_inv / (128 * B_inv ^ 3))) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hB_ratio 3)
              (mul_le_mul_of_nonneg_left hu3_rpow (by norm_num))
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (u3Pow8Real_nonneg D_Q) _)) (by positivity)
        _ = c_inv / 16 := by field_simp [hB_inv_pos.ne']; ring
    exact hloc.trans (by linarith)
  have hcorr_orth : ‖corr (fun x => wTrickedLamOnZMod w b H P x - Λ_Q_full x)‖ ≤ c_inv / 8 := by
    have ho := hOrth H P hH_orth' hPp hP_lo hP_hi b hb hbcop S ρ ρ_c κ φ t
      hSd hρ_lo hρ_hi hρc_lo hκ_lo hκ_hi hρ'_le hreg hφ
    have hrew :
        corr (fun x => wTrickedLamOnZMod w b H P x - Λ_Q_full x) =
        ((((W.totient : ℝ) / (W : ℝ)) * ((H : ℝ) / (P : ℝ)) : ℝ) : ℂ) *
          ((H : ℂ)⁻¹ * ∑ h ∈ Finset.Icc 1 H,
            ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ H) (W * h + b) : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))) := by
      dsimp only [corr]
      have hshift :
          ∑ x : ZMod P, ((wTrickedLamOnZMod w b H P (x + t) - Λ_Q_full (x + t) : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ x : ℂ) * eR (φ x) =
          ∑ y : ZMod P, ((wTrickedLamOnZMod w b H P y - Λ_Q_full y : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ (y - t) : ℂ) * eR (φ (y - t)) := by
        rw [← sum_add_right_zmod (fun y =>
          ((wTrickedLamOnZMod w b H P y - Λ_Q_full y : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ (y - t) : ℂ) * eR (φ (y - t))) t]
        exact Finset.sum_congr rfl fun _ _ => by simp only [add_sub_cancel_right]
      rw [hshift]
      have hIcc :
          ∑ y : ZMod P, ((wTrickedLamOnZMod w b H P y - Λ_Q_full y : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ (y - t) : ℂ) * eR (φ (y - t)) =
          (((W.totient : ℝ) / (W : ℝ) : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H,
            ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ H) (W * h + b) : ℝ) : ℂ) *
            (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t)) := by
        have hzero : ∀ y : ZMod P, ¬ (1 ≤ y.val ∧ y.val ≤ H) →
            ((wTrickedLamOnZMod w b H P y - Λ_Q_full y : ℝ) : ℂ) *
              (bohrCutoff S ρ_c κ (y - t) : ℂ) * eR (φ (y - t)) = 0 := fun y hy => by
          unfold wTrickedLamOnZMod; dsimp only [Λ_Q_full]; rw [ite_eq_right hy, ite_eq_right hy]; simp
        rw [← Finset.sum_subset (Finset.filter_subset (fun y : ZMod P => 1 ≤ y.val ∧ y.val ≤ H) Finset.univ)
          (fun y _ hy => hzero y (by simpa using hy)), Finset.mul_sum]
        refine Finset.sum_nbij (fun y : ZMod P => y.val)
          (fun _ hy => Finset.mem_Icc.mpr (Finset.mem_filter.mp hy).2)
          (fun _ _ _ _ h => ZMod.val_injective P h)
          (fun h hh => ⟨(h : ZMod P), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hh).2 hHP)]
            exact Finset.mem_Icc.mp hh⟩,
            ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hh).2 hHP)⟩)
          (fun y hy => ?_)
        have hyI := (Finset.mem_filter.mp hy).2
        unfold wTrickedLamOnZMod; dsimp only [Λ_Q_full]; unfold lambdaQW
        rw [ite_eq_left hyI, ite_eq_left hyI, ZMod.natCast_zmod_val]
        have hprim : primorial w = primorialW w := rfl
        rw [hprim]; dsimp only [W]
        push_cast; ring
      rw [hIcc]
      push_cast
      have hHne : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hPp.ne_zero
      field_simp [hHne, hPne]
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (by positivity))]
    have hfac_le1 : ((W.totient : ℝ) / (W : ℝ)) * ((H : ℝ) / (P : ℝ)) ≤ 1 := by
      have h1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (primorialW_pos w))).mpr (by exact_mod_cast Nat.totient_le W)
      have h2 : (H : ℝ) / (P : ℝ) ≤ 1 := (div_le_one hPpos).mpr (by exact_mod_cast hHP.le)
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul hfac_le1 ho (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsum_corr :
      corr (fun x => g x - intervalIndReal H P x) =
        corr (fun x => wTrickedLamOnZMod w b H P x - Λ_Q_full x) + corr D_Q -
        corr (fun x => wTrickedLamOnZMod w b H P x - g x) := by
    dsimp only [corr, D_Q]
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => by push_cast; ring
  rw [hsum_corr] at hcorr_g
  have htri : ‖corr (fun x => wTrickedLamOnZMod w b H P x - Λ_Q_full x) + corr D_Q -
      corr (fun x => wTrickedLamOnZMod w b H P x - g x)‖ ≤
      ‖corr (fun x => wTrickedLamOnZMod w b H P x - Λ_Q_full x)‖ + ‖corr D_Q‖ +
      ‖corr (fun x => wTrickedLamOnZMod w b H P x - g x)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Theorem 3.2 `Comparison3Prop` unconditionally deduced from the four sibling-module
inputs `(hGtLF, hU3Inv, hLambdaQU3, hOrthog)`. -/
theorem comparison3_of_inputs
    (hGtLF : GtNuLinearForms4Prop)
    (hU3Inv : U3InverseBohrProp)
    (hLambdaQU3 : LambdaQU3SmallProp)
    (hOrthog : LambdaSubLambdaQOrthogProp) :
    Comparison3Prop :=
  comparison_of_cutSmall3 (cutSmall3_of_inputs hGtLF hU3Inv hLambdaQU3 hOrthog)

/-- Sharp regular-Bohr variant of `comparison3_of_inputs`. -/
theorem comparison3_of_inputs_sharp
    (hGtLF : GtNuLinearForms4Prop)
    (hU3InvSharp : U3InverseBohrSharpProp)
    (hLambdaQU3 : LambdaQU3SmallProp)
    (hOrthog : LambdaSubLambdaQOrthogProp) :
    Comparison3Prop :=
  comparison3_of_inputs hGtLF (u3InverseBohrProp_of_sharp hU3InvSharp) hLambdaQU3 hOrthog

end

end MrtTt2018
