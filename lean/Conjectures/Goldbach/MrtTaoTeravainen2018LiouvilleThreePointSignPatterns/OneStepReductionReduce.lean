import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionEngineI
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionEngineII
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionBox
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIVaughan

/-!
# Type I Weighted-AP and Dyadic Type II Hyperbola-Box Reductions to the B-Pipeline

Pure Mathlib module proving:
- `weighted_ap_small_d_to_corr_le`: pigeonholes a weighted Type I sum over `1 ≤ r ≤ D₁` into
  `small_d_typeI_implies_corr_le`,
- `dyadic_boxes_to_corr_le`: pigeonholes a dyadic sum of hyperbola boxes into
  `hyperbola_box_to_bilMap` + `bilinear_box_implies_corr_le`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

private lemma card_Icc_log_le {a b N : ℕ} (hN : 16 ≤ N) (hb : b ≤ Nat.log 2 N) :
    ((Icc a b).card : ℝ) ≤ 3 * Real.log (N : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4); rwa [Real.log_exp] at h
  have hpow : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlog_nat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ)) hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    have h2 : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith only [h, h2]
  have hc : ((Icc a b).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : b + 1 - a ≤ Nat.log 2 N + 1)
  linarith

set_option maxHeartbeats 600000 in
/-- Pigeonholes a weighted small-`d` Type I sum over `r ∈ [1, D₁]` into a single progression
and invokes `small_d_typeI_implies_corr_le`. -/
theorem weighted_ap_small_d_to_corr_le {P H M d W b : ℕ} [NeZero P]
    (hPp : P.Prime) (hH : 16 ≤ H) (hM : 5 ≤ M) (hP_lo : M * H < P) (hP_hi : P ≤ 2 * M * H)
    (hW : 1 ≤ W) (hb : b < W) (hbcop : Nat.Coprime b W)
    (S : Finset (ZMod P)) (hSd : S.card ≤ d) {ρ ρ_c κ : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hρ_supp : ρ_c * (1 + κ) ≤ 2 * ρ)
    (hρ_hi : ρ ≤ 1 / 50) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (f : ℕ → ℝ) {L₁ E_exp ε_tgt B B₁ : ℝ} (hL₁ : 1 ≤ L₁) (hE_nn : 0 ≤ E_exp) (hε_tgt : 0 < ε_tgt)
    (hf_L1 : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f h| ≤ L₁)
    (hExp : ∀ α : ℝ, ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f h : ℂ) * eR (α * (h : ℝ))‖ ≤ E_exp)
    (hB₁10 : (10000000000 : ℝ) ≤ B₁) (hB₁B : B₁ ^ 10 ≤ B)
    (hB_ρ : B⁻¹ ≤ ρ) (hB_dCL : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ B)
    (hB_κ : (3 / κ) ^ S.card ≤ B) (hB_L1 : L₁ / ε_tgt ≤ B)
    (hB_P : (B ^ 20) ^ pipeExpC d < (P : ℝ)) (hB_exp : (B ^ 20) ^ pipeExpC d * E_exp ≤ ε_tgt / 8)
    (ψ : ZMod P → ℂ) {M₀ : ℝ} (hM₀ : 0 < M₀) (hψ_b : ∀ z, ‖ψ z‖ ≤ 1)
    (hψ_supp : ∀ x, x - t ∉ BohrSet S (2 * ρ) → ψ x = 0) (hψ_L1 : fourierL1 P ψ ≤ M₀)
    {D₁ : ℕ} (hD₁1 : 1 ≤ D₁) (hD₁H : D₁ ≤ H) (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}
    (hWmax : 1 ≤ W_max) (hηI : 0 < η_I) (hwt_le : ∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max)
    (lo hi : ℕ → ℕ)
    (hsum : η_I * (H : ℝ) ≤
      ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖)
    (hB₁_Mδ : 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁)
    (hB₁_P : 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁)
    (hB₁_ρ : B₁⁻¹ ≤ ρ) (hB₁_d : (4 : ℝ) ^ (d + 1) * (D₁ : ℝ) ≤ B₁) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (f h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
      ε_tgt / 4 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_nn : 0 ≤ Real.log (D₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hD₁1)
  let δ₁ : ℝ := η_I / (W_max * (1 + Real.log (D₁ : ℝ)))
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hex_r : ∃ r ∈ Icc 1 D₁, δ₁ * ((H : ℝ) / (r : ℝ)) ≤
      ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ := by
    by_contra hno; push Not at hno
    have hne : (Icc 1 D₁).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hD₁1⟩⟩
    have hlt : ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ < η_I * (H : ℝ) := by
      have hterm : ∀ r ∈ Icc 1 D₁,
          wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ <
            W_max * (δ₁ * ((H : ℝ) / (r : ℝ))) := fun r hr => by
        have hlt_r := hno r hr
        calc wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖
            ≤ W_max * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ :=
              mul_le_mul_of_nonneg_right (hwt_le r hr) (norm_nonneg _)
          _ < W_max * (δ₁ * ((H : ℝ) / (r : ℝ))) := mul_lt_mul_of_pos_left hlt_r (by linarith)
      calc _ < ∑ r ∈ Icc 1 D₁, W_max * (δ₁ * ((H : ℝ) / (r : ℝ))) := Finset.sum_lt_sum_of_nonempty hne hterm
        _ = W_max * δ₁ * (H : ℝ) * ∑ r ∈ Icc 1 D₁, (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ W_max * δ₁ * (H : ℝ) * (1 + Real.log (D₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log hD₁1) (by positivity)
        _ = η_I * (H : ℝ) := by dsimp [δ₁]; field_simp [(by linarith : W_max ≠ 0), (by linarith : 1 + Real.log (D₁ : ℝ) ≠ 0)]
    linarith
  obtain ⟨r, hrI, hr_lb⟩ := hex_r
  have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
  have hrD : r ≤ D₁ := (mem_Icc.mp hrI).2
  obtain ⟨c₀, L_ap, hL_le, heq⟩ := ap_F_sum_eq_shifted_prog hW hb hbcop ψ φ t hr1 (a := lo r) (K' := hi r)
  rw [heq] at hr_lb
  have htriv : ‖∑ m ∈ Icc 1 L_ap, ψ (c₀ + ((r * m : ℕ) : ZMod P)) *
      eR (φ (c₀ + ((r * m : ℕ) : ZMod P) - t))‖ ≤ (L_ap : ℝ) := by
    calc _ ≤ ∑ _m ∈ Icc 1 L_ap, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by
            rw [norm_mul, norm_eR, mul_one]; exact hψ_b _)
      _ = (L_ap : ℝ) := by simp
  have hL_ge : δ₁ * ((H : ℝ) / (r : ℝ)) ≤ (L_ap : ℝ) := hr_lb.trans htriv
  have hL_pos : 1 ≤ L_ap := by
    by_contra h0; have hL0 : L_ap = 0 := by omega
    rw [hL0, Nat.cast_zero] at hL_ge
    linarith [mul_pos hδ₁_pos (div_pos hHpos (Nat.cast_pos.mpr hr1))]
  have hrLP : r * L_ap ≤ P := by
    have h1 : r * L_ap ≤ r * (H / r + 1) := Nat.mul_le_mul_left r hL_le
    have h2 : r * (H / r) ≤ H := Nat.mul_div_le H r
    have h3 : r * L_ap ≤ H + r := by rw [Nat.mul_add, mul_one] at h1; omega
    have h4 : 2 * H < P := lt_of_le_of_lt (Nat.mul_le_mul_right H (by omega : 2 ≤ M)) hP_lo
    omega
  have hL_ub : (L_ap : ℝ) ≤ 2 * ((H : ℝ) / (r : ℝ)) := by
    have hrH : (r : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hrD.trans hD₁H)
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hdiv : ((H / r : ℕ) : ℝ) ≤ (H : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hrpos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le H r)
    have h1 : (1 : ℝ) ≤ (H : ℝ) / (r : ℝ) := (one_le_div hrpos).mpr hrH
    have hcast : (L_ap : ℝ) ≤ ((H / r : ℕ) : ℝ) + 1 := by exact_mod_cast hL_le
    linarith
  have hsum_ap : (δ₁ / 2) * (L_ap : ℝ) ≤
      ‖∑ m ∈ Icc 1 L_ap, ψ (c₀ + ((r * m : ℕ) : ZMod P)) * eR (φ (c₀ + ((r * m : ℕ) : ZMod P) - t))‖ :=
    (show (δ₁ / 2) * (L_ap : ℝ) ≤ δ₁ * ((H : ℝ) / (r : ℝ)) by
      have hm := mul_le_mul_of_nonneg_left hL_ub (half_pos hδ₁_pos).le; linarith).trans hr_lb
  have hMδ_b : M₀ / (δ₁ / 2) ≤ B₁ := by
    refine le_trans ?_ hB₁_Mδ
    dsimp [δ₁]; field_simp [hηI.ne', (by linarith : W_max ≠ 0), (by linarith : 1 + Real.log (D₁ : ℝ) ≠ 0)]; rfl
  have hP_b : (P : ℝ) / ((r : ℝ) * (L_ap : ℝ)) ≤ B₁ := by
    have hrL : δ₁ * (H : ℝ) ≤ (r : ℝ) * (L_ap : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hL_ge (Nat.cast_nonneg (α := ℝ) r)
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq' : (r : ℝ) * (δ₁ * ((H : ℝ) / (r : ℝ))) = δ₁ * (H : ℝ) := by field_simp [hrne]
      linarith
    have hP_le : (P : ℝ) ≤ 2 * (M : ℝ) * (H : ℝ) := by exact_mod_cast hP_hi
    calc (P : ℝ) / ((r : ℝ) * (L_ap : ℝ)) ≤ (2 * (M : ℝ) * (H : ℝ)) / (δ₁ * (H : ℝ)) :=
          div_le_div₀ (by positivity) hP_le (by positivity) hrL
      _ = 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I := by
          dsimp [δ₁]; field_simp [hHpos.ne', hηI.ne', (by linarith : W_max ≠ 0), (by linarith : 1 + Real.log (D₁ : ℝ) ≠ 0)]
      _ ≤ B₁ := hB₁_P
  have hd_b : (4 : ℝ) ^ (d + 1) * (r : ℝ) ≤ B₁ :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hrD) (by positivity)).trans hB₁_d
  exact small_d_typeI_implies_corr_le hPp (by omega) S hSd hρ hρc hκ0 hκ1 hρ_supp hρ_hi hφ t f
    hL₁ hE_nn hε_tgt hf_L1 hExp hB₁10 hB₁B hB_ρ hB_dCL hB_κ hB_L1 hB_P hB_exp ψ hM₀ hψ_supp hψ_L1
    c₀ hr1 hL_pos hrLP (half_pos hδ₁_pos) hsum_ap hMδ_b hP_b hB₁_ρ hd_b

set_option maxHeartbeats 600000 in
/-- Pigeonholes a dyadic sum of hyperbola boxes `(u, v) ∈ [2^j, 2·2^j] × [2^ℓ, 2·2^ℓ]` (`u*v ≤ N`)
into `hyperbola_box_to_bilMap` + `bilinear_box_implies_corr_le`. -/
theorem dyadic_boxes_to_corr_le {P H M d W b N X₀ D_cut : ℕ} [NeZero P]
    (hPp : P.Prime) (hH : 16 ≤ H) (hM : 5 ≤ M) (hP_lo : M * H < P) (hP_hi : P ≤ 2 * M * H)
    (hW : 1 ≤ W) (hb1 : 1 ≤ b) (hb : b < W) (hN : N = W * H + b) (hX₀ : 4 ≤ X₀)
    (hPNT : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / (4 * Real.log ((2 * X : ℕ) : ℝ)) ≤ (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ))
    (hDcut_W : 8 * W ≤ D_cut)
    (S : Finset (ZMod P)) (hSd : S.card ≤ d) {ρ ρ_c κ : ℝ}
    (hρ : 0 < ρ) (hρc : 0 < ρ_c) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hρ_supp : ρ_c * (1 + κ) ≤ 2 * ρ)
    (hρ_hi : ρ ≤ 1 / 50) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) (t : ZMod P)
    (f : ℕ → ℝ) {L₁ E_exp ε_tgt B B₂ : ℝ} (hL₁ : 1 ≤ L₁) (hE_nn : 0 ≤ E_exp) (hε_tgt : 0 < ε_tgt)
    (hf_L1 : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f h| ≤ L₁)
    (hExp : ∀ α : ℝ, ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f h : ℂ) * eR (α * (h : ℝ))‖ ≤ E_exp)
    (hB₂10 : (10000000000 : ℝ) ≤ B₂) (hB₂B : (B₂ ^ 10) ^ 4 ≤ B)
    (hB_ρ : B⁻¹ ≤ ρ) (hB_dCL : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ B)
    (hB_κ : (3 / κ) ^ S.card ≤ B) (hB_L1 : L₁ / ε_tgt ≤ B)
    (hB_P : (B ^ 20) ^ pipeExpC d < (P : ℝ)) (hB_exp : (B ^ 20) ^ pipeExpC d * E_exp ≤ ε_tgt / 8)
    (ψ : ZMod P → ℂ) {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (hψ_b : ∀ z, ‖ψ z‖ ≤ 1)
    (hψ_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ z = 0) (hψ_L1 : fourierL1 P ψ ≤ M₀)
    {j₁ j₂ ℓ₁ ℓ₂ : ℕ} (hj₁₂ : j₁ ≤ j₂) (hℓ₁₂ : ℓ₁ ≤ ℓ₂)
    (hj₂ : j₂ ≤ Nat.log 2 N) (hℓ₂ : ℓ₂ ≤ Nat.log 2 N)
    (hj₁_cut : D_cut / 2 ≤ 2 ^ j₁) (hℓ₁_cut : D_cut / 2 ≤ 2 ^ ℓ₁)
    (α_j β_ℓ : ℕ → ℕ → ℂ)
    (hα : ∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1)
    (hβ : ∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1)
    {η_II : ℝ} (hηII : 0 < η_II)
    (hsum : η_II * (H : ℝ) ≤
      ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖)
    (hbd_cut : 128 * (W : ℝ) ^ 2 * (9 * (Real.log (N : ℝ)) ^ 2) / η_II ≤ (D_cut : ℝ))
    (hB₂_δmin : (((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
      (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2))⁻¹) ≤ B₂)
    (hB₂_δ : (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)))⁻¹ ≤ B₂)
    (hB₂_ρ : ρ⁻¹ ≤ B₂)
    (hB₂_CMK : max 1 (144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II) ≤ B₂)
    (hB₂_eps : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4 ≤ B₂)
    (hMb_big : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
      ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
        (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) /
      min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))) ≤ (((D_cut / 2) / W : ℕ) : ℝ))
    (hBohr_big : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ)) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (f h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
      ε_tgt / 4 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16 : 16 ≤ N := by rw [hN]; nlinarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hP4 : 4 ≤ P := by have : 5 * 16 < P := lt_of_le_of_lt (Nat.mul_le_mul hM hH) hP_lo; omega
  have h5HP : 5 * H < P := lt_of_le_of_lt (Nat.mul_le_mul_right H hM) hP_lo
  let η_box : ℝ := η_II / (9 * (Real.log (N : ℝ)) ^ 2)
  have hηbox_pos : 0 < η_box := by dsimp [η_box]; positivity
  have hex_box : ∃ j ∈ Icc j₁ j₂, ∃ ℓ ∈ Icc ℓ₁ ℓ₂, η_box * (H : ℝ) ≤
      ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
        α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ := by
    by_contra hno; push Not at hno
    have hneJ : (Icc j₁ j₂).Nonempty := ⟨j₁, mem_Icc.mpr ⟨le_rfl, hj₁₂⟩⟩
    have hneL : (Icc ℓ₁ ℓ₂).Nonempty := ⟨ℓ₁, mem_Icc.mpr ⟨le_rfl, hℓ₁₂⟩⟩
    have hcJ := card_Icc_log_le (a := j₁) hN16 hj₂
    have hcL := card_Icc_log_le (a := ℓ₁) hN16 hℓ₂
    have hlt : ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ < η_II * (H : ℝ) := by
      calc _ < ∑ _j ∈ Icc j₁ j₂, ∑ _ℓ ∈ Icc ℓ₁ ℓ₂, (η_box * (H : ℝ)) :=
            Finset.sum_lt_sum_of_nonempty hneJ fun j hj => Finset.sum_lt_sum_of_nonempty hneL fun ℓ hℓ => hno j hj ℓ hℓ
        _ = ((Icc j₁ j₂).card : ℝ) * ((Icc ℓ₁ ℓ₂).card : ℝ) * (η_box * (H : ℝ)) := by simp [mul_assoc]
        _ ≤ (3 * Real.log (N : ℝ)) * (3 * Real.log (N : ℝ)) * (η_box * (H : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcJ hcL (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = η_II * (H : ℝ) := by dsimp [η_box]; field_simp [hlogN_pos.ne']; ring
    linarith
  obtain ⟨j, hjI, ℓ, hℓI, hbox_lb⟩ := hex_box
  set M_j := 2 ^ j; set K_ℓ := 2 ^ ℓ
  have hMj_cut : D_cut / 2 ≤ M_j := hj₁_cut.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hjI).1)
  have hKℓ_cut : D_cut / 2 ≤ K_ℓ := hℓ₁_cut.trans (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hℓI).1)
  have hMj_4W : 4 * W ≤ M_j := le_trans (by omega) hMj_cut
  have hKℓ_4W : 4 * W ≤ K_ℓ := le_trans (by omega) hKℓ_cut
  have hMK_N : M_j * K_ℓ ≤ N := by
    by_contra hgt; push Not at hgt
    have hz : ∑ u ∈ Icc M_j (2 * M_j), ∑ v ∈ (Icc K_ℓ (2 * K_ℓ)).filter (fun v => u * v ≤ N),
        α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
        exfalso; have huI := mem_Icc.mp hu; have hvI := mem_Icc.mp (mem_filter.mp hv).1
        have huv := (mem_filter.mp hv).2; have : M_j * K_ℓ ≤ u * v := Nat.mul_le_mul huI.1 hvI.1; omega
    rw [hz, norm_zero] at hbox_lb; linarith [mul_pos hηbox_pos hHpos]
  have hbd_err : 4 * (W : ℝ) * ((M_j : ℝ) + (K_ℓ : ℝ)) ≤ (η_box / 2) * (H : ℝ) := by
    have hDpos : (0 : ℝ) < (D_cut : ℝ) := by exact_mod_cast (by omega : 0 < D_cut)
    have hD2 : (D_cut : ℝ) / 4 ≤ ((D_cut / 2 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod D_cut 2; have hlt := Nat.mod_lt D_cut (by norm_num : 0 < 2)
      have : (D_cut : ℝ) ≤ 2 * ((D_cut / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : D_cut ≤ 2 * (D_cut / 2) + 1)
      have h8 : (8 : ℝ) ≤ (D_cut : ℝ) := by exact_mod_cast (by omega : 8 ≤ D_cut)
      linarith
    have hN2 : (N : ℝ) ≤ 2 * (W : ℝ) * (H : ℝ) := by
      rw [hN]; push_cast; have : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
      nlinarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)]
    have hMK_R : (M_j : ℝ) * (K_ℓ : ℝ) ≤ 2 * (W : ℝ) * (H : ℝ) := (by exact_mod_cast hMK_N : (M_j : ℝ) * (K_ℓ : ℝ) ≤ (N : ℝ)).trans hN2
    have hMj_le : (M_j : ℝ) ≤ 8 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) := by
      rw [le_div_iff₀ hDpos]
      have hK4 : (D_cut : ℝ) / 4 ≤ (K_ℓ : ℝ) := hD2.trans (by exact_mod_cast hKℓ_cut)
      have hm := mul_le_mul_of_nonneg_left hK4 (Nat.cast_nonneg (α := ℝ) M_j); linarith
    have hKℓ_le : (K_ℓ : ℝ) ≤ 8 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) := by
      rw [le_div_iff₀ hDpos]
      have hM4 : (D_cut : ℝ) / 4 ≤ (M_j : ℝ) := hD2.trans (by exact_mod_cast hMj_cut)
      have hm := mul_le_mul_of_nonneg_right hM4 (Nat.cast_nonneg (α := ℝ) K_ℓ); linarith
    have hsum16 : (M_j : ℝ) + (K_ℓ : ℝ) ≤ 16 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) := by
      have heq : 8 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) + 8 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) =
          16 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ) := by ring
      linarith only [hMj_le, hKℓ_le, heq]
    calc 4 * (W : ℝ) * ((M_j : ℝ) + (K_ℓ : ℝ))
        ≤ 4 * (W : ℝ) * (16 * (W : ℝ) * (H : ℝ) / (D_cut : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum16 (by positivity)
      _ = (64 * (W : ℝ) ^ 2 / (D_cut : ℝ)) * (H : ℝ) := by ring
      _ ≤ (η_box / 2) * (H : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hHpos.le
          rw [div_le_iff₀ hDpos]
          have h1 : 64 * (W : ℝ) ^ 2 / (η_box / 2) ≤ (D_cut : ℝ) := by
            refine le_trans ?_ hbd_cut
            dsimp [η_box]; field_simp [hηII.ne', hlogN_pos.ne']; norm_num
          have hm := (div_le_iff₀ (half_pos hηbox_pos)).mp h1; linarith only [hm]
  obtain ⟨M_b, K_b, c_u, c_v, c_0, α', β', hMb_lo, hMb_le_Kb, hMbP, hKbP, hMK_ub, hMK_lb, hα', hβ', hbil_lb⟩ :=
    hyperbola_box_to_bilMap hW (by omega) hb1 hb hN h5HP hMj_4W hKℓ_4W hMK_N ψ φ t hψ_b
      (α_j j) (β_ℓ ℓ) (hα j hjI) (hβ ℓ hℓI) hηbox_pos hbd_err hbox_lb
  have hMb1 : 1 ≤ M_b := le_trans (by
    have : 4 ≤ min (M_j / W) (K_ℓ / W) := le_min ((Nat.le_div_iff_mul_le (by omega)).mpr hMj_4W)
      ((Nat.le_div_iff_mul_le (by omega)).mpr hKℓ_4W)
    omega) hMb_lo
  have hKb1 : 1 ≤ K_b := hMb1.trans hMb_le_Kb
  set ψ₁ : ZMod P → ℂ := ψ * intervalInd P 1 H
  set M₁ : ℝ := M₀ * (4 * Real.log (P : ℝ))
  have hlogP1 : (1 : ℝ) ≤ Real.log (P : ℝ) := by
    have h4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP4
    have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4); rwa [Real.log_exp] at h
  have hM₁_ge1 : 1 ≤ M₁ := one_le_mul_of_one_le_of_one_le hM₀ (by linarith only [hlogP1])
  have hψ₁_b : ∀ z, ‖ψ₁ z‖ ≤ 1 := fun z => by
    dsimp [ψ₁, Pi.mul_apply, intervalInd]; rw [norm_mul]
    have h1 : ‖if 1 ≤ z.val ∧ z.val ≤ H then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact (mul_le_mul (hψ_b z) h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hψ₁_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ₁ z = 0 := fun z hz => by
    dsimp [ψ₁, Pi.mul_apply]; rw [hψ_supp z hz, zero_mul]
  have hψ₁_L1 : fourierL1 P ψ₁ ≤ M₁ :=
    (fourierL1_mul_le P ψ (intervalInd P 1 H)).trans
      (mul_le_mul hψ_L1 (fourierL1_interval_le hPp.two_le 1 H) (fourierL1_nonneg _ _) (by linarith only [hM₀]))
  have hδ_eq : min 1 (η_box / (4 * (W : ℝ))) = min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
    congr 1; dsimp [η_box]; ring
  rw [hδ_eq] at hbil_lb
  set δ := min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  set C_MK : ℝ := max 1 (144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II)
  have hCMK_le : (P : ℝ) / ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) ≤ C_MK := by
    have hP_le : (P : ℝ) ≤ 2 * (M : ℝ) * (H : ℝ) := by exact_mod_cast hP_hi
    calc (P : ℝ) / ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ))
        ≤ (2 * (M : ℝ) * (H : ℝ)) / ((η_box / (8 * (W : ℝ))) * (H : ℝ)) :=
          div_le_div₀ (by positivity) hP_le (by positivity) hMK_lb
      _ = 144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II := by
          dsimp [η_box]; field_simp [hHpos.ne', hηII.ne', hlogN_pos.ne', (Nat.cast_pos.mpr hW).ne']; ring
      _ ≤ C_MK := le_max_right _ _
  have hMb_lo' : ((D_cut / 2) / W : ℕ) ≤ M_b :=
    (le_min (Nat.div_le_div_right hMj_cut) (Nat.div_le_div_right hKℓ_cut)).trans hMb_lo
  have hMb_sqrt : (M_b : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
    have hsq : (M_b : ℝ) ^ 2 ≤ 2 * (H : ℝ) := by
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      calc (M_b : ℝ) ^ 2 = (M_b : ℝ) * (M_b : ℝ) := sq _
        _ ≤ (M_b : ℝ) * (K_b : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hMb_le_Kb) (Nat.cast_nonneg _)
        _ ≤ 2 * (H : ℝ) / (W : ℝ) := hMK_ub
        _ ≤ 2 * (H : ℝ) := div_le_self (by positivity) hW1
    have h4H : 2 * (H : ℝ) ≤ (2 * Real.sqrt (H : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hHpos.le]; linarith
    have := Real.sqrt_le_sqrt (hsq.trans h4H)
    rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hBohr_mb : 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (M_b : ℝ) ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ) := by
    calc 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (M_b : ℝ)
        ≤ 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hMb_sqrt (by positivity)
      _ = 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) := by ring
      _ ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ) := hBohr_big
  exact bilinear_box_implies_corr_le hPp hP4 (by omega) hW hX₀ hPNT S hSd hρ hρc hκ0 hκ1 hρ_supp hρ_hi
    hφ t f hL₁ hE_nn hε_tgt hf_L1 hExp hB₂10 hB₂B hB_ρ hB_dCL hB_κ hB_L1 hB_P hB_exp
    ψ₁ hM₁_ge1 hψ₁_b hψ₁_supp hψ₁_L1 c_u c_v c_0 hMb1 hKb1 hMbP hKbP α' β' hα' hβ'
    hδ_pos hδ_le1 (le_max_left _ _) hCMK_le hbil_lb hB₂_δmin hB₂_δ hB₂_ρ hB₂_CMK hB₂_eps
    (hMb_big.trans (by exact_mod_cast hMb_lo')) hBohr_mb

end

end MrtTt2018
