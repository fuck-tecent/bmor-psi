import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionEngineI
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionTypeII

/-!
# Bilinear Type II Reduction to the B-Pipeline
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

set_option maxHeartbeats 800000 in
lemma bilinear_box_implies_corr_le {P H d W X₀ : ℕ} [NeZero P] (hPp : P.Prime) (hP4 : 4 ≤ P)
    (hH : 1 ≤ H) (hW : 1 ≤ W) (hX₀ : 4 ≤ X₀)
    (hPNT : ∀ X : ℕ, X₀ ≤ X → (X : ℝ) / (4 * Real.log ((2 * X : ℕ) : ℝ)) ≤ (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ))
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
    (ψ₁ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 1 ≤ M₁) (hψ₁_b : ∀ z, ‖ψ₁ z‖ ≤ 1)
    (hψ₁_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ₁ z = 0) (hψ₁_L1 : fourierL1 P ψ₁ ≤ M₁)
    (c_u c_v c_0 : ZMod P) {M_b K_b : ℕ} (hMb : 1 ≤ M_b) (hKb : 1 ≤ K_b) (hMbP : M_b ≤ P) (hKbP : K_b ≤ P)
    (α β : ℕ → ℂ) (hα : ∀ ℓ ∈ Icc M_b (2 * M_b), ‖α ℓ‖ ≤ 1) (hβ : ∀ m ∈ Icc K_b (2 * K_b), ‖β m‖ ≤ 1)
    {δ C_MK : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hCMK1 : 1 ≤ C_MK)
    (hCMK : (P : ℝ) / ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) ≤ C_MK)
    (hsum : δ * (M_b : ℝ) * (K_b : ℝ) ≤
      ‖∑ ℓ ∈ Icc M_b (2 * M_b), ∑ m ∈ Icc K_b (2 * K_b),
        α ℓ * β m * ψ₁ (bilMap W c_u c_v c_0 ℓ m) * eR (φ (bilMap W c_u c_v c_0 ℓ m - t))‖)
    (hB₂_δmin : (((δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2))⁻¹) ≤ B₂)
    (hB₂_δ : δ⁻¹ ≤ B₂) (hB₂_ρ : ρ⁻¹ ≤ B₂) (hB₂_CMK : C_MK ≤ B₂)
    (hB₂_eps : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4 ≤ B₂)
    (hMb_big : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
      ((δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) / δ) ≤ (M_b : ℝ))
    (hBohr_big : 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (M_b : ℝ) ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ)) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (f h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
      ε_tgt / 4 := by
  classical
  set S' := insert (1 : ZMod P) S
  have h1S : (1 : ZMod P) ∈ S' := mem_insert_self 1 S
  have hd'_le : S'.card ≤ d + 1 := (Finset.card_insert_le 1 S).trans (Nat.add_le_add_right hSd 1)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlog4P_pos : 0 < 4 * Real.log ((4 * P : ℕ) : ℝ) :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * P)))
  have hB₂1 : 1 ≤ B₂ := le_trans (by norm_num) hB₂10
  have hB₂pos : 0 < B₂ := lt_of_lt_of_le zero_lt_one hB₂1
  set B₂_10 : ℝ := B₂ ^ 10
  have hB₂10_1 : 1 ≤ B₂_10 := one_le_pow₀ hB₂1
  have hB₂_le_B : B₂ ≤ B :=
    ((le_self_pow₀ hB₂1 (by norm_num : 10 ≠ 0)).trans (le_self_pow₀ hB₂10_1 (by norm_num : 4 ≠ 0))).trans hB₂B
  have hB10 : (10000000000 : ℝ) ≤ B := hB₂10.trans hB₂_le_B
  let δ_min : ℝ := (δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)
  have hδmin_pos : 0 < δ_min := by dsimp [δ_min]; positivity
  have hδmin_le1 : δ_min ≤ 1 := by
    have hlog4P_ge1 : (1 : ℝ) ≤ 4 * Real.log ((4 * P : ℕ) : ℝ) := by
      have h16 : (4 : ℝ) ≤ ((4 * P : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 4 * P)
      have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h16); rw [Real.log_exp] at h; linarith only [h]
    dsimp [δ_min]; rw [div_le_one (by positivity)]
    have hnum : (δ / 8) ^ 16 ≤ 1 := pow_le_one₀ (by positivity) (by linarith only [hδ1])
    have hden : (1 : ℝ) ≤ 729 * M₁ ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ M₁ ^ 16 := one_le_pow₀ hM₁
      have h2 : (1 : ℝ) ≤ (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 := one_le_pow₀ hlog4P_ge1
      have h12 := one_le_mul_of_one_le_of_one_le h1 h2
      linarith [mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 729)]
    linarith only [hnum, hden]
  let T_II : ℝ := (10000000000000000 : ℝ) / δ_min ^ 12
  have hTII_pos : 0 < T_II := by dsimp [T_II]; positivity
  have hTII_ge1 : 1 ≤ T_II := by
    dsimp [T_II]; rw [one_le_div (pow_pos hδmin_pos 12)]
    exact (pow_le_one₀ hδmin_pos.le hδmin_le1).trans (by norm_num)
  have hTII_hi : T_II ≤ B₂ ^ 14 := by
    dsimp [T_II]; rw [div_eq_mul_inv, ← inv_pow]
    have h16 : (10000000000000000 : ℝ) ≤ B₂ ^ 2 := by nlinarith only [hB₂10]
    calc _ ≤ B₂ ^ 2 * B₂ ^ 12 := mul_le_mul h16 (pow_le_pow_left₀ (by positivity) hB₂_δmin 12) (by positivity) (by positivity)
      _ = B₂ ^ 14 := by ring
  let ε_A : ℝ := 1 / ((16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4)
  let Q₀ : ℝ := 2 * (10 : ℝ) ^ 14 / δ_min ^ 7
  let c_prod : ℝ := min (ρ / 2) (δ ^ 2 / (16384 * C_MK))
  let M_diag : ℝ := (10 : ℝ) ^ 40 / (δ_min ^ 22 * c_prod ^ 2)
  have hεA_pos : 0 < ε_A := by dsimp [ε_A]; positivity
  have hεA_le1 : ε_A ≤ 1 := by
    dsimp [ε_A]; rw [div_le_one (by positivity)]
    have hlog1 : (1 : ℝ) ≤ Real.log (P : ℝ) := by
      have h4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP4
      have h := Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4); rwa [Real.log_exp] at h
    have h1 : (1 : ℝ) ≤ (16 : ℝ) ^ S'.card := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (W : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hW)
    have h3 : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ 4 := one_le_pow₀ hlog1
    have h12 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    linarith [mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 1024)]
  have hεA_lo : B₂⁻¹ ≤ ε_A := by
    dsimp [ε_A]; rw [one_div]; refine inv_anti₀ (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hd'_le) (by positivity)) (by norm_num)) (by positivity)).trans hB₂_eps
  have hQ0_1 : 1 ≤ Q₀ := by
    dsimp [Q₀]; rw [one_le_div (pow_pos hδmin_pos 7)]; exact (pow_le_one₀ hδmin_pos.le hδmin_le1).trans (by norm_num)
  have hQ0_hi : Q₀ ≤ B₂ ^ 9 := by
    dsimp [Q₀]; rw [div_eq_mul_inv, ← inv_pow]
    have h14 : 2 * (10 : ℝ) ^ 14 ≤ B₂ ^ 2 := by nlinarith only [hB₂10]
    calc _ ≤ B₂ ^ 2 * B₂ ^ 7 := mul_le_mul h14 (pow_le_pow_left₀ (by positivity) hB₂_δmin 7) (by positivity) (by positivity)
      _ = B₂ ^ 9 := by ring
  have hcprod_pos : 0 < c_prod := lt_min (by positivity) (by positivity)
  have hcprod_lo : (B₂ ^ 4)⁻¹ ≤ c_prod := by
    have hρ_lo : B₂⁻¹ ≤ ρ := by have := inv_anti₀ (by positivity : 0 < ρ⁻¹) hB₂_ρ; rwa [inv_inv] at this
    have hδ_lo : B₂⁻¹ ≤ δ := by have := inv_anti₀ (by positivity : 0 < δ⁻¹) hB₂_δ; rwa [inv_inv] at this
    refine le_min ?_ ?_
    · exact (inv_anti₀ (pow_pos hB₂pos 2) (pow_le_pow_right₀ hB₂1 (by norm_num : 2 ≤ 4))).trans
        ((inv_pow_le_div 2 hB₂1 (by norm_num) (by linarith only [hB₂10]) 1).trans (by rw [pow_one]; linarith only [hρ_lo]))
    · have h1 : (B₂ ^ 4)⁻¹ ≤ (B₂ ^ 3)⁻¹ / 16384 := inv_pow_le_div 16384 hB₂1 (by norm_num) (by linarith only [hB₂10]) 3
      have h2 : (B₂ ^ 3)⁻¹ / 16384 = (B₂⁻¹) ^ 2 / (16384 * B₂) := by field_simp [hB₂pos.ne']
      exact h1.trans (h2.symm ▸ div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hδ_lo 2) (by positivity) (by linarith only [hB₂_CMK]))
  have hMdiag_pos : 0 < M_diag := by dsimp [M_diag]; positivity
  have hMdiag_hi : M_diag ≤ B₂_10 ^ 3 * B₂ ^ 4 := by
    have h40 : (10 : ℝ) ^ 40 ≤ B₂ ^ 4 := by
      have : (10 : ℝ) ^ 40 = (10000000000 : ℝ) ^ 4 := by norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num) hB₂10 4
    have hd22 : (δ_min⁻¹) ^ 22 ≤ B₂_10 ^ 2 * B₂ ^ 2 := by
      have h10 : (δ_min⁻¹) ^ 10 ≤ B₂_10 := pow_le_pow_left₀ (by positivity) hB₂_δmin 10
      have h2 : (δ_min⁻¹) ^ 2 ≤ B₂ ^ 2 := pow_le_pow_left₀ (by positivity) hB₂_δmin 2
      calc (δ_min⁻¹) ^ 22 = ((δ_min⁻¹) ^ 10) ^ 2 * (δ_min⁻¹) ^ 2 := by ring
        _ ≤ B₂_10 ^ 2 * B₂ ^ 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) h10 2) h2 (by positivity) (by positivity)
    have hcp : (c_prod⁻¹) ^ 2 ≤ B₂ ^ 8 := by
      have h1 : c_prod⁻¹ ≤ B₂ ^ 4 := by have := inv_anti₀ (by positivity : 0 < (B₂ ^ 4)⁻¹) hcprod_lo; rwa [inv_inv] at this
      calc (c_prod⁻¹) ^ 2 ≤ (B₂ ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = B₂ ^ 8 := by ring
    dsimp [M_diag]; rw [div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    calc (10 : ℝ) ^ 40 * ((δ_min⁻¹) ^ 22 * (c_prod⁻¹) ^ 2)
        ≤ B₂ ^ 4 * ((B₂_10 ^ 2 * B₂ ^ 2) * B₂ ^ 8) :=
          mul_le_mul h40 (mul_le_mul hd22 hcp (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = B₂_10 ^ 2 * (B₂ ^ 10 * B₂ ^ 4) := by ring
      _ = B₂_10 ^ 3 * B₂ ^ 4 := by dsimp [B₂_10]; ring
  let K_sm : ℝ := 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * M_diag
  let r₀ : ℝ := min (min ρ (1 / 8)) (min (min (δ ^ 2 / (65536 * C_MK * T_II ^ 2)) (ρ / (16 * T_II ^ 2)))
    (1 / Real.sqrt (K_sm + 1)))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hρ (by norm_num)) (lt_min (lt_min (by positivity) (by positivity)) (by dsimp [K_sm]; positivity))
  obtain ⟨r, hr_mem, hreg⟩ := exists_regular_bohr S' hr₀_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hr₀_pos) hr_mem.1
  have hr_ρ : r ≤ ρ := hr_mem.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_8 : r ≤ 1 / 8 := hr_mem.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_V1 : r ≤ δ ^ 2 / (65536 * C_MK * T_II ^ 2) :=
    hr_mem.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr_V2 : r ≤ ρ / (16 * T_II ^ 2) :=
    hr_mem.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr_sq : r ≤ 1 / Real.sqrt (K_sm + 1) :=
    hr_mem.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_lo : (B₂_10 ^ 4)⁻¹ ≤ r := by
    have hρ_lo : B₂⁻¹ ≤ ρ := by have := inv_anti₀ (by positivity : 0 < ρ⁻¹) hB₂_ρ; rwa [inv_inv] at this
    have hδ_lo : B₂⁻¹ ≤ δ := by have := inv_anti₀ (by positivity : 0 < δ⁻¹) hB₂_δ; rwa [inv_inv] at this
    have hT2_hi : T_II ^ 2 ≤ B₂_10 ^ 2 * B₂ ^ 8 := by
      calc T_II ^ 2 ≤ (B₂ ^ 14) ^ 2 := pow_le_pow_left₀ hTII_pos.le hTII_hi 2
        _ = (B₂ ^ 10) ^ 2 * B₂ ^ 8 := by ring
    have hr₀_lo : (B₂_10 ^ 3 * B₂ ^ 2)⁻¹ ≤ r₀ := by
      have hB2_le : B₂ ≤ B₂_10 ^ 3 * B₂ ^ 2 := by
        have : (1 : ℝ) ≤ B₂_10 ^ 3 * B₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB₂10_1) hB₂1
        nlinarith only [this, hB₂pos]
      refine le_min (le_min ?_ ?_) (le_min (le_min ?_ ?_) ?_)
      · exact (inv_anti₀ hB₂pos hB2_le).trans hρ_lo
      · rw [one_div]; exact inv_anti₀ (by norm_num) ((by linarith only [hB₂10] : (8 : ℝ) ≤ B₂).trans hB2_le)
      · have h1 : (B₂_10 ^ 3 * B₂ ^ 2)⁻¹ = (B₂ ^ 4)⁻¹ * (B₂_10 ^ 2 * B₂ ^ 8)⁻¹ := by
          rw [← mul_inv]; congr 1; dsimp [B₂_10]; ring
        have h2 : (B₂ ^ 4)⁻¹ ≤ (B₂ ^ 3)⁻¹ / 65536 := inv_pow_le_div 65536 hB₂1 (by norm_num) (by linarith only [hB₂10]) 3
        have h3 : (B₂ ^ 3)⁻¹ / 65536 = (B₂⁻¹) ^ 2 / (65536 * B₂) := by field_simp [hB₂pos.ne']
        have h4 : (B₂ ^ 4)⁻¹ ≤ δ ^ 2 / (65536 * C_MK) :=
          h2.trans (h3.symm ▸ div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hδ_lo 2) (by positivity) (by linarith only [hB₂_CMK]))
        have h5 : (B₂_10 ^ 2 * B₂ ^ 8)⁻¹ ≤ (T_II ^ 2)⁻¹ := inv_anti₀ (by positivity) hT2_hi
        rw [h1, show δ ^ 2 / (65536 * C_MK * T_II ^ 2) = (δ ^ 2 / (65536 * C_MK)) * (T_II ^ 2)⁻¹ by ring]
        exact mul_le_mul h4 h5 (by positivity) (by positivity)
      · have h1 : (B₂_10 ^ 3 * B₂ ^ 2)⁻¹ ≤ (B₂ ^ 2)⁻¹ * (B₂_10 ^ 2 * B₂ ^ 8)⁻¹ := by
          rw [← mul_inv]; refine inv_anti₀ (by positivity) ?_
          calc B₂ ^ 2 * (B₂_10 ^ 2 * B₂ ^ 8) = B₂_10 ^ 3 := by dsimp [B₂_10]; ring
            _ ≤ B₂_10 ^ 3 * B₂ ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB₂1)
        have h2 : (B₂ ^ 2)⁻¹ ≤ ρ / 16 :=
          (inv_pow_le_div 16 hB₂1 (by norm_num) (by linarith only [hB₂10]) 1).trans (by rw [pow_one]; linarith only [hρ_lo])
        have h3 : (B₂_10 ^ 2 * B₂ ^ 8)⁻¹ ≤ (T_II ^ 2)⁻¹ := inv_anti₀ (by positivity) hT2_hi
        rw [show ρ / (16 * T_II ^ 2) = (ρ / 16) * (T_II ^ 2)⁻¹ by ring]
        exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
      · rw [one_div]; refine inv_anti₀ (Real.sqrt_pos.mpr (by dsimp [K_sm]; positivity)) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        have hceil : ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) ≤ B₂_10 * B₂ := by
          have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / (ε_A / (2 * Q₀)) by positivity)
          have hinv : ε_A⁻¹ ≤ B₂ := by have := inv_anti₀ (by positivity : 0 < B₂⁻¹) hεA_lo; rwa [inv_inv] at this
          have h32 : 16 / (ε_A / (2 * Q₀)) ≤ 32 * B₂_10 := by
            rw [div_div_eq_mul_div, div_eq_mul_inv]
            calc 16 * (2 * Q₀) * ε_A⁻¹ ≤ (32 * B₂ ^ 9) * B₂ :=
                  mul_le_mul (by linarith only [hQ0_hi]) hinv (by positivity) (by positivity)
              _ = 32 * B₂_10 := by dsimp [B₂_10]; ring
          calc ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) ≤ 33 * B₂_10 := by linarith only [hlt, h32, hB₂10_1]
            _ ≤ B₂ * B₂_10 := mul_le_mul_of_nonneg_right (by linarith only [hB₂10]) (by positivity)
            _ = B₂_10 * B₂ := mul_comm _ _
        have hK : K_sm ≤ 16 * (B₂_10 ^ 4 * B₂ ^ 5) := by
          dsimp [K_sm]
          calc _ ≤ 16 * (B₂_10 * B₂) * (B₂_10 ^ 3 * B₂ ^ 4) :=
                mul_le_mul (by linarith only [hceil]) hMdiag_hi hMdiag_pos.le (by positivity)
            _ = 16 * (B₂_10 ^ 4 * B₂ ^ 5) := by ring
        have h1_45 : (1 : ℝ) ≤ B₂_10 ^ 4 * B₂ ^ 5 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB₂10_1) (one_le_pow₀ hB₂1)
        calc K_sm + 1 ≤ 17 * (B₂_10 ^ 4 * B₂ ^ 5) := by linarith only [hK, h1_45]
          _ ≤ B₂ * (B₂_10 ^ 4 * B₂ ^ 5) := mul_le_mul_of_nonneg_right (by linarith only [hB₂10]) (by positivity)
          _ = B₂_10 ^ 4 * B₂ ^ 6 := by ring
          _ ≤ B₂_10 ^ 6 * B₂ ^ 4 := by
              have : B₂ ^ 6 ≤ B₂_10 ^ 2 * B₂ ^ 4 := by
                have : B₂ ^ 2 ≤ B₂_10 ^ 2 := pow_le_pow_left₀ hB₂pos.le (le_self_pow₀ hB₂1 (by norm_num)) 2
                calc B₂ ^ 6 = B₂ ^ 2 * B₂ ^ 4 := by ring
                  _ ≤ B₂_10 ^ 2 * B₂ ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
              calc B₂_10 ^ 4 * B₂ ^ 6 ≤ B₂_10 ^ 4 * (B₂_10 ^ 2 * B₂ ^ 4) := mul_le_mul_of_nonneg_left this (by positivity)
                _ = B₂_10 ^ 6 * B₂ ^ 4 := by ring
          _ = (B₂_10 ^ 3 * B₂ ^ 2) ^ 2 := by ring
    have hhalf : (B₂_10 ^ 4)⁻¹ ≤ (B₂_10 ^ 3 * B₂ ^ 2)⁻¹ / 2 := by
      rw [le_div_iff₀ (by norm_num), mul_comm _ (2 : ℝ), mul_comm (2 : ℝ), inv_mul_le_iff₀ (by positivity)]
      calc (2 : ℝ) ≤ B₂ ^ 8 := (by linarith only [hB₂10] : (2 : ℝ) ≤ B₂).trans (le_self_pow₀ hB₂1 (by norm_num))
        _ = (B₂_10 ^ 4) * (B₂_10 ^ 3 * B₂ ^ 2)⁻¹ := by
            rw [show B₂_10 ^ 4 = B₂ ^ 8 * (B₂_10 ^ 3 * B₂ ^ 2) by dsimp [B₂_10]; ring,
              mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    exact hhalf.trans ((div_le_div_of_nonneg_right hr₀_lo (by norm_num)).trans hr_mem.1)
  set X : ℕ := ⌊δ * (M_b : ℝ) / (256 * T_II)⌋₊
  have hrat_ge : max (2 : ℝ) (X₀ : ℝ) ≤ δ * (M_b : ℝ) / (256 * T_II) := by
    rw [le_div_iff₀ (by positivity)]
    calc max (2 : ℝ) (X₀ : ℝ) * (256 * T_II) = max (2 : ℝ) (X₀ : ℝ) * (256 * T_II / δ) * δ := by field_simp [hδ.ne']
      _ ≤ (M_b : ℝ) * δ := mul_le_mul_of_nonneg_right hMb_big hδ.le
      _ = δ * (M_b : ℝ) := mul_comm _ _
  have hX_geX0 : X₀ ≤ X := Nat.le_floor ((le_max_right _ _).trans hrat_ge)
  have hX_ge2 : 2 ≤ X := Nat.le_floor ((le_max_left _ _).trans hrat_ge)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_le : (X : ℝ) ≤ δ * (M_b : ℝ) / (256 * T_II) := Nat.floor_le (by positivity)
  have hX_ge_half : δ * (M_b : ℝ) / (512 * T_II) ≤ (X : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ * (M_b : ℝ) / (256 * T_II))
    have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge2
    change δ * (M_b : ℝ) / (256 * T_II) < (X : ℝ) + 1 at hlt
    linarith [show δ * (M_b : ℝ) / (512 * T_II) = (δ * (M_b : ℝ) / (256 * T_II)) / 2 by ring]
  have h2X_le_Mb : (2 * X : ℕ) ≤ M_b := by
    have h1 : ((2 * X : ℕ) : ℝ) ≤ (M_b : ℝ) := by
      push_cast
      calc 2 * (X : ℝ) ≤ 2 * (δ * (M_b : ℝ) / (256 * T_II)) := by linarith only [hX_le]
        _ ≤ 2 * (1 * (M_b : ℝ) / (256 * 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _))
              (by norm_num : (0 : ℝ) < 256 * 1) (by linarith only [hTII_ge1])) (by norm_num)
        _ ≤ (M_b : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) M_b]
    exact_mod_cast h1
  have hprimes : (X : ℝ) / (4 * Real.log (P : ℝ)) ≤ (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ) := by
    have hlog2X_pos : 0 < 4 * Real.log ((2 * X : ℕ) : ℝ) :=
      mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * X)))
    refine (div_le_div_of_nonneg_left hX_pos.le hlog2X_pos ?_).trans (hPNT X hX_geX0)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * X))
      (by exact_mod_cast (h2X_le_Mb.trans hMbP))) (by norm_num)
  have hB_big : 2 * (4 : ℝ) ^ S'.card * (W : ℝ) * ((2 * X : ℕ) : ℝ) ≤ ((BohrSet S' r).card : ℝ) := by
    have hrB : B⁻¹ ≤ r := (inv_anti₀ (by positivity) hB₂B).trans hr_lo
    have hlow := bohrSet_card_lower_bound S' hr_pos (by linarith only [hr_8])
    have h1 : (1 / (2 * B)) ^ (d + 1) ≤ (r / 2) ^ S'.card := by
      have hle1 : 1 / (2 * B) ≤ 1 := by rw [div_le_one (by linarith only [hB10])]; linarith only [hB10]
      have hle_r : 1 / (2 * B) ≤ r / 2 := by rw [show 1 / (2 * B) = B⁻¹ / 2 by ring]; linarith only [hrB]
      exact (pow_le_pow_of_le_one (by positivity) hle1 hd'_le).trans (pow_le_pow_left₀ (by positivity) hle_r _)
    have h2 : 2 * (4 : ℝ) ^ S'.card * (W : ℝ) * ((2 * X : ℕ) : ℝ) ≤ 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (M_b : ℝ) := by
      have hXM : ((2 * X : ℕ) : ℝ) ≤ 2 * (M_b : ℝ) := by exact_mod_cast (h2X_le_Mb.trans (by omega : M_b ≤ 2 * M_b))
      have h4d : (4 : ℝ) ^ S'.card ≤ (4 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) hd'_le
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul h4d hXM (Nat.cast_nonneg _) (by positivity))
        (show 0 ≤ 2 * (W : ℝ) by positivity)
      calc 2 * (4 : ℝ) ^ S'.card * (W : ℝ) * ((2 * X : ℕ) : ℝ)
          = 2 * (W : ℝ) * ((4 : ℝ) ^ S'.card * ((2 * X : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (W : ℝ) * ((4 : ℝ) ^ (d + 1) * (2 * (M_b : ℝ))) := hmul
        _ = 4 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (M_b : ℝ) := by ring
    exact (h2.trans hBohr_big).trans ((mul_le_mul_of_nonneg_right h1 hPpos.le).trans hlow)
  set J := (Ioc X (2 * X)).filter Nat.Prime
  let Bp : ℕ → Finset (ZMod P) := fun p =>
    ((BohrSet S' r).filter (fun x => ((W * p : ℕ) : ℤ) ∣ signedVal P x)).erase 0
  set A := J.biUnion Bp
  have hAB : A ⊆ BohrSet S' r := Finset.biUnion_subset.mpr fun p _ x hx => (mem_filter.mp (mem_erase.mp hx).2).1
  have hAcard : ε_A * ((BohrSet S' r).card : ℝ) ≤ (A.card : ℝ) := by
    have h72 := bohr_prime_union_card_ge hP4 S' h1S hr_pos (by linarith only [hr_8]) hW (by omega) hprimes hB_big
    exact (show ε_A * ((BohrSet S' r).card : ℝ) =
      ((BohrSet S' r).card : ℝ) / ((16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4) by
      dsimp [ε_A]; ring).trans_le h72
  have hA : ∀ x ∈ A, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ torusDist ((q : ℝ) * quadBracket φ x x) ≤ M_diag * r ^ 2 := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨p, hpJ, hxBp⟩
    rcases mem_erase.mp hxBp with ⟨hx0, hxFilt⟩
    rcases mem_filter.mp hxFilt with ⟨hxB, hdvd⟩
    have hpI := mem_Ioc.mp (mem_filter.mp hpJ).1
    have hp1 : 1 ≤ p := by omega
    have hnx_pos : 0 < bohrNorm S' x := lt_of_lt_of_le (div_pos zero_lt_one hPpos) (bohrNorm_pos_of_ne_zero h1S hx0)
    have hnx_le : bohrNorm S' x ≤ r := (bohrNorm_le_iff_mem_bohrSet S' hr_pos.le x).mpr hxB
    obtain ⟨az, haz⟩ := hdvd
    have haz0 : az ≠ 0 := fun h0 => hx0 (by rw [← signedVal_cast_zmod P x, haz, h0, mul_zero, Int.cast_zero])
    set b_st : ℕ := az.natAbs
    have hb_st1 : 1 ≤ b_st := Int.natAbs_pos.mpr haz0
    have hWab_abs : ((W * p * b_st : ℕ) : ℝ) = |(signedVal P x : ℝ)| := by
      have h1 : W * p * b_st = (signedVal P x).natAbs := by
        rw [haz, Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have hWab_zmod : ((W * p * b_st : ℕ) : ZMod P) = x ∨ ((W * p * b_st : ℕ) : ZMod P) = -x := by
      rcases Int.natAbs_eq az with h1 | h1
      · left; rw [← signedVal_cast_zmod P x, haz]; dsimp [b_st]
        have hZ : (az : ZMod P) = (az.natAbs : ZMod P) := by simpa using congrArg (fun z : ℤ => (z : ZMod P)) h1
        push_cast; rw [hZ]
      · right; rw [← signedVal_cast_zmod P x, haz]; dsimp [b_st]
        have hZ : (az : ZMod P) = -(az.natAbs : ZMod P) := by simpa using congrArg (fun z : ℤ => (z : ZMod P)) h1
        push_cast; rw [hZ]; ring
    have hWab_bn : bohrNorm S' ((W * p * b_st : ℕ) : ZMod P) = bohrNorm S' x := by
      rcases hWab_zmod with h1 | h1; rw [h1]; rw [h1, bohrNorm_neg]
    have hWab_le : (W : ℝ) * (p : ℝ) * (b_st : ℝ) ≤ (P : ℝ) * bohrNorm S' x := by
      have : ((W * p * b_st : ℕ) : ℝ) = (W : ℝ) * (p : ℝ) * (b_st : ℝ) := by push_cast; ring
      rw [← this, hWab_abs]; exact abs_signedVal_le_mul_bohrNorm h1S x
    set U_s : ℕ := ⌊δ * (M_b : ℝ) / (64 * (p : ℝ))⌋₊
    have hUrat_ge : 2 * T_II ≤ δ * (M_b : ℝ) / (64 * (p : ℝ)) := by
      have hp2X : (p : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hpI.2
      calc 2 * T_II = δ * (M_b : ℝ) / (128 * (δ * (M_b : ℝ) / (256 * T_II))) := by
            field_simp [hδ.ne', (Nat.cast_pos.mpr hMb).ne', hTII_pos.ne']; ring
        _ ≤ δ * (M_b : ℝ) / (128 * (X : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hX_le])
        _ ≤ δ * (M_b : ℝ) / (64 * (p : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hp2X])
    have hUs_ge_T : T_II ≤ (U_s : ℝ) := by
      have hlt := Nat.lt_floor_add_one (δ * (M_b : ℝ) / (64 * (p : ℝ)))
      change δ * (M_b : ℝ) / (64 * (p : ℝ)) < (U_s : ℝ) + 1 at hlt; linarith only [hlt, hUrat_ge, hTII_ge1]
    have hUs1 : 1 ≤ U_s := by exact_mod_cast (hTII_ge1.trans hUs_ge_T)
    have hUs_le_rat : (U_s : ℝ) ≤ δ * (M_b : ℝ) / (64 * (p : ℝ)) := Nat.floor_le (by positivity)
    have hUs_ge_half : δ * (M_b : ℝ) / (128 * (p : ℝ)) ≤ (U_s : ℝ) := by
      have hlt := Nat.lt_floor_add_one (δ * (M_b : ℝ) / (64 * (p : ℝ)))
      have h1 : (1 : ℝ) ≤ (U_s : ℝ) := by exact_mod_cast hUs1
      change δ * (M_b : ℝ) / (64 * (p : ℝ)) < (U_s : ℝ) + 1 at hlt
      linarith [show δ * (M_b : ℝ) / (128 * (p : ℝ)) = (δ * (M_b : ℝ) / (64 * (p : ℝ))) / 2 by ring]
    have hUs_le_8T : (U_s : ℝ) ≤ 8 * T_II := by
      have hXp : (X : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpI.1.le
      calc (U_s : ℝ) ≤ δ * (M_b : ℝ) / (64 * (X : ℝ)) :=
            hUs_le_rat.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hXp]))
        _ ≤ δ * (M_b : ℝ) / (64 * (δ * (M_b : ℝ) / (512 * T_II))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hX_ge_half])
        _ = 8 * T_II := by field_simp [hδ.ne', (Nat.cast_pos.mpr hMb).ne', hTII_pos.ne']; ring
    have hUs_le_P : U_s ≤ P := by
      have h1 : (U_s : ℝ) ≤ (M_b : ℝ) :=
        hUs_le_rat.trans ((div_le_iff₀ (by positivity)).mpr (by
          have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
          have h1' : δ * (M_b : ℝ) ≤ 1 * (M_b : ℝ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
          have h2' : (M_b : ℝ) * 1 ≤ (M_b : ℝ) * (64 * (p : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hp1R]) (Nat.cast_nonneg _)
          linarith only [h1', h2']))
      exact (by exact_mod_cast h1 : U_s ≤ M_b).trans hMbP
    let v_arg : ℝ := min (δ * (K_b : ℝ) / (64 * (b_st : ℝ))) (ρ / ((U_s : ℝ) * bohrNorm S' x))
    set V_s : ℕ := ⌊v_arg⌋₊
    have hv_ge : 2 * T_II ≤ v_arg := by
      refine le_min ?_ ?_
      · have hb_le : (b_st : ℝ) ≤ (P : ℝ) * r / ((W : ℝ) * (X : ℝ)) := by
          have hXp : (X : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpI.1.le
          rw [le_div_iff₀ (by positivity)]
          calc (b_st : ℝ) * ((W : ℝ) * (X : ℝ)) ≤ (W : ℝ) * (p : ℝ) * (b_st : ℝ) := by
                have hm := mul_le_mul_of_nonneg_left hXp (show 0 ≤ (W : ℝ) * (b_st : ℝ) by positivity)
                linarith only [hm]
            _ ≤ (P : ℝ) * bohrNorm S' x := hWab_le
            _ ≤ (P : ℝ) * r := mul_le_mul_of_nonneg_left hnx_le hPpos.le
        have hstep1 : δ * (K_b : ℝ) * ((W : ℝ) * (X : ℝ)) / (64 * (P : ℝ) * r) ≤ δ * (K_b : ℝ) / (64 * (b_st : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (b_st : ℝ) * ((W : ℝ) * (X : ℝ)) ≤ (P : ℝ) * r :=
            (le_div_iff₀ (by positivity : 0 < (W : ℝ) * (X : ℝ))).mp hb_le
          have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 64 * δ * (K_b : ℝ) by positivity)
          linarith only [hm]
        have hstep2 : δ ^ 2 / (32768 * C_MK * T_II * r) ≤ δ * (K_b : ℝ) * ((W : ℝ) * (X : ℝ)) / (64 * (P : ℝ) * r) := by
          have hP_le : (P : ℝ) ≤ C_MK * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) :=
            (div_le_iff₀ (by positivity)).mp hCMK
          have hnum : δ ^ 2 * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) / (512 * T_II) ≤ δ * (K_b : ℝ) * ((W : ℝ) * (X : ℝ)) := by
            have hm := mul_le_mul_of_nonneg_left hX_ge_half (show 0 ≤ δ * (K_b : ℝ) * (W : ℝ) by positivity)
            have heq : δ * (K_b : ℝ) * (W : ℝ) * (δ * (M_b : ℝ) / (512 * T_II)) =
              δ ^ 2 * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) / (512 * T_II) := by ring
            linarith only [hm, heq]
          have hden : 64 * (P : ℝ) * r ≤ 64 * (C_MK * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ))) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by norm_num)) hr_pos.le
          calc δ ^ 2 / (32768 * C_MK * T_II * r)
              = (δ ^ 2 * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) / (512 * T_II)) /
                  (64 * (C_MK * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ))) * r) := by
                field_simp [(Nat.cast_pos.mpr hW).ne', (Nat.cast_pos.mpr hMb).ne',
                  (Nat.cast_pos.mpr hKb).ne', hTII_pos.ne', hr_pos.ne', (by linarith only [hCMK1] : C_MK ≠ 0)]; ring
            _ ≤ (δ * (K_b : ℝ) * ((W : ℝ) * (X : ℝ))) / (64 * (P : ℝ) * r) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
        have hstep3 : 2 * T_II ≤ δ ^ 2 / (32768 * C_MK * T_II * r) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := (le_div_iff₀ (by positivity : 0 < 65536 * C_MK * T_II ^ 2)).mp hr_V1
          linarith only [hm]
        exact hstep3.trans (hstep2.trans hstep1)
      · calc 2 * T_II ≤ ρ / (8 * T_II * r) := by
              rw [le_div_iff₀ (by positivity)]
              have hm := (le_div_iff₀ (by positivity : 0 < 16 * T_II ^ 2)).mp hr_V2
              linarith only [hm]
          _ ≤ ρ / ((U_s : ℝ) * bohrNorm S' x) :=
              div_le_div_of_nonneg_left hρ.le (by positivity) (mul_le_mul hUs_le_8T hnx_le hnx_pos.le (by positivity))
    have hVs_ge_T : T_II ≤ (V_s : ℝ) := by
      have hlt := Nat.lt_floor_add_one v_arg
      change v_arg < (V_s : ℝ) + 1 at hlt; linarith only [hlt, hv_ge, hTII_ge1]
    have hVs1 : 1 ≤ V_s := by exact_mod_cast (hTII_ge1.trans hVs_ge_T)
    have hVs_le_arg : (V_s : ℝ) ≤ v_arg := Nat.floor_le (by positivity)
    have hVs_ge_half : v_arg / 2 ≤ (V_s : ℝ) := by
      have hlt := Nat.lt_floor_add_one v_arg
      have h1 : (1 : ℝ) ≤ (V_s : ℝ) := by exact_mod_cast hVs1
      change v_arg < (V_s : ℝ) + 1 at hlt; linarith only [hlt, h1]
    have hVs_le_P : V_s ≤ P := by
      have h1 : (V_s : ℝ) ≤ (K_b : ℝ) :=
        (hVs_le_arg.trans (min_le_left _ _)).trans ((div_le_iff₀ (by positivity)).mpr (by
          have hb1R : (1 : ℝ) ≤ (b_st : ℝ) := by exact_mod_cast hb_st1
          have h1' : δ * (K_b : ℝ) ≤ 1 * (K_b : ℝ) := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)
          have h2' : (K_b : ℝ) * 1 ≤ (K_b : ℝ) * (64 * (b_st : ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hb1R]) (Nat.cast_nonneg _)
          linarith only [h1', h2']))
      exact (by exact_mod_cast h1 : V_s ≤ K_b).trans hKbP
    have hδ_le_star : δ_min ≤ (δ / 8) ^ 16 /
        (729 * M₁ ^ 16 * (4 * Real.log ((4 * U_s : ℕ) : ℝ)) * (4 * Real.log ((4 * V_s : ℕ) : ℝ))) := by
      have hlU : Real.log ((4 * U_s : ℕ) : ℝ) ≤ Real.log ((4 * P : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * U_s)) (by exact_mod_cast Nat.mul_le_mul_left 4 hUs_le_P)
      have hlV : Real.log ((4 * V_s : ℕ) : ℝ) ≤ Real.log ((4 * P : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * V_s)) (by exact_mod_cast Nat.mul_le_mul_left 4 hVs_le_P)
      have hlUp : 0 < 4 * Real.log ((4 * U_s : ℕ) : ℝ) := mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * U_s)))
      have hlVp : 0 < 4 * Real.log ((4 * V_s : ℕ) : ℝ) := mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < 4 * V_s)))
      dsimp [δ_min]; refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [sq, mul_assoc (729 * M₁ ^ 16)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hlU (by norm_num))
          (mul_le_mul_of_nonneg_left hlV (by norm_num)) hlVp.le hlog4P_pos.le) (by positivity)
    have hshift_bd : 4 * ((U_s * p : ℕ) : ℝ) * (K_b : ℝ) + 4 * ((V_s * b_st : ℕ) : ℝ) * (M_b : ℝ) ≤
        (δ / 4) * (M_b : ℝ) * (K_b : ℝ) := by
      have h1 : (U_s : ℝ) * (p : ℝ) ≤ δ * (M_b : ℝ) / 64 := by
        have hm := (le_div_iff₀ (by positivity : 0 < 64 * (p : ℝ))).mp hUs_le_rat; linarith only [hm]
      have h2 : (V_s : ℝ) * (b_st : ℝ) ≤ δ * (K_b : ℝ) / 64 := by
        have hm := (le_div_iff₀ (by positivity : 0 < 64 * (b_st : ℝ))).mp (hVs_le_arg.trans (min_le_left _ _)); linarith only [hm]
      have ha1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg (α := ℝ) K_b)
      have ha2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg (α := ℝ) M_b)
      have hsum12 : 4 * (δ * (M_b : ℝ) / 64) * (K_b : ℝ) + 4 * (δ * (K_b : ℝ) / 64) * (M_b : ℝ) =
          (δ / 8) * (M_b : ℝ) * (K_b : ℝ) := by ring
      have hnn : 0 ≤ δ * (M_b : ℝ) * (K_b : ℝ) := by positivity
      push_cast; linarith only [ha1, ha2, hsum12, hnn]
    have hab_bohr : ((U_s * V_s : ℕ) : ℝ) * bohrNorm S' ((W * p * b_st : ℕ) : ZMod P) ≤ ρ := by
      rw [hWab_bn]; push_cast
      have hm := (le_div_iff₀ (by positivity : 0 < (U_s : ℝ) * bohrNorm S' x)).mp (hVs_le_arg.trans (min_le_right _ _))
      linarith only [hm]
    have hT_star : (10 : ℝ) ^ 16 /
        ((δ / 8) ^ 16 / (729 * M₁ ^ 16 * (4 * Real.log ((4 * U_s : ℕ) : ℝ)) * (4 * Real.log ((4 * V_s : ℕ) : ℝ)))) ^ 12 ≤ T_II := by
      rw [show (10 : ℝ) ^ 16 = (10000000000000000 : ℝ) by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hδmin_pos 12) (pow_le_pow_left₀ hδmin_pos.le hδ_le_star 12)
    obtain ⟨q, hq1, hq_le, htd⟩ := shifted_typeII_bilinear_major_arc S hρ hφ t ψ₁ (by linarith only [hM₁])
      hψ₁_b hψ₁_supp hψ₁_L1 c_u c_v c_0 hMb hKb α β hα hβ hδ hδ1 hsum hp1 hb_st1 hUs1 hVs1
      hshift_bd hab_bohr (hT_star.trans hUs_ge_T) (hT_star.trans hVs_ge_T)
    have htd_x : torusDist ((q : ℝ) * quadBracket φ ((W * p * b_st : ℕ) : ZMod P) ((W * p * b_st : ℕ) : ZMod P)) =
        torusDist ((q : ℝ) * quadBracket φ x x) := by
      rcases hWab_zmod with h1 | h1
      · rw [h1]
      · rw [h1]; exact torusDist_quadBracket_neg hρ hφ (mem_bohrSet.mpr fun ξ hξ =>
          mem_bohrSet.mp (bohrSet_mono S' hr_ρ hxB) ξ (mem_insert_of_mem hξ)) q
    rw [htd_x] at htd
    have hUV_lb : c_prod / bohrNorm S' x ≤ (U_s : ℝ) * (V_s : ℝ) := by
      have h1 : (U_s : ℝ) * (v_arg / 2) ≤ (U_s : ℝ) * (V_s : ℝ) :=
        mul_le_mul_of_nonneg_left hVs_ge_half (Nat.cast_nonneg _)
      refine le_trans ?_ h1
      rcases le_total (ρ / ((U_s : ℝ) * bohrNorm S' x)) (δ * (K_b : ℝ) / (64 * (b_st : ℝ))) with hmin | hmin
      · rw [show v_arg = ρ / ((U_s : ℝ) * bohrNorm S' x) from min_eq_right hmin]
        have hUs_ne : (U_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc c_prod / bohrNorm S' x ≤ (ρ / 2) / bohrNorm S' x := div_le_div_of_nonneg_right (min_le_left _ _) hnx_pos.le
          _ = (U_s : ℝ) * (ρ / ((U_s : ℝ) * bohrNorm S' x) / 2) := by field_simp [hUs_ne, hnx_pos.ne']
      · rw [show v_arg = δ * (K_b : ℝ) / (64 * (b_st : ℝ)) from min_eq_left hmin]
        have hP_le : (P : ℝ) ≤ C_MK * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) := (div_le_iff₀ (by positivity)).mp hCMK
        have hstep : δ ^ 2 / (16384 * C_MK * bohrNorm S' x) ≤
            (δ * (M_b : ℝ) / (128 * (p : ℝ))) * (δ * (K_b : ℝ) / (64 * (b_st : ℝ)) / 2) := by
          have hrew : (δ * (M_b : ℝ) / (128 * (p : ℝ))) * (δ * (K_b : ℝ) / (64 * (b_st : ℝ)) / 2) =
              δ ^ 2 * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) / (16384 * ((W : ℝ) * (p : ℝ) * (b_st : ℝ))) := by
            field_simp [(Nat.cast_pos.mpr hW).ne', (Nat.cast_pos.mpr hp1).ne', (Nat.cast_pos.mpr hb_st1).ne']; ring
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
          calc δ ^ 2 * (16384 * ((W : ℝ) * (p : ℝ) * (b_st : ℝ)))
              ≤ δ ^ 2 * (16384 * ((P : ℝ) * bohrNorm S' x)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWab_le (by norm_num)) (sq_nonneg δ)
            _ ≤ δ ^ 2 * (16384 * (C_MK * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) * bohrNorm S' x)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_le hnx_pos.le) (by norm_num)) (sq_nonneg δ)
            _ = δ ^ 2 * ((W : ℝ) * (M_b : ℝ) * (K_b : ℝ)) * (16384 * C_MK * bohrNorm S' x) := by ring
        calc c_prod / bohrNorm S' x ≤ (δ ^ 2 / (16384 * C_MK)) / bohrNorm S' x :=
              div_le_div_of_nonneg_right (min_le_right _ _) hnx_pos.le
          _ = δ ^ 2 / (16384 * C_MK * bohrNorm S' x) := by ring
          _ ≤ (δ * (M_b : ℝ) / (128 * (p : ℝ))) * (δ * (K_b : ℝ) / (64 * (b_st : ℝ)) / 2) := hstep
          _ ≤ (U_s : ℝ) * (δ * (K_b : ℝ) / (64 * (b_st : ℝ)) / 2) :=
              mul_le_mul_of_nonneg_right hUs_ge_half (by positivity)
    refine ⟨q, hq1, hq_le.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hδmin_pos 7)
      (pow_le_pow_left₀ hδmin_pos.le hδ_le_star 7)), ?_⟩
    have hUV2 : (c_prod / bohrNorm S' x) ^ 2 ≤ (U_s : ℝ) ^ 2 * (V_s : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hUV_lb 2
    calc torusDist ((q : ℝ) * quadBracket φ x x)
        ≤ (10 : ℝ) ^ 40 / (δ_min ^ 22 * (c_prod / bohrNorm S' x) ^ 2) :=
          htd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
            rw [mul_assoc]
            exact mul_le_mul (pow_le_pow_left₀ hδmin_pos.le hδ_le_star 22) hUV2 (by positivity) (by positivity)))
      _ = M_diag * (bohrNorm S' x) ^ 2 := by dsimp [M_diag]; field_simp [hδmin_pos.ne', hcprod_pos.ne', hnx_pos.ne']
      _ ≤ M_diag * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bohrNorm_nonneg _ _) hnx_le 2) hMdiag_pos.le
  have hsmall : 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * (M_diag * r ^ 2) ≤ 1 := by
    have hKnn : 0 ≤ K_sm := by dsimp [K_sm]; positivity
    have hr2 : r ^ 2 ≤ 1 / (K_sm + 1) := by
      calc r ^ 2 ≤ (1 / Real.sqrt (K_sm + 1)) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_sq 2
        _ = 1 / (K_sm + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by linarith only [hKnn])]
    rw [show 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * (M_diag * r ^ 2) = K_sm * r ^ 2 by dsimp [K_sm]; ring]
    calc K_sm * r ^ 2 ≤ K_sm * (1 / (K_sm + 1)) := mul_le_mul_of_nonneg_left hr2 hKnn
      _ = K_sm / (K_sm + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith only [hKnn])).mpr (by linarith only [hKnn])
  exact corr_le_of_dense_diag_B hPp hH S hSd hρ hρc hκ0 hκ1 hρ_supp hρ_hi hφ t f hL₁ hE_nn hε_tgt
    hf_L1 hExp hB10 hB_ρ hB_dCL hB_κ hB_L1 hB_P hB_exp hr_pos (by linarith only [hr_ρ, hρ]) hreg
    A hAB hεA_pos hεA_le1 hQ0_1 hMdiag_pos hAcard hA hsmall
    ((inv_anti₀ hB₂pos hB₂_le_B).trans hεA_lo)
    (hQ0_hi.trans ((pow_le_pow_right₀ hB₂1 (by norm_num : 9 ≤ 10)).trans ((le_self_pow₀ hB₂10_1 (by norm_num)).trans hB₂B)))
    (hMdiag_hi.trans (by
      have h4 : B₂ ^ 4 ≤ B₂_10 := pow_le_pow_right₀ hB₂1 (by norm_num)
      calc B₂_10 ^ 3 * B₂ ^ 4 ≤ B₂_10 ^ 3 * B₂_10 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = B₂_10 ^ 4 := by ring
        _ ≤ B := hB₂B))
    ((inv_anti₀ (by positivity) hB₂B).trans hr_lo)

end

end MrtTt2018
