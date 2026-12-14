import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionPipe
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionTypeI
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionDensity

/-!
# Small-d Type I Reduction to the B-Pipeline
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

lemma torusDist_quadBracket_neg {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ) {x : ZMod P} (hx : x ∈ BohrSet S ρ) (q : ℕ) :
    torusDist ((q : ℝ) * quadBracket φ (-x) (-x)) = torusDist ((q : ℝ) * quadBracket φ x x) := by
  have hx20 : x ∈ BohrSet S (20 * ρ) := bohrSet_mono S (by linarith) hx
  have heR : eR (quadBracket φ (-x) (-x)) = eR (quadBracket φ x x) := by
    rw [eR_quadBracket_neg_left hρ hφ hx20 (neg_mem_bohrSet hx20), eR_neg,
      quadBracket_comm, eR_quadBracket_neg_left hρ hφ hx20 hx20, eR_neg, inv_inv]
  have h1 : eR (quadBracket φ (-x) (-x) - quadBracket φ x x) = 1 := by
    rw [sub_eq_add_neg, eR_add, eR_neg, heR, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
  rw [show (q : ℝ) * quadBracket φ (-x) (-x) = (q : ℝ) * quadBracket φ x x + (((q : ℤ) * k : ℤ) : ℝ) by
    push_cast; linear_combination (q : ℝ) * hk, torusDist_add_int]

set_option maxHeartbeats 600000 in
lemma small_d_typeI_implies_corr_le {P H d : ℕ} [NeZero P] (hPp : P.Prime) (hH : 1 ≤ H)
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
    (ψ : ZMod P → ℂ) {M₁ : ℝ} (hM₁ : 0 < M₁)
    (hψ_supp : ∀ x, x - t ∉ BohrSet S (2 * ρ) → ψ x = 0) (hψ_L1 : fourierL1 P ψ ≤ M₁)
    (c₀ : ZMod P) {d_ap L_ap : ℕ} (hd_ap : 1 ≤ d_ap) (hL_ap : 1 ≤ L_ap) (hdLP : d_ap * L_ap ≤ P)
    {δ : ℝ} (hδ : 0 < δ)
    (hsum : δ * (L_ap : ℝ) ≤
      ‖∑ m ∈ Icc 1 L_ap, ψ (c₀ + ((d_ap * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d_ap * m : ℕ) : ZMod P) - t))‖)
    (hB₁_Mδ : M₁ / δ ≤ B₁) (hB₁_P : (P : ℝ) / ((d_ap : ℝ) * (L_ap : ℝ)) ≤ B₁)
    (hB₁_ρ : B₁⁻¹ ≤ ρ) (hB₁_d : (4 : ℝ) ^ (d + 1) * (d_ap : ℝ) ≤ B₁) :
    ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (f h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
      ε_tgt / 4 := by
  set S' := insert (1 : ZMod P) S
  have h1S : (1 : ZMod P) ∈ S' := mem_insert_self 1 S
  have hd'_le : S'.card ≤ d + 1 := (Finset.card_insert_le 1 S).trans (Nat.add_le_add_right hSd 1)
  have hB₁1 : 1 ≤ B₁ := le_trans (by norm_num) hB₁10
  have hB₁pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁1
  have hB₁_le_B : B₁ ≤ B := (le_self_pow₀ hB₁1 (by norm_num)).trans hB₁B
  have hB10 : (10000000000 : ℝ) ≤ B := hB₁10.trans hB₁_le_B
  let c_I : ℝ := min (δ / (2 * M₁)) (14 * ρ)
  let ε_A : ℝ := 1 / ((4 : ℝ) ^ S'.card * (d_ap : ℝ))
  let Q₀ : ℝ := 1280 * (2 * M₁ / δ) ^ 4
  let M_diag : ℝ := 10240 * (2 * M₁ / δ) ^ 4 * ((P : ℝ) / (c_I * (d_ap : ℝ) * (L_ap : ℝ))) ^ 2
  have hcI_pos : 0 < c_I := lt_min (by positivity) (by positivity)
  have hεA_pos : 0 < ε_A := by dsimp [ε_A]; positivity
  have hεA_le1 : ε_A ≤ 1 := by
    dsimp [ε_A]; rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hd_ap)
  have hεA_lo : B₁⁻¹ ≤ ε_A := by
    dsimp [ε_A]; rw [one_div]; refine inv_anti₀ (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd'_le) (Nat.cast_nonneg _)).trans hB₁_d
  have hδ_le_M₁ : δ ≤ M₁ := by
    have htriv : ‖∑ m ∈ Icc 1 L_ap, ψ (c₀ + ((d_ap * m : ℕ) : ZMod P)) *
        eR (φ (c₀ + ((d_ap * m : ℕ) : ZMod P) - t))‖ ≤ M₁ * (L_ap : ℝ) := by
      calc _ ≤ ∑ _m ∈ Icc 1 L_ap, M₁ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by
              rw [norm_mul, norm_eR, mul_one]; exact (norm_le_fourierL1 P ψ _).trans hψ_L1)
        _ = M₁ * (L_ap : ℝ) := by simp [mul_comm]
    nlinarith [show (0 : ℝ) < (L_ap : ℝ) from Nat.cast_pos.mpr hL_ap]
  have hQ0_1 : 1 ≤ Q₀ := by
    have : (1 : ℝ) ≤ 2 * M₁ / δ := by rw [one_le_div hδ]; linarith
    dsimp [Q₀]; nlinarith [one_le_pow₀ (n := 4) this]
  have h2Mδ_pow : (2 * M₁ / δ) ^ 4 ≤ 16 * B₁ ^ 4 := by
    calc (2 * M₁ / δ) ^ 4 = 16 * (M₁ / δ) ^ 4 := by ring
      _ ≤ 16 * B₁ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB₁_Mδ 4) (by norm_num)
  have hQ0_hi : Q₀ ≤ B₁ ^ 5 := by
    dsimp [Q₀]
    calc 1280 * (2 * M₁ / δ) ^ 4 ≤ 1280 * (16 * B₁ ^ 4) := mul_le_mul_of_nonneg_left h2Mδ_pow (by norm_num)
      _ = 20480 * B₁ ^ 4 := by ring
      _ ≤ B₁ * B₁ ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hB₁10]) (by positivity)
      _ = B₁ ^ 5 := by ring
  have hcI_lo : (2 * B₁)⁻¹ ≤ c_I := by
    refine le_min ?_ ?_
    · rw [show δ / (2 * M₁) = (2 * (M₁ / δ))⁻¹ by rw [mul_inv, inv_div]; ring]
      exact inv_anti₀ (by positivity) (by linarith only [hB₁_Mδ])
    · exact (inv_anti₀ hB₁pos (by linarith only [hB₁pos])).trans (hB₁_ρ.trans (by linarith only [hρ]))
  have hMdiag_pos : 0 < M_diag := by
    dsimp [M_diag]; have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
    have : 0 < (d_ap : ℝ) := Nat.cast_pos.mpr hd_ap; have : 0 < (L_ap : ℝ) := Nat.cast_pos.mpr hL_ap
    positivity
  have hMdiag_hi : M_diag ≤ B₁ ^ 9 := by
    have hfrac : (P : ℝ) / (c_I * (d_ap : ℝ) * (L_ap : ℝ)) ≤ 2 * B₁ ^ 2 := by
      have h1 : (P : ℝ) / (c_I * (d_ap : ℝ) * (L_ap : ℝ)) = c_I⁻¹ * ((P : ℝ) / ((d_ap : ℝ) * (L_ap : ℝ))) := by ring
      rw [h1]
      have hci : c_I⁻¹ ≤ 2 * B₁ := by
        have := inv_anti₀ (by positivity : 0 < (2 * B₁)⁻¹) hcI_lo; rwa [inv_inv] at this
      calc c_I⁻¹ * ((P : ℝ) / ((d_ap : ℝ) * (L_ap : ℝ))) ≤ (2 * B₁) * B₁ :=
            mul_le_mul hci hB₁_P (by positivity) (by positivity)
        _ = 2 * B₁ ^ 2 := by ring
    dsimp [M_diag]
    calc 10240 * (2 * M₁ / δ) ^ 4 * ((P : ℝ) / (c_I * (d_ap : ℝ) * (L_ap : ℝ))) ^ 2
        ≤ 10240 * (16 * B₁ ^ 4) * (2 * B₁ ^ 2) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hfrac 2) (by positivity) (by positivity)
      _ = 655360 * B₁ ^ 8 := by ring
      _ ≤ B₁ * B₁ ^ 8 := mul_le_mul_of_nonneg_right (by linarith only [hB₁10]) (by positivity)
      _ = B₁ ^ 9 := by ring
  let K_sm : ℝ := 16 * ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) * M_diag
  let r₀ : ℝ := min (min ρ (1 / 8)) (1 / Real.sqrt (K_sm + 1))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hρ (by norm_num)) (by dsimp [K_sm]; positivity)
  obtain ⟨r, hr_mem, hreg⟩ := exists_regular_bohr S' hr₀_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hr₀_pos) hr_mem.1
  have hr_ρ : r ≤ ρ := hr_mem.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_8 : r ≤ 1 / 8 := hr_mem.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_sq : r ≤ 1 / Real.sqrt (K_sm + 1) := hr_mem.2.trans (min_le_right _ _)
  have hr_lo : (B₁ ^ 10)⁻¹ ≤ r := by
    have hr₀_lo : (B₁ ^ 9)⁻¹ ≤ r₀ := by
      refine le_min (le_min ?_ ?_) ?_
      · exact (inv_anti₀ hB₁pos (le_self_pow₀ hB₁1 (by norm_num : 9 ≠ 0))).trans hB₁_ρ
      · rw [one_div]
        exact inv_anti₀ (by norm_num) ((by linarith only [hB₁10] : (8 : ℝ) ≤ B₁).trans (le_self_pow₀ hB₁1 (by norm_num : 9 ≠ 0)))
      · rw [one_div]; refine inv_anti₀ (Real.sqrt_pos.mpr (by dsimp [K_sm]; positivity)) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        have hceil : ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) ≤ B₁ ^ 7 := by
          have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 / (ε_A / (2 * Q₀)) by positivity)
          have h32 : 16 / (ε_A / (2 * Q₀)) ≤ 32 * B₁ ^ 6 := by
            rw [div_div_eq_mul_div, div_eq_mul_inv]
            have hinv : ε_A⁻¹ ≤ B₁ := by have := inv_anti₀ (by positivity : 0 < B₁⁻¹) hεA_lo; rwa [inv_inv] at this
            calc 16 * (2 * Q₀) * ε_A⁻¹ ≤ 32 * B₁ ^ 5 * B₁ :=
                  mul_le_mul (by linarith) hinv (by positivity) (by positivity)
              _ = 32 * B₁ ^ 6 := by ring
          have h1_6 : (1 : ℝ) ≤ B₁ ^ 6 := one_le_pow₀ hB₁1
          calc ((⌈16 / (ε_A / (2 * Q₀))⌉₊ : ℕ) : ℝ) ≤ 33 * B₁ ^ 6 := by linarith only [hlt, h32, h1_6]
            _ ≤ B₁ * B₁ ^ 6 := mul_le_mul_of_nonneg_right (by linarith only [hB₁10]) (by positivity)
            _ = B₁ ^ 7 := by ring
        have hK16 : K_sm ≤ 16 * B₁ ^ 16 := by
          dsimp [K_sm]
          calc _ ≤ 16 * B₁ ^ 7 * B₁ ^ 9 := mul_le_mul (by linarith) hMdiag_hi hMdiag_pos.le (by positivity)
            _ = 16 * B₁ ^ 16 := by ring
        have h1_16 : (1 : ℝ) ≤ B₁ ^ 16 := one_le_pow₀ hB₁1
        calc K_sm + 1 ≤ 17 * B₁ ^ 16 := by linarith only [hK16, h1_16]
          _ ≤ B₁ * B₁ ^ 16 := mul_le_mul_of_nonneg_right (by linarith only [hB₁10]) (by positivity)
          _ ≤ B₁ ^ 18 := by rw [← pow_succ']; exact pow_le_pow_right₀ hB₁1 (by norm_num)
          _ = (B₁ ^ 9) ^ 2 := by ring
    exact (inv_pow_le_div 2 hB₁1 (by norm_num) (by linarith only [hB₁10]) 9).trans
      ((div_le_div_of_nonneg_right hr₀_lo (by norm_num)).trans hr_mem.1)
  set A := (BohrSet S' r).filter (fun x => (d_ap : ℤ) ∣ signedVal P x)
  have hAcard : ε_A * ((BohrSet S' r).card : ℝ) ≤ (A.card : ℝ) := by
    have h71 := bohr_divisible_card_ge S' h1S hr_pos (by linarith only [hr_8]) hd_ap
    simpa [ε_A, one_div, div_eq_mul_inv, mul_comm] using h71
  have hA : ∀ x ∈ A, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ torusDist ((q : ℝ) * quadBracket φ x x) ≤ M_diag * r ^ 2 := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxB, hdvd⟩
    obtain ⟨q, hq1, hq_le, htd⟩ := typeI_divisible_diag_bound S hρ hφ t c₀ ψ hM₁ hψ_supp hψ_L1
      hd_ap hL_ap hdLP hδ hsum x (bohrSet_mono S' hr_ρ hxB) hdvd
    have hbn : bohrNorm S' x ≤ r := (bohrNorm_le_iff_mem_bohrSet S' hr_pos.le x).mpr hxB
    exact ⟨q, hq1, hq_le, htd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bohrNorm_nonneg _ _) hbn 2) hMdiag_pos.le)⟩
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
    A (Finset.filter_subset _ _) hεA_pos hεA_le1 hQ0_1 hMdiag_pos hAcard hA hsmall
    ((inv_anti₀ hB₁pos hB₁_le_B).trans hεA_lo)
    (hQ0_hi.trans ((pow_le_pow_right₀ hB₁1 (by norm_num : 5 ≤ 10)).trans hB₁B))
    (hMdiag_hi.trans ((pow_le_pow_right₀ hB₁1 (by norm_num : 9 ≤ 10)).trans hB₁B))
    ((inv_anti₀ (pow_pos hB₁pos 10) hB₁B).trans hr_lo)

end

end MrtTt2018
