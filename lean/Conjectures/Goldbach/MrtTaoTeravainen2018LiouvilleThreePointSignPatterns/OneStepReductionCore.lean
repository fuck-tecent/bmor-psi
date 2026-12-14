import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionReduce
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCase1
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionCase2
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransference

/-!
# One-Step Reduction Core: Master Proof of `LambdaSubLambdaQOrthogProp`

Pure Mathlib module proving `lambda_sub_lambdaQ_orthog_locQuad_core`, parameterized on the
uniform GRH linear exponential-sum cancellation hypothesis for von Mangoldt minus `lambdaQ`.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real

noncomputable section

private lemma pow_eq_of_nat_eq (x : ℝ) {a b : ℕ} (h : a = b) : x ^ a = x ^ b := by
  subst h; rfl

private lemma pow_tower_B {C₀ L : ℝ} (d : ℕ) :
    let L1000 := ((L ^ 10) ^ 10) ^ 10
    let B₀ := C₀ * L1000 ^ 2
    ((((B₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) =
      ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * L ^ (1600000 * pipeExpC d) := by
  intro L1000 B₀
  have h1 : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc (((L ^ 10) ^ 10) ^ 10) ^ 2 = L ^ (10 * 10 * 10 * 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have h2 : ((B₀ ^ 4) ^ 10) ^ 20 = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (1600000 : ℕ) := by
    calc (((C₀ * L1000 ^ 2) ^ 4) ^ 10) ^ 20
        = (((C₀ ^ 4) ^ 10) ^ 20) * (((L ^ (2000 : ℕ)) ^ 4) ^ 10) ^ 20 := by
          rw [h1, mul_pow, mul_pow, mul_pow]
      _ = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (2000 * 4 * 10 * 20) := by
          rw [← pow_mul L 2000 4, ← pow_mul L (2000 * 4) 10, ← pow_mul L (2000 * 4 * 10) 20]
      _ = (((C₀ ^ 4) ^ 10) ^ 20) * L ^ (1600000 : ℕ) :=
          congrArg ((((C₀ ^ 4) ^ 10) ^ 20) * ·) (pow_eq_of_nat_eq L (by decide))
  rw [h2, mul_pow, ← pow_mul L 1600000 (pipeExpC d)]

private lemma pow_tower_Bohr {C₀ L : ℝ} (d : ℕ) :
    let L1000 := ((L ^ 10) ^ 10) ^ 10
    let B := ((C₀ * L1000 ^ 2) ^ 4) ^ 10
    (2 * B) ^ (d + 1) = (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1)) := by
  intro L1000 B
  have h1 : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc (((L ^ 10) ^ 10) ^ 10) ^ 2 = L ^ (10 * 10 * 10 * 2) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have h2 : 2 * B = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (80000 : ℕ) := by
    calc 2 * ((C₀ * L1000 ^ 2) ^ 4) ^ 10
        = (2 * ((C₀ ^ 4) ^ 10)) * ((L ^ (2000 : ℕ)) ^ 4) ^ 10 := by
          rw [h1, mul_pow, mul_pow, mul_assoc]
      _ = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (2000 * 4 * 10) := by
          rw [← pow_mul L 2000 4, ← pow_mul L (2000 * 4) 10]
      _ = (2 * ((C₀ ^ 4) ^ 10)) * L ^ (80000 : ℕ) :=
          congrArg ((2 * ((C₀ ^ 4) ^ 10)) * ·) (pow_eq_of_nat_eq L (by decide))
  rw [h2, mul_pow, ← pow_mul L 80000 (d + 1)]

set_option maxHeartbeats 800000 in
/-- Master pure-Mathlib One-Step Reduction theorem: uniform GRH linear exponential-sum
cancellation for von Mangoldt minus `lambdaQ` implies `LambdaSubLambdaQOrthogProp`. -/
theorem lambda_sub_lambdaQ_orthog_locQuad_core
    (hExpSum :
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ), 16 ≤ N → ∀ (α : ℝ),
          ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              (((ArithmeticFunction.vonMangoldt n - lambdaQ (roughQ N) n : ℝ) : ℂ) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)))‖ ≤
            C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))) :
    LambdaSubLambdaQOrthogProp := by
  classical
  obtain ⟨c_e, hc_e, C_e, hC_e, hExpAll⟩ := hExpSum
  obtain ⟨c_fl, hc_fl, C_fl, hC_fl, hFL⟩ := lambdaQW_fl_approx
  obtain ⟨X₀, hX₀, hPNT⟩ := primes_in_dyadic_card_ge
  intro w hw M d hM ρ_min κ_min ε hρ_min hκ_min hκ_min1 hε
  obtain ⟨W, hW_def⟩ : ∃ x : ℕ, x = primorial w := ⟨primorial w, rfl⟩
  have hW_eq : primorialW w = W := hW_def.symm
  have hW_prim : primorial w = W := hW_def.symm
  have hWpos : 1 ≤ W := by rw [hW_def]; exact primorial_pos w
  have hW2 : 2 ≤ W := by
    rw [hW_def]
    exact Nat.le_of_dvd (primorial_pos w)
      (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hw⟩, Nat.prime_two⟩))
  have hWposR : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hWpos
  obtain ⟨M₀, hM₀_def⟩ : ∃ x : ℝ, x = (3 / κ_min) ^ d := ⟨_, rfl⟩
  have hM₀_ge1 : 1 ≤ M₀ := by rw [hM₀_def]; exact one_le_pow₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1]))
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  obtain ⟨ε_tgt, hεt_def⟩ : ∃ x : ℝ, x = 3 * ε := ⟨_, rfl⟩
  have hε_tgt : 0 < ε_tgt := by rw [hεt_def]; positivity
  obtain ⟨c_II, hcII_def⟩ : ∃ x : ℝ, x = min (ε / (32 * (W : ℝ) * Real.exp 8)) (ε / (32 * 512)) := ⟨_, rfl⟩
  have hcII_pos : 0 < c_II := by rw [hcII_def]; exact lt_min (by positivity) (by positivity)
  have hcII_le1 : c_II ≤ ε / (32 * (W : ℝ) * Real.exp 8) := by rw [hcII_def]; exact min_le_left _ _
  have hcII_le2 : c_II ≤ ε / (32 * 512) := by rw [hcII_def]; exact min_le_right _ _
  obtain ⟨c_δ, hcδ_def⟩ : ∃ x : ℝ, x = min 1 (c_II / (144 * (W : ℝ))) := ⟨_, rfl⟩
  have hcδ_pos : 0 < c_δ := by rw [hcδ_def]; exact lt_min zero_lt_one (by positivity)
  have hcδ_le1 : c_δ ≤ 1 := by rw [hcδ_def]; exact min_le_left _ _
  have hcδ_le2 : c_δ ≤ c_II / (144 * (W : ℝ)) := by rw [hcδ_def]; exact min_le_right _ _
  obtain ⟨c_δmin, hcδmin_def⟩ : ∃ x : ℝ, x = (c_δ / 8) ^ 16 / (729 * (8 * M₀) ^ 16 * 64) := ⟨_, rfl⟩
  have hcδmin_pos : 0 < c_δmin := by rw [hcδmin_def]; positivity
  obtain ⟨C_Mb, hCMb_def⟩ : ∃ x : ℝ, x = max (2 : ℝ) (X₀ : ℝ) * (256 * (10000000000000000 : ℝ) / (c_δmin ^ 12 * c_δ)) := ⟨_, rfl⟩
  have hCMb_pos : 0 < C_Mb := by rw [hCMb_def]; positivity
  obtain ⟨C₀, hC₀_def⟩ : ∃ x : ℝ, x =
      max (max (max (10000000000 : ℝ) ρ_min⁻¹) (max (((d + 1 : ℕ) : ℝ) * latConst (d + 1)) M₀))
        (max (max ((3 + 8 * Real.exp 8) / ε_tgt) (max c_δmin⁻¹ c_δ⁻¹))
          (max (max (max 1 (576 * (M : ℝ) * (W : ℝ) / c_II)) ((16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16))
            (max (50000 * max M₀ (M : ℝ) / c_II) ((4 : ℝ) ^ (d + 1))))) := ⟨_, rfl⟩
  have hC₀10 : (10000000000 : ℝ) ≤ C₀ := by
    rw [hC₀_def]; exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC₀pos : 0 < C₀ := by linarith only [hC₀10]
  have hC₀1 : 1 ≤ C₀ := by linarith only [hC₀10]
  obtain ⟨H_sh, _, hShift⟩ := lambdaQ_roughQ_shift_l1_le hw (show 0 < ε / 4 by linarith only [hε])
  obtain ⟨C_p1, hCp1_def⟩ : ∃ x : ℝ, x =
      ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * max (2 * (W : ℝ) * C_e) (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) := ⟨_, rfl⟩
  let K_p1 : ℕ := 1600000 * pipeExpC d + 3
  have hCp1_pos : 0 < C_p1 := by
    rw [hCp1_def]
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity : 0 < 2 * (W : ℝ) * C_e) (le_max_left _ _))
  obtain ⟨H_e1, _, hHe1⟩ := exists_large_H_log hc_e hCp1_pos (show 0 < min (ε_tgt / 16) 1 by positivity) K_p1
  obtain ⟨C_p2, hCp2_def⟩ : ∃ x : ℝ, x =
      8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) := ⟨_, rfl⟩
  let K_p2 : ℕ := 80000 * (d + 1)
  have hCp2_pos : 0 < C_p2 := by rw [hCp2_def]; positivity
  obtain ⟨H_e2, _, hHe2⟩ := exists_large_H_log (c := 1) (C := C_p2) (η := 1) (by norm_num) hCp2_pos zero_lt_one K_p2
  obtain ⟨H_fl, _, hHfl⟩ := exists_large_H_log hc_fl hC_fl (show 0 < ε / (16 * (W : ℝ)) by positivity) 0
  obtain ⟨C_tail, hCtail_def⟩ : ∃ x : ℝ, x = max (128 * (W : ℝ) * Real.exp 8 / ε + 1) (64 / ε + 1) := ⟨_, rfl⟩
  have hCtail_pos : 0 < C_tail := by
    rw [hCtail_def]; exact lt_of_lt_of_le (by positivity : 0 < 64 / ε + 1) (le_max_right _ _)
  obtain ⟨H_tl, _, hHtl⟩ := exists_large_H_log (c := 1) (C := C_tail) (η := 1) (by norm_num) hCtail_pos zero_lt_one 6006
  obtain ⟨L_min, hLmin_def⟩ : ∃ x : ℝ, x =
      max (max 16 (Real.log ((2 * W : ℕ) : ℝ) + Real.log ((8 * M : ℕ) : ℝ) + 2))
        (max (max (8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1) (1 + Real.sqrt (300000 * (W : ℝ) / ε)))
          (max (128 * (W : ℝ) ^ 2 * 36 / c_II + 1) ((Real.log (2 * (w : ℝ) + 2)) ^ 10 + 2))) := ⟨_, rfl⟩
  let H_sqε : ℕ := ⌈(16 / ε_tgt) ^ 2⌉₊ + 1
  let H₀ : ℕ := max (max (max 16 H_sh) (max H_e1 H_e2)) (max (max H_fl H_tl) (max H_sqε (⌈Real.exp L_min⌉₊ + 1)))
  refine ⟨H₀, le_trans (by norm_num : 1 ≤ 16)
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)),
    fun H P _ hH hPp hP_lo hP_hi b hb hbcop S ρ ρ_c κ φ t hSd hρ_lo hρ_hi hρc_lo hκ_lo hκ_hi hρ_supp _ hφ => ?_⟩
  rw [hW_eq] at hb hbcop ⊢
  have hH16 : 16 ≤ H := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPp.pos
  have hρ : 0 < ρ := lt_of_lt_of_le hρ_min hρ_lo
  have hρc : 0 < ρ_c := lt_of_lt_of_le hρ_min hρc_lo
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ_min hκ_lo
  have hb1 : 1 ≤ b := by
    by_contra h0; have hb0 : b = 0 := by omega
    rw [hb0, Nat.coprime_zero_left] at hbcop; omega
  obtain ⟨L, hL_def⟩ : ∃ x : ℝ, x = Real.log (H : ℝ) := ⟨_, rfl⟩
  have hL_ge : L_min ≤ L := by
    have h1 : Real.exp L_min ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH)))))
    rw [hL_def]; simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hL16 : (16 : ℝ) ≤ L := by
    rw [hLmin_def] at hL_ge; exact (le_max_left _ _).trans ((le_max_left _ _).trans hL_ge)
  have hLpos : 0 < L := by linarith only [hL16]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
  obtain ⟨N, hN_def⟩ : ∃ x : ℕ, x = W * H + b := ⟨_, rfl⟩
  have hN16 : 16 ≤ N := by rw [hN_def]; exact hH16.trans ((Nat.le_mul_of_pos_left H hWpos).trans (Nat.le_add_right _ _))
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * L := by
    have h1 : (N : ℝ) ≤ ((2 * W : ℕ) : ℝ) * (H : ℝ) := by
      rw [hN_def]; push_cast
      have hbW : (b : ℝ) ≤ (W : ℝ) := by exact_mod_cast hb.le
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
      nlinarith only [hH1, hWposR, hbW]
    have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) h1
    rw [Real.log_mul (by positivity) hHpos.ne', ← hL_def] at h2
    have h3 : Real.log ((2 * W : ℕ) : ℝ) + Real.log ((8 * M : ℕ) : ℝ) + 2 ≤ L := by
      rw [hLmin_def] at hL_ge; exact (le_max_right _ _).trans ((le_max_left _ _).trans hL_ge)
    have h4 : 0 ≤ Real.log ((8 * M : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 8 * M))
    linarith only [h2, h3, h4]
  have hlog4P_le : Real.log ((4 * P : ℕ) : ℝ) ≤ 2 * L := by
    have h1 : ((4 * P : ℕ) : ℝ) ≤ ((8 * M : ℕ) : ℝ) * (H : ℝ) := by
      have : 4 * P ≤ (8 * M) * H :=
        (Nat.mul_le_mul_left 4 hP_hi).trans_eq (by ring)
      exact_mod_cast this
    have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 4 * P)) h1
    rw [Real.log_mul (by positivity) hHpos.ne', ← hL_def] at h2
    have h3 : Real.log ((2 * W : ℕ) : ℝ) + Real.log ((8 * M : ℕ) : ℝ) + 2 ≤ L := by
      rw [hLmin_def] at hL_ge; exact (le_max_right _ _).trans ((le_max_left _ _).trans hL_ge)
    have h4 : 0 ≤ Real.log ((2 * W : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * W))
    linarith only [h2, h3, h4]
  have hlogP_le : Real.log (P : ℝ) ≤ 2 * L :=
    (Real.log_le_log hPpos (by exact_mod_cast (by omega : P ≤ 4 * P))).trans hlog4P_le
  have hlogN_ge : L ≤ Real.log (N : ℝ) := by
    rw [hL_def]
    exact Real.log_le_log hHpos (by exact_mod_cast (by rw [hN_def]; exact (Nat.le_mul_of_pos_left H hWpos).trans (Nat.le_add_right _ _) : H ≤ N))
  -- Cutoff `ψ` and target function `f₂`
  let ψ : ZMod P → ℂ := fun x => (bohrCutoff S ρ_c κ (x - t) : ℂ)
  have hψ_b : ∀ z, ‖ψ z‖ ≤ 1 := fun z => by
    dsimp [ψ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bohrCutoff_nonneg S ρ_c κ _)]
    exact bohrCutoff_le_one S (mul_pos hρc hκ0).le _
  have hψ_supp : ∀ z, z - t ∉ BohrSet S (2 * ρ) → ψ z = 0 := fun z hz => by
    dsimp [ψ]; rw [bohrCutoff_eq_zero_of_not_mem S fun h => hz (bohrSet_mono S hρ_supp h), Complex.ofReal_zero]
  have hψ_L1 : fourierL1 P ψ ≤ M₀ := by
    have h1 : ψ = fun x => (bohrCutoff S ρ_c κ (-t + 1 * x) : ℂ) := by ext x; dsimp [ψ]; congr 2; ring
    rw [h1, hM₀_def]
    refine (fourierL1_comp_affine_le P (fun x => (bohrCutoff S ρ_c κ x : ℂ)) (-t) 1).trans ?_
    refine (fourierL1_bohrCutoff_le S hρc hκ0 hκ_hi).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hκ_min hκ_lo) _).trans
      (pow_le_pow_right₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1])) hSd)
  have hF_ap_le1 : ∀ n, ‖F_ap W b H P ψ φ t n‖ ≤ 1 := fun n => by
    unfold F_ap; split_ifs
    · rw [norm_mul, norm_eR, mul_one]; exact hψ_b _
    · simp
  let f₂ : ℕ → ℝ := fun h => ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ N) (W * h + b)
  obtain ⟨L₁, hL₁_def⟩ : ∃ x : ℝ, x = (2 + 8 * Real.exp 8) * L ^ 3 + 1 := ⟨_, rfl⟩
  have hL₁_ge1 : 1 ≤ L₁ := by rw [hL₁_def]; linarith only [show 0 ≤ (2 + 8 * Real.exp 8) * L ^ 3 by positivity]
  have hf₂_L1 : (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |f₂ h| ≤ L₁ := by
    have hpt : ∀ h ∈ Icc 1 H, |f₂ h| ≤ L₁ := fun h hh => by
      have hhI := mem_Icc.mp hh
      have h1 : |ArithmeticFunction.vonMangoldt (W * h + b)| ≤ 2 * L := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (by exact_mod_cast (Nat.add_pos_right (W * h) hb1 : 0 < W * h + b))
            (by exact_mod_cast (by rw [hN_def]; exact Nat.add_le_add_right (Nat.mul_le_mul_left W hhI.2) b : W * h + b ≤ N))).trans hlogN_le)
      have h2 : |lambdaQ (roughQ N) (W * h + b)| ≤ 8 * Real.exp 8 * L ^ 3 := by
        rw [abs_of_nonneg (lambdaQ_nonneg _ _)]
        calc lambdaQ (roughQ N) (W * h + b) ≤ Real.exp 8 * (Real.log (N : ℝ)) ^ 3 := lambdaQ_roughQ_le_exp8_log3 hN16 _
          _ ≤ Real.exp 8 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hlogN_ge, hLpos]) hlogN_le 3) (Real.exp_pos 8).le
          _ = 8 * Real.exp 8 * L ^ 3 := by ring
      have hL_L3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
      calc |f₂ h| ≤ |ArithmeticFunction.vonMangoldt (W * h + b)| + |lambdaQ (roughQ N) (W * h + b)| := abs_sub _ _
        _ ≤ 2 * L + 8 * Real.exp 8 * L ^ 3 := by linarith only [h1, h2]
        _ ≤ L₁ := by rw [hL₁_def, add_mul]; linarith only [hL_L3]
    calc _ ≤ (H : ℝ)⁻¹ * ∑ _h ∈ Icc 1 H, L₁ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = L₁ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hHpos.ne', one_mul]
  obtain ⟨E_exp, hEexp_def⟩ : ∃ x : ℝ, x =
      2 * (W : ℝ) * C_e * Real.exp (-c_e * L ^ (1 / 10 : ℝ)) +
        (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ) := ⟨_, rfl⟩
  have hE_nn : 0 ≤ E_exp := by
    rw [hEexp_def]
    have : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hWpos)
    have : 0 ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge, hLpos]
    positivity
  have hExp_f₂ : ∀ α : ℝ, ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * eR (α * (h : ℝ))‖ ≤ E_exp := by
    rw [hEexp_def, hL_def]
    have hExp := linear_exp_sum_on_ap hw hH16 (by rwa [hW_prim]) (by rwa [hW_prim]) hc_e hC_e
      fun α => hExpAll (primorial w * H + b) (by rwa [hW_prim, ← hN_def]) α
    intro α; simpa only [hW_prim, ← hN_def] using hExp α
  -- Opaque scale tower `L1000, B₀, B₁, B`
  obtain ⟨L1000, hL1000_def⟩ : ∃ x : ℝ, x = ((L ^ 10) ^ 10) ^ 10 := ⟨_, rfl⟩
  have hL1000_ge1 : 1 ≤ L1000 := by rw [hL1000_def]; exact one_le_pow₀ (one_le_pow₀ (one_le_pow₀ hL1))
  have hL_pow_le : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b := fun hab => pow_le_pow_right₀ hL1 hab
  have hL1000_eq : L1000 = L ^ (1000 : ℕ) := by
    rw [hL1000_def]
    calc ((L ^ 10) ^ 10) ^ 10 = L ^ (10 * 10 * 10) := by rw [← pow_mul, ← pow_mul]
      _ = L ^ (1000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hL1000_sq : L1000 ^ 2 = L ^ (2000 : ℕ) := by
    calc L1000 ^ 2 = (L ^ (1000 : ℕ)) ^ 2 := by rw [hL1000_eq]
      _ = L ^ (1000 * 2) := by rw [← pow_mul L 1000 2]
      _ = L ^ (2000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hL1000_cu : L1000 ^ 3 = L ^ (3000 : ℕ) := by
    calc L1000 ^ 3 = (L ^ (1000 : ℕ)) ^ 3 := by rw [hL1000_eq]
      _ = L ^ (1000 * 3) := by rw [← pow_mul L 1000 3]
      _ = L ^ (3000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  obtain ⟨B₀, hB₀_def⟩ : ∃ x : ℝ, x = C₀ * L1000 ^ 2 := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁_def⟩ : ∃ x : ℝ, x = B₀ ^ 4 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = B₁ ^ 10 := ⟨_, rfl⟩
  have hB₀10 : (10000000000 : ℝ) ≤ B₀ := by
    rw [hB₀_def]; exact hC₀10.trans (le_mul_of_one_le_right hC₀pos.le (one_le_pow₀ hL1000_ge1))
  have hB₀1 : (1 : ℝ) ≤ B₀ := by linarith only [hB₀10]
  have hB₁10 : (10000000000 : ℝ) ≤ B₁ := by
    rw [hB₁_def]; exact hB₀10.trans (le_self_pow₀ hB₀1 (by norm_num))
  have hB₁1 : (1 : ℝ) ≤ B₁ := by linarith only [hB₁10]
  have hB₁_le_B : B₁ ≤ B := by rw [hB_def]; exact le_self_pow₀ hB₁1 (by norm_num)
  have hB_pos : 0 < B := by linarith only [hB₁10, hB₁_le_B]
  have hB₀_le_B₁ : B₀ ≤ B₁ := by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num)
  have hB₀_le_B : B₀ ≤ B := hB₀_le_B₁.trans hB₁_le_B
  have hB₂B : (B₀ ^ 10) ^ 4 ≤ B := by
    rw [hB_def, hB₁_def, ← pow_mul B₀ 10 4, ← pow_mul B₀ 4 10]
  have hC₀_le_B₀ : C₀ ≤ B₀ := by rw [hB₀_def]; exact le_mul_of_one_le_right hC₀pos.le (one_le_pow₀ hL1000_ge1)
  have hB_pow_C : (B ^ 20) ^ pipeExpC d = ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d) * L ^ (1600000 * pipeExpC d) := by
    rw [hB_def, hB₁_def, hB₀_def, hL1000_def]; exact pow_tower_B d
  have h2B_pow : (2 * B) ^ (d + 1) = (2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1)) := by
    rw [hB_def, hB₁_def, hB₀_def, hL1000_def]; exact pow_tower_Bohr d
  have hB_ρ0 : B₀⁻¹ ≤ ρ := by
    have hc : ρ_min⁻¹ ≤ C₀ := by rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have h1 : ρ_min⁻¹ ≤ B₀ := hc.trans hC₀_le_B₀
    have h2 : B₀⁻¹ ≤ ρ_min := by have := inv_anti₀ (by positivity : 0 < ρ_min⁻¹) h1; rwa [inv_inv] at this
    exact h2.trans hρ_lo
  have hB_ρ : B⁻¹ ≤ ρ := (inv_anti₀ (by linarith only [hB₀10]) hB₀_le_B).trans hB_ρ0
  have hB₁_ρ : B₁⁻¹ ≤ ρ := (inv_anti₀ (by linarith only [hB₀10]) hB₀_le_B₁).trans hB_ρ0
  have hB_dCL : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ B := by
    have hc : ((d + 1 : ℕ) : ℝ) * latConst (d + 1) ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (hc.trans hC₀_le_B₀).trans hB₀_le_B
  have hB_κ : (3 / κ) ^ S.card ≤ B := by
    have h1 : (3 / κ) ^ S.card ≤ M₀ := by
      rw [hM₀_def]
      exact (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hκ_min hκ_lo) _).trans
        (pow_le_pow_right₀ ((one_le_div hκ_min).mpr (by linarith only [hκ_min1])) hSd)
    have hc : M₀ ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact h1.trans ((hc.trans hC₀_le_B₀).trans hB₀_le_B)
  have hB_L1 : L₁ / ε_tgt ≤ B := by
    have h1 : (3 + 8 * Real.exp 8) / ε_tgt ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hL3 : L ^ 3 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
    have h1L3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
    have h2 : L₁ / ε_tgt ≤ ((3 + 8 * Real.exp 8) / ε_tgt) * L ^ 3 := by
      rw [hL₁_def, ← mul_div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith only [h1L3]) hε_tgt.le
    have h3 : ((3 + 8 * Real.exp 8) / ε_tgt) * L ^ 3 ≤ B₀ := by
      rw [hB₀_def]; exact mul_le_mul h1 hL3 (by positivity) hC₀pos.le
    exact (h2.trans h3).trans hB₀_le_B
  have hHe1_p := hHe1 H (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hH))
  rw [← hL_def] at hHe1_p
  have hB_P : (B ^ 20) ^ pipeExpC d < (P : ℝ) := by
    have hC1_ge1 : (1 : ℝ) ≤ max (2 * (W : ℝ) * C_e) (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) :=
      le_trans (by linarith only [Real.log_nonneg (by exact_mod_cast hWpos : (1 : ℝ) ≤ (W : ℝ)), Real.exp_pos 8]) (le_max_right _ _)
    have hle : (B ^ 20) ^ pipeExpC d ≤ C_p1 * L ^ K_p1 := by
      rw [hB_pow_C, hCp1_def]
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) hC1_ge1) (hL_pow_le (by omega)) (by positivity) (by positivity)
    have hsq : Real.sqrt (H : ℝ) < (P : ℝ) := by
      have h1 : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      have h2 : (H : ℝ) < (P : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega : 0 < M)) hP_lo)
      linarith only [h1, h2]
    exact lt_of_le_of_lt (hle.trans hHe1_p.2) hsq
  have hB_exp : (B ^ 20) ^ pipeExpC d * E_exp ≤ ε_tgt / 8 := by
    have hB20_nn : 0 ≤ (B ^ 20) ^ pipeExpC d := by positivity
    have ht1 : (B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e * Real.exp (-c_e * L ^ (1 / 10 : ℝ))) ≤ ε_tgt / 16 := by
      have hle : (B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e) ≤ C_p1 * L ^ K_p1 := by
        rw [hB_pow_C, hCp1_def, mul_right_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
          (hL_pow_le (by omega)) (by positivity) (by positivity)
      calc _ = ((B ^ 20) ^ pipeExpC d * (2 * (W : ℝ) * C_e)) * Real.exp (-c_e * L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ (C_p1 * L ^ K_p1) * Real.exp (-c_e * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ ≤ ε_tgt / 16 := hHe1_p.1.trans (min_le_left _ _)
    have ht2 : (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ)) ≤ ε_tgt / 16 := by
      have hnum : Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3 := by
        have hWnn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hWpos)
        have h1 : Real.log (W : ℝ) ≤ Real.log (W : ℝ) * L ^ 3 := le_mul_of_one_le_right hWnn (one_le_pow₀ hL1)
        have h2 : (Real.log (N : ℝ)) ^ 3 ≤ 8 * L ^ 3 :=
          (pow_le_pow_left₀ (by linarith only [hlogN_ge, hLpos]) hlogN_le 3).trans_eq (by ring)
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 8).le
        have h4 : (0 : ℝ) ≤ L ^ 3 := by positivity
        linarith only [h1, h3, h4]
      have hprod : (B ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) ≤ Real.sqrt (H : ℝ) := by
        calc _ ≤ (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3) :=
              mul_le_mul_of_nonneg_left hnum hB20_nn
          _ ≤ C_p1 * L ^ K_p1 := by
              rw [hB_pow_C, hCp1_def]
              have hrearr :
                  (((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d * L ^ (1600000 * pipeExpC d) *
                    ((Real.log (W : ℝ) + 8 * Real.exp 8 + 1) * L ^ 3) =
                  ((((C₀ ^ 4) ^ 10) ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + 8 * Real.exp 8 + 1)) * L ^ K_p1 := by
                rw [mul_mul_mul_comm, ← pow_add L (1600000 * pipeExpC d) 3]
              rw [hrearr]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
          _ ≤ Real.sqrt (H : ℝ) := hHe1_p.2
      have hsq_ge : 16 / ε_tgt ≤ Real.sqrt (H : ℝ) := by
        have hHge : (16 / ε_tgt) ^ 2 ≤ (H : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH)))))
        exact (Real.le_sqrt (by positivity) hHpos.le).mpr hHge
      have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
      calc (B ^ 20) ^ pipeExpC d * ((Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3) / (H : ℝ))
          = ((B ^ 20) ^ pipeExpC d * (Real.log (W : ℝ) + Real.exp 8 * (Real.log (N : ℝ)) ^ 3)) / (H : ℝ) := by ring
        _ ≤ Real.sqrt (H : ℝ) / (H : ℝ) := div_le_div_of_nonneg_right hprod hHpos.le
        _ = 1 / Real.sqrt (H : ℝ) := by
            have h2 := Real.mul_self_sqrt hHpos.le; field_simp [hHpos.ne', hsq_pos.ne']; linarith only [h2]
        _ ≤ 1 / (16 / ε_tgt) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_ge
        _ = ε_tgt / 16 := by field_simp [hε_tgt.ne']
    rw [hEexp_def, mul_add]; linarith only [ht1, ht2]
  have hBohr_big : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) ≤ (1 / (2 * B)) ^ (d + 1) * (P : ℝ) := by
    have hHe2_p := (hHe2 H (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hH))).2
    rw [← hL_def] at hHe2_p
    have h1 : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * B) ^ (d + 1) ≤ Real.sqrt (H : ℝ) := by
      rw [h2B_pow]
      have heq : 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * ((2 * ((C₀ ^ 4) ^ 10)) ^ (d + 1) * L ^ (80000 * (d + 1))) =
          C_p2 * L ^ K_p2 := by rw [hCp2_def, ← mul_assoc]
      rw [heq]; exact hHe2_p
    have hHP : (H : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left H (by omega : 0 < M)) hP_lo))
    have hsq_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHpos
    have h2B_pos : 0 < (2 * B) ^ (d + 1) := pow_pos (mul_pos two_pos hB_pos) _
    rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ h2B_pos]
    calc 8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * Real.sqrt (H : ℝ) * (2 * B) ^ (d + 1)
        = (8 * (4 : ℝ) ^ (d + 1) * (W : ℝ) * (2 * B) ^ (d + 1)) * Real.sqrt (H : ℝ) := by ring
      _ ≤ Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := mul_le_mul_of_nonneg_right h1 hsq_pos.le
      _ = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      _ ≤ (P : ℝ) := hHP
  -- Cutoff `D_cut = ⌊L1000^3⌋₊`
  obtain ⟨D_cut, hDcut_def⟩ : ∃ x : ℕ, x = ⌊L1000 ^ 3⌋₊ := ⟨_, rfl⟩
  have hDcut_le : (D_cut : ℝ) ≤ L1000 ^ 3 := by rw [hDcut_def]; exact Nat.floor_le (by positivity)
  have hDcut_ge : L1000 ^ 3 / 2 ≤ (D_cut : ℝ) := by
    have hlt := Nat.lt_floor_add_one (L1000 ^ 3)
    rw [← hDcut_def] at hlt
    have h2 : (2 : ℝ) ≤ L1000 ^ 3 := by
      have : (2 : ℝ) ≤ L := by linarith only [hL16]
      rw [hL1000_cu]; exact this.trans (le_self_pow₀ hL1 (by norm_num))
    linarith only [hlt, h2]
  have hDcut_8W : 8 * W ≤ D_cut := by
    have h1 : 16 * (W : ℝ) ≤ L := by
      rw [hLmin_def] at hL_ge
      have hWC : 0 ≤ 8 * (W : ℝ) * C_Mb := by positivity
      exact (le_trans (by linarith only [hWC] : 16 * (W : ℝ) ≤ 8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1)
        ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge))))
    have h2 : L ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact le_self_pow₀ hL1 (by norm_num)
    exact_mod_cast (by push_cast; linarith only [h1, h2, hDcut_ge] : ((8 * W : ℕ) : ℝ) ≤ (D_cut : ℝ))
  have hDcut_1 : 1 ≤ D_cut := by omega
  have hHtl_p := (hHtl H (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hH))).2
  rw [← hL_def] at hHtl_p
  have hL6000 : L1000 ^ 3 * L1000 ^ 3 = L ^ (6000 : ℕ) := by
    calc L1000 ^ 3 * L1000 ^ 3 = L ^ (3000 : ℕ) * L ^ (3000 : ℕ) := by rw [hL1000_cu]
      _ = L ^ (3000 + 3000) := by rw [← pow_add L 3000 3000]
      _ = L ^ (6000 : ℕ) := pow_eq_of_nat_eq L (by decide)
  have hDcut2_H : D_cut * D_cut ≤ H := by
    have h1 : (D_cut : ℝ) * (D_cut : ℝ) ≤ (H : ℝ) := by
      have hsq : L1000 ^ 3 * L1000 ^ 3 ≤ L ^ (6006 : ℕ) := by rw [hL6000]; exact hL_pow_le (by decide)
      have hC1 : (1 : ℝ) ≤ C_tail := by
        rw [hCtail_def]; exact le_trans (by linarith only [show 0 ≤ 64 / ε by positivity]) (le_max_right _ _)
      have h3 : (D_cut : ℝ) * (D_cut : ℝ) ≤ Real.sqrt (H : ℝ) :=
        (mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans
          (hsq.trans ((le_mul_of_one_le_left (by positivity) hC1).trans hHtl_p))
      have h4 : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      exact h3.trans h4
    exact_mod_cast h1
  -- Unified Type II trigger
  have hTypeII_run : ∀ {j₁ j₂ ℓ₁ ℓ₂ : ℕ}, j₁ ≤ j₂ → ℓ₁ ≤ ℓ₂ → j₂ ≤ Nat.log 2 N → ℓ₂ ≤ Nat.log 2 N →
      D_cut / 2 ≤ 2 ^ j₁ → D_cut / 2 ≤ 2 ^ ℓ₁ →
      ∀ (α_j β_ℓ : ℕ → ℕ → ℂ),
      (∀ j ∈ Icc j₁ j₂, ∀ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ‖α_j j u‖ ≤ 1) →
      (∀ ℓ ∈ Icc ℓ₁ ℓ₂, ∀ v ∈ Icc (2 ^ ℓ) (2 * 2 ^ ℓ), ‖β_ℓ ℓ v‖ ≤ 1) →
      (c_II / L ^ 9) * (H : ℝ) ≤ ∑ j ∈ Icc j₁ j₂, ∑ ℓ ∈ Icc ℓ₁ ℓ₂,
        ‖∑ u ∈ Icc (2 ^ j) (2 * 2 ^ j), ∑ v ∈ (Icc (2 ^ ℓ) (2 * 2 ^ ℓ)).filter (fun v => u * v ≤ N),
          α_j j u * β_ℓ ℓ v * F_ap W b H P ψ φ t (u * v)‖ →
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 := by
    intro j₁ j₂ ℓ₁ ℓ₂ hj₁₂ hℓ₁₂ hj₂ hℓ₂ hj₁ hℓ₁ α_j β_ℓ hα hβ hsum_II
    obtain ⟨η_II, hη_def⟩ : ∃ x : ℝ, x = c_II / L ^ 9 := ⟨_, rfl⟩
    have hηII_pos : 0 < η_II := by rw [hη_def]; positivity
    rw [← hη_def] at hsum_II
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge, hLpos]
    have hlogN2 : (Real.log (N : ℝ)) ^ 2 ≤ 4 * L ^ 2 :=
      (pow_le_pow_left₀ hlogN_pos.le hlogN_le 2).trans_eq (by ring)
    have hδ_lb : c_δ / L ^ 11 ≤ min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
      refine le_min ((div_le_self hcδ_pos.le (one_le_pow₀ hL1)).trans hcδ_le1) ?_
      calc c_δ / L ^ 11 ≤ (c_II / (144 * (W : ℝ))) / L ^ 11 := div_le_div_of_nonneg_right hcδ_le2 (by positivity)
        _ = (c_II / L ^ 9) / (36 * (W : ℝ) * (4 * L ^ 2)) := by field_simp [hWposR.ne', hLpos.ne']; ring
        _ ≤ η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
            rw [← hη_def]
            exact div_le_div_of_nonneg_left hηII_pos.le (by positivity) (by nlinarith only [hlogN2, hWposR])
    obtain ⟨p176, hp176⟩ : ∃ x : ℝ, x = L ^ (176 : ℕ) := ⟨_, rfl⟩
    obtain ⟨p194, hp194⟩ : ∃ x : ℝ, x = L ^ (194 : ℕ) := ⟨_, rfl⟩
    have hp176_pos : 0 < p176 := by rw [hp176]; positivity
    have hp194_pos : 0 < p194 := by rw [hp194]; positivity
    have h11_16 : (L ^ 11) ^ 16 = p176 := by rw [hp176, ← pow_mul L 11 16]
    have h176_18 : p176 * L ^ 18 = p194 := by rw [hp176, hp194, ← pow_add L 176 18]
    have hδmin_lb : c_δmin / p194 ≤
        (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
          (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2) := by
      have hnum : (c_δ / 8) ^ 16 / p176 ≤ (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 := by
        have h := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hδ_lb (by norm_num : (0 : ℝ) ≤ 8)) 16
        refine (le_of_eq ?_).trans h
        rw [div_div, div_pow, div_pow, mul_pow, h11_16]; ring
      have hden : 729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 ≤
          (729 * (8 * M₀) ^ 16 * 64) * L ^ 18 := by
        have hM1 : M₀ * (4 * Real.log (P : ℝ)) ≤ (8 * M₀) * L := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogP_le (by norm_num : (0 : ℝ) ≤ 4)) hM₀_pos.le
          linarith only [this, show M₀ * (4 * (2 * L)) = (8 * M₀) * L by ring]
        have h4P : 4 * Real.log ((4 * P : ℕ) : ℝ) ≤ 8 * L := by linarith only [hlog4P_le]
        have h16 : (M₀ * (4 * Real.log (P : ℝ))) ^ 16 ≤ (8 * M₀) ^ 16 * L ^ 16 :=
          (pow_le_pow_left₀ (by positivity) hM1 16).trans_eq (mul_pow _ _ _)
        have h2 : (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2 ≤ 64 * L ^ 2 :=
          (pow_le_pow_left₀ (by positivity) h4P 2).trans_eq (by ring)
        calc _ ≤ 729 * ((8 * M₀) ^ 16 * L ^ 16) * (64 * L ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h16 (by norm_num)) h2 (by positivity) (by positivity)
          _ = (729 * (8 * M₀) ^ 16 * 64) * (L ^ 16 * L ^ 2) := by ring
          _ = (729 * (8 * M₀) ^ 16 * 64) * L ^ 18 := by rw [← pow_add]
      have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hPp.one_lt)
      have hlog4P_pos : 0 < Real.log ((4 * P : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by have := hPp.two_le; omega : 1 < 4 * P))
      calc c_δmin / p194 = ((c_δ / 8) ^ 16 / p176) / ((729 * (8 * M₀) ^ 16 * 64) * L ^ 18) := by
            rw [hcδmin_def, ← h176_18]; field_simp [hp176_pos.ne', hLpos.ne', hM₀_pos.ne']
        _ ≤ _ := div_le_div₀ (by positivity) hnum (by positivity) hden
    have hbd_cut : 128 * (W : ℝ) ^ 2 * (9 * (Real.log (N : ℝ)) ^ 2) / η_II ≤ (D_cut : ℝ) := by
      have h1 : 128 * (W : ℝ) ^ 2 * 36 / c_II ≤ L := by
        rw [hLmin_def] at hL_ge
        exact le_trans (by linarith only [] : 128 * (W : ℝ) ^ 2 * 36 / c_II ≤ 128 * (W : ℝ) ^ 2 * 36 / c_II + 1)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge)))
      have h2 : L ^ 12 ≤ L1000 ^ 3 / 2 := by
        have hL2 : 2 * L ^ 12 ≤ L ^ 13 := by
          rw [pow_succ' L 12]; exact mul_le_mul_of_nonneg_right (by linarith only [hL16]) (by positivity)
        have hL3 : L ^ 13 ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact hL_pow_le (by decide)
        linarith only [hL2, hL3]
      calc 128 * (W : ℝ) ^ 2 * (9 * (Real.log (N : ℝ)) ^ 2) / η_II
          ≤ 128 * (W : ℝ) ^ 2 * (9 * (4 * L ^ 2)) / (c_II / L ^ 9) := by
            rw [hη_def]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogN2 (by norm_num)) (by positivity)) (by positivity)
        _ = (128 * (W : ℝ) ^ 2 * 36 / c_II) * L ^ 11 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ L * L ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L ^ 12 := by rw [← pow_succ']
        _ ≤ L1000 ^ 3 / 2 := h2
        _ ≤ (D_cut : ℝ) := hDcut_ge
    have hB₂_δmin : (((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
        (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2))⁻¹) ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < c_δmin / p194) hδmin_lb
      rw [inv_div c_δmin p194, div_eq_mul_inv p194 c_δmin, mul_comm p194] at h1
      have hc : c_δmin⁻¹ ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hL : p194 ≤ L1000 ^ 2 := by rw [hp194, hL1000_sq]; exact hL_pow_le (by decide)
      exact h1.trans (by rw [hB₀_def]; exact mul_le_mul hc hL hp194_pos.le hC₀pos.le)
    have hB₂_δ : (min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)))⁻¹ ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < c_δ / L ^ 11) hδ_lb
      rw [inv_div c_δ (L ^ 11), div_eq_mul_inv (L ^ 11) c_δ, mul_comm (L ^ 11)] at h1
      have hc : c_δ⁻¹ ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hL : L ^ 11 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      exact h1.trans (by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le)
    have hB₂_ρ : ρ⁻¹ ≤ B₀ := by
      have h1 := inv_anti₀ (by positivity : 0 < B₀⁻¹) hB_ρ0; rwa [inv_inv] at h1
    have hB₂_CMK : max 1 (144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II) ≤ B₀ := by
      refine max_le hB₀1 ?_
      have hc : 576 * (M : ℝ) * (W : ℝ) / c_II ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hL : L ^ 11 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      calc 144 * (M : ℝ) * (W : ℝ) * (Real.log (N : ℝ)) ^ 2 / η_II
          ≤ 144 * (M : ℝ) * (W : ℝ) * (4 * L ^ 2) / (c_II / L ^ 9) := by
            rw [hη_def]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogN2 (by positivity)) (by positivity)
        _ = (576 * (M : ℝ) * (W : ℝ) / c_II) * L ^ 11 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le
    have hB₂_eps : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4 ≤ B₀ := by
      have hc : (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16 ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hP4 : (Real.log (P : ℝ)) ^ 4 ≤ 16 * L ^ 4 :=
        (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hPp.pos)) hlogP_le 4).trans_eq (by ring)
      have hL : L ^ 4 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
      calc _ ≤ (16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * (16 * L ^ 4) := mul_le_mul_of_nonneg_left hP4 (by positivity)
        _ = ((16 : ℝ) ^ (d + 1) * (W : ℝ) ^ 2 * 1024 * 16) * L ^ 4 := by ring
        _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hc hL (by positivity) hC₀pos.le
    have hMb_big : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
        ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
          (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) /
        min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))) ≤ (((D_cut / 2) / W : ℕ) : ℝ) := by
      obtain ⟨p2328, hp2328⟩ : ∃ x : ℝ, x = L ^ (2328 : ℕ) := ⟨_, rfl⟩
      obtain ⟨p2339, hp2339⟩ : ∃ x : ℝ, x = L ^ (2339 : ℕ) := ⟨_, rfl⟩
      have hp2328_pos : 0 < p2328 := by rw [hp2328]; positivity
      have h194_12 : p194 ^ 12 = p2328 := by rw [hp194, hp2328, ← pow_mul L 194 12]
      have h2328_11 : p2328 * L ^ 11 = p2339 := by rw [hp2328, hp2339, ← pow_add L 2328 11]
      have h2339_pos : 0 < p2339 := by rw [hp2339]; positivity
      have h1 : (10000000000000000 : ℝ) /
          ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
            (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12 ≤
          (10000000000000000 : ℝ) / c_δmin ^ 12 * p2328 := by
        refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) hδmin_lb 12)).trans_eq ?_
        rw [div_pow, div_div_eq_mul_div, h194_12]; ring
      have h2 : max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) /
          ((min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2)) / 8) ^ 16 /
            (729 * (M₀ * (4 * Real.log (P : ℝ))) ^ 16 * (4 * Real.log ((4 * P : ℕ) : ℝ)) ^ 2)) ^ 12) /
          min 1 (η_II / (36 * (W : ℝ) * (Real.log (N : ℝ)) ^ 2))) ≤ C_Mb * p2339 := by
        calc _ ≤ max (2 : ℝ) (X₀ : ℝ) * (256 * ((10000000000000000 : ℝ) / c_δmin ^ 12 * p2328) / (c_δ / L ^ 11)) :=
              mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num))
                (by positivity) hδ_lb) (by positivity)
          _ = C_Mb * (p2328 * L ^ 11) := by rw [hCMb_def]; field_simp [hcδmin_pos.ne', hcδ_pos.ne', hLpos.ne']
          _ = C_Mb * p2339 := by rw [h2328_11]
      have h3 : L1000 ^ 3 / (8 * (W : ℝ)) ≤ (((D_cut / 2) / W : ℕ) : ℝ) := by
        have hdm1 : D_cut ≤ 2 * (D_cut / 2) + 1 := by omega
        have hdm2 : D_cut / 2 ≤ W * ((D_cut / 2) / W) + W := by
          have := Nat.div_add_mod (D_cut / 2) W; have := Nat.mod_lt (D_cut / 2) hWpos; omega
        have hD_le : (D_cut : ℝ) ≤ 2 * (W : ℝ) * (((D_cut / 2) / W : ℕ) : ℝ) + 2 * (W : ℝ) + 1 := by
          have h2m := Nat.mul_le_mul_left 2 hdm2
          have : D_cut ≤ 2 * W * ((D_cut / 2) / W) + 2 * W + 1 := by linarith only [hdm1, h2m]
          exact_mod_cast this
        have hW4 : 2 * (W : ℝ) + 1 ≤ (D_cut : ℝ) / 2 := by
          have h1 : 8 * (W : ℝ) ≤ (D_cut : ℝ) := by exact_mod_cast hDcut_8W
          have h2 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
          linarith only [h1, h2]
        rw [div_le_iff₀ (by positivity)]
        linarith only [hD_le, hW4, hDcut_ge]
      have h4 : C_Mb * p2339 ≤ L1000 ^ 3 / (8 * (W : ℝ)) := by
        have hL_Mb : 8 * (W : ℝ) * C_Mb ≤ L := by
          rw [hLmin_def] at hL_ge
          exact le_trans (by linarith only [hWposR] : _ ≤ 8 * (W : ℝ) * C_Mb + 16 * (W : ℝ) + 1)
            ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)))
        rw [le_div_iff₀ (by positivity)]
        calc C_Mb * p2339 * (8 * (W : ℝ)) = (8 * (W : ℝ) * C_Mb) * p2339 := by ring
          _ ≤ L * p2339 := mul_le_mul_of_nonneg_right hL_Mb h2339_pos.le
          _ = L ^ (2340 : ℕ) := by rw [hp2339, ← pow_succ' L 2339]
          _ ≤ L1000 ^ 3 := by rw [hL1000_cu]; exact hL_pow_le (by decide)
      exact h2.trans (h4.trans h3)
    exact dyadic_boxes_to_corr_le hPp hH16 hM hP_lo hP_hi hWpos hb1 hb hN_def hX₀ hPNT hDcut_8W S hSd
      hρ hρc hκ0 hκ_hi hρ_supp hρ_hi hφ t f₂ hL₁_ge1 hE_nn hε_tgt hf₂_L1 hExp_f₂ hB₀10 hB₂B hB_ρ hB_dCL
      hB_κ hB_L1 hB_P hB_exp ψ hM₀_ge1 hψ_b hψ_supp hψ_L1 hj₁₂ hℓ₁₂ hj₂ hℓ₂ hj₁ hℓ₁ α_j β_ℓ hα hβ
      hηII_pos hsum_II hbd_cut hB₂_δmin hB₂_δ hB₂_ρ hB₂_CMK hB₂_eps hMb_big hBohr_big
  -- Unified Small-d Type I trigger
  have hTypeI_run : ∀ {D₁ : ℕ}, 1 ≤ D₁ → D₁ ≤ D_cut * D_cut →
      ∀ (wt_bd : ℕ → ℝ) {W_max η_I : ℝ}, 1 ≤ W_max → W_max ≤ 4 * L → 0 < η_I → c_II / L ^ 3 ≤ η_I →
      (∀ r ∈ Icc 1 D₁, wt_bd r ≤ W_max) → ∀ (lo hi : ℕ → ℕ),
      η_I * (H : ℝ) ≤ ∑ r ∈ Icc 1 D₁, wt_bd r * ‖∑ k ∈ Icc (lo r) (hi r), F_ap W b H P ψ φ t (r * k)‖ →
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 := by
    intro D₁ hD₁1 hD₁_sq wt_bd W_max η_I hWmax hWmax_le hηI hηI_lb hwt_le lo hi hsum_I
    have hlogD : 1 + Real.log (D₁ : ℝ) ≤ 6001 * L := by
      have hD1_L : (D₁ : ℝ) ≤ L ^ (6000 : ℕ) :=
        (by exact_mod_cast hD₁_sq : (D₁ : ℝ) ≤ (D_cut : ℝ) * (D_cut : ℝ)).trans
          ((mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans_eq hL6000)
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hD₁1) hD1_L
      rw [Real.log_pow] at h1
      have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLpos).trans (by linarith only [])
      push_cast at h1; linarith only [h1, hlogL, hL1]
    have hfac : W_max * (1 + Real.log (D₁ : ℝ)) / η_I ≤ (25000 / c_II) * L ^ 5 := by
      calc W_max * (1 + Real.log (D₁ : ℝ)) / η_I
          ≤ (4 * L) * (6001 * L) / (c_II / L ^ 3) :=
            div_le_div₀ (by positivity) (mul_le_mul hWmax_le hlogD (by positivity) (by positivity))
              (by positivity) hηI_lb
        _ = (24004 / c_II) * L ^ 5 := by field_simp [hcII_pos.ne', hLpos.ne']; ring
        _ ≤ (25000 / c_II) * L ^ 5 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hcII_pos.le) (by positivity)
    have hC_I : 50000 * max M₀ (M : ℝ) / c_II ≤ C₀ := by
      rw [hC₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hL5 : L ^ 5 ≤ L1000 ^ 2 := by rw [hL1000_sq]; exact hL_pow_le (by decide)
    have hB₁_Mδ : 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁ := by
      have h1 : 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₀ := by
        rw [mul_div_assoc]
        calc 2 * M₀ * (W_max * (1 + Real.log (D₁ : ℝ)) / η_I)
            ≤ 2 * max M₀ (M : ℝ) * ((25000 / c_II) * L ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hfac (by positivity) (by positivity)
          _ = (50000 * max M₀ (M : ℝ) / c_II) * L ^ 5 := by ring
          _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hC_I hL5 (by positivity) hC₀pos.le
      exact h1.trans (by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num))
    have hB₁_P : 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₁ := by
      have h1 : 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ))) / η_I ≤ B₀ := by
        rw [mul_div_assoc]
        calc 2 * (M : ℝ) * (W_max * (1 + Real.log (D₁ : ℝ)) / η_I)
            ≤ 2 * max M₀ (M : ℝ) * ((25000 / c_II) * L ^ 5) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hfac (by positivity) (by positivity)
          _ = (50000 * max M₀ (M : ℝ) / c_II) * L ^ 5 := by ring
          _ ≤ B₀ := by rw [hB₀_def]; exact mul_le_mul hC_I hL5 (by positivity) hC₀pos.le
      exact h1.trans (by rw [hB₁_def]; exact le_self_pow₀ hB₀1 (by norm_num))
    have hB₁_d : (4 : ℝ) ^ (d + 1) * (D₁ : ℝ) ≤ B₁ := by
      have hc4 : (4 : ℝ) ^ (d + 1) ≤ C₀ := by
        rw [hC₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hD1_le : (D₁ : ℝ) ≤ L1000 ^ 6 :=
        (by exact_mod_cast hD₁_sq : (D₁ : ℝ) ≤ (D_cut : ℝ) * (D_cut : ℝ)).trans
          ((mul_le_mul hDcut_le hDcut_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
      calc (4 : ℝ) ^ (d + 1) * (D₁ : ℝ) ≤ C₀ * L1000 ^ 6 := mul_le_mul hc4 hD1_le (Nat.cast_nonneg _) hC₀pos.le
        _ ≤ C₀ ^ 4 * L1000 ^ 8 := mul_le_mul (le_self_pow₀ hC₀1 (by norm_num))
            (pow_le_pow_right₀ hL1000_ge1 (by norm_num)) (by positivity) (by positivity)
        _ = B₁ := by rw [hB₁_def, hB₀_def]; ring
    exact weighted_ap_small_d_to_corr_le hPp hH16 hM hP_lo hP_hi hWpos hb hbcop S hSd hρ hρc hκ0 hκ_hi
      hρ_supp hρ_hi hφ t f₂ hL₁_ge1 hE_nn hε_tgt hf₂_L1 hExp_f₂ hB₁10 hB_def.symm.le hB_ρ hB_dCL hB_κ hB_L1
      hB_P hB_exp ψ hM₀_pos hψ_b hψ_supp hψ_L1 hD₁1 (hD₁_sq.trans hDcut2_H) wt_bd hWmax hηI hwt_le
      lo hi hsum_I hB₁_Mδ hB₁_P hB₁_ρ hB₁_d
  -- Contradiction + L^1 shift bridge `roughQ H` vs `roughQ N`
  by_contra hgt; push Not at hgt
  have hgt' : ε < ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
      ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ H) (W * h + b) : ℝ) : ℂ) *
        ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    simpa only [ψ, Complex.ofReal_natCast] using hgt
  have hshift_err :
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        ((lambdaQ (roughQ H) (W * h + b) - lambdaQ (roughQ N) (W * h + b) : ℝ) : ℂ) *
          ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ ≤ ε / 4 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hHpos]
    calc (H : ℝ)⁻¹ * ‖∑ h ∈ Icc 1 H, _‖
        ≤ (H : ℝ)⁻¹ * ∑ h ∈ Icc 1 H, |lambdaQ (roughQ H) (W * h + b) - lambdaQ (roughQ N) (W * h + b)| :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => by
            rw [norm_mul, norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hψ_b _) (abs_nonneg _)).trans_eq (mul_one _))) (by positivity)
      _ ≤ ε / 4 := by
          have hs := hShift H (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hH))
            b (by rwa [hW_prim]) (by rwa [hW_prim])
          simpa only [hW_prim, ← hN_def] using hs
  have hf₂_gt : 3 * ε / 4 <
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    have hdecomp :
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ H) (W * h + b) : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) =
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) -
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((lambdaQ (roughQ H) (W * h + b) - lambdaQ (roughQ N) (W * h + b) : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by dsimp [f₂]; push_cast; ring
    have htri := norm_sub_le
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        ((lambdaQ (roughQ H) (W * h + b) - lambdaQ (roughQ N) (W * h + b) : ℝ) : ℂ) *
          ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
    rw [hdecomp] at hgt'; linarith only [hgt', htri, hshift_err]
  have hsplit_cases :
      ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (lambdaQ (roughQ H) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ ∨
      ε / 4 ≤ ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
        (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))‖ := by
    by_contra hboth; push Not at hboth
    have heq :
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H,
          ((ArithmeticFunction.vonMangoldt (W * h + b) - lambdaQ (roughQ H) (W * h + b) : ℝ) : ℂ) *
            ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) =
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) -
        (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ (roughQ H) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun h _ => by push_cast; ring
    have htr := norm_sub_le
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (ArithmeticFunction.vonMangoldt (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
      (((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (lambdaQ (roughQ H) (W * h + b) : ℂ) * ψ (h : ZMod P) * eR (φ ((h : ZMod P) - t)))
    rw [heq] at hgt'; linarith only [hgt', htr, hboth.1, hboth.2, hε]
  suffices hcontra :
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ h ∈ Icc 1 H, (f₂ h : ℂ) * (bohrCutoff S ρ_c κ ((h : ZMod P) - t) : ℂ) * eR (φ ((h : ZMod P) - t))‖ ≤
        ε_tgt / 4 by
    rw [hεt_def] at hcontra; linarith only [hf₂_gt, hcontra]
  rcases hsplit_cases with hCase1 | hCase2
  · have hwQ : w ≤ roughQ H := by
      have h1 : (Real.log (2 * (w : ℝ) + 2)) ^ 10 + 2 ≤ L := by
        rw [hLmin_def] at hL_ge; exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
      have hlog_nn : 0 ≤ Real.log (2 * (w : ℝ) + 2) := by
        have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        exact Real.log_nonneg (by linarith only [hwR])
      have h2 : Real.log (2 * (w : ℝ) + 2) ≤ L ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow (pow_nonneg hlog_nn 10)
          (by linarith only [h1] : (Real.log (2 * (w : ℝ) + 2)) ^ 10 ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 10)
        have h10 : ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 := by norm_num
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn, h10, Real.rpow_one] at h
        exact h
      have h3 : 2 * (w : ℝ) + 2 ≤ Real.exp (L ^ (1 / 10 : ℝ)) := by
        simpa [Real.exp_log (show 0 < 2 * (w : ℝ) + 2 by positivity)] using Real.exp_le_exp.mpr h2
      have hlt := Nat.lt_floor_add_one (Real.exp (L ^ (1 / 10 : ℝ)))
      have hq : Real.exp (L ^ (1 / 10 : ℝ)) < (roughQ H : ℝ) + 1 := by simpa [roughQ, hL_def] using hlt
      exact_mod_cast (by linarith only [h3, hq] : (w : ℝ) ≤ (roughQ H : ℝ))
    obtain ⟨hwt_b, hwt_supp, hsand, hfl_err⟩ := hFL H w b hH16 hwQ (by rwa [hW_prim])
    have hfl_small : C_fl * Real.exp (-c_fl * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ≤ ε / (16 * (W : ℝ)) := by
      have h := (hHfl H (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hH))).1
      rwa [pow_zero, mul_one] at h
    have hDcut_sq : (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε) ≤ Real.sqrt (H : ℝ) := by
      have h1 : 32 * (W : ℝ) * Real.exp 8 / ε ≤ C_tail := by
        rw [hCtail_def]
        have hWε : 0 < (W : ℝ) * Real.exp 8 / ε := by positivity
        have h32 : 32 * (W : ℝ) * Real.exp 8 / ε = 32 * ((W : ℝ) * Real.exp 8 / ε) := by ring
        have h128 : 128 * (W : ℝ) * Real.exp 8 / ε = 128 * ((W : ℝ) * Real.exp 8 / ε) := by ring
        exact (by linarith only [hWε, h32, h128] :
          32 * (W : ℝ) * Real.exp 8 / ε ≤ 128 * (W : ℝ) * Real.exp 8 / ε + 1).trans (le_max_left _ _)
      have h2 : L1000 ^ 3 * L ^ 3 ≤ L ^ (6006 : ℕ) := by
        rw [hL1000_cu, ← pow_add L 3000 3]; exact hL_pow_le (by decide)
      calc (D_cut : ℝ) * (32 * (W : ℝ) * Real.exp 8 * L ^ 3 / ε)
          = (32 * (W : ℝ) * Real.exp 8 / ε) * ((D_cut : ℝ) * L ^ 3) := by ring
        _ ≤ C_tail * (L1000 ^ 3 * L ^ 3) := mul_le_mul h1 (mul_le_mul_of_nonneg_right hDcut_le (by positivity))
            (by positivity) hCtail_pos.le
        _ ≤ C_tail * L ^ (6006 : ℕ) := mul_le_mul_of_nonneg_left h2 hCtail_pos.le
        _ ≤ Real.sqrt (H : ℝ) := hHtl_p
    have hfl_err' : (H : ℝ)⁻¹ * ∑ n ∈ Icc 1 H,
        (sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
          (brunWtUpper ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b) -
         sieveTypeI ((Ioc w (roughQ H)).filter Nat.Prime)
          (brunWtLower ((Ioc w (roughQ H)).filter Nat.Prime) (brunK (roughQ H) (sieveD H))) (W * n + b)) ≤
        C_fl * Real.exp (-c_fl * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := by
      simpa only [hW_prim] using hfl_err
    exact lambdaQ_case_to_corr_le hWpos hW_prim hH16 hb1 hb hN_def hDcut_1 hDcut2_H hL_def hL16 hε
      hcII_pos hcII_le1 hDcut_sq ψ φ t hψ_b hF_ap_le1 hCase1
      (fun d => (hwt_b d).1) (fun d hd => hwt_supp d (Or.inl hd))
      (fun n => by simpa only [hW_prim] using hsand n)
      (hfl_err'.trans hfl_small)
      hTypeI_run hTypeII_run
  · have hS0_bd : (D_cut : ℝ) * (2 * L) ≤ (ε / 32) * (H : ℝ) := by
      have hC64 : 64 / ε ≤ C_tail := by
        rw [hCtail_def]; exact (by linarith only [] : 64 / ε ≤ 64 / ε + 1).trans (le_max_right _ _)
      have hL_p : L1000 ^ 3 * L ≤ L ^ (6006 : ℕ) := by
        rw [hL1000_cu, ← pow_succ L 3000]; exact hL_pow_le (by decide)
      have hsq : (D_cut : ℝ) * (2 * L) * (32 / ε) ≤ Real.sqrt (H : ℝ) := by
        calc _ = (64 / ε) * ((D_cut : ℝ) * L) := by ring
          _ ≤ C_tail * L ^ (6006 : ℕ) :=
              mul_le_mul hC64 ((mul_le_mul_of_nonneg_right hDcut_le hLpos.le).trans hL_p) (by positivity) hCtail_pos.le
          _ ≤ Real.sqrt (H : ℝ) := hHtl_p
      have hsqH : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith only [hHpos, show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast (by omega : 1 ≤ H)])
        rwa [Real.sqrt_sq hHpos.le] at this
      rw [show (ε / 32) * (H : ℝ) = (H : ℝ) / (32 / ε) by field_simp [hε.ne'], le_div_iff₀ (by positivity)]
      exact hsq.trans hsqH
    have hL_sq_T : 300000 * (W : ℝ) / ε ≤ (Real.log (N : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (300000 * (W : ℝ) / ε) ≤ Real.log (N : ℝ) := by
        rw [hLmin_def] at hL_ge
        exact (by linarith only [] : _ ≤ 1 + Real.sqrt (300000 * (W : ℝ) / ε)).trans
          (((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL_ge))).trans hlogN_ge)
      have hmul := mul_le_mul h1 h1 (Real.sqrt_nonneg _) (by linarith only [hlogN_ge, hLpos])
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hmul
    exact vonMangoldt_case_to_corr_le hWpos hH16 hb1 hb hN_def hDcut_1 hDcut2_H hL16 hlogN_ge hlogN_le
      hε hcII_pos hcII_le2 hS0_bd hL_sq_T ψ φ t hF_ap_le1 hCase2 hTypeI_run hTypeII_run

end

end MrtTt2018
