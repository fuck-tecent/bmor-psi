import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case1Split

/-!
Layer 2D Part 3D-2 (`BfiS1Case1In2`):
Complete Case 1 inner smoothed square bound `case1_in2_shell_bound`, combining:
1. Diagonal (`case1In2Diag`, `-0.87 ε` saving),
2. Zero mode (`case1In2Zero`, Ramanujan sum bound `norm_kloostermanSum_zero_le` + `sum_gcd_Icc_le_mul_divisors`, `-2/7` saving),
3. Smooth-dyadic Poisson tail (`case1In2Tail`, `s1_kloosterman_smooth_dyadic_decomp`, `X^(-10)` saving),
4. Four positive/negative nonzero shells (`case1In2Nz`, via `case1_in2_nonzero_pos_bound` + `star_contDiff_and_iteratedDeriv`, `-ε/2` saving).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

set_option maxHeartbeats 1200000 in
/-- Complete Case 1 inner smoothed square bound `case1_in2_shell_bound`:
combines Diagonal, Zero mode, Tail, and Nonzero shells into a single
`≤ C_in2 * Kw^2 * (K₁^2 R₁^3 / (g^2 d₀)) * X^(-ε/4)` bound! -/
theorem case1_in2_shell_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_in2 X₀ : ℝ), 0 < C_in2 ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((1 : ℝ) / 3 - ε / 40) ≤ (K₁ : ℝ) →
          (K₁ : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 7) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (g d₀ v_f : ℕ) (a_eff : ℤ) (C_s F' B Kw : ℝ) (R_sub : Finset ℕ) (γ_u : ℕ → ℂ) (W_h : ℝ → ℂ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          a_eff.natAbs = a.natAbs →
          (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) ≤ C_s →
          C_s ≤ 4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) →
          1 ≤ F' → (2 : ℝ) ^ v_f * F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          0 ≤ Kw →
          (∀ r' ∈ R_sub, Odd r' ∧ (R₁ : ℝ) / (g : ℝ) ≤ (r' : ℝ) ∧ (r' : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ)) →
          (∀ r' ∈ R_sub, ‖γ_u r'‖ ≤ 1) →
          ContDiff ℝ 4 W_h → (∀ x ∉ Set.Icc (B / 2) (2 * B), W_h x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W_h x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h ≤
            C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
              (X : ℝ) ^ (-(ε / 4)) := by
  obtain ⟨C_nz, X₀_nz, hCnz_pos, hX₀_nz, hNz⟩ := case1_in2_nonzero_pos_bound ha hε hε_le
  let N_dec : ℕ := ⌈6000 / ε⌉₊ + 2
  have hNdec2 : 2 ≤ N_dec := by dsimp only [N_dec]; omega
  obtain ⟨C_tail, hCtail_pos, hTail⟩ := s1_kloosterman_smooth_dyadic_decomp hNdec2
  let η_div : ℝ := ε / 200
  have hη_div : 0 < η_div := by dsimp only [η_div]; positivity
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := η_div) hη_div
  have ha_pos : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  obtain ⟨v_a, a_odd, hva_eq, haodd_odd, haodd1⟩ := nat_factor_two_part ha_pos
  have haodd_le : a_odd ≤ a.natAbs := by
    have : 1 ≤ 2 ^ v_a := Nat.one_le_pow v_a 2 (by decide)
    calc a_odd = 1 * a_odd := (one_mul a_odd).symm
      _ ≤ 2 ^ v_a * a_odd := Nat.mul_le_mul_right a_odd this
      _ = a.natAbs := hva_eq.symm
  let C_in2 : ℝ := 10000 * (1 + C_nz + C_tail + Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1))
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_nz ≤ x ∧ Real.exp 2000 ≤ x ∧
      (16 : ℝ) ≤ x ^ (ε / 200) ∧
      (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x ∧
      (10000 : ℝ) * (Real.log x) ^ 4 ≤ x ^ (ε / 4) ∧
      (10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1) * x ^ (20 : ℕ) ≤ x ^ (29 : ℕ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, X₀_nz ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (ε / 200) :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 200)).eventually_ge_atTop 16
    have h4 : ∀ᶠ x : ℝ in atTop, (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x := eventually_ge_atTop _
    have h5 : ∀ᶠ x : ℝ in atTop, (10000 : ℝ) * (Real.log x) ^ 4 ≤ x ^ (ε / 4) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < ε / 4 by positivity)).bound
        (show (0 : ℝ) < (1 : ℝ) / 10000 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlog_pos : 0 < Real.log x := by
        have : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
        linarith only [this]
      have hxpos : 0 < x := (Real.exp_pos 2000).trans_le hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
      rw [show (Real.log x) ^ (4 : ℕ) = (Real.log x) ^ (4 : ℝ) from (Real.rpow_natCast _ 4).symm]
      linarith only [hx]
    have h6 : ∀ᶠ x : ℝ in atTop,
        (10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1) * x ^ (20 : ℕ) ≤ x ^ (29 : ℕ) := by
      filter_upwards [eventually_ge_atTop (max 1 ((10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1)))] with x hx
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hxc : (10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1) ≤ x := (le_max_right _ _).trans hx
      calc (10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1) * x ^ (20 : ℕ)
          ≤ x * x ^ (20 : ℕ) := mul_le_mul_of_nonneg_right hxc (by positivity)
        _ = x ^ (21 : ℕ) := by ring
        _ ≤ x ^ (29 : ℕ) := pow_le_pow_right₀ hx1 (by decide)
    filter_upwards [h1, h2, h3, h4, h5, h6] with x hx1 hx2 hx3 hx4 hx5 hx6 using ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨C_in2, max X₀ (Real.exp 2000), by positivity, le_max_right _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ v_f a_eff C_s F' B Kw R_sub γ_u W_h
    hg1 hg2 hDg hd01 hd0F hd0R haeff_abs hCs_lo hCs_hi hF' hvF hB1 hB_hi hKw
    hRsub hγu hWh_sm hWh_supp hWh_bd
  obtain ⟨hX_nz, hX_exp, hX16, hX_a, hLog4_le, hTail_dom⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hlX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlX_2000]
  have hCs_pos : 0 < C_s := lt_of_lt_of_le (by positivity) hCs_lo
  have hF'_pos : 0 < F' := by linarith only [hF']
  have hBpos : 0 < B := by linarith only [hB1]
  have hW0_bd : ∀ x : ℝ, ‖W_h x‖ ≤ Kw := fun x => by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] using hWh_bd 0 (by decide) x
  have hX_big : (1000000 : ℝ) ≤ (X : ℝ) := by
    have h1 : (1024 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) 2).trans hX_a
    have h0 : (1000000 : ℝ) ≤ (1024 : ℝ) ^ (2 : ℕ) := by norm_num
    exact h0.trans h1
  have hDR_le_2X : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
    have hDR_hi' : (D₂ : ℝ) * (R₂ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
      simpa only [Nat.cast_mul] using hDR_hi
    push_cast at h1
    exact h1.trans (hDR_hi'.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
  have hR_le_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_le_2X
  have hK_le_X : (K₁ : ℝ) ≤ (X : ℝ) :=
    hK_hi.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one _))
  have hKR_le_16X : (K₁ : ℝ) * (R₁ : ℝ) ≤ 16 * (X : ℝ) := by
    have hR1_le : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
      (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))).mp hR1_le
    have h2 : (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) ≤ (X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)
    nlinarith only [h1, h2]
  have hF_le : F' ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hvF
  have hB_le_64X3 : B ≤ 64 * (X : ℝ) ^ (3 : ℕ) := by
    have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
    have h1 : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
      refine hB_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)) (by norm_num)) (by positivity))
        |>.trans_eq (by ring)
    have h2 : (D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ) ≤ 4 * (X : ℝ) ^ (2 : ℕ) := by
      calc _ ≤ (2 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul hDR_le_2X hR_le_2X (by positivity) (by positivity)
        _ = 4 * (X : ℝ) ^ (2 : ℕ) := by ring
    calc B ≤ 16 * (4 * (X : ℝ) ^ (2 : ℕ)) * (X : ℝ) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hXeps (by positivity) (by positivity))
      _ = 64 * (X : ℝ) ^ (3 : ℕ) := by ring
  set s_a : ℤ := if 0 < a_eff then 1 else -1
  have hsa : |s_a| = 1 := by unfold s_a; split_ifs <;> norm_num
  have haeff_ne : a_eff ≠ 0 := fun h0 => by
    have : a_eff.natAbs = 0 := by simp [h0]
    omega
  have haeff_eq : a_eff = s_a * ((2 : ℕ) ^ v_a * a_odd : ℤ) := by
    have hnat : ((a_eff.natAbs : ℕ) : ℤ) = ((2 : ℕ) ^ v_a * a_odd : ℤ) := by
      rw [haeff_abs, hva_eq]; push_cast; rfl
    rw [← hnat]; unfold s_a
    by_cases hpos : 0 < a_eff
    · rw [ite_eq_left hpos, one_mul, Int.natAbs_of_nonneg hpos.le]
    · rw [ite_eq_right hpos, neg_one_mul]; omega
  set L_J : ℕ := Nat.log 2 ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ + 1
  set J_cut : ℕ := 2 ^ L_J
  have hJcut_lo : (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) ≤ (J_cut : ℝ) := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hlt)
  have hJcut_hi : (J_cut : ℝ) ≤ 8 * (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
    have hge1 : (1 : ℝ) ≤ (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
      have h1 : (1 / 8 : ℝ) ≤ C_s / (K₁ : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))]
        have hgd : (g : ℝ) * (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hd0R; linarith only [this]
        have h2 : (1 / 8 : ℝ) * (K₁ : ℝ) ≤ (K₁ : ℝ) * (R₁ : ℝ) / (4 * (g : ℝ) * (d₀ : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hgd, show (0 : ℝ) ≤ (K₁ : ℝ) by positivity]
        exact h2.trans hCs_lo
      nlinarith only [h1, hX16]
    have hfl1 : 1 ≤ ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ := Nat.le_floor hge1
    have hp := Nat.pow_log_le_self 2 (by omega : ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ ≠ 0)
    have h2 : (J_cut : ℝ) ≤ 2 * (⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ : ℝ) := by
      unfold J_cut L_J; rw [pow_succ']; push_cast; exact_mod_cast Nat.mul_le_mul_left 2 hp
    have h3 : (⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ : ℝ) ≤ (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) :=
      Nat.floor_le (by positivity)
    linarith only [h2, h3, hge1]
  have hLJ_card : ((L_J + 1 : ℕ) : ℝ) ≤ 8 * Real.log (X : ℝ) := by
    have hCs_le : C_s / (K₁ : ℝ) ≤ 4 * (R₁ : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))]
      exact hCs_hi.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)) |>.trans_eq (by ring)
    have harg : (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) ^ (3 : ℕ) := by
      have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
      have hX8 : (8 : ℝ) ≤ (X : ℝ) := by linarith only [hX16, hXeps]
      calc (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) ≤ (8 * (X : ℝ)) * (X : ℝ) :=
            mul_le_mul (hCs_le.trans (by linarith only [hR_le_2X])) hXeps (by positivity) (by positivity)
        _ ≤ ((X : ℝ) * (X : ℝ)) * (X : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX8 hXpos.le) hXpos.le
        _ = (X : ℝ) ^ (3 : ℕ) := by ring
    have hlg : (Nat.log 2 ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ : ℝ) ≤ 6 * Real.log (X : ℝ) := by
      by_cases hfl0 : ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ = 0
      · rw [hfl0, Nat.log_zero_right, Nat.cast_zero]; positivity
      · have hp : (2 : ℝ) ^ Nat.log 2 ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ ≤ (X : ℝ) ^ (3 : ℕ) :=
          ((by exact_mod_cast Nat.pow_log_le_self 2 hfl0 :
              (2 : ℝ) ^ Nat.log 2 ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ ≤
                (⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))).trans harg
        have h1 := Real.log_le_log (by positivity) hp
        rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1
        have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        nlinarith only [h1, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊(C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)⌋₊)]
    unfold L_J; push_cast; linarith only [hlg, hlX_2000]
  have hsplit_4 := case1In2_eq_four_parts (v_f := v_f) (L_J := L_J) (C_s := C_s) (F' := F') (B := B) (γ_u := γ_u) (W_h := W_h)
    hR₁ hg1 hK₁ haodd1 haeff_eq hRsub
  have hsum_g1_inv : (∑ g₁ ∈ case1G1Set R₁ g, (1 / (g₁ : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
    by_cases hfl0 : ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ = 0
    · have hem : case1G1Set R₁ g = ∅ := by
        ext g₁; simp only [case1G1Set, hfl0, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hem, Finset.sum_empty]; positivity
    · have hfl1 : 1 ≤ ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := Nat.pos_of_ne_zero hfl0
      have h1 : (∑ g₁ ∈ case1G1Set R₁ g, (1 / (g₁ : ℝ))) ≤ 1 + Real.log (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans
          (sum_inv_Icc_le_one_add_log hfl1)
      have h2 : (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ) ≤ 4 * (X : ℝ) :=
        (Nat.floor_le (by positivity)).trans ((div_le_self (by positivity) (by exact_mod_cast hg1)).trans (by linarith only [hR_le_2X]))
      have hlg := Real.log_le_log (by exact_mod_cast hfl1) h2
      rw [Real.log_mul (by norm_num) hXpos.ne'] at hlg
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have h2' : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 2
          rw [← Real.exp_nat_mul] at h2'; norm_num at h2'; linarith only [h2']
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) this
      linarith only [h1, hlg, hlog4, hlX_2000]
  have hPcard : ∀ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ) ≤ 16 * (case1U0 R₁ g g₁ : ℝ) ^ 2 := fun g₁ hg₁ => by
    have h1 : (case1PairsOf R₁ g R_sub g₁).card ≤ (4 * case1U0 R₁ g g₁) * (4 * case1U0 R₁ g g₁) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product]
      have hu1 := (case1U0_props hR₁ hg1 hg₁).1
      have hI : (Finset.Icc (case1U0 R₁ g g₁) (4 * case1U0 R₁ g g₁)).card ≤ 4 * case1U0 R₁ g g₁ := by rw [Nat.card_Icc]; omega
      exact Nat.mul_le_mul hI hI
    exact (by exact_mod_cast h1 : ((case1PairsOf R₁ g R_sub g₁).card : ℝ) ≤
      ((4 * case1U0 R₁ g g₁ * (4 * case1U0 R₁ g g₁) : ℕ) : ℝ)).trans_eq (by push_cast; ring)
  have hsum_Pcard : (∑ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ)) ≤ 128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 := by
    calc (∑ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ))
        ≤ ∑ g₁ ∈ case1G1Set R₁ g, 64 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 * (1 / (g₁ : ℝ) ^ 2) := Finset.sum_le_sum fun g₁ hg₁ => by
            have hU := (case1U0_props hR₁ hg1 hg₁).2.2
            calc ((case1PairsOf R₁ g R_sub g₁).card : ℝ) ≤ 16 * (case1U0 R₁ g g₁ : ℝ) ^ 2 := hPcard g₁ hg₁
              _ ≤ 16 * (2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) ^ 2 := by gcongr
              _ = 64 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 * (1 / (g₁ : ℝ) ^ 2) := by ring
      _ = 64 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 * (∑ g₁ ∈ case1G1Set R₁ g, (1 : ℝ) / (g₁ : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 * 2 := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans
              (sum_inv_sq_Icc_le_two _)) (by positivity)
      _ = 128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 := by ring
  have hsum_c_wt : (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) ≤ 6 * C_s := by
    calc _ ≤ ∑ _c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (2 : ℝ) := Finset.sum_le_sum fun c _ => by
            by_cases hc : (c : ℝ) / C_s ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
            · have hc_ge : C_s / 2 ≤ (c : ℝ) := by have := (le_div_iff₀ hCs_pos).mp hc.1; linarith only [this]
              have hrat : C_s / (c : ℝ) ≤ 2 := (div_le_iff₀ (by linarith only [hc_ge, hCs_pos])).mpr (by linarith only [hc_ge])
              exact (mul_le_mul hrat (dispPhi_le_one _) (dispPhi_nonneg _) (by norm_num)).trans_eq (mul_one 2)
            · rw [dispPhi_eq_zero_of_not_mem hc, mul_zero]; norm_num
      _ = ((Finset.Icc 1 ⌊3 * C_s⌋₊).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * C_s) * 2 := mul_le_mul_of_nonneg_right
          ((by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 ⌊3 * C_s⌋₊).card ≤ ⌊3 * C_s⌋₊) :
              ((Finset.Icc 1 ⌊3 * C_s⌋₊).card : ℝ) ≤ (⌊3 * C_s⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))) (by norm_num)
      _ = 6 * C_s := by ring
  have hsum_f_wt : (∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, dispPhiTight ((f : ℝ) / F')) ≤ 2 * F' := by
    calc _ ≤ ∑ _f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, (1 : ℝ) := Finset.sum_le_sum fun f _ => dispPhiTight_le_one _
      _ = (((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).card : ℝ) := by simp
      _ ≤ (⌊2 * F'⌋₊ : ℝ) := by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      _ ≤ 2 * F' := Nat.floor_le (by positivity)
  -- Bound 1: Diagonal `‖case1In2Diag ...‖ ≤ Kw^2 * (K₁^2 R₁^3 / (g^2 d₀)) * X^(-ε/4)`!
  have hDiag_bd : ‖case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h‖ ≤
      Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
    have hper_g1 : ∀ g₁ ∈ case1G1Set R₁ g,
        (∑ p ∈ case1PairsOf R₁ g R_sub g₁, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0) ≤
        64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B := by
      intro g₁ hg₁
      have hU := case1U0_props hR₁ hg1 hg₁
      have hper_p : ∀ p ∈ case1PairsOf R₁ g R_sub g₁,
          (∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0) ≤
          Kw ^ 2 * (2 * B / (case1U0 R₁ g g₁ : ℝ)) := by
        intro p hp
        obtain ⟨hP, _, _, hcop⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hp2I⟩ := Finset.mem_product.mp hP
        have hp2_ge : case1U0 R₁ g g₁ ≤ p.2 := (Finset.mem_Icc.mp hp2I).1
        have hp2_pos : 1 ≤ p.2 := hU.1.trans hp2_ge
        have hinner : ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            (∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0) ≤
            if p.2 ∣ h₁ then Kw ^ 2 else 0 := fun h₁ _ => by
          by_cases hdvd : p.2 ∣ h₁
          · rw [ite_eq_left hdvd]
            have huniq : ((Finset.Icc 1 ⌊2 * B⌋₊).filter (fun h₂ => p.1 * h₁ = p.2 * h₂)).card ≤ 1 := by
              refine Finset.card_le_one.mpr fun a ha b hb => ?_
              exact mul_left_cancel₀ (by omega : p.2 ≠ 0) ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right (by exact_mod_cast huniq) (sq_nonneg Kw)).trans_eq (one_mul _)
          · rw [ite_eq_right hdvd]
            refine le_of_eq (Finset.sum_eq_zero fun h₂ _ => ite_eq_right fun heq => hdvd ?_)
            exact hcop.symm.dvd_of_dvd_mul_left ⟨h₂, heq⟩
        have hsum_dvd : (((Finset.Icc 1 ⌊2 * B⌋₊).filter (p.2 ∣ ·)).card : ℝ) ≤ 2 * B / (case1U0 R₁ g g₁ : ℝ) := by
          have hsub : (Finset.Icc 1 ⌊2 * B⌋₊).filter (p.2 ∣ ·) ⊆ (Finset.Icc 1 (⌊2 * B⌋₊ / p.2)).image (p.2 * ·) := by
            intro h₁ hh₁
            obtain ⟨hI, t, rfl⟩ := Finset.mem_filter.mp hh₁
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
            exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨
              Nat.pos_of_ne_zero fun ht0 => by rw [ht0, mul_zero] at h1; omega,
              (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h2)⟩, rfl⟩
          have hcard_im : ((Finset.Icc 1 (⌊2 * B⌋₊ / p.2)).image (p.2 * ·)).card ≤ ⌊2 * B⌋₊ / p.2 :=
            Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          have hc : ((Finset.Icc 1 ⌊2 * B⌋₊).filter (p.2 ∣ ·)).card ≤ ⌊2 * B⌋₊ / p.2 :=
            (Finset.card_le_card hsub).trans hcard_im
          calc (((Finset.Icc 1 ⌊2 * B⌋₊).filter (p.2 ∣ ·)).card : ℝ)
              ≤ ((⌊2 * B⌋₊ / p.2 : ℕ) : ℝ) := by exact_mod_cast hc
            _ ≤ (⌊2 * B⌋₊ : ℝ) / (p.2 : ℝ) := Nat.cast_div_le
            _ ≤ (2 * B) / (case1U0 R₁ g g₁ : ℝ) := div_le_div₀ (by positivity) (Nat.floor_le (by positivity))
                (by exact_mod_cast hU.1) (by exact_mod_cast hp2_ge)
        calc _ ≤ ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if p.2 ∣ h₁ then Kw ^ 2 else 0 := Finset.sum_le_sum hinner
          _ = (((Finset.Icc 1 ⌊2 * B⌋₊).filter (p.2 ∣ ·)).card : ℝ) * Kw ^ 2 := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * B / (case1U0 R₁ g g₁ : ℝ)) * Kw ^ 2 := mul_le_mul_of_nonneg_right hsum_dvd (sq_nonneg Kw)
          _ = Kw ^ 2 * (2 * B / (case1U0 R₁ g g₁ : ℝ)) := by ring
      calc _ ≤ ∑ _p ∈ case1PairsOf R₁ g R_sub g₁, Kw ^ 2 * (2 * B / (case1U0 R₁ g g₁ : ℝ)) := Finset.sum_le_sum hper_p
        _ = ((case1PairsOf R₁ g R_sub g₁).card : ℝ) * (Kw ^ 2 * (2 * B / (case1U0 R₁ g g₁ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (case1U0 R₁ g g₁ : ℝ) ^ 2) * (Kw ^ 2 * (2 * B / (case1U0 R₁ g g₁ : ℝ))) :=
            mul_le_mul_of_nonneg_right (hPcard g₁ hg₁) (by positivity)
        _ = 32 * Kw ^ 2 * (case1U0 R₁ g g₁ : ℝ) * B := by
            field_simp [(show (case1U0 R₁ g g₁ : ℝ) ≠ 0 by exact_mod_cast (by omega : case1U0 R₁ g g₁ ≠ 0))]; ring
        _ ≤ 32 * Kw ^ 2 * (2 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B := by gcongr; exact hU.2.2
        _ = 64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B := by ring
    have hdiag_raw : ‖case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h‖ ≤
        (6 * C_s) * (2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / (g : ℝ)) * B * (4 * Real.log (X : ℝ))) := by
      unfold case1In2Diag
      have h1 : ‖∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁, if (g₁ * p.1 * p.2).Coprime c then
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if p.1 * h₁ = p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) * s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) 0
                else 0 else 0 else 0‖ ≤
          ∑ g₁ ∈ case1G1Set R₁ g, (6 * C_s) * (2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ => (norm_sum_le _ _).trans ?_)
        calc ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ‖_‖
            ≤ ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) *
                ((2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B)) := by
              refine Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans ?_
              calc ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ‖_‖
                  ≤ ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, dispPhiTight ((f : ℝ) / F') *
                      (((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) *
                        ((3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B))) := by
                    refine Finset.sum_le_sum fun f _ => ?_
                    split_ifs
                    · refine (norm_sum_le _ _).trans ?_
                      calc _ ≤ ∑ p ∈ case1PairsOf R₁ g R_sub g₁, ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * dispPhiTight ((f : ℝ) / F') * (3 * (K₁ : ℝ)) *
                              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0 := by
                            refine Finset.sum_le_sum fun p hp => ?_
                            split_ifs
                            · rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
                                dispPhiS_apply, dispPhiTightS_apply, ← Complex.ofReal_mul, Complex.norm_real,
                                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                                abs_of_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)),
                                abs_of_nonneg (dispPhiTight_nonneg _)]
                              have hγ1 : ‖γ_u (g₁ * p.2)‖ * ‖γ_u (g₁ * p.1)‖ ≤ 1 :=
                                (mul_le_mul (hγu _ (Finset.mem_filter.mp hp).2.1) (hγu _ (Finset.mem_filter.mp hp).2.2.1)
                                  (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
                              have hk2_bd : ‖∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                                  s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) 0‖ ≤ 3 * (K₁ : ℝ) := by
                                calc _ ≤ ∑ _k₂ ∈ Finset.Icc 1 (3 * K₁), (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => by
                                        rw [norm_mul, dispPhiS_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
                                        exact (mul_le_mul (dispPhi_le_one _) (norm_s1InvPhaseBfi_le_one _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
                                  _ = 3 * (K₁ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; push_cast; ring
                              have hhh : ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                                    if p.1 * h₁ = p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                                      ∑ k₂ ∈ Finset.Icc 1 (3 * K₁), dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) * s1InvPhaseBfi c ((g₁ * p.1 * p.2) * k₂) 0
                                    else 0‖ ≤
                                  (3 * (K₁ : ℝ)) * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                                    if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0 := by
                                rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ => ?_)
                                rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => ?_)
                                split_ifs
                                · rw [norm_mul, norm_mul, RCLike.norm_conj]
                                  calc _ ≤ (Kw * Kw) * (3 * (K₁ : ℝ)) :=
                                        mul_le_mul (mul_le_mul (hW0_bd _) (hW0_bd _) (norm_nonneg _) hKw) hk2_bd (norm_nonneg _) (by positivity)
                                    _ = 3 * (K₁ : ℝ) * Kw ^ 2 := by ring
                                · simp
                              have hdp0 : 0 ≤ dispPhi ((c : ℝ) / C_s) := dispPhi_nonneg _
                              have hdt0 : 0 ≤ dispPhiTight ((f : ℝ) / F') := dispPhiTight_nonneg _
                              have hcp0 : 0 ≤ (C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s) := mul_nonneg (by positivity) hdp0
                              calc _ ≤ 1 * ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * dispPhiTight ((f : ℝ) / F') *
                                    ((3 * (K₁ : ℝ)) * ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                                      if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0) := by gcongr
                                _ = _ := by ring
                            · rw [norm_zero]
                              exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _))
                                (dispPhiTight_nonneg _)) (by positivity))
                                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                        _ = ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * dispPhiTight ((f : ℝ) / F') * (3 * (K₁ : ℝ)) *
                              ∑ p ∈ case1PairsOf R₁ g R_sub g₁, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                                if p.1 * h₁ = p.2 * h₂ then Kw ^ 2 else 0 := (Finset.mul_sum _ _ _).symm
                        _ ≤ ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * dispPhiTight ((f : ℝ) / F') * (3 * (K₁ : ℝ)) *
                              (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B) :=
                            mul_le_mul_of_nonneg_left (hper_g1 g₁ hg₁) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (dispPhiTight_nonneg _)) (by positivity))
                        _ = _ := by ring
                    · rw [norm_zero]; exact mul_nonneg (dispPhiTight_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (by positivity))
                _ = (∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, dispPhiTight ((f : ℝ) / F')) *
                      (((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * ((3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B))) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ (2 * F') * (((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) * ((3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B))) :=
                    mul_le_mul_of_nonneg_right hsum_f_wt (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (by positivity))
                _ = _ := by ring
          _ = (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) *
                ((2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (6 * C_s) * ((2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B)) :=
              mul_le_mul_of_nonneg_right hsum_c_wt (by positivity)
          _ = _ := by ring
      refine h1.trans ?_
      have hpull : (∑ g₁ ∈ case1G1Set R₁ g, (6 * C_s) * (2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * B)) =
          (6 * C_s) * (2 * F') * (3 * (K₁ : ℝ)) * (64 * Kw ^ 2 * ((R₁ : ℝ) / (g : ℝ)) * B) * (∑ g₁ ∈ case1G1Set R₁ g, (1 / (g₁ : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => by ring
      rw [hpull]
      exact (mul_le_mul_of_nonneg_left hsum_g1_inv (by positivity)).trans_eq (by ring)
    have hKR_M : (K₁ : ℝ) * (R₁ : ℝ) / (M₁ : ℝ) * (X : ℝ) ^ (ε / 200) ≤ 16 * (X : ℝ) ^ (-(ε / 2)) := by
      have hR1_le : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
        (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
      have hMK_R : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ) := by push_cast at hMK_lo; exact hMK_lo
      have hKR_le : (K₁ : ℝ) * (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))).mp hR1_le; linarith only [this]
      calc (K₁ : ℝ) * (R₁ : ℝ) / (M₁ : ℝ) * (X : ℝ) ^ (ε / 200)
          = (K₁ : ℝ) * ((K₁ : ℝ) * (R₁ : ℝ)) / ((M₁ : ℝ) * (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
              field_simp [(show (K₁ : ℝ) ≠ 0 by positivity), (show (M₁ : ℝ) ≠ 0 by positivity)]
        _ ≤ (X : ℝ) ^ ((3 : ℝ) / 7) * (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) / (X : ℝ) ^ (1 - ε / 40) * (X : ℝ) ^ (ε / 200) := by gcongr
        _ = 16 * (X : ℝ) ^ ((3 : ℝ) / 7 + ((4 : ℝ) / 7 - ε + ε / 10) - (1 - ε / 40) + ε / 200) := by
              have hre : (X : ℝ) ^ ((3 : ℝ) / 7) * (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) / (X : ℝ) ^ (1 - ε / 40) * (X : ℝ) ^ (ε / 200) =
                  16 * ((X : ℝ) ^ ((3 : ℝ) / 7) * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (X : ℝ) ^ (1 - ε / 40) * (X : ℝ) ^ (ε / 200)) := by ring
              rw [hre, ← Real.rpow_add hXpos, ← Real.rpow_sub hXpos, ← Real.rpow_add hXpos]
        _ ≤ 16 * (X : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])) (by norm_num)
    have hdiag_ratio : C_s * F' * (K₁ : ℝ) * ((R₁ : ℝ) / (g : ℝ)) * B ≤
        4096 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 2)) := by
      have hg2_ge1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (d₀ : ℝ) := by
        have hg_ge : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
        have hd_ge : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd01
        nlinarith only [hg_ge, hd_ge]
      calc C_s * F' * (K₁ : ℝ) * ((R₁ : ℝ) / (g : ℝ)) * B
          ≤ (4 * (K₁ : ℝ) * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) *
              (4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) * (K₁ : ℝ) * ((R₁ : ℝ) / (g : ℝ)) *
              (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) := by gcongr
        _ = 256 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
              ((1 / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * ((K₁ : ℝ) * (R₁ : ℝ) / (M₁ : ℝ) * (X : ℝ) ^ (ε / 200))) := by
              field_simp [(show (D₁ : ℝ) ≠ 0 by positivity), (show (g : ℝ) ≠ 0 by positivity),
                (show (d₀ : ℝ) ≠ 0 by positivity), (show (M₁ : ℝ) ≠ 0 by positivity)]; ring
        _ ≤ 256 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (1 * (16 * (X : ℝ) ^ (-(ε / 2)))) := by
              gcongr; exact (div_le_one (by positivity)).mpr hg2_ge1
        _ = _ := by ring
    have hconst : (6 * 2 * 3 * 64 * 4 * 4096 : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 := by
      have : (2000 : ℝ) ^ 3 ≤ (Real.log (X : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlX_2000 3
      norm_num at this; linarith only [this]
    have hlog_abs : (6 * 2 * 3 * 64 * 4 * 4096 : ℝ) * Real.log (X : ℝ) * (X : ℝ) ^ (-(ε / 2)) ≤ (X : ℝ) ^ (-(ε / 4)) := by
      have h1 : (6 * 2 * 3 * 64 * 4 * 4096 : ℝ) * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 := by
        calc _ ≤ (Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hconst hlX_pos.le
          _ = (Real.log (X : ℝ)) ^ 4 := by ring
      have h2 : (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (ε / 4) := by
        linarith only [hLog4_le, show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 by positivity]
      calc _ ≤ (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
        _ = (X : ℝ) ^ (ε / 4 + -(ε / 2)) := (Real.rpow_add hXpos _ _).symm
        _ = (X : ℝ) ^ (-(ε / 4)) := by congr 1; ring
    calc ‖case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h‖
        ≤ (6 * 2 * 3 * 64 * 4 : ℝ) * Kw ^ 2 * (C_s * F' * (K₁ : ℝ) * ((R₁ : ℝ) / (g : ℝ)) * B) * Real.log (X : ℝ) :=
            hdiag_raw.trans_eq (by ring)
      _ ≤ (6 * 2 * 3 * 64 * 4 : ℝ) * Kw ^ 2 * (4096 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 2))) * Real.log (X : ℝ) := by gcongr
      _ = Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * ((6 * 2 * 3 * 64 * 4 * 4096 : ℝ) * Real.log (X : ℝ) * (X : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by gcongr
  -- Bound 2: Zero mode `‖case1In2Zero ...‖` (saving `-2/7`)!
  have hZero_bd : ‖case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h‖ ≤
      Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) * Kw ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
    have hc_div_bd : ∀ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (c.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (2 * η_div) := fun c hc => by
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hc_le : (c : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
        have hCs_le : C_s ≤ 64 * (X : ℝ) :=
          hCs_hi.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)).trans (by linarith only [hKR_le_16X]))
        have h1 : (c : ℝ) ≤ 3 * C_s := (by exact_mod_cast (Finset.mem_Icc.mp hc).2 : (c : ℝ) ≤ (⌊3 * C_s⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        calc (c : ℝ) ≤ 192 * (X : ℝ) := by linarith only [h1, hCs_le]
          _ ≤ (X : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) hXpos.le
          _ = (X : ℝ) ^ (2 : ℕ) := by ring
      calc (c.divisors.card : ℝ) ≤ Cdiv * (c : ℝ) ^ η_div := hDiv c hc1
        _ ≤ Cdiv * ((X : ℝ) ^ (2 : ℕ)) ^ η_div := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le hη_div.le) hCdiv_pos.le
        _ = Cdiv * (X : ℝ) ^ (2 * η_div) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
    have hN_div_bd : ∀ g₁ ∈ case1G1Set R₁ g, ∀ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∀ p ∈ case1PairsOf R₁ g R_sub g₁,
        ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, p.1 * h₁ ≠ p.2 * h₂ →
        1 ≤ (case1NInt v_f a_eff f p h₁ h₂).natAbs ∧
        (((case1NInt v_f a_eff f p h₁ h₂).natAbs).divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (7 * η_div) := by
      intro g₁ hg₁ f hf p hp h₁ hh₁ h₂ hh₂ hne
      have hf1 : 1 ≤ f := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1
      have hNne : case1NInt v_f a_eff f p h₁ h₂ ≠ 0 := by
        unfold case1NInt
        refine mul_ne_zero (mul_ne_zero haeff_ne ?_) ?_
        · exact_mod_cast (Nat.mul_pos (Nat.one_le_pow v_f 2 (by decide)) hf1).ne'
        · intro h0; apply hne
          have h1 : ((p.1 * h₁ : ℕ) : ℤ) = ((p.2 * h₂ : ℕ) : ℤ) := by push_cast; linarith only [h0]
          exact_mod_cast h1
      have hN1 : 1 ≤ (case1NInt v_f a_eff f p h₁ h₂).natAbs := Int.natAbs_pos.mpr hNne
      refine ⟨hN1, ?_⟩
      have hN_le : ((case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ) ≤ (X : ℝ) ^ (7 : ℕ) := by
        have ha_leX : (a_eff.natAbs : ℝ) ≤ (X : ℝ) := by
          rw [haeff_abs]
          have h1 : (a.natAbs : ℝ) ≤ 1024 * (a.natAbs : ℝ) + 1024 := by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]
          exact h1.trans ((le_self_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) (by decide)).trans hX_a)
        have hvf_le : (((2 : ℕ) ^ v_f * f : ℕ) : ℝ) ≤ 8 * (X : ℝ) := by
          have hf_le : (f : ℝ) ≤ 2 * F' :=
            (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).2 : (f : ℝ) ≤ (⌊2 * F'⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
          push_cast
          calc (2 : ℝ) ^ v_f * (f : ℝ) ≤ (2 : ℝ) ^ v_f * (2 * F') := mul_le_mul_of_nonneg_left hf_le (by positivity)
            _ = 2 * ((2 : ℝ) ^ v_f * F') := by ring
            _ ≤ 2 * (4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ))) := mul_le_mul_of_nonneg_left hvF (by norm_num)
            _ ≤ 2 * (4 * (K₁ : ℝ)) := mul_le_mul_of_nonneg_left
                  (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01)) (by norm_num)
            _ ≤ 8 * (X : ℝ) := by linarith only [hK_le_X]
        have hdiff_le : ((((p.1 : ℤ) * (h₁ : ℤ) - (p.2 : ℤ) * (h₂ : ℤ)).natAbs : ℕ) : ℝ) ≤ 2048 * (X : ℝ) ^ (4 : ℕ) := by
          have hU := (case1U0_props hR₁ hg1 hg₁).2.2
          have hP := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          have hU_4X : (case1U0 R₁ g g₁ : ℝ) ≤ 4 * (X : ℝ) :=
            hU.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1)).trans
              (by linarith only [hR_le_2X]))
          have hp1_le : (p.1 : ℝ) ≤ 16 * (X : ℝ) := (by exact_mod_cast (Finset.mem_Icc.mp hP.1).2 : (p.1 : ℝ) ≤ 4 * (case1U0 R₁ g g₁ : ℝ)).trans (by linarith only [hU_4X])
          have hp2_le : (p.2 : ℝ) ≤ 16 * (X : ℝ) := (by exact_mod_cast (Finset.mem_Icc.mp hP.2).2 : (p.2 : ℝ) ≤ 4 * (case1U0 R₁ g g₁ : ℝ)).trans (by linarith only [hU_4X])
          have hh1_le : (h₁ : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) :=
            (by exact_mod_cast (Finset.mem_Icc.mp hh₁).2 : (h₁ : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans ((Nat.floor_le (by positivity)).trans (by linarith only [hB_le_64X3]))
          have hh2_le : (h₂ : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) :=
            (by exact_mod_cast (Finset.mem_Icc.mp hh₂).2 : (h₂ : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans ((Nat.floor_le (by positivity)).trans (by linarith only [hB_le_64X3]))
          have habs : |((p.1 : ℝ) * (h₁ : ℝ) - (p.2 : ℝ) * (h₂ : ℝ))| ≤ 2048 * (X : ℝ) ^ (4 : ℕ) := by
            have h1 : (p.1 : ℝ) * (h₁ : ℝ) ≤ 2048 * (X : ℝ) ^ (4 : ℕ) :=
              (mul_le_mul hp1_le hh1_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
            have h2 : (p.2 : ℝ) * (h₂ : ℝ) ≤ 2048 * (X : ℝ) ^ (4 : ℕ) :=
              (mul_le_mul hp2_le hh2_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
            rw [abs_le]; constructor <;> nlinarith only [h1, h2, mul_nonneg (Nat.cast_nonneg (α := ℝ) p.1) (Nat.cast_nonneg (α := ℝ) h₁),
              mul_nonneg (Nat.cast_nonneg (α := ℝ) p.2) (Nat.cast_nonneg (α := ℝ) h₂)]
          have hcast : ((((p.1 : ℤ) * (h₁ : ℤ) - (p.2 : ℤ) * (h₂ : ℤ)).natAbs : ℕ) : ℝ) =
              |(p.1 : ℝ) * (h₁ : ℝ) - (p.2 : ℝ) * (h₂ : ℝ)| := by
            rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; push_cast; rfl
          rw [hcast]; exact habs
        have hN_mul : ((case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ) =
            (a_eff.natAbs : ℝ) * (((2 : ℕ) ^ v_f * f : ℕ) : ℝ) *
              ((((p.1 : ℤ) * (h₁ : ℤ) - (p.2 : ℤ) * (h₂ : ℤ)).natAbs : ℕ) : ℝ) := by
          unfold case1NInt
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]; push_cast; rfl
        rw [hN_mul]
        calc _ ≤ (X : ℝ) * (8 * (X : ℝ)) * (2048 * (X : ℝ) ^ (4 : ℕ)) :=
              mul_le_mul (mul_le_mul ha_leX hvf_le (by positivity) hXpos.le) hdiff_le (by positivity) (by positivity)
          _ = 16384 * (X : ℝ) ^ (6 : ℕ) := by ring
          _ ≤ (X : ℝ) * (X : ℝ) ^ (6 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hX_big]) (by positivity)
          _ = (X : ℝ) ^ (7 : ℕ) := by ring
      calc (((case1NInt v_f a_eff f p h₁ h₂).natAbs).divisors.card : ℝ)
          ≤ Cdiv * ((case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ) ^ η_div := hDiv _ hN1
        _ ≤ Cdiv * ((X : ℝ) ^ (7 : ℕ)) ^ η_div := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hη_div.le) hCdiv_pos.le
        _ = Cdiv * (X : ℝ) ^ (7 * η_div) := by rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul hXpos.le]; ring_nf
    have hzero_raw : ‖case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h‖ ≤
        (12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div)) *
          (K₁ : ℝ) * (2 * F') * (128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2) * (4 * B ^ 2) := by
      unfold case1In2Zero
      have hstep1 : ‖∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁, if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if p.1 * h₁ ≠ p.2 * h₂ then W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  𝓕 (dispPhiS : ℝ → ℂ) 0 *
                  kloostermanSum c 0 ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
                else 0 else 0 else 0‖ ≤
          ∑ g₁ ∈ case1G1Set R₁ g, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if p.1 * h₁ ≠ p.2 * h₂ then
                (4 * (K₁ : ℝ) / C_s) * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (Cdiv * (X : ℝ) ^ (2 * η_div)) *
                  ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ)
              else 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ => ?_)
        have hswap_c :
            (∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if p.1 * h₁ ≠ p.2 * h₂ then
                  (4 * (K₁ : ℝ) / C_s) * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (Cdiv * (X : ℝ) ^ (2 * η_div)) *
                    (Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ)
                else 0) =
            ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if p.1 * h₁ ≠ p.2 * h₂ then
                  (4 * (K₁ : ℝ) / C_s) * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (Cdiv * (X : ℝ) ^ (2 * η_div)) *
                    ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ)
                else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases hne : p.1 * h₁ ≠ p.2 * h₂
          · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
          · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
        rw [← hswap_c]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
        by_cases hfc : f.Coprime c
        · rw [ite_eq_left hfc]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          by_cases hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0
          · rw [dite_eq_left hcop]
            have : NeZero c := ⟨hcop.2⟩
            by_cases hsupp : (c : ℝ) / C_s ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
            · have hc_ge : C_s / 2 ≤ (c : ℝ) := by have := (le_div_iff₀ hCs_pos).mp hsupp.1; linarith only [this]
              have hC_rat : C_s / (c : ℝ) ≤ 2 := (div_le_iff₀ (by linarith only [hc_ge, hCs_pos])).mpr (by linarith only [hc_ge])
              have hK_rat : (K₁ : ℝ) / (c : ℝ) ≤ 2 * (K₁ : ℝ) / C_s :=
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hc_ge).trans_eq (by ring)
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
                dispPhiS_apply, dispPhiTightS_apply, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)),
                abs_of_nonneg (dispPhiTight_nonneg _), abs_of_nonneg (by positivity)]
              have hγ1 : ‖γ_u (g₁ * p.2)‖ * ‖γ_u (g₁ * p.1)‖ ≤ 1 :=
                (mul_le_mul (hγu _ (Finset.mem_filter.mp hp).2.1) (hγu _ (Finset.mem_filter.mp hp).2.2.1)
                  (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
              have hpref : ‖γ_u (g₁ * p.2)‖ * ‖γ_u (g₁ * p.1)‖ * ((C_s / (c : ℝ)) * dispPhi ((c : ℝ) / C_s)) *
                  dispPhiTight ((f : ℝ) / F') * ((K₁ : ℝ) / (c : ℝ)) ≤ 4 * (K₁ : ℝ) / C_s := by
                have hdp1 : dispPhi ((c : ℝ) / C_s) ≤ 1 := dispPhi_le_one _
                have hdt1 : dispPhiTight ((f : ℝ) / F') ≤ 1 := dispPhiTight_le_one _
                have hdp0 : 0 ≤ dispPhi ((c : ℝ) / C_s) := dispPhi_nonneg _
                have hdt0 : 0 ≤ dispPhiTight ((f : ℝ) / F') := dispPhiTight_nonneg _
                calc _ ≤ 1 * (2 * 1) * 1 * (2 * (K₁ : ℝ) / C_s) := by gcongr
                  _ = 4 * (K₁ : ℝ) / C_s := by ring
              refine (mul_le_mul_of_nonneg_right hpref (norm_nonneg _)).trans ?_
              refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₁ _ => ?_
              refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₂ _ => ?_
              by_cases hne : p.1 * h₁ ≠ p.2 * h₂
              · rw [ite_eq_left hne, ite_eq_left hne, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
                have hkl := norm_kloostermanSum_zero_le hc1 (case1NInt v_f a_eff f p h₁ h₂) (ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)
                have hcd := hc_div_bd c hc
                calc _ ≤ (4 * (K₁ : ℝ) / C_s) * ((Kw * Kw) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
                      ((Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ) * (Cdiv * (X : ℝ) ^ (2 * η_div)))) := by
                      gcongr
                      · exact hW0_bd _
                      · exact hW0_bd _
                      · exact hkl.trans (mul_le_mul_of_nonneg_left hcd (Nat.cast_nonneg _))
                  _ = _ := by ring
              · rw [ite_eq_right hne, ite_eq_right hne, norm_zero, mul_zero]
            · rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hsupp, Complex.ofReal_zero, mul_zero, mul_zero, zero_mul,
                zero_mul, zero_mul, norm_zero]
              exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · rw [dite_eq_right hcop, norm_zero]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · rw [ite_eq_right hfc, norm_zero]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      refine hstep1.trans ?_
      have hstep2 : ∀ g₁ ∈ case1G1Set R₁ g, ∀ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∀ p ∈ case1PairsOf R₁ g R_sub g₁,
          ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            (if p.1 * h₁ ≠ p.2 * h₂ then
              (4 * (K₁ : ℝ) / C_s) * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (Cdiv * (X : ℝ) ^ (2 * η_div)) *
                ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ)
            else 0) ≤
            12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div) * (K₁ : ℝ) := by
        intro g₁ hg₁ f hf p hp h₁ hh₁ h₂ hh₂
        by_cases hne : p.1 * h₁ ≠ p.2 * h₂
        · rw [ite_eq_left hne]
          obtain ⟨hN1, hNd⟩ := hN_div_bd g₁ hg₁ f hf p hp h₁ hh₁ h₂ hh₂ hne
          have hgcd_s : ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, (Nat.gcd c (case1NInt v_f a_eff f p h₁ h₂).natAbs : ℝ) ≤
              (3 * C_s) * (Cdiv * (X : ℝ) ^ (7 * η_div)) :=
            (sum_gcd_Icc_le_mul_divisors hN1 ⌊3 * C_s⌋₊).trans
              (mul_le_mul (Nat.floor_le (by positivity)) hNd (Nat.cast_nonneg _) (by positivity))
          have hX9 : (X : ℝ) ^ (2 * η_div) * (X : ℝ) ^ (7 * η_div) = (X : ℝ) ^ (9 * η_div) := by
            rw [← Real.rpow_add hXpos]; ring_nf
          calc _ ≤ (4 * (K₁ : ℝ) / C_s) * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (Cdiv * (X : ℝ) ^ (2 * η_div)) *
                ((3 * C_s) * (Cdiv * (X : ℝ) ^ (7 * η_div))) :=
                mul_le_mul_of_nonneg_left hgcd_s (by positivity)
            _ = 12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 *
                ((X : ℝ) ^ (2 * η_div) * (X : ℝ) ^ (7 * η_div)) * (K₁ : ℝ) := by
                field_simp [hCs_pos.ne']; ring
            _ = _ := by rw [hX9]
        · rw [ite_eq_right hne]; positivity
      have hcard_f : (((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).card : ℝ) ≤ 2 * F' :=
        (by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega) : _ ≤ (⌊2 * F'⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hcard_B : ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ 2 * B :=
        (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 ⌊2 * B⌋₊).card ≤ ⌊2 * B⌋₊) : _ ≤ (⌊2 * B⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      calc ∑ g₁ ∈ case1G1Set R₁ g, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ p ∈ case1PairsOf R₁ g R_sub g₁,
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊, _
          ≤ ∑ g₁ ∈ case1G1Set R₁ g, ∑ _f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd, ∑ _p ∈ case1PairsOf R₁ g R_sub g₁,
              ∑ _h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ _h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                (12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div) * (K₁ : ℝ)) :=
            Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun f hf => Finset.sum_le_sum fun p hp =>
              Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => hstep2 g₁ hg₁ f hf p hp h₁ hh₁ h₂ hh₂
        _ = (12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div)) *
              (K₁ : ℝ) * (((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).card : ℝ) *
              (∑ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ)) * ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div)) *
              (K₁ : ℝ) * (2 * F') * (128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2) * (2 * B) ^ 2 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcard_f (by positivity))
                hsum_Pcard (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_B 2) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hzero_ratio : (D₁ : ℝ) * (R₁ : ℝ) ^ 3 / (M₁ : ℝ) ^ 2 * (X : ℝ) ^ (9 * η_div + ε / 100) ≤
        512 * (X : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hDR1 : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        have hDR_hi' : (D₂ : ℝ) * (R₂ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
          simpa only [Nat.cast_mul] using hDR_hi
        push_cast at h1; exact h1.trans hDR_hi'
      have hKR1 : (K₁ : ℝ) * (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) := by
        have hR1_le : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
          (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (K₁ : ℝ))).mp hR1_le; linarith only [this]
      have hMK1 : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ) := by push_cast at hMK_lo; exact hMK_lo
      have hKR_sq : ((K₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ 256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10)) := by
        calc ((K₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hKR1 2
          _ = 256 * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) ^ (2 : ℕ) := by ring
          _ = 256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
      have hMK_sq : (X : ℝ) ^ (2 * (1 - ε / 40)) ≤ ((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 := by
        calc (X : ℝ) ^ (2 * (1 - ε / 40)) = ((X : ℝ) ^ (1 - ε / 40)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; ring_nf
          _ ≤ ((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hMK1 2
      calc (D₁ : ℝ) * (R₁ : ℝ) ^ 3 / (M₁ : ℝ) ^ 2 * (X : ℝ) ^ (9 * η_div + ε / 100)
          = ((D₁ : ℝ) * (R₁ : ℝ)) * ((K₁ : ℝ) * (R₁ : ℝ)) ^ 2 / ((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 *
              (X : ℝ) ^ (9 * η_div + ε / 100) := by
              field_simp [(show (K₁ : ℝ) ≠ 0 by positivity), (show (M₁ : ℝ) ≠ 0 by positivity)]
        _ ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε)) * (256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10))) /
              (X : ℝ) ^ (2 * (1 - ε / 40)) * (X : ℝ) ^ (9 * η_div + ε / 100) := by gcongr
        _ = 512 * (X : ℝ) ^ (((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10) - 2 * (1 - ε / 40) + (9 * η_div + ε / 100)) := by
              have hre : (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε)) * (256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10))) /
                    (X : ℝ) ^ (2 * (1 - ε / 40)) * (X : ℝ) ^ (9 * η_div + ε / 100) =
                  512 * (((X : ℝ) ^ ((4 : ℝ) / 7 - ε) * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10))) /
                    (X : ℝ) ^ (2 * (1 - ε / 40)) * (X : ℝ) ^ (9 * η_div + ε / 100)) := by ring
              rw [hre, ← Real.rpow_add hXpos, ← Real.rpow_sub hXpos, ← Real.rpow_add hXpos]
        _ ≤ 512 * (X : ℝ) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [η_div]; linarith only [hε, hε_le])) (by norm_num)
    have hB_sq : B ^ 2 ≤ 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) := by
      calc B ^ 2 ≤ (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hB_hi 2
        _ = 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * ((X : ℝ) ^ (ε / 200)) ^ (2 : ℕ) := by ring
        _ = 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 200)) 2, ← Real.rpow_mul hXpos.le]; ring_nf
    have hX14 : (10 : ℝ) ^ (10 : ℕ) * (X : ℝ) ^ (-(1 : ℝ) / 4) ≤ (X : ℝ) ^ (-(ε / 4)) := by
      have hX200 : (10 : ℝ) ^ (10 : ℕ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
        have h1 : (10 : ℝ) ^ (10 : ℕ) ≤ Real.exp 250 := by
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h10 : (10 : ℝ) ≤ Real.exp 4 := by
            have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp1 4
            rw [← Real.exp_nat_mul] at h4
            have h16 : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
            exact h16.trans (by simpa only [Nat.cast_ofNat, mul_one] using h4)
          have h40 : (10 : ℝ) ^ (10 : ℕ) ≤ Real.exp 40 := by
            have := pow_le_pow_left₀ (by norm_num) h10 10
            rw [← Real.exp_nat_mul] at this
            simpa only [Nat.cast_ofNat, show (10 : ℝ) * 4 = 40 by norm_num] using this
          exact h40.trans (Real.exp_le_exp.mpr (by norm_num))
        have h2 : Real.exp 250 ≤ (X : ℝ) ^ ((1 : ℝ) / 8) := by
          have := Real.rpow_le_rpow (Real.exp_pos 2000).le hX_exp (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
          rw [← Real.exp_mul] at this; norm_num at this; exact this
        exact h1.trans h2
      calc (10 : ℝ) ^ (10 : ℕ) * (X : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ (X : ℝ) ^ ((1 : ℝ) / 8) * (X : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hX200 (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 8 + -(1 : ℝ) / 4) := (Real.rpow_add hXpos _ _).symm
        _ ≤ (X : ℝ) ^ (-(ε / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε, hε_le])
    have hg3_ge1 : (1 : ℝ) ≤ (g : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hg1)
    have hnormF_le : ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1 := by linarith
    calc ‖case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h‖
        ≤ (12 * Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (X : ℝ) ^ (9 * η_div)) *
            (K₁ : ℝ) * (2 * (4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)))) *
            (128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2) *
            (4 * (256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100))) :=
          hzero_raw.trans (by gcongr)
      _ = Cdiv ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            (12582912 * (1 / (g : ℝ) ^ 3) * ((D₁ : ℝ) * (R₁ : ℝ) ^ 3 / (M₁ : ℝ) ^ 2 * ((X : ℝ) ^ (9 * η_div) * (X : ℝ) ^ (ε / 100)))) := by
            field_simp [(show (D₁ : ℝ) ≠ 0 by positivity), (show (g : ℝ) ≠ 0 by positivity),
              (show (d₀ : ℝ) ≠ 0 by positivity), (show (M₁ : ℝ) ≠ 0 by positivity)]; ring
      _ ≤ Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            (12582912 * 1 * (512 * (X : ℝ) ^ (-(1 : ℝ) / 4))) := by
            rw [← Real.rpow_add hXpos]; gcongr; exact (div_le_one (by positivity)).mpr hg3_ge1
      _ ≤ Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            ((10 : ℝ) ^ (10 : ℕ) * (X : ℝ) ^ (-(1 : ℝ) / 4)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [show (12582912 : ℝ) * 1 * (512 * (X : ℝ) ^ (-(1 : ℝ) / 4)) = (12582912 * 512 : ℝ) * (X : ℝ) ^ (-(1 : ℝ) / 4) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            (X : ℝ) ^ (-(ε / 4)) := by gcongr
  -- Bound 3: Tail `‖case1In2Tail ...‖ ≤ 4 * C_tail * Kw^2 * (K₁^2 R₁^3 / (g^2 d₀)) * X^(-ε/4)`!
  have hTail_bd : ‖case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h‖ ≤
      4 * C_tail * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
    have hmain_ge : (1 : ℝ) ≤ 4 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) := by
      have hg_le : (g : ℝ) ≤ 2 * (R₁ : ℝ) := (by exact_mod_cast hg2 : (g : ℝ) ≤ (R₂ : ℝ)).trans (by exact_mod_cast hR₂)
      have hgd : (g : ℝ) * (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hd0R; linarith only [this]
      have hden : (g : ℝ) ^ 2 * (d₀ : ℝ) ≤ 4 * (R₁ : ℝ) ^ 2 := by
        calc (g : ℝ) ^ 2 * (d₀ : ℝ) = (g : ℝ) * ((g : ℝ) * (d₀ : ℝ)) := by ring
          _ ≤ (2 * (R₁ : ℝ)) * (2 * (R₁ : ℝ)) := mul_le_mul hg_le hgd (by positivity) (by positivity)
          _ = 4 * (R₁ : ℝ) ^ 2 := by ring
      have hK2_ge : (1 : ℝ) ≤ (K₁ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hK₁)
      have hR1_ge : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁
      rw [mul_div_assoc', one_le_div (by positivity)]
      calc (g : ℝ) ^ 2 * (d₀ : ℝ) ≤ 4 * (R₁ : ℝ) ^ 2 := hden
        _ = 4 * (R₁ : ℝ) ^ 2 * 1 := by ring
        _ ≤ 4 * (R₁ : ℝ) ^ 2 * ((K₁ : ℝ) ^ 2 * (R₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK2_ge hR1_ge) (by positivity)
        _ = 4 * ((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) := by ring
    have hpow_tail : ((3 : ℝ) ^ (N_dec - 1)) * ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) ≤
        (3 : ℝ) ^ (N_dec - 1) * (X : ℝ) ^ (-30 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp : (30 : ℝ) ≤ (ε / 200) * ((N_dec - 1 : ℕ) : ℝ) := by
        have h1 : 6000 / ε ≤ ((N_dec - 1 : ℕ) : ℝ) := by
          have : ⌈6000 / ε⌉₊ ≤ N_dec - 1 := by dsimp only [N_dec]; omega
          exact (Nat.le_ceil _).trans (by exact_mod_cast this)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 200)
        have h3 : (ε / 200) * (6000 / ε) = 30 := by field_simp [hε.ne']; norm_num
        linarith only [h2, h3]
      calc ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1)
          = (((X : ℝ) ^ (ε / 200)) ^ (N_dec - 1))⁻¹ := inv_pow _ _
        _ = ((X : ℝ) ^ ((ε / 200) * ((N_dec - 1 : ℕ) : ℝ)))⁻¹ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        _ ≤ ((X : ℝ) ^ (30 : ℝ))⁻¹ := inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hX1 hexp)
        _ = (X : ℝ) ^ (-30 : ℝ) := (Real.rpow_neg hXpos.le 30).symm
    have hCs_le_64X : C_s ≤ 64 * (X : ℝ) :=
      hCs_hi.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)).trans (by linarith only [hKR_le_16X]))
    have hJcut_le_X2 : (J_cut : ℝ) ≤ 512 * (X : ℝ) ^ (2 : ℕ) := by
      have hXeps : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
      have h1 : C_s / (K₁ : ℝ) ≤ 64 * (X : ℝ) := (div_le_self (by positivity) (by exact_mod_cast hK₁)).trans hCs_le_64X
      calc (J_cut : ℝ) ≤ 8 * (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := hJcut_hi
        _ ≤ 8 * (64 * (X : ℝ)) * (X : ℝ) := by gcongr
        _ = 512 * (X : ℝ) ^ (2 : ℕ) := by ring
    have hpt_tail : ∀ g₁ ∈ case1G1Set R₁ g, ∀ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∀ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
        ∀ p ∈ case1PairsOf R₁ g R_sub g₁, ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
        (if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
          letI : NeZero c := ⟨hcop.2⟩
          ‖(γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
            dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
            (if p.1 * h₁ ≠ p.2 * h₂ then
              let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c)
              let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ((∑' j : ℤ, F_j j) - F_j 0 -
                ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
            else 0)‖
        else 0) ≤
        C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * (10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-30 : ℝ) := by
      intro g₁ _ c hc f _ p hp h₁ _ h₂ _
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      split_ifs with hcop hne
      · have : NeZero c := ⟨hcop.2⟩
        by_cases hsupp : (c : ℝ) / C_s ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
        · have hc_ge : C_s / 2 ≤ (c : ℝ) := by have := (le_div_iff₀ hCs_pos).mp hsupp.1; linarith only [this]
          have hc_le : (c : ℝ) ≤ 3 * C_s := by have := (div_le_iff₀ hCs_pos).mp hsupp.2; linarith only [this, hCs_pos]
          have hC_rat : C_s / (c : ℝ) ≤ 2 := (div_le_iff₀ (by linarith only [hc_ge, hCs_pos])).mpr (by linarith only [hc_ge])
          have harg_ge : (1 / 3 : ℝ) * (X : ℝ) ^ (ε / 200) ≤ ((K₁ : ℝ) / (c : ℝ)) * (J_cut : ℝ) := by
            calc (1 / 3 : ℝ) * (X : ℝ) ^ (ε / 200)
                = ((K₁ : ℝ) / (3 * C_s)) * ((C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200)) := by
                    field_simp [(show (K₁ : ℝ) ≠ 0 by positivity), hCs_pos.ne']
              _ ≤ ((K₁ : ℝ) / (c : ℝ)) * (J_cut : ℝ) :=
                  mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hc_le) hJcut_lo (by positivity) (by positivity)
          have hinv_le : (((K₁ : ℝ) / (c : ℝ)) * (J_cut : ℝ))⁻¹ ^ (N_dec - 1) ≤
              (3 : ℝ) ^ (N_dec - 1) * (X : ℝ) ^ (-30 : ℝ) := by
            have h1 : (((K₁ : ℝ) / (c : ℝ)) * (J_cut : ℝ))⁻¹ ≤ 3 * ((X : ℝ) ^ (ε / 200))⁻¹ := by
              calc (((K₁ : ℝ) / (c : ℝ)) * (J_cut : ℝ))⁻¹ ≤ ((1 / 3 : ℝ) * (X : ℝ) ^ (ε / 200))⁻¹ :=
                    inv_anti₀ (by positivity) harg_ge
                _ = 3 * ((X : ℝ) ^ (ε / 200))⁻¹ := by rw [mul_inv]; norm_num
            calc _ ≤ (3 * ((X : ℝ) ^ (ε / 200))⁻¹) ^ (N_dec - 1) := pow_le_pow_left₀ (by positivity) h1 _
              _ = (3 : ℝ) ^ (N_dec - 1) * ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) := mul_pow _ _ _
              _ ≤ (3 : ℝ) ^ (N_dec - 1) * (X : ℝ) ^ (-30 : ℝ) := hpow_tail
          have htr := hTail (K₀ := K₁) (M := c) (L_J := L_J) hK₁ hc1
            ((case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c))
          have hsum_le : (c : ℝ) / (K₁ : ℝ) + (J_cut : ℝ) ≤ 1000 * (X : ℝ) ^ (2 : ℕ) := by
            have hc_X : (c : ℝ) / (K₁ : ℝ) ≤ 192 * (X : ℝ) :=
              (div_le_self (by positivity) (by exact_mod_cast hK₁)).trans (by linarith only [hc_le, hCs_le_64X])
            have hX_X2 : (X : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by nlinarith only [hX1]
            linarith only [hc_X, hJcut_le_X2, hX_X2]
          have hγ1 : ‖γ_u (g₁ * p.2)‖ * ‖γ_u (g₁ * p.1)‖ ≤ 1 :=
            (mul_le_mul (hγu _ (Finset.mem_filter.mp hp).2.1) (hγu _ (Finset.mem_filter.mp hp).2.2.1)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hKc_le : (K₁ : ℝ) / (c : ℝ) * (c : ℝ) = (K₁ : ℝ) := div_mul_cancel₀ _ (by positivity)
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
            dispPhiS_apply, dispPhiTightS_apply, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by positivity), abs_of_nonneg (dispPhi_nonneg _),
            abs_of_nonneg (dispPhiTight_nonneg _), abs_of_nonneg (by positivity)]
          have hdp0 : 0 ≤ dispPhi ((c : ℝ) / C_s) := dispPhi_nonneg _
          have hdp1 : dispPhi ((c : ℝ) / C_s) ≤ 1 := dispPhi_le_one _
          have hdt0 : 0 ≤ dispPhiTight ((f : ℝ) / F') := dispPhiTight_nonneg _
          have hdt1 : dispPhiTight ((f : ℝ) / F') ≤ 1 := dispPhiTight_le_one _
          have hW1 : ‖W_h (h₁ : ℝ)‖ ≤ Kw := hW0_bd _
          have hW2 : ‖W_h (h₂ : ℝ)‖ ≤ Kw := hW0_bd _
          have htail_1 := htr.trans (mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hsum_le (by positivity) (by positivity))
          calc _ ≤ 1 * (2 * 1) * 1 * ((K₁ : ℝ) / (c : ℝ)) * (Kw * Kw *
                (C_tail * (c : ℝ) * ((3 : ℝ) ^ (N_dec - 1) * (X : ℝ) ^ (-30 : ℝ)) * (1000 * (X : ℝ) ^ (2 : ℕ)))) := by
                gcongr
            _ = C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * (2000 * ((K₁ : ℝ) / (c : ℝ) * (c : ℝ)) * (X : ℝ) ^ (2 : ℕ)) * (X : ℝ) ^ (-30 : ℝ) := by ring
            _ ≤ C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * ((10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ)) * (X : ℝ) ^ (-30 : ℝ) := by
                rw [hKc_le, mul_assoc (2000 : ℝ)]
                have hX3 : (X : ℝ) * (X : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) ^ (4 : ℕ) := by
                  have h1 : (X : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ hX1 (by decide)
                  linarith only [h1, show (X : ℝ) * (X : ℝ) ^ (2 : ℕ) = (X : ℝ) ^ (3 : ℕ) by ring]
                have hKX : (K₁ : ℝ) * (X : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) ^ (4 : ℕ) :=
                  (mul_le_mul_of_nonneg_right hK_le_X (by positivity)).trans hX3
                have h2000 : (2000 : ℝ) ≤ (10 : ℝ) ^ (6 : ℕ) := by norm_num
                gcongr
            _ = _ := by ring
        · rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hsupp, Complex.ofReal_zero, mul_zero, mul_zero, zero_mul,
            zero_mul, zero_mul, norm_zero]; positivity
      · rw [mul_zero, norm_zero]; positivity
      · positivity
    have htail_norm : ‖case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h‖ ≤
        C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * ((10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (20 : ℕ) * (X : ℝ) ^ (-30 : ℝ)) := by
      unfold case1In2Tail
      have h1 : ‖∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
            if f.Coprime c then ∑ p ∈ case1PairsOf R₁ g R_sub g₁, if hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0 then
              letI : NeZero c := ⟨hcop.2⟩
              (γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) * (((C_s / (c : ℝ) : ℝ) : ℂ) * dispPhiS ((c : ℝ) / C_s)) *
              dispPhiTightS ((f : ℝ) / F') * (((K₁ : ℝ) / (c : ℝ) : ℝ) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if p.1 * h₁ ≠ p.2 * h₂ then
                  let N' : ZMod c := (case1NInt v_f a_eff f p h₁ h₂ : ZMod c) * (↑(ZMod.unitOfCoprime (g₁ * p.1 * p.2) hcop.1)⁻¹ : ZMod c)
                  let F_j : ℤ → ℂ := fun j => 𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / (c : ℝ)) * kloostermanSum c (j : ZMod c) N'
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ((∑' j : ℤ, F_j j) - F_j 0 -
                    ∑ k_j ∈ Finset.range (L_J + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
                else 0 else 0 else 0‖ ≤
          ((Finset.Icc 1 ⌊3 * C_s⌋₊).card : ℝ) * (((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).card : ℝ) *
          (∑ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ)) * ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ^ 2 *
          (C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * (10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-30 : ℝ)) := by
        calc _ ≤ ∑ g₁ ∈ case1G1Set R₁ g, ∑ c ∈ Finset.Icc 1 ⌊3 * C_s⌋₊, ∑ f ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd,
              ∑ p ∈ case1PairsOf R₁ g R_sub g₁, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                (C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * (10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-30 : ℝ)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_))
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
              by_cases hfc : f.Coprime c
              · rw [ite_eq_left hfc]
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
                by_cases hcop : (g₁ * p.1 * p.2).Coprime c ∧ c ≠ 0
                · rw [dite_eq_left hcop, Finset.mul_sum]
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ hh₁ => ?_)
                  rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ hh₂ => ?_)
                  have h := hpt_tail g₁ hg₁ c hc f hf p hp h₁ hh₁ h₂ hh₂
                  rwa [dite_eq_left hcop] at h
                · rw [dite_eq_right hcop, norm_zero]
                  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
              · rw [ite_eq_right hfc, norm_zero]
                exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      have hc_card : ((Finset.Icc 1 ⌊3 * C_s⌋₊).card : ℝ) ≤ 192 * (X : ℝ) :=
        ((by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 ⌊3 * C_s⌋₊).card ≤ ⌊3 * C_s⌋₊) : _ ≤ (⌊3 * C_s⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))).trans (by linarith only [hCs_le_64X])
      have hf_card : (((Finset.Icc 1 ⌊2 * F'⌋₊).filter Odd).card : ℝ) ≤ 8 * (X : ℝ) := by
        have hF_4X : F' ≤ 4 * (X : ℝ) :=
          hF_le.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01)).trans (by linarith only [hK_le_X]))
        exact ((by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega) : _ ≤ (⌊2 * F'⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))).trans (by linarith only [hF_4X])
      have hP_le : (∑ g₁ ∈ case1G1Set R₁ g, ((case1PairsOf R₁ g R_sub g₁).card : ℝ)) ≤ 512 * (X : ℝ) ^ (2 : ℕ) := by
        have hRg : (R₁ : ℝ) / (g : ℝ) ≤ 2 * (X : ℝ) := (div_le_self (by positivity) (by exact_mod_cast hg1)).trans hR_le_2X
        calc _ ≤ 128 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 := hsum_Pcard
          _ ≤ 128 * (2 * (X : ℝ)) ^ 2 := by gcongr
          _ = 512 * (X : ℝ) ^ (2 : ℕ) := by ring
      have hB_card : ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) :=
        ((by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 1 ⌊2 * B⌋₊).card ≤ ⌊2 * B⌋₊) : _ ≤ (⌊2 * B⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))).trans (by linarith only [hB_le_64X3])
      have hprod_le : (192 * (X : ℝ)) * (8 * (X : ℝ)) * (512 * (X : ℝ) ^ (2 : ℕ)) * (128 * (X : ℝ) ^ (3 : ℕ)) ^ 2 *
          ((10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ)) ≤ (10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (20 : ℕ) := by
        have hcoeff : (192 * 8 * 512 * 128 ^ 2 * 10 ^ 6 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (6 : ℕ) := by
          have hX100 : (10 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) := by
            have : (10 : ℝ) ^ (2 : ℕ) ≤ (1000000 : ℝ) := by norm_num
            exact this.trans hX_big
          have hX1e12 : (10 : ℝ) ^ (12 : ℕ) ≤ (X : ℝ) ^ (6 : ℕ) := by
            have h1 := pow_le_pow_left₀ (by positivity) hX100 6
            rw [← pow_mul] at h1; exact h1
          have : (192 * 8 * 512 * 128 ^ 2 * 10 ^ 6 : ℝ) ≤ (10 : ℝ) ^ (12 : ℕ) * (10 : ℝ) ^ (12 : ℕ) := by norm_num
          exact this.trans (mul_le_mul_of_nonneg_left hX1e12 (by positivity))
        calc _ = (192 * 8 * 512 * 128 ^ 2 * 10 ^ 6 : ℝ) * (X : ℝ) ^ (14 : ℕ) := by ring
          _ ≤ ((10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (6 : ℕ)) * (X : ℝ) ^ (14 : ℕ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = (10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (20 : ℕ) := by ring
      calc ‖case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h‖
          ≤ (192 * (X : ℝ)) * (8 * (X : ℝ)) * (512 * (X : ℝ) ^ (2 : ℕ)) * (128 * (X : ℝ) ^ (3 : ℕ)) ^ 2 *
              (C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * (10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-30 : ℝ)) := by
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact mul_le_mul (mul_le_mul (mul_le_mul hc_card hf_card (Nat.cast_nonneg _) (by positivity))
              hP_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card 2) (sq_nonneg _) (by positivity)
        _ = C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) *
              ((192 * (X : ℝ)) * (8 * (X : ℝ)) * (512 * (X : ℝ) ^ (2 : ℕ)) * (128 * (X : ℝ) ^ (3 : ℕ)) ^ 2 *
                ((10 : ℝ) ^ (6 : ℕ) * (X : ℝ) ^ (4 : ℕ))) * (X : ℝ) ^ (-30 : ℝ) := by ring
        _ ≤ C_tail * Kw ^ 2 * (3 : ℝ) ^ (N_dec - 1) * ((10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (20 : ℕ)) * (X : ℝ) ^ (-30 : ℝ) := by gcongr
        _ = _ := by ring
    have hX_save : (3 : ℝ) ^ (N_dec - 1) * ((10 : ℝ) ^ (12 : ℕ) * (X : ℝ) ^ (20 : ℕ) * (X : ℝ) ^ (-30 : ℝ)) ≤
        (X : ℝ) ^ (-(ε / 4)) := by
      calc _ = ((10 : ℝ) ^ (12 : ℕ) * (3 : ℝ) ^ (N_dec - 1) * (X : ℝ) ^ (20 : ℕ)) * (X : ℝ) ^ (-30 : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (29 : ℕ) * (X : ℝ) ^ (-30 : ℝ) := mul_le_mul_of_nonneg_right hTail_dom (by positivity)
        _ = (X : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_natCast _ 29, ← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (-(ε / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε, hε_le])
    calc ‖case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h‖
        ≤ C_tail * Kw ^ 2 * (X : ℝ) ^ (-(ε / 4)) :=
          htail_norm.trans (by rw [mul_assoc (C_tail * Kw ^ 2)]; exact mul_le_mul_of_nonneg_left hX_save (by positivity))
      _ = C_tail * Kw ^ 2 * 1 * (X : ℝ) ^ (-(ε / 4)) := by ring
      _ ≤ C_tail * Kw ^ 2 * (4 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ)))) * (X : ℝ) ^ (-(ε / 4)) := by gcongr
      _ = _ := by ring
  -- Bound 4: Nonzero shells `‖case1In2Nz ...‖` via `case1_in2_nonzero_pos_bound`!
  have hNz_bd : ‖case1In2Nz R₁ g K₁ v_a v_f a_odd L_J s_a C_s F' B R_sub γ_u W_h‖ ≤
      C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
    obtain ⟨hWh_conj_sm, hWh_conj_iter⟩ := star_contDiff_and_iteratedDeriv hWh_sm
    have hWh_conj_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W_h x) = 0 := fun x hx => by
      rw [hWh_supp x hx, RingHom.map_zero]
    have hWh_conj_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun y => starRingEnd ℂ (W_h y)) x‖ ≤ Kw * B ^ (-(k : ℤ)) :=
      fun k hk x => (hWh_conj_iter k x).le.trans (hWh_bd k hk x)
    have hpiece_bd : ∀ g₁ ∈ case1G1Set R₁ g, ∀ k_j ∈ Finset.range (L_J + 1), ∀ (s_j s_a_eff : ℤ)
        (w_p_eff : (ℕ × ℕ) → ℂ) (W₁ W₂ : ℝ → ℂ),
        |s_j| = 1 → |s_a_eff| = 1 → (∀ p ∈ case1PairsOf R₁ g R_sub g₁, ‖w_p_eff p‖ ≤ 1) →
        ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
        (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
        ‖case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j s_j s_a_eff w_p_eff W₁ W₂‖ ≤
          C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
            (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2)) := by
      intro g₁ hg₁ k_j hkj s_j s_a_eff w_p_eff W₁ W₂ hsj hsa_e hw hW1_sm hW1_supp hW1_bd hW2_sm hW2_supp hW2_bd
      have hg1_1 : 1 ≤ g₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1
      have hg1_odd : Odd g₁ := (Finset.mem_filter.mp hg₁).2
      have hg1R : (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).2 : (g₁ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hU := case1U0_props hR₁ hg1 hg₁
      have hkj_le : (2 : ℝ) ^ k_j ≤ 8 * (C_s / (K₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
        have h1 : (2 : ℝ) ^ k_j ≤ (J_cut : ℝ) := by
          dsimp only [J_cut]
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkj))
        exact h1.trans hJcut_hi
      have hPairs_prop : ∀ p ∈ case1PairsOf R₁ g R_sub g₁,
          case1U0 R₁ g g₁ ≤ p.1 ∧ p.1 ≤ 4 * case1U0 R₁ g g₁ ∧ case1U0 R₁ g g₁ ≤ p.2 ∧ p.2 ≤ 4 * case1U0 R₁ g g₁ ∧
          Odd p.1 ∧ Odd p.2 ∧ p.1.Coprime p.2 := fun p hp => by
        obtain ⟨hP, hr2, hr1, hcop⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1I, hp2I⟩ := Finset.mem_product.mp hP
        exact ⟨(Finset.mem_Icc.mp hp1I).1, (Finset.mem_Icc.mp hp1I).2,
          (Finset.mem_Icc.mp hp2I).1, (Finset.mem_Icc.mp hp2I).2,
          (hRsub _ hr1).1.of_dvd_nat (dvd_mul_left p.1 g₁),
          (hRsub _ hr2).1.of_dvd_nat (dvd_mul_left p.2 g₁), hcop⟩
      exact hNz X hX_nz M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
        hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
        hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
        g d₀ g₁ v_a v_f a_odd (case1U0 R₁ g g₁) k_j s_a_eff s_j
        hg1 hg2 hDg hd01 hd0F hd0R hg1_1 hg1_odd hg1R
        haodd1 haodd_le hva_eq.symm hsa_e hsj hU.1 hU.2.1 hU.2.2
        C_s F' B Kw hCs_lo hCs_hi hF' hvF hB1 hB_hi hkj_le hKw
        (case1PairsOf R₁ g R_sub g₁) hPairs_prop w_p_eff hw W₁ W₂ hW1_sm hW1_supp hW1_bd hW2_sm hW2_supp hW2_bd
    have h4_bd : ∀ g₁ ∈ case1G1Set R₁ g, ∀ k_j ∈ Finset.range (L_J + 1),
        ‖case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j 1 s_a
            (fun p => γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) W_h (fun x => starRingEnd ℂ (W_h x)) +
         case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j (-1) s_a
            (fun p => γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))) W_h (fun x => starRingEnd ℂ (W_h x)) +
         case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j 1 (-s_a)
            (fun p => γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))) (fun x => starRingEnd ℂ (W_h x)) W_h +
         case1In2NzPiece R₁ g K₁ v_a v_f a_odd C_s F' B R_sub g₁ k_j (-1) (-s_a)
            (fun p => γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))) (fun x => starRingEnd ℂ (W_h x)) W_h‖ ≤
        4 * (C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
          (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2))) := by
      intro g₁ hg₁ k_j hkj
      have hw1 : ∀ p ∈ case1PairsOf R₁ g R_sub g₁, ‖γ_u (g₁ * p.2) * starRingEnd ℂ (γ_u (g₁ * p.1))‖ ≤ 1 := fun p hp => by
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hγu _ (Finset.mem_filter.mp hp).2.1) (hγu _ (Finset.mem_filter.mp hp).2.2.1)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hw2 : ∀ p ∈ case1PairsOf R₁ g R_sub g₁, ‖γ_u (g₁ * p.1) * starRingEnd ℂ (γ_u (g₁ * p.2))‖ ≤ 1 := fun p hp => by
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hγu _ (Finset.mem_filter.mp hp).2.2.1) (hγu _ (Finset.mem_filter.mp hp).2.1)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hb1 := hpiece_bd g₁ hg₁ k_j hkj 1 s_a _ W_h (fun x => starRingEnd ℂ (W_h x)) (by norm_num) hsa hw1
        hWh_sm hWh_supp hWh_bd hWh_conj_sm hWh_conj_supp hWh_conj_bd
      have hb2 := hpiece_bd g₁ hg₁ k_j hkj (-1) s_a _ W_h (fun x => starRingEnd ℂ (W_h x)) (by norm_num) hsa hw1
        hWh_sm hWh_supp hWh_bd hWh_conj_sm hWh_conj_supp hWh_conj_bd
      have hb3 := hpiece_bd g₁ hg₁ k_j hkj 1 (-s_a) _ (fun x => starRingEnd ℂ (W_h x)) W_h (by norm_num) (by rw [abs_neg]; exact hsa) hw2
        hWh_conj_sm hWh_conj_supp hWh_conj_bd hWh_sm hWh_supp hWh_bd
      have hb4 := hpiece_bd g₁ hg₁ k_j hkj (-1) (-s_a) _ (fun x => starRingEnd ℂ (W_h x)) W_h (by norm_num) (by rw [abs_neg]; exact hsa) hw2
        hWh_conj_sm hWh_conj_supp hWh_conj_bd hWh_sm hWh_supp hWh_bd
      have htri : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := fun z₁ z₂ z₃ z₄ => by
        linarith only [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
      exact (htri _ _ _ _).trans (by linarith only [hb1, hb2, hb3, hb4])
    have hlog4_abs : (128 : ℝ) * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(ε / 2)) ≤ (X : ℝ) ^ (-(ε / 4)) := by
      have h1 : (128 : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (ε / 4) := by
        linarith only [hLog4_le, show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ 4 by positivity]
      calc _ ≤ (X : ℝ) ^ (ε / 4) * (X : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (X : ℝ) ^ (ε / 4 + -(ε / 2)) := (Real.rpow_add hXpos _ _).symm
        _ = (X : ℝ) ^ (-(ε / 4)) := by congr 1; ring
    unfold case1In2Nz
    calc ‖∑ g₁ ∈ case1G1Set R₁ g, ∑ k_j ∈ Finset.range (L_J + 1), _‖
        ≤ ∑ g₁ ∈ case1G1Set R₁ g, ∑ k_j ∈ Finset.range (L_J + 1),
            4 * (C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ))) *
              (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k_j hkj => h4_bd g₁ hg₁ k_j hkj))
      _ = ((L_J + 1 : ℕ) : ℝ) * (∑ g₁ ∈ case1G1Set R₁ g, (1 / (g₁ : ℝ))) *
            (4 * C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
              (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ => by ring
      _ ≤ (8 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
            (4 * C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
              (Real.log (X : ℝ)) ^ 2 * (X : ℝ) ^ (-(ε / 2))) := by gcongr
      _ = C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            (128 * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ C_nz * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) *
            (X : ℝ) ^ (-(ε / 4)) := by gcongr
  have htri4 : ∀ z₁ z₂ z₃ z₄ : ℂ, ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := fun z₁ z₂ z₃ z₄ => by
    linarith only [norm_add_le (z₁ + z₂ + z₃) z₄, norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  have hCsum : 1 + Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) + 4 * C_tail + C_nz ≤ C_in2 := by
    dsimp only [C_in2]; nlinarith only [hCnz_pos, hCtail_pos, hCdiv_pos, norm_nonneg (𝓕 (dispPhiS : ℝ → ℂ) 0)]
  calc case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h
      ≤ |case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h| := le_abs_self _
    _ = ‖((case1In2 K₁ v_f a_eff C_s F' B R_sub γ_u W_h : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h +
          case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h +
          case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h +
          case1In2Nz R₁ g K₁ v_a v_f a_odd L_J s_a C_s F' B R_sub γ_u W_h‖ := by rw [hsplit_4]
    _ ≤ ‖case1In2Diag R₁ g K₁ C_s F' B R_sub γ_u W_h‖ +
        ‖case1In2Zero R₁ g K₁ v_f a_eff C_s F' B R_sub γ_u W_h‖ +
        ‖case1In2Tail R₁ g K₁ v_f L_J a_eff C_s F' B R_sub γ_u W_h‖ +
        ‖case1In2Nz R₁ g K₁ v_a v_f a_odd L_J s_a C_s F' B R_sub γ_u W_h‖ := htri4 _ _ _ _
    _ ≤ (1 + Cdiv ^ 2 * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) + 4 * C_tail + C_nz) *
          Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
        linarith only [hDiag_bd, hZero_bd, hTail_bd, hNz_bd]
    _ ≤ C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 3) / ((g : ℝ) ^ 2 * (d₀ : ℝ))) * (X : ℝ) ^ (-(ε / 4)) := by
        gcongr

end
end Bfi47
