import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2BSplit
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdBounds

/-!
Layer 2D Part 5C-2a (`BfiS1Case2BIn2DiagZeroTail`):
Diagonal, zero-mode, and shifted smooth-dyadic Poisson tail bounds for Case 2B
(`X^(49/100) ≤ K₁ ≤ 16 X^(1/2)`), combining `case2BIn2Diag`, `case2BIn2Zero`, and `case2BIn2Tail`
with cutoff `case2BLJ`.
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

/-- Shifted smooth-dyadic Poisson cutoff `L_J(g₂)` for Case 2B. -/
def case2BLJ (X R₁ g d₀ f_odd : ℕ) (ε : ℝ) (g₂ : ℕ) : ℕ :=
  Nat.log 2 ⌊40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200)⌋₊ + 1

set_option maxHeartbeats 3200000 in
/-- Combined diagonal, zero-mode, and shifted Poisson-tail bound for Case 2B on a single `(3/2)`-ratio
cross-coprime sub-block `S_blk` for FIXED `f_odd`. -/
theorem case2B_in2_diag_zero_tail_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_dzt X₀ : ℝ), 0 < C_dzt ∧ Real.exp 2000 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ (X : ℝ) →
        ∀ (M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂ : ℕ),
          1 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
          1 ≤ K₁ → K₁ ≤ K₂ → K₂ ≤ 2 * K₁ →
          (X : ℝ) ^ ((49 : ℝ) / 100) ≤ (K₁ : ℝ) →
          (K₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) →
          (X : ℝ) ^ (1 - ε / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
          M₂ * K₂ ≤ X →
          1 ≤ D₁ → D₁ ≤ D₂ → D₂ ≤ 2 * D₁ →
          1 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ 2 * R₁ →
          (D₂ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) →
          (R₂ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) →
          (X : ℝ) ^ ((1 : ℝ) / 2 - ε / 5) ≤ ((D₁ * R₁ : ℕ) : ℝ) →
          ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) →
        ∀ (g d₀ v_f f_odd : ℕ) (a_eff : ℤ) (A₁ A₂ B Kw : ℝ)
          (S_blk : Finset (ℕ × ℕ)) (γ_u : ℕ × ℕ → ℂ) (W_h : ℝ → ℂ),
          1 ≤ g → g ≤ R₂ → D₁ * g ≤ K₁ →
          1 ≤ d₀ → d₀ ≤ K₁ / (D₁ * g) → (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) →
          1 ≤ f_odd → Odd f_odd →
          (2 : ℝ) ^ v_f * (f_odd : ℝ) ≤ 4 * (K₁ : ℝ) / ((D₁ : ℝ) * (g : ℝ) * (d₀ : ℝ)) →
          a_eff.natAbs = a.natAbs →
          (R₁ : ℝ) / (g : ℝ) ≤ A₁ → A₁ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) →
          (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ A₂ → A₂ ≤ (3 / 2 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
          1 ≤ B → B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200) →
          0 ≤ Kw →
          (∀ x ∈ S_blk, Odd x.1 ∧ Odd x.2 ∧
            A₁ ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ (3 / 2 : ℝ) * A₁ ∧
            A₂ ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) ≤ (3 / 2 : ℝ) * A₂ ∧
            (x.1 : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) ∧ (x.2 : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) →
          (∀ x ∈ S_blk, ∀ y ∈ S_blk, x.1.Coprime y.2) →
          (∀ x ∈ S_blk, ‖γ_u x‖ ≤ 1) →
          ContDiff ℝ 4 W_h → (∀ x ∉ Set.Icc (B / 2) (2 * B), W_h x = 0) →
          (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W_h x‖ ≤ Kw * B ^ (-(k : ℤ))) →
          ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h‖ +
          ‖case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h‖ +
          ‖case2BIn2Tail R₁ g d₀ K₁ v_f f_odd (case2BLJ X R₁ g d₀ f_odd ε) a_eff B S_blk γ_u W_h‖ ≤
            C_dzt * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20)) := by
  let N_dec : ℕ := ⌈6000 / ε⌉₊ + 2
  have hNdec2 : 2 ≤ N_dec := by dsimp only [N_dec]; omega
  obtain ⟨C_tail, hCtail_pos, hTail⟩ := s1_shifted_kloosterman_smooth_dyadic_decomp hNdec2
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := ε / 200) (by positivity)
  have ha_pos : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  let C_in2 : ℝ := 10000000000000 * (1 + C_tail +
    Cdiv * (a.natAbs : ℝ) * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1))
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp 2000 ≤ x ∧
      (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x ∧
      (Real.log x) ^ 2 ≤ x ^ (ε / 50) ∧
      (10 : ℝ) ^ (15 : ℕ) * x ^ (18 : ℕ) ≤ x ^ (29 : ℕ) := by
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x := eventually_ge_atTop _
    have h4 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 2 ≤ x ^ (ε / 50) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < ε / 50 by positivity)).bound zero_lt_one
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlog_pos : 0 < Real.log x := by
        have : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
        linarith only [this]
      have hxpos : 0 < x := (Real.exp_pos 2000).trans_le hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hx
      rwa [show (Real.log x) ^ (2 : ℕ) = (Real.log x) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm]
    have h5 : ∀ᶠ x : ℝ in atTop, (10 : ℝ) ^ (15 : ℕ) * x ^ (18 : ℕ) ≤ x ^ (29 : ℕ) := by
      filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ (15 : ℕ))] with x hx
      have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ)).trans hx
      calc (10 : ℝ) ^ (15 : ℕ) * x ^ (18 : ℕ) ≤ x * x ^ (18 : ℕ) := mul_le_mul_of_nonneg_right hx (by positivity)
        _ = x ^ (19 : ℕ) := by ring
        _ ≤ x ^ (29 : ℕ) := pow_le_pow_right₀ hx1 (by decide)
    filter_upwards [h2, h3, h4, h5] with x h2 h3 h4 h5 using ⟨h2, h3, h4, h5⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨C_in2, max X₀ (Real.exp 2000), by positivity, le_max_right _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ v_f f_odd a_eff A₁ A₂ B Kw S_blk γ_u W_h
    hg1 hg2 hDg hd01 hd0F hd0R hfodd1 hfodd_odd hvf_f haeff_abs hA₁_lo hA₁_hi hA₂_lo hA₂_hi hB1 hB_hi hKw
    hSblk hScross hγu hWh_sm hWh_supp hWh_bd
  obtain ⟨hX_exp, hX_a, hLog2_le, hTail_dom⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hfodd_pos : (0 : ℝ) < (f_odd : ℝ) := by positivity
  have hBpos : 0 < B := by linarith only [hB1]
  have hL₁_pos : (0 : ℝ) < (R₁ : ℝ) / (g : ℝ) := by positivity
  have hL₂_pos : (0 : ℝ) < (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by positivity
  have hW0_bd : ∀ x : ℝ, ‖W_h x‖ ≤ Kw := fun x => by
    simpa only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] using hWh_bd 0 (by decide) x
  -- Basic size bounds on `D₁, R₁, K₁, f_odd, B`!
  have hDR_le_2X : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
    have h2 : ((D₂ * R₂ : ℕ) : ℝ) ≤ 2 * (X : ℝ) :=
      hDR_hi.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num))
    push_cast at h1 h2; exact h1.trans h2
  have hR_le_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_le_2X
  have hK_le_X : (K₁ : ℝ) ≤ (X : ℝ) := by
    have h1 : K₁ ≤ M₂ * K₂ := (hK.trans (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂)))
    exact_mod_cast h1.trans hMK_hi
  have hf_le_4K : (f_odd : ℝ) ≤ 4 * (K₁ : ℝ) := by
    have h1 : (f_odd : ℝ) ≤ (2 : ℝ) ^ v_f * (f_odd : ℝ) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact h1.trans (hvf_f.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01)))
  have hf_le_4X : (f_odd : ℝ) ≤ 4 * (X : ℝ) := hf_le_4K.trans (by linarith only [hK_le_X])
  have hB_le_64X3 : B ≤ 64 * (X : ℝ) ^ (3 : ℕ) := by
    have hXe : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
    have h1 : B ≤ 16 * ((D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ)) * (X : ℝ) ^ (ε / 200) := by
      refine hB_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hM₁)) (by norm_num)) (by positivity))
        |>.trans_eq (by ring)
    have h2 : (D₁ : ℝ) * (R₁ : ℝ) * (R₁ : ℝ) ≤ 4 * (X : ℝ) ^ (2 : ℕ) := by
      calc _ ≤ (2 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul hDR_le_2X hR_le_2X (by positivity) (by positivity)
        _ = 4 * (X : ℝ) ^ (2 : ℕ) := by ring
    calc B ≤ 16 * (4 * (X : ℝ) ^ (2 : ℕ)) * (X : ℝ) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hXe (by positivity) (by positivity))
      _ = 64 * (X : ℝ) ^ (3 : ℕ) := by ring
  have hKR4_ge : (1 / 32 : ℝ) ≤ ((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ)) := by
    have hg_le2R : (g : ℝ) ≤ 2 * (R₁ : ℝ) := by exact_mod_cast (hg2.trans hR₂)
    have hgd0_le2R : (g : ℝ) * (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hd0R; linarith only [this]
    have h1 : (1 / 2 : ℝ) ≤ (R₁ : ℝ) / (g : ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hg_le2R])
    have h2 : (1 / 2 : ℝ) ≤ (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hgd0_le2R])
    have h3 : (1 / 4 : ℝ) ≤ (K₁ : ℝ) / (f_odd : ℝ) := (le_div_iff₀ hfodd_pos).mpr (by linarith only [hf_le_4K])
    have hR1 : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁
    have hK1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁
    have h2v : (1 : ℝ) ≤ (2 : ℝ) ^ v_f := one_le_pow₀ (by norm_num)
    have heq : ((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ)) =
        ((K₁ : ℝ) * (R₁ : ℝ) * (2 : ℝ) ^ v_f) * ((K₁ : ℝ) / (f_odd : ℝ)) *
        ((R₁ : ℝ) / (g : ℝ)) ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by ring
    rw [heq]
    have hA : (1 : ℝ) ≤ (K₁ : ℝ) * (R₁ : ℝ) * (2 : ℝ) ^ v_f :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK1 hR1) h2v
    have hB : (1 / 4 : ℝ) ≤ ((R₁ : ℝ) / (g : ℝ)) ^ 2 := by nlinarith only [h1]
    have hAB : (1 / 4 : ℝ) ≤ ((K₁ : ℝ) * (R₁ : ℝ) * (2 : ℝ) ^ v_f) * ((K₁ : ℝ) / (f_odd : ℝ)) := by nlinarith only [hA, h3]
    have hCD : (1 / 8 : ℝ) ≤ ((R₁ : ℝ) / (g : ℝ)) ^ 2 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by nlinarith only [hB, h2]
    nlinarith only [hAB, hCD]
  -- Define `L_J g₂` = `case2BLJ X R₁ g d₀ f_odd ε g₂`!
  let L_J (g₂ : ℕ) : ℕ := case2BLJ X R₁ g d₀ f_odd ε g₂
  have hJcut_bds : ∀ g₂ ∈ case2G2Set R₁ g d₀,
      40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) ≤ (2 : ℝ) ^ L_J g₂ ∧
      (2 : ℝ) ^ L_J g₂ ≤ 128 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) ∧
      ((L_J g₂ + 1 : ℕ) : ℝ) ≤ 10 * Real.log (X : ℝ) := by
    intro g₂ hg₂
    have hg2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1
    have hg2_1 : 1 ≤ g₂ := hg2I.1
    have hg2_le : (g₂ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) :=
      (by exact_mod_cast hg2I.2 : (g₂ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    set arg : ℝ := 40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200)
    have harg_ge1 : 1 ≤ arg := by
      have hgd0_le2R : (g : ℝ) * (d₀ : ℝ) ≤ 2 * (R₁ : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp hd0R; linarith only [this]
      have hrat1 : (1 / 2 : ℝ) ≤ (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hgd0_le2R])
      have hrat2 : (1 / 2 : ℝ) ≤ (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ) * (d₀ : ℝ))).mp hg2_le
        linarith only [this]
      have hprod : (1 / 4 : ℝ) ≤ (f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (f_odd : ℝ) := by exact_mod_cast hfodd1
        have h2 : (1 / 4 : ℝ) ≤ (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by
          have : ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ))) =
              (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by ring
          rw [← this]; nlinarith only [hrat1, hrat2]
        rw [show (f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) =
          (f_odd : ℝ) * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) by ring]
        nlinarith only [h1, h2]
      have hXe1 : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 200) := Real.one_le_rpow hX1 (by positivity)
      unfold arg; nlinarith only [hprod, hXe1]
    have hlo : arg ≤ (2 : ℝ) ^ L_J g₂ := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊arg⌋₊
      exact (Nat.lt_floor_add_one arg).le.trans (by exact_mod_cast hlt)
    have hhi : (2 : ℝ) ^ L_J g₂ ≤ 2 * arg := by
      have hfl1 : 1 ≤ ⌊arg⌋₊ := Nat.le_floor harg_ge1
      have hp := Nat.pow_log_le_self 2 (by omega : ⌊arg⌋₊ ≠ 0)
      have h2 : ((2 ^ L_J g₂ : ℕ) : ℝ) ≤ 2 * (⌊arg⌋₊ : ℝ) := by
        have hnat : 2 ^ L_J g₂ ≤ 2 * ⌊arg⌋₊ := by
          change 2 ^ (Nat.log 2 ⌊arg⌋₊ + 1) ≤ 2 * ⌊arg⌋₊
          rw [pow_succ']; exact Nat.mul_le_mul_left 2 hp
        exact_mod_cast hnat
      push_cast at h2; exact h2.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
    have hhi128 : (2 : ℝ) ^ L_J g₂ ≤ 128 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) := by
      have hnn : 0 ≤ ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) := by positivity
      dsimp only [arg] at hhi; linarith only [hhi, hnn]
    have hcard : ((L_J g₂ + 1 : ℕ) : ℝ) ≤ 10 * Real.log (X : ℝ) := by
      have hXe : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
      have harg_leX : arg ≤ (X : ℝ) ^ (5 : ℕ) := by
        have hden1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ) := by
          have : 1 ≤ g * g * d₀ * d₀ * g₂ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1 hg1) hd01) hd01) hg2_1
          exact_mod_cast (by simpa [sq, mul_assoc] using this : 1 ≤ g ^ 2 * d₀ ^ 2 * g₂)
        have hfR2_le : (f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ 16 * (X : ℝ) ^ (3 : ℕ) := by
          refine (div_le_self (by positivity) hden1).trans ?_
          calc (f_odd : ℝ) * (R₁ : ℝ) ^ 2 ≤ (4 * (X : ℝ)) * (2 * (X : ℝ)) ^ 2 :=
                mul_le_mul hf_le_4X (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le_2X 2) (by positivity) (by positivity)
            _ = 16 * (X : ℝ) ^ (3 : ℕ) := by ring
        have h640 : (640 : ℝ) ≤ (X : ℝ) := by
          have h1 : (1024 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) :=
            (pow_le_pow_left₀ (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) 2).trans hX_a
          have h2 : (1024 : ℝ) ^ (2 : ℕ) = 1048576 := by norm_num
          linarith only [h1, h2]
        calc arg ≤ 40 * (16 * (X : ℝ) ^ (3 : ℕ)) * (X : ℝ) := by unfold arg; gcongr
          _ = 640 * (X : ℝ) ^ (4 : ℕ) := by ring
          _ ≤ (X : ℝ) * (X : ℝ) ^ (4 : ℕ) := mul_le_mul_of_nonneg_right h640 (by positivity)
          _ = (X : ℝ) ^ (5 : ℕ) := by ring
      have hfl1 : 1 ≤ ⌊arg⌋₊ := Nat.le_floor harg_ge1
      have hp : (2 : ℝ) ^ Nat.log 2 ⌊arg⌋₊ ≤ (X : ℝ) ^ (5 : ℕ) :=
        ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊arg⌋₊ ≠ 0) : (2 : ℝ) ^ Nat.log 2 ⌊arg⌋₊ ≤ (⌊arg⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))).trans harg_leX
      have h1 := Real.log_le_log (by positivity) hp
      rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h2 : (Nat.log 2 ⌊arg⌋₊ : ℝ) ≤ 10 * Real.log (X : ℝ) := by
        nlinarith only [h1, hln2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊arg⌋₊)]
      -- Wait: `Nat.log 2 ⌊arg⌋₊ + 2 ≤ 10 * log X` because `log 2 > 0.69` ⇒ `5 / 0.69 < 7.3`!
      have hln2' : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h2' : (Nat.log 2 ⌊arg⌋₊ : ℝ) ≤ 8 * Real.log (X : ℝ) := by
        nlinarith only [h1, hln2', Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊arg⌋₊)]
      dsimp only [L_J, case2BLJ]; push_cast; linarith only [h2', hlX_2000]
    exact ⟨hlo, hhi128, hcard⟩
  -- Harmonic sums on `case2G1Set` and `case2G2Set`, plus smooth weight sums!
  have hsum_g1_inv : (∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
    by_cases hfl0 : ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ = 0
    · have hem : case2G1Set R₁ g = ∅ := by
        ext g₁; simp only [case2G1Set, hfl0, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hem, Finset.sum_empty]; positivity
    · have hfl1 : 1 ≤ ⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ := Nat.pos_of_ne_zero hfl0
      have h1 : (∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ))) ≤ 1 + Real.log (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ) :=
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
  have hsum_g2_inv : (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ))) ≤ 4 * Real.log (X : ℝ) := by
    by_cases hfl0 : ⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ = 0
    · have hem : case2G2Set R₁ g d₀ = ∅ := by
        ext g₂; simp only [case2G2Set, hfl0, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hem, Finset.sum_empty]; positivity
    · have hfl1 : 1 ≤ ⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ := Nat.pos_of_ne_zero hfl0
      have h1 : (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ))) ≤ 1 + Real.log (⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans
          (sum_inv_Icc_le_one_add_log hfl1)
      have h2 : (⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ : ℝ) ≤ 4 * (X : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)).trans (by linarith only [hR_le_2X]))
      have hlg := Real.log_le_log (by exact_mod_cast hfl1) h2
      rw [Real.log_mul (by norm_num) hXpos.ne'] at hlg
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have h2' : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith only [this]) 2
          rw [← Real.exp_nat_mul] at h2'; norm_num at h2'; linarith only [h2']
        rw [← Real.log_exp 2]; exact Real.log_le_log (by norm_num) this
      linarith only [h1, hlg, hlog4, hlX_2000]
  have hsum_k1_wt : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) ≤ 6 * (K₁ : ℝ) := by
    calc _ ≤ ∑ _k₁ ∈ Finset.Icc 1 (3 * K₁), (2 : ℝ) := Finset.sum_le_sum fun k₁ _ => by
            by_cases hk : (k₁ : ℝ) / (K₁ : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
            · have hk_ge : (K₁ : ℝ) / 2 ≤ (k₁ : ℝ) := by have := (le_div_iff₀ hK₁_pos).mp hk.1; linarith only [this]
              have hrat : (K₁ : ℝ) / (k₁ : ℝ) ≤ 2 := (div_le_iff₀ (by linarith only [hk_ge, hK₁_pos])).mpr (by linarith only [hk_ge])
              exact (mul_le_mul hrat (dispPhi_le_one _) (dispPhi_nonneg _) (by norm_num)).trans_eq (mul_one 2)
            · rw [dispPhi_eq_zero_of_not_mem hk, mul_zero]; norm_num
      _ = ((Finset.Icc 1 (3 * K₁)).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 6 * (K₁ : ℝ) := by rw [Nat.card_Icc]; push_cast; ring
  have hQcard : ∀ g₁ ∈ case2G1Set R₁ g, ∀ g₂ ∈ case2G2Set R₁ g d₀,
      ((case2QOf S_blk g₁ g₂).card : ℝ) ≤ 81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by
    intro g₁ hg₁ g₂ hg₂
    have hg1_pos : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1
    have hg2_pos : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1).1
    set U1 : ℕ := ⌊3 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))⌋₊
    set U2 : ℕ := ⌊3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ))⌋₊
    have hsub : case2QOf S_blk g₁ g₂ ⊆ (Finset.Icc 1 U1 ×ˢ Finset.Icc 1 U1) ×ˢ (Finset.Icc 1 U2 ×ˢ Finset.Icc 1 U2) := by
      intro q hq
      have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
        (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
        hScross hq
      have hbox_u : ∀ u : ℕ, ((g₁ * u : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁ → u ≤ U1 := fun u hu => by
        refine Nat.le_floor ?_; push_cast at hu
        rw [le_div_iff₀ (by positivity)]
        have h1 : (g₁ : ℝ) * (u : ℝ) ≤ (9 / 4 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) := by linarith only [hu, hA₁_hi]
        have h1' : (g₁ : ℝ) * (u : ℝ) ≤ 3 * (R₁ : ℝ) / (g : ℝ) := by
          have : 3 * (R₁ : ℝ) / (g : ℝ) = 3 * ((R₁ : ℝ) / (g : ℝ)) := by ring
          linarith only [h1, hL₁_pos, this]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ))).mp h1'
        nlinarith only [h2]
      have hbox_v : ∀ v : ℕ, ((g₂ * v : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂ → v ≤ U2 := fun v hv => by
        refine Nat.le_floor ?_; push_cast at hv
        rw [le_div_iff₀ (by positivity)]
        have h1 : (g₂ : ℝ) * (v : ℝ) ≤ (9 / 4 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by linarith only [hv, hA₂_hi]
        have h1' : (g₂ : ℝ) * (v : ℝ) ≤ 3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by
          have : 3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) = 3 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by ring
          linarith only [h1, hL₂_pos, this]
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ) * (d₀ : ℝ))).mp h1'
        nlinarith only [h2]
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.2.2.2.2.2.2.1, hbox_u _ hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        Finset.mem_Icc.mpr ⟨hqp.2.2.2.2.2.2.2.1, hbox_u _ hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.2.2.2.2.2.2.2.2.1, hbox_v _ hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        Finset.mem_Icc.mpr ⟨hqp.2.2.2.2.2.2.2.2.2.1, hbox_v _ hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩
    have hc1 : (case2QOf S_blk g₁ g₂).card ≤ U1 * U1 * (U2 * U2) := by
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]; exact le_rfl
    calc ((case2QOf S_blk g₁ g₂).card : ℝ)
        ≤ (U1 : ℝ) * (U1 : ℝ) * ((U2 : ℝ) * (U2 : ℝ)) := by exact_mod_cast hc1
      _ ≤ (3 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) * (3 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ))) *
            ((3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ))) * (3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ)))) := by
            have h1 : (U1 : ℝ) ≤ 3 * (R₁ : ℝ) / ((g : ℝ) * (g₁ : ℝ)) := Nat.floor_le (by positivity)
            have h2 : (U2 : ℝ) ≤ 3 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ) * (g₂ : ℝ)) := Nat.floor_le (by positivity)
            gcongr
      _ = 81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) := by ring
  -- PART 1: Diagonal bound (`D₁ / M₁ ≤ 256 * X^(-3ε/40)`, saving `X^(-ε/20)`!)
  have hDiag_bd : ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h‖ ≤
      (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
        (X : ℝ) ^ (-(ε / 20)) := by
    unfold case2BIn2Diag
    have hk2_card : ∀ k₁ : ℕ, (((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)).card : ℝ) ≤
        7 * (K₁ : ℝ) / (f_odd : ℝ) := by
      intro k₁
      have hinj : Set.InjOn (fun k₂ : ℕ => k₂ / f_odd) ↑((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)) := by
        intro x hx y hy heq
        have hxm := (Finset.mem_filter.mp hx).2; have hym := (Finset.mem_filter.mp hy).2
        have hx0 := Nat.div_add_mod x f_odd; have hy0 := Nat.div_add_mod y f_odd
        dsimp only at heq; nlinarith only [hxm, hym, hx0, hy0, heq]
      have himg : ((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)).image (fun k₂ => k₂ / f_odd) ⊆
          Finset.Icc 0 (3 * K₁ / f_odd) := by
        intro t ht
        obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2⟩
      have hc : ((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)).card ≤ 3 * K₁ / f_odd + 1 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc]; simp)
      have h1_le : (1 : ℝ) ≤ 4 * (K₁ : ℝ) / (f_odd : ℝ) := (le_div_iff₀ hfodd_pos).mpr (by linarith only [hf_le_4K])
      have hdiv : ((3 * K₁ / f_odd : ℕ) : ℝ) ≤ 3 * (K₁ : ℝ) / (f_odd : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := 3 * K₁) (n := f_odd); push_cast at this; exact this
      calc (((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)).card : ℝ)
          ≤ ((3 * K₁ / f_odd + 1 : ℕ) : ℝ) := by exact_mod_cast hc
        _ = ((3 * K₁ / f_odd : ℕ) : ℝ) + 1 := by push_cast; rfl
        _ ≤ 3 * (K₁ : ℝ) / (f_odd : ℝ) + 4 * (K₁ : ℝ) / (f_odd : ℝ) := by linarith only [hdiv, h1_le]
        _ = 7 * (K₁ : ℝ) / (f_odd : ℝ) := by ring
    have hper_g : ∀ g₁ ∈ case2G1Set R₁ g, ∀ g₂ ∈ case2G2Set R₁ g d₀,
        ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                    dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                    s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
                else 0
            else 0‖ ≤
        (6 * (K₁ : ℝ)) * (81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2))) *
          ((32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) := by
      intro g₁ hg₁ g₂ hg₂
      set U₀ : ℕ := max 1 ⌊(A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))⌋₊
      have hU₀_pos : (0 : ℝ) < (U₀ : ℝ) := by
        exact Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
      have hU_lo_R : (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) := by
        have h1 : (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤
            (A₁ * A₂) / (2 * (g₁ : ℝ) * (g₂ : ℝ)) := by
          have hA : (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ)) ≤ A₁ * A₂ := by
            calc (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ)) = ((R₁ : ℝ) / (g : ℝ)) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by ring
              _ ≤ A₁ * A₂ := mul_le_mul hA₁_lo hA₂_lo hL₂_pos.le (lt_of_lt_of_le hL₁_pos hA₁_lo).le
          have hden : 0 < (g₁ : ℝ) * (g₂ : ℝ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1).1; positivity
          calc (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))
              = (1 / 16 : ℝ) * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ))) / ((g₁ : ℝ) * (g₂ : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)) :=
                div_le_div_of_nonneg_right (by linarith only [hA, show (0 : ℝ) ≤ (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ)) by positivity]) hden.le
            _ = (A₁ * A₂) / (2 * (g₁ : ℝ) * (g₂ : ℝ)) := by ring
        by_cases hx2 : (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)) < 2
        · exact h1.trans (by
            have hle1 : (1 : ℝ) ≤ (U₀ : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
            have : (A₁ * A₂) / (2 * (g₁ : ℝ) * (g₂ : ℝ)) = (1 / 2 : ℝ) * ((A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
            linarith only [hx2, hle1, this])
        · push Not at hx2
          have hfl : (A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)) - 1 ≤ (⌊(A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))⌋₊ : ℝ) := by
            linarith only [Nat.lt_floor_add_one ((A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ)))]
          have hmx : (⌊(A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))⌋₊ : ℝ) ≤ (U₀ : ℝ) :=
            Nat.cast_le.mpr (le_max_right 1 _)
          have : (A₁ * A₂) / (2 * (g₁ : ℝ) * (g₂ : ℝ)) = (1 / 2 : ℝ) * ((A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))) := by ring
          linarith only [h1, hx2, hfl, hmx, this]
      have h2B_U₀ : 2 * B / (U₀ : ℝ) ≤ 32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2 := by
        have hg1p : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1
        have hg2p : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1).1
        have hR_ne : (R₁ : ℝ) ≠ 0 := by positivity
        have hg_ne : (g : ℝ) ≠ 0 := by positivity
        have hd0_ne : (d₀ : ℝ) ≠ 0 := by positivity
        calc 2 * B / (U₀ : ℝ) ≤ 2 * B / ((R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hU_lo_R
          _ = 32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2 := by
              field_simp [hR_ne, hg_ne, hd0_ne, hg1p.ne', hg2p.ne']; ring
      have hper_q : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁), ∀ q ∈ case2QOf S_blk g₁ g₂,
            ‖if f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) then
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                    dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                    s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
                else 0
            else 0‖ ≤
            (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
              ((32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) := by
        intro k₁ _ q hq
        have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
          (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
          hScross hq
        have hgb := case2_box_geom_bounds hL₁_pos hL₂_pos hA₁_lo hA₁_hi hA₂_lo hA₂_hi
          hqp.1 hqp.2.2.1 hqp.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.1
          hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        split_ifs
        · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
          have hγ1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ ≤ 1 :=
            (mul_le_mul (hγu _ hqp.2.2.2.2.1) (hγu _ hqp.2.2.2.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have hphi_n : ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ =
              ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) := by
            rw [norm_mul, dispPhiS_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by positivity), abs_of_nonneg (dispPhi_nonneg _)]
          rw [hphi_n]
          have hk2_bd : ‖∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
              dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
              s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0‖ ≤ 7 * (K₁ : ℝ) / (f_odd : ℝ) := by
            calc _ ≤ ∑ _k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd), (1 : ℝ) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ _ => by
                    rw [norm_mul, dispPhiS_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dispPhi_nonneg _)]
                    exact (mul_le_mul (dispPhi_le_one _) (norm_s1InvPhaseBfi_le_one _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
              _ = (((Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd)).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ 7 * (K₁ : ℝ) / (f_odd : ℝ) := hk2_card k₁
          set DiagH := (Finset.Icc 1 ⌊2 * B⌋₊ ×ˢ Finset.Icc 1 ⌊2 * B⌋₊).filter
            (fun hh => q.1.2 * q.2.2 * hh.1 = q.1.1 * q.2.1 * hh.2)
          have hDiagH_card : (DiagH.card : ℝ) ≤ 2 * B / (U₀ : ℝ) := by
            have hp2_ge : U₀ ≤ q.1.1 * q.2.1 := hgb.2.2.2.1
            have hp2_pos : 0 < q.1.1 * q.2.1 := lt_of_lt_of_le (le_max_left 1 _) hp2_ge
            have hinj : Set.InjOn (fun hh : ℕ × ℕ => hh.1 / (q.1.1 * q.2.1)) (DiagH : Set (ℕ × ℕ)) := by
              intro a ha b hb heq
              obtain ⟨_, ha_eq⟩ := Finset.mem_filter.mp ha
              obtain ⟨_, hb_eq⟩ := Finset.mem_filter.mp hb
              have hcop := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hda : q.1.1 * q.2.1 ∣ a.1 := hcop.symm.dvd_of_dvd_mul_left ⟨a.2, ha_eq⟩
              have hdb : q.1.1 * q.2.1 ∣ b.1 := hcop.symm.dvd_of_dvd_mul_left ⟨b.2, hb_eq⟩
              dsimp only at heq
              have h1 : a.1 = b.1 := by rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, heq]
              have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left hp2_pos (by rw [← ha_eq, ← hb_eq, h1])
              exact Prod.ext h1 h2
            have himg : DiagH.image (fun hh : ℕ × ℕ => hh.1 / (q.1.1 * q.2.1)) ⊆ Finset.Icc 1 (⌊2 * B⌋₊ / U₀) := by
              intro t ht
              obtain ⟨hh, hhh, rfl⟩ := Finset.mem_image.mp ht
              obtain ⟨hP, h_eq⟩ := Finset.mem_filter.mp hhh
              have hh1 := Finset.mem_Icc.mp (Finset.mem_product.mp hP).1
              have hcop := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hd1 : q.1.1 * q.2.1 ∣ hh.1 := hcop.symm.dvd_of_dvd_mul_left ⟨hh.2, h_eq⟩
              refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hh1.1 hd1) hp2_pos,
                (Nat.div_le_div_right hh1.2).trans (Nat.div_le_div_left hp2_ge (le_max_left 1 _))⟩
            have hc : DiagH.card ≤ ⌊2 * B⌋₊ / U₀ := by
              rw [← Finset.card_image_of_injOn hinj]
              exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
            calc (DiagH.card : ℝ) ≤ ((⌊2 * B⌋₊ / U₀ : ℕ) : ℝ) := by exact_mod_cast hc
              _ ≤ (⌊2 * B⌋₊ : ℝ) / (U₀ : ℝ) := Nat.cast_div_le
              _ ≤ 2 * B / (U₀ : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hU₀_pos.le
          have hh_bd : ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                  dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                  s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
              else 0‖ ≤ (32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ)) := by
            rw [← Finset.sum_product', ← Finset.sum_filter]
            calc _ ≤ ∑ _hh ∈ DiagH, (Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun hh _ => by
                    rw [norm_mul, norm_mul, RCLike.norm_conj]
                    have hw2 : ‖W_h (hh.1 : ℝ)‖ * ‖W_h (hh.2 : ℝ)‖ ≤ Kw ^ 2 := by
                      rw [sq]; exact mul_le_mul (hW0_bd _) (hW0_bd _) (norm_nonneg _) hKw
                    exact mul_le_mul hw2 hk2_bd (norm_nonneg _) (sq_nonneg Kw))
              _ = (DiagH.card : ℝ) * (Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * (Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hDiagH_card.trans h2B_U₀) (by positivity)
              _ = _ := by ring
          have hnn_p : 0 ≤ (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) := mul_nonneg (by positivity) (dispPhi_nonneg _)
          let S_hh : ℂ := ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
            if q.1.2 * q.2.2 * h₁ = q.1.1 * q.2.1 * h₂ then
              W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
              ∑ k₂ ∈ (Finset.Icc 1 (3 * K₁)).filter (fun k₂ => k₂ % f_odd = k₁ % f_odd),
                dispPhiS ((k₂ : ℝ) / (K₁ : ℝ)) *
                s1InvPhaseBfi (k₁ * (g₂ * q.2.1 * q.2.2)) ((g₁ * q.1.1 * q.1.2) * k₂) 0
            else 0
          change ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
              (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ‖S_hh‖ ≤ _
          calc ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ‖S_hh‖
              = (‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖) *
                  ((((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ‖S_hh‖) := by ring
            _ ≤ 1 * ((((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ‖S_hh‖) :=
                mul_le_mul_of_nonneg_right hγ1 (mul_nonneg hnn_p (norm_nonneg _))
            _ = (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ‖S_hh‖ := one_mul _
            _ ≤ _ := mul_le_mul_of_nonneg_left hh_bd hnn_p
        · rw [norm_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (by positivity)
      calc _ ≤ ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ _q ∈ case2QOf S_blk g₁ g₂,
              (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
                ((32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hper_q k₁ hk₁ q hq))
        _ = (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
              ((case2QOf S_blk g₁ g₂).card : ℝ) *
              ((32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) := by
            symm
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            have hq := hQcard g₁ hg₁ g₂ hg₂
            have hnn1 : 0 ≤ ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) :=
              Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (dispPhi_nonneg _)
            gcongr
    have hD_div_M : ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) * (Real.log (X : ℝ)) ^ 2 ≤ 256 * (X : ℝ) ^ (-(ε / 20)) := by
      have hDM : (D₁ : ℝ) / (M₁ : ℝ) ≤ 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by
        have hMK : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ) := by push_cast at hMK_lo; exact hMK_lo
        have hD1_hi : (D₁ : ℝ) ≤ (K₁ : ℝ) / (X : ℝ) ^ (ε / 10) := (by exact_mod_cast hD : (D₁ : ℝ) ≤ (D₂ : ℝ)).trans hD_hi
        have hK1_hi : (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((1 : ℝ) / 2) := (by exact_mod_cast hK : (K₁ : ℝ) ≤ (K₂ : ℝ)).trans hK_hi
        have hK2 : (K₁ : ℝ) ^ 2 ≤ 256 * (X : ℝ) := by
          calc (K₁ : ℝ) ^ 2 ≤ (16 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hK1_hi 2
            _ = 256 * ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by ring
            _ = 256 * (X : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; norm_num
        have hDX : (D₁ : ℝ) * (K₁ : ℝ) ≤ 256 * (X : ℝ) / (X : ℝ) ^ (ε / 10) := by
          calc (D₁ : ℝ) * (K₁ : ℝ) ≤ ((K₁ : ℝ) / (X : ℝ) ^ (ε / 10)) * (K₁ : ℝ) := mul_le_mul_of_nonneg_right hD1_hi (Nat.cast_nonneg _)
            _ = (K₁ : ℝ) ^ 2 / (X : ℝ) ^ (ε / 10) := by ring
            _ ≤ 256 * (X : ℝ) / (X : ℝ) ^ (ε / 10) := div_le_div_of_nonneg_right hK2 (by positivity)
        calc (D₁ : ℝ) / (M₁ : ℝ) = ((D₁ : ℝ) * (K₁ : ℝ)) / ((M₁ : ℝ) * (K₁ : ℝ)) := by field_simp [hK₁_pos.ne']
          _ ≤ (256 * (X : ℝ) / (X : ℝ) ^ (ε / 10)) / (X : ℝ) ^ (1 - ε / 40) :=
              div_le_div₀ (by positivity) hDX (by positivity) hMK
          _ = 256 * ((X : ℝ) ^ (1 : ℝ) / ((X : ℝ) ^ (ε / 10) * (X : ℝ) ^ (1 - ε / 40))) := by rw [Real.rpow_one]; ring
          _ = 256 * (X : ℝ) ^ (1 - (ε / 10 + (1 - ε / 40))) := by rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]
          _ = 256 * (X : ℝ) ^ (-(3 * ε / 40)) := by congr 2; ring
      calc ((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) * (Real.log (X : ℝ)) ^ 2
          ≤ (256 * (X : ℝ) ^ (-(3 * ε / 40))) * (X : ℝ) ^ (ε / 200) * (X : ℝ) ^ (ε / 50) := by gcongr
        _ = 256 * (X : ℝ) ^ (-(3 * ε / 40) + ε / 200 + ε / 50) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; ring
        _ = 256 * (X : ℝ) ^ (-(ε / 20)) := by congr 2; ring
    have h2v : (1 : ℝ) ≤ (2 : ℝ) ^ v_f := one_le_pow₀ (by norm_num)
    calc _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
            (6 * (K₁ : ℝ)) * (81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2))) *
              ((32 * B * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) / (R₁ : ℝ) ^ 2) * Kw ^ 2 * (7 * (K₁ : ℝ) / (f_odd : ℝ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₂ hg₂ => hper_g g₁ hg₁ g₂ hg₂))
      _ = (∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ))) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ))) *
            (108864 * Kw ^ 2 * ((K₁ : ℝ) ^ 2 / (f_odd : ℝ)) * B * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ)))) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₂ hg₂ => ?_
          have hg1_ne : (g₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1).1)
          have hg2_ne : (g₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1).1)
          have hR_ne : (R₁ : ℝ) ≠ 0 := by positivity
          have hg_ne : (g : ℝ) ≠ 0 := by positivity
          have hd0_ne : (d₀ : ℝ) ≠ 0 := by positivity
          field_simp [hg1_ne, hg2_ne, hR_ne, hg_ne, hd0_ne, hfodd_pos.ne']; ring
      _ ≤ (4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ)) *
            (108864 * Kw ^ 2 * ((K₁ : ℝ) ^ 2 / (f_odd : ℝ)) *
              (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) *
              ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ)))) := by gcongr
      _ = 27869184 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * 1) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (((D₁ : ℝ) / (M₁ : ℝ)) * (X : ℝ) ^ (ε / 200) * (Real.log (X : ℝ)) ^ 2) := by
          field_simp [(show (g : ℝ) ≠ 0 by positivity), (show (d₀ : ℝ) ≠ 0 by positivity),
            (show (M₁ : ℝ) ≠ 0 by positivity), hfodd_pos.ne']; ring
      _ ≤ 27869184 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (256 * (X : ℝ) ^ (-(ε / 20))) := by gcongr
      _ ≤ (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
          have hC : (27869184 * 256 : ℝ) ≤ C_in2 / 4 := by
            dsimp only [C_in2]
            have hnn : 0 ≤ C_tail + Cdiv * (a.natAbs : ℝ) * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) := by positivity
            linarith only [hnn]
          calc _ = (27869184 * 256 : ℝ) * Kw ^ 2 *
                (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) * (X : ℝ) ^ (-(ε / 20)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg Kw)) (by positivity)) (by positivity)
  -- PART 2: Zero mode bound (`norm_kloostermanSum_zero_le` + `sum_gcd_Icc_le_mul_divisors`, saving `X^(-143/700)`!)
  have hZero_bd : ‖case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h‖ ≤
      (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
        (X : ℝ) ^ (-(ε / 20)) := by
    unfold case2BIn2Zero
    have hper_g : ∀ g₁ ∈ case2G1Set R₁ g, ∀ g₂ ∈ case2G2Set R₁ g d₀,
        ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              (𝓕 (dispPhiS : ℝ → ℂ) 0 * s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                    (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                      (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                else 0
            else 0‖ ≤
        81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
          (4 * B ^ 2 * Kw ^ 2) *
          (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ) *
            (12 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20))) := by
      intro g₁ hg₁ g₂ hg₂
      have hterm_le : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁), ∀ q ∈ case2QOf S_blk g₁ g₂,
            ‖if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              (𝓕 (dispPhiS : ℝ → ℂ) 0 * s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                    (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                      (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                else 0
            else 0‖ ≤
            ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                  (Nat.gcd k₁ ((((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs) : ℝ)
              else 0 := by
        intro k₁ hk₁ q hq
        have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
          (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
          hScross hq
        by_cases hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
        · rw [dite_eq_left hcop]
          let s := g₂ * q.2.1 * q.2.2
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.mul_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1) hqp.2.2.2.2.2.2.2.2.2.1
          have hM_pos : 1 ≤ k₁ * (g₂ * q.2.1 * q.2.2) := Nat.mul_pos (Finset.mem_Icc.mp hk₁).1 hs_pos
          by_cases hk_mem : (k₁ : ℝ) / (K₁ : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
          · have hk_ge : (K₁ : ℝ) / 2 ≤ (k₁ : ℝ) := by have := (le_div_iff₀ hK₁_pos).mp hk_mem.1; linarith only [this]
            have hK_k : (K₁ : ℝ) / (k₁ : ℝ) ≤ 2 := (div_le_iff₀ (by linarith only [hk_ge, hK₁_pos])).mpr (by linarith only [hk_ge])
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul (γ_u _), norm_mul (𝓕 (dispPhiS : ℝ → ℂ) 0), RCLike.norm_conj]
            have hγ1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ ≤ 1 :=
              (mul_le_mul (hγu _ hqp.2.2.2.2.1) (hγu _ hqp.2.2.2.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hphi1 : ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ ≤ 2 := by
              rw [norm_mul, dispPhiS_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by positivity), abs_of_nonneg (dispPhi_nonneg _)]
              exact (mul_le_mul hK_k (dispPhi_le_one _) (dispPhi_nonneg _) (by norm_num)).trans_eq (mul_one 2)
            have hfac_M : ‖(((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 2 / ((f_odd : ℝ) * (s : ℝ)) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              change (K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ) ≤ 2 / ((f_odd : ℝ) * (s : ℝ))
              push_cast
              calc (K₁ : ℝ) / ((f_odd : ℝ) * ((k₁ : ℝ) * (s : ℝ))) = ((K₁ : ℝ) / (k₁ : ℝ)) / ((f_odd : ℝ) * (s : ℝ)) := by ring
                _ ≤ 2 / ((f_odd : ℝ) * (s : ℝ)) := div_le_div_of_nonneg_right hK_k (by positivity)
            have hph1 : ‖s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0‖ ≤ 1 := norm_s1InvPhaseBfi_le_one _ _ _
            have hpref_le : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ *
                ‖(((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ)‖ *
                (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0‖) ≤
                (4 / ((f_odd : ℝ) * (s : ℝ))) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ := by
              have h1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                  ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ ≤ 2 :=
                (mul_le_mul hγ1 hphi1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)
              have h2 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                  ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ *
                  ‖(((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ 4 / ((f_odd : ℝ) * (s : ℝ)) :=
                (mul_le_mul h1 hfac_M (norm_nonneg _) (by norm_num)).trans_eq (by ring)
              have h3 : ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * ‖s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) 0‖ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ :=
                (mul_le_of_le_one_right (norm_nonneg _) hph1)
              exact mul_le_mul h2 h3 (by positivity) (by positivity)
            let S_hh : ℂ := ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                  (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                    (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
              else 0
            have hS_tri : ‖S_hh‖ ≤ ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                ‖if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                  kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                    (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                      (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                else 0‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ => norm_sum_le _ _)
            refine (mul_le_mul hpref_le hS_tri (norm_nonneg S_hh) (by positivity)).trans ?_
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₁ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₂ _ => ?_
            by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
            · rw [ite_eq_left hne, ite_eq_left hne, norm_mul, norm_mul, RCLike.norm_conj]
              have hw2 : ‖W_h (h₁ : ℝ)‖ * ‖W_h (h₂ : ℝ)‖ ≤ Kw ^ 2 := by
                rw [sq]; exact mul_le_mul (hW0_bd _) (hW0_bd _) (norm_nonneg _) hKw
              set D := (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs
              have hN_abs : (case2BNInt v_f a_eff q h₁ h₂).natAbs = a.natAbs * 2 ^ v_f * D := by
                unfold case2BNInt; rw [Int.natAbs_mul, Int.natAbs_mul, haeff_abs]; simp only [Int.natAbs_pow, Int.natAbs_natCast]; rfl
              have hD_pos : 1 ≤ D := by
                dsimp only [D]
                have : (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)) ≠ 0 := by
                  intro h0; apply hne
                  have h0' : ((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) = ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ) := sub_eq_zero.mp h0
                  have : ((q.1.2 * q.2.2 * h₁ : ℕ) : ℤ) = ((q.1.1 * q.2.1 * h₂ : ℕ) : ℤ) := by push_cast at h0' ⊢; exact h0'
                  exact_mod_cast this
                omega
              have hN_ne : case2BNInt v_f a_eff q h₁ h₂ ≠ 0 := Int.natAbs_ne_zero.mp (by
                rw [hN_abs]; exact (Nat.mul_pos (Nat.mul_pos ha_pos (Nat.one_le_pow v_f 2 (by decide))) hD_pos).ne')
              have hkl := Bfi47Spec.Watt.norm_kloostermanSum_zero_left_mul_unit_le (k₁ * (g₂ * q.2.1 * q.2.2)) hN_ne
                (ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)
              have hgcd_le : Nat.gcd (k₁ * s) (case2BNInt v_f a_eff q h₁ h₂).natAbs ≤
                  s * (a.natAbs * 2 ^ v_f * Nat.gcd k₁ D) := by
                rw [hN_abs]
                have h1 : Nat.gcd (k₁ * s) (a.natAbs * 2 ^ v_f * D) ≤ s * Nat.gcd k₁ (a.natAbs * 2 ^ v_f * D) := by
                  have hdvd : Nat.gcd (k₁ * s) (a.natAbs * 2 ^ v_f * D) ∣ s * Nat.gcd k₁ (a.natAbs * 2 ^ v_f * D) := by
                    rw [← Nat.gcd_mul_left]
                    exact Nat.dvd_gcd (by rw [mul_comm]; exact Nat.gcd_dvd_left _ _)
                      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) s)
                  have hpos : 0 < s * Nat.gcd k₁ (a.natAbs * 2 ^ v_f * D) :=
                    Nat.mul_pos hs_pos (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hk₁).1)
                  exact Nat.le_of_dvd hpos hdvd
                have h2 : Nat.gcd k₁ (a.natAbs * 2 ^ v_f * D) ≤ a.natAbs * 2 ^ v_f * Nat.gcd k₁ D := by
                  have hdvd : Nat.gcd k₁ (a.natAbs * 2 ^ v_f * D) ∣ a.natAbs * 2 ^ v_f * Nat.gcd k₁ D := by
                    rw [← Nat.gcd_mul_left]
                    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
                  have hpos : 0 < a.natAbs * 2 ^ v_f * Nat.gcd k₁ D :=
                    Nat.mul_pos (Nat.mul_pos ha_pos (Nat.one_le_pow v_f 2 (by decide)))
                      (Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp hk₁).1)
                  exact Nat.le_of_dvd hpos hdvd
                exact h1.trans (Nat.mul_le_mul_left s h2)
              have hgcd_R : (Nat.gcd (k₁ * (g₂ * q.2.1 * q.2.2)) (case2BNInt v_f a_eff q h₁ h₂).natAbs : ℝ) ≤
                  (s : ℝ) * ((a.natAbs : ℝ) * (2 : ℝ) ^ v_f * (Nat.gcd k₁ D : ℝ)) := by
                have : (Nat.gcd (k₁ * s) (case2BNInt v_f a_eff q h₁ h₂).natAbs : ℝ) ≤
                    ((s * (a.natAbs * 2 ^ v_f * Nat.gcd k₁ D) : ℕ) : ℝ) := by exact_mod_cast hgcd_le
                push_cast at this; exact this
              have hkl_R := hkl.trans hgcd_R
              calc (4 / ((f_odd : ℝ) * (s : ℝ))) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
                    (‖W_h (h₁ : ℝ)‖ * ‖W_h (h₂ : ℝ)‖ *
                      ‖kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2)) 0
                        (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))‖)
                  ≤ (4 / ((f_odd : ℝ) * (s : ℝ))) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ *
                      (Kw ^ 2 * ((s : ℝ) * ((a.natAbs : ℝ) * (2 : ℝ) ^ v_f * (Nat.gcd k₁ D : ℝ)))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul hw2 hkl_R (norm_nonneg _) (sq_nonneg Kw)) (by positivity)
                _ = Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) * (Nat.gcd k₁ D : ℝ) := by
                    field_simp [(by exact_mod_cast hs_pos : (0 : ℝ) < (s : ℝ)).ne', hfodd_pos.ne']
            · rw [ite_eq_right hne, ite_eq_right hne, norm_zero, mul_zero]
          · have h0 : dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) = 0 := by
              rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hk_mem, Complex.ofReal_zero]
            simp only [h0, mul_zero, zero_mul, norm_zero]
            exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        · rw [dite_eq_right hcop, norm_zero]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have hgcd_sum : ∀ q ∈ case2QOf S_blk g₁ g₂, ∀ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∀ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
          q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ →
          (∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
            (Nat.gcd k₁ ((((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs) : ℝ)) ≤
          3 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20) := by
        intro q hq h₁ hh₁ h₂ hh₂ hne
        set D := (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs
        have hD_pos : 1 ≤ D := by
          dsimp only [D]
          have : (((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)) ≠ 0 := by
            intro h0; apply hne
            have h0' : ((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) = ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ) := sub_eq_zero.mp h0
            have : ((q.1.2 * q.2.2 * h₁ : ℕ) : ℤ) = ((q.1.1 * q.2.1 * h₂ : ℕ) : ℤ) := by push_cast at h0' ⊢; exact h0'
            exact_mod_cast this
          omega
        have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
          (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
          hScross hq
        have hD_leX10 : (D : ℝ) ≤ (X : ℝ) ^ (10 : ℕ) := by
          have hp_le : ∀ (u v : ℕ), ((g₁ * u : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₁ → ((g₂ * v : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * A₂ →
              ((u * v : ℕ) : ℝ) ≤ 25 * (X : ℝ) ^ (2 : ℕ) := fun u v hu hv => by
            have hu' : (u : ℝ) ≤ 5 * (X : ℝ) := by
              have h1 : (u : ℝ) ≤ ((g₁ * u : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left u hqp.1
              have h2 : (3 / 2 : ℝ) * A₁ ≤ (9 / 4 : ℝ) * ((R₁ : ℝ) / (g : ℝ)) := by linarith only [hA₁_hi]
              have h3 : (R₁ : ℝ) / (g : ℝ) ≤ 2 * (X : ℝ) := (div_le_self (by positivity) (by exact_mod_cast hg1)).trans hR_le_2X
              linarith only [h1, hu, h2, h3, hXpos]
            have hv' : (v : ℝ) ≤ 5 * (X : ℝ) := by
              have h1 : (v : ℝ) ≤ ((g₂ * v : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left v hqp.2.2.1
              have h2 : (3 / 2 : ℝ) * A₂ ≤ (9 / 4 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by linarith only [hA₂_hi]
              have h3 : (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) ≤ 2 * (X : ℝ) :=
                (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos hg1 hd01)).trans hR_le_2X
              linarith only [h1, hv, h2, h3, hXpos]
            push_cast
            calc (u : ℝ) * (v : ℝ) ≤ (5 * (X : ℝ)) * (5 * (X : ℝ)) := mul_le_mul hu' hv' (Nat.cast_nonneg _) (by positivity)
              _ = 25 * (X : ℝ) ^ (2 : ℕ) := by ring
          have hp1 := hp_le q.1.2 q.2.2 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hp2 := hp_le q.1.1 q.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hh1_le : (h₁ : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) :=
            ((by exact_mod_cast (Finset.mem_Icc.mp hh₁).2 : (h₁ : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))).trans
              (by linarith only [hB_le_64X3])
          have hh2_le : (h₂ : ℝ) ≤ 128 * (X : ℝ) ^ (3 : ℕ) :=
            ((by exact_mod_cast (Finset.mem_Icc.mp hh₂).2 : (h₂ : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))).trans
              (by linarith only [hB_le_64X3])
          have hDR : (D : ℝ) = |((q.1.2 * q.2.2 : ℕ) : ℝ) * (h₁ : ℝ) - ((q.1.1 * q.2.1 : ℕ) : ℝ) * (h₂ : ℝ)| := by
            dsimp only [D]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
          have hXbig : (6400 : ℝ) ≤ (X : ℝ) := by
            have h1 : (1024 : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) :=
              (pow_le_pow_left₀ (by norm_num) (by linarith only [Nat.cast_nonneg (α := ℝ) a.natAbs]) 2).trans hX_a
            have h2 : (1024 : ℝ) ^ (2 : ℕ) = 1048576 := by norm_num
            linarith only [h1, h2]
          rw [hDR]
          calc |((q.1.2 * q.2.2 : ℕ) : ℝ) * (h₁ : ℝ) - ((q.1.1 * q.2.1 : ℕ) : ℝ) * (h₂ : ℝ)|
              ≤ |((q.1.2 * q.2.2 : ℕ) : ℝ) * (h₁ : ℝ)| + |((q.1.1 * q.2.1 : ℕ) : ℝ) * (h₂ : ℝ)| := abs_sub _ _
            _ = ((q.1.2 * q.2.2 : ℕ) : ℝ) * (h₁ : ℝ) + ((q.1.1 * q.2.1 : ℕ) : ℝ) * (h₂ : ℝ) := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ (25 * (X : ℝ) ^ (2 : ℕ)) * (128 * (X : ℝ) ^ (3 : ℕ)) +
                  (25 * (X : ℝ) ^ (2 : ℕ)) * (128 * (X : ℝ) ^ (3 : ℕ)) := by gcongr
            _ = 6400 * (X : ℝ) ^ (5 : ℕ) := by ring
            _ ≤ (X : ℝ) * (X : ℝ) ^ (5 : ℕ) := mul_le_mul_of_nonneg_right hXbig (by positivity)
            _ = (X : ℝ) ^ (6 : ℕ) := by ring
            _ ≤ (X : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ hX1 (by decide)
        have h1R : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), (Nat.gcd k₁ D : ℝ)) ≤ (3 * (K₁ : ℝ)) * (D.divisors.card : ℝ) := by
          have h1 := sum_gcd_Icc_le_mul_divisors (N := D) hD_pos (3 * K₁)
          push_cast at h1; exact h1
        have h2 : (D.divisors.card : ℝ) ≤ Cdiv * (X : ℝ) ^ (ε / 20) := by
          calc (D.divisors.card : ℝ) ≤ Cdiv * (D : ℝ) ^ (ε / 200) := hDiv D hD_pos
            _ ≤ Cdiv * ((X : ℝ) ^ (10 : ℕ)) ^ (ε / 200) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hD_leX10 (by positivity)) hCdiv_pos.le
            _ = Cdiv * (X : ℝ) ^ (ε / 20) := by
                rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
        exact h1R.trans (by
          calc (3 * (K₁ : ℝ)) * (D.divisors.card : ℝ) ≤ (3 * (K₁ : ℝ)) * (Cdiv * (X : ℝ) ^ (ε / 20)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 3 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20) := by ring)
      calc _ ≤ ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                    (Nat.gcd k₁ ((((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs) : ℝ)
                else 0 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hterm_le k₁ hk₁ q hq))
        _ = ∑ q ∈ case2QOf S_blk g₁ g₂, ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                  ∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
                    (Nat.gcd k₁ ((((q.1.2 * q.2.2 : ℕ) : ℤ) * (h₁ : ℤ) - ((q.1.1 * q.2.1 : ℕ) : ℤ) * (h₂ : ℤ)).natAbs) : ℝ)
              else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
            by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
            · simp_rw [ite_eq_left hne, ← Finset.mul_sum]
            · simp_rw [ite_eq_right hne, Finset.sum_const_zero]
        _ ≤ ∑ _q ∈ case2QOf S_blk g₁ g₂, ∑ _h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ _h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
              (Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                (3 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20))) :=
            Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => by
              by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
              · rw [ite_eq_left hne]; exact mul_le_mul_of_nonneg_left (hgcd_sum q hq h₁ hh₁ h₂ hh₂ hne) (by positivity)
              · rw [ite_eq_right hne]; positivity
        _ = ((case2QOf S_blk g₁ g₂).card : ℝ) * ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ^ 2 *
              (Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                (3 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20))) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2))) *
              (2 * B) ^ 2 *
              (Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (4 * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
                (3 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20))) := by
            have hbc : ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ 2 * B :=
              (by rw [Nat.card_Icc]; exact_mod_cast (by omega : ⌊2 * B⌋₊ + 1 - 1 ≤ ⌊2 * B⌋₊) :
                ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
            have hq := hQcard g₁ hg₁ g₂ hg₂; gcongr
        _ = _ := by ring
    have hZero_exp : ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((K₁ : ℝ) * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 20) ≤
        1024 * (X : ℝ) ^ (-(ε / 20)) := by
      have hDR1 : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) := by
        have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
        push_cast at h1 hDR_hi; exact h1.trans hDR_hi
      have hDR2 : ((D₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ 4 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε)) := by
        calc ((D₁ : ℝ) * (R₁ : ℝ)) ^ 2 ≤ (2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε)) ^ 2 := pow_le_pow_left₀ (by positivity) hDR1 2
          _ = 4 * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε)) ^ (2 : ℕ) := by ring
          _ = 4 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε)) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
      have hR1 : (R₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) / (K₁ : ℝ) :=
        (by exact_mod_cast hR : (R₁ : ℝ) ≤ (R₂ : ℝ)).trans hR_hi
      have hRK2 : ((R₁ : ℝ) * (K₁ : ℝ)) ^ 2 ≤ 256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10)) := by
        have hRK1 : (R₁ : ℝ) * (K₁ : ℝ) ≤ 16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10) := (le_div_iff₀ hK₁_pos).mp hR1
        calc ((R₁ : ℝ) * (K₁ : ℝ)) ^ 2 ≤ (16 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) ^ 2 := pow_le_pow_left₀ (by positivity) hRK1 2
          _ = 256 * ((X : ℝ) ^ ((4 : ℝ) / 7 - ε + ε / 10)) ^ (2 : ℕ) := by ring
          _ = 256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10)) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
      have hMK : (X : ℝ) ^ (1 - ε / 40) ≤ (M₁ : ℝ) * (K₁ : ℝ) := by push_cast at hMK_lo; exact hMK_lo
      have hM2 : (X : ℝ) ^ (2 * (1 - ε / 40)) ≤ ((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 := by
        calc (X : ℝ) ^ (2 * (1 - ε / 40)) = ((X : ℝ) ^ (1 - ε / 40)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
          _ ≤ ((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hMK 2
      have hfrac : (D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((K₁ : ℝ) * (M₁ : ℝ) ^ 2) ≤
          1024 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10) - 2 * (1 - ε / 40) - (49 : ℝ) / 100) := by
        have hrew : (D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((K₁ : ℝ) * (M₁ : ℝ) ^ 2) =
            (((D₁ : ℝ) * (R₁ : ℝ)) ^ 2 * ((R₁ : ℝ) * (K₁ : ℝ)) ^ 2) / (((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 * (K₁ : ℝ)) := by
          field_simp [hK₁_pos.ne', (show (M₁ : ℝ) ≠ 0 by positivity)]
        rw [hrew]
        calc (((D₁ : ℝ) * (R₁ : ℝ)) ^ 2 * ((R₁ : ℝ) * (K₁ : ℝ)) ^ 2) / (((M₁ : ℝ) * (K₁ : ℝ)) ^ 2 * (K₁ : ℝ))
            ≤ (4 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε)) * (256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10)))) /
                ((X : ℝ) ^ (2 * (1 - ε / 40)) * (X : ℝ) ^ ((49 : ℝ) / 100)) :=
              div_le_div₀ (by positivity) (mul_le_mul hDR2 hRK2 (by positivity) (by positivity))
                (by positivity) (mul_le_mul hM2 hK_lo (by positivity) (by positivity))
          _ = 1024 * ((X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10)) /
                (X : ℝ) ^ (2 * (1 - ε / 40) + (49 : ℝ) / 100)) := by
              have hnum : (4 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε))) * (256 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10))) =
                  1024 * ((X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε)) * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε + ε / 10))) := by ring
              rw [hnum, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring
          _ = 1024 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10) - 2 * (1 - ε / 40) - (49 : ℝ) / 100) := by
              rw [← Real.rpow_sub hXpos]; congr 2; ring
      calc ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((K₁ : ℝ) * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 20)
          ≤ (1024 * (X : ℝ) ^ (2 * ((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10) - 2 * (1 - ε / 40) - (49 : ℝ) / 100)) *
              (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 20) := by gcongr
        _ = 1024 * (X : ℝ) ^ ((2 * ((4 : ℝ) / 7 - ε) + 2 * ((4 : ℝ) / 7 - ε + ε / 10) - 2 * (1 - ε / 40) - (49 : ℝ) / 100) +
              ε / 100 + ε / 20) := by rw [mul_assoc, mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; ring
        _ ≤ 1024 * (X : ℝ) ^ (-(ε / 20)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε, hε_le])) (by norm_num)
    have hsum_g_sq : (∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ) ^ 2)) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ) ^ 2)) ≤ 4 := by
      have h1 : ∑ g₁ ∈ case2G1Set R₁ g, (1 : ℝ) / (g₁ : ℝ) ^ 2 ≤ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le_two _)
      have h2 : ∑ g₂ ∈ case2G2Set R₁ g d₀, (1 : ℝ) / (g₂ : ℝ) ^ 2 ≤ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le_two _)
      nlinarith only [h1, h2, Finset.sum_nonneg (s := case2G1Set R₁ g) (f := fun g₁ : ℕ => (1 : ℝ) / (g₁ : ℝ) ^ 2) (fun _ _ => by positivity),
        Finset.sum_nonneg (s := case2G2Set R₁ g d₀) (f := fun g₂ : ℕ => (1 : ℝ) / (g₂ : ℝ) ^ 2) (fun _ _ => by positivity)]
    have hB2 : B ^ 2 ≤ 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) := by
      calc B ^ 2 ≤ (16 * ((D₁ : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) * (M₁ : ℝ))) * (X : ℝ) ^ (ε / 200)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hB_hi 2
        _ = 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * ((X : ℝ) ^ (ε / 200)) ^ 2 := by ring
        _ = 256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 200)) 2, ← Real.rpow_mul hXpos.le]; congr 2; push_cast; ring
    have hinv_gd : 1 / ((g : ℝ) ^ 3 * (d₀ : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ (g : ℝ) ^ 3 * (d₀ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hg1)) (by exact_mod_cast hd01)
      exact div_le_one_of_le₀ this (by positivity)
    calc _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
            81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) *
              (4 * B ^ 2 * Kw ^ 2) *
              (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ) *
                (12 * (K₁ : ℝ) * Cdiv * (X : ℝ) ^ (ε / 20))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₂ hg₂ => hper_g g₁ hg₁ g₂ hg₂))
      _ = ((∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ) ^ 2)) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ) ^ 2))) *
            (3888 * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv *
              ((K₁ : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) * B ^ 2 *
              ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 20)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => by ring
      _ ≤ 4 * (3888 * Kw ^ 2 * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * (a.natAbs : ℝ) * Cdiv *
              ((K₁ : ℝ) * (2 : ℝ) ^ v_f / (f_odd : ℝ)) *
              (256 * ((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 2 * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100)) *
              ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 20)) := by gcongr
      _ = 3981312 * Cdiv * (a.natAbs : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (((D₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 / ((K₁ : ℝ) * (M₁ : ℝ) ^ 2)) * (X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 20)) *
            (1 / ((g : ℝ) ^ 3 * (d₀ : ℝ))) := by
          field_simp [hK₁_pos.ne', (show (g : ℝ) ≠ 0 by positivity), (show (d₀ : ℝ) ≠ 0 by positivity),
            (show (M₁ : ℝ) ≠ 0 by positivity), hfodd_pos.ne']; ring
      _ ≤ 3981312 * Cdiv * (a.natAbs : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (1024 * (X : ℝ) ^ (-(ε / 20))) * 1 := by gcongr
      _ ≤ (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
          have hC : 3981312 * 1024 * (Cdiv * (a.natAbs : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖) ≤ C_in2 / 4 := by
            dsimp only [C_in2]
            have hnn1 : 0 ≤ 1 + C_tail := by positivity
            have hnn2 : 0 ≤ Cdiv * (a.natAbs : ℝ) := by positivity
            have hnn3 : 0 ≤ Cdiv * (a.natAbs : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ := by positivity
            nlinarith only [hnn1, hnn2, hnn3]
          calc _ = (3981312 * 1024 * (Cdiv * (a.natAbs : ℝ) * ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖)) *
                Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
                (X : ℝ) ^ (-(ε / 20)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg Kw)) (by positivity)) (by positivity)
  -- PART 3: Tail bound (`s1_shifted_kloosterman_smooth_dyadic_decomp`, `X^(-10)` saving!)
  have hTail_bd : ‖case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h‖ ≤
      (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
        (X : ℝ) ^ (-(ε / 20)) := by
    unfold case2BIn2Tail
    have hXeps_inv : ((X : ℝ) ^ (ε / 200))⁻¹ ^ (N_dec - 1) ≤ (X : ℝ) ^ (-(30 : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast _ (N_dec - 1), ← Real.rpow_mul hXpos.le, ← Real.rpow_neg hXpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hX1 ?_
      have hNge : 6000 / ε ≤ ((N_dec - 1 : ℕ) : ℝ) := by
        dsimp only [N_dec]; have h1 : 6000 / ε ≤ (⌈6000 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ⌈6000 / ε⌉₊ ≤ ⌈6000 / ε⌉₊ + 2 - 1 := by omega
        exact h1.trans (by exact_mod_cast h2)
      have hmul : (30 : ℝ) ≤ (ε / 200) * ((N_dec - 1 : ℕ) : ℝ) := by
        calc (30 : ℝ) = (ε / 200) * (6000 / ε) := by field_simp [hε.ne']; norm_num
          _ ≤ (ε / 200) * ((N_dec - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hNge (by positivity)
      linarith only [hmul]
    have hper_g : ∀ g₁ ∈ case2G1Set R₁ g, ∀ g₂ ∈ case2G2Set R₁ g d₀,
        ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  let M := k₁ * (g₂ * q.2.1 * q.2.2)
                  let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                    (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                  let F_j : ℤ → ℂ := fun j =>
                    𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                    kloostermanSum M (j : ZMod M) N'
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    ((∑' j : ℤ, F_j j) - F_j 0 -
                      ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                        dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
                else 0
            else 0‖ ≤
        (6 * (K₁ : ℝ)) * ((case2QOf S_blk g₁ g₂).card : ℝ) * (4 * B ^ 2 * Kw ^ 2) *
          (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ))) := by
      intro g₁ hg₁ g₂ hg₂
      have hJ := hJcut_bds g₂ hg₂
      have hper_q : ∀ k₁ ∈ Finset.Icc 1 (3 * K₁), ∀ q ∈ case2QOf S_blk g₁ g₂,
            ‖if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  let M := k₁ * (g₂ * q.2.1 * q.2.2)
                  let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                    (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                  let F_j : ℤ → ℂ := fun j =>
                    𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                    kloostermanSum M (j : ZMod M) N'
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    ((∑' j : ℤ, F_j j) - F_j 0 -
                      ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                        dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
                else 0
            else 0‖ ≤
            (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
              ((4 * B ^ 2 * Kw ^ 2) * (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) := by
        intro k₁ hk₁ q hq
        have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
          (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
          hScross hq
        by_cases hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
        · rw [dite_eq_left hcop]
          let s := g₂ * q.2.1 * q.2.2
          letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
          have hs_pos : 1 ≤ s := Nat.mul_pos (Nat.mul_pos hqp.2.2.1 hqp.2.2.2.2.2.2.2.2.1) hqp.2.2.2.2.2.2.2.2.2.1
          have hM_pos : 1 ≤ k₁ * (g₂ * q.2.1 * q.2.2) := Nat.mul_pos (Finset.mem_Icc.mp hk₁).1 hs_pos
          by_cases hk_mem : (k₁ : ℝ) / (K₁ : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
          · have hk_hi : (k₁ : ℝ) ≤ (5 / 2 : ℝ) * (K₁ : ℝ) := (div_le_iff₀ hK₁_pos).mp hk_mem.2
            have hs_hi : (s : ℝ) ≤ 16 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) := by
              have h1 := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have h2 := hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              push_cast at h1 h2
              have hg2p : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast hqp.2.2.1
              have hA2_9 : (3 / 2 : ℝ) * A₂ ≤ (9 / 4 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) := by linarith only [hA₂_hi]
              calc (s : ℝ) = ((g₂ : ℝ) * (q.2.1 : ℝ)) * ((g₂ : ℝ) * (q.2.2 : ℝ)) / (g₂ : ℝ) := by
                    dsimp only [s]; push_cast; field_simp [hg2p.ne']
                _ ≤ ((9 / 4 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))) *
                      ((9 / 4 : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))) / (g₂ : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul (h1.trans hA2_9) (h2.trans hA2_9) (by positivity) (by positivity)) hg2p.le
                _ = (81 / 16 : ℝ) * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) := by ring
                _ ≤ 16 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) := by
                    have hnn : 0 ≤ (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by positivity
                    linarith only [hnn]
            have harg_ge : (X : ℝ) ^ (ε / 200) ≤ ((K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ)) * ((2 ^ L_J g₂ : ℕ) : ℝ) := by
              have hM_le : ((f_odd * (k₁ * s) : ℕ) : ℝ) ≤
                  (K₁ : ℝ) * (40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)))) := by
                push_cast
                calc (f_odd : ℝ) * ((k₁ : ℝ) * (s : ℝ))
                    ≤ (f_odd : ℝ) * (((5 / 2 : ℝ) * (K₁ : ℝ)) * (16 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul hk_hi hs_hi (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
                  _ = (K₁ : ℝ) * (40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)))) := by ring
              have hlo : 40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) ≤
                  ((2 ^ L_J g₂ : ℕ) : ℝ) := by push_cast; exact hJ.1
              rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              calc (X : ℝ) ^ (ε / 200) * ((f_odd * (k₁ * s) : ℕ) : ℝ)
                  ≤ (X : ℝ) ^ (ε / 200) * ((K₁ : ℝ) * (40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))))) :=
                    mul_le_mul_of_nonneg_left hM_le (by positivity)
                _ = (K₁ : ℝ) * (40 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200)) := by ring
                _ ≤ (K₁ : ℝ) * ((2 ^ L_J g₂ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
            have hsum_MJ : ((f_odd * (k₁ * s) : ℕ) : ℝ) / (K₁ : ℝ) + ((2 ^ L_J g₂ : ℕ) : ℝ) ≤ 4096 * (X : ℝ) ^ (4 : ℕ) := by
              have hden1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ) := by
                have : 1 ≤ g * g * d₀ * d₀ * g₂ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1 hg1) hd01) hd01) hqp.2.2.1
                exact_mod_cast (by simpa [sq, mul_assoc] using this : 1 ≤ g ^ 2 * d₀ ^ 2 * g₂)
              have hR2_le : (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ 4 * (X : ℝ) ^ (2 : ℕ) :=
                (div_le_self (by positivity) hden1).trans (by
                  calc (R₁ : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le_2X 2
                    _ = 4 * (X : ℝ) ^ (2 : ℕ) := by ring)
              have hfR2_le : (f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ 16 * (X : ℝ) ^ (3 : ℕ) := by
                rw [mul_div_assoc]
                calc (f_odd : ℝ) * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)))
                    ≤ (4 * (X : ℝ)) * (4 * (X : ℝ) ^ (2 : ℕ)) := mul_le_mul hf_le_4X hR2_le (by positivity) (by positivity)
                  _ = 16 * (X : ℝ) ^ (3 : ℕ) := by ring
              have hXe : (X : ℝ) ^ (ε / 200) ≤ (X : ℝ) :=
                (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε_le])).trans_eq (Real.rpow_one _)
              have h1 : ((f_odd * (k₁ * s) : ℕ) : ℝ) / (K₁ : ℝ) ≤ 640 * (X : ℝ) ^ (4 : ℕ) := by
                push_cast
                calc (f_odd : ℝ) * ((k₁ : ℝ) * (s : ℝ)) / (K₁ : ℝ) = (f_odd : ℝ) * ((k₁ : ℝ) / (K₁ : ℝ)) * (s : ℝ) := by ring
                  _ ≤ (4 * (X : ℝ)) * (5 / 2 : ℝ) * (16 * (4 * (X : ℝ) ^ (2 : ℕ))) := by
                      have hs_b := hs_hi.trans (mul_le_mul_of_nonneg_left hR2_le (by norm_num))
                      exact mul_le_mul (mul_le_mul hf_le_4X hk_mem.2 (by positivity) (by positivity)) hs_b (Nat.cast_nonneg _) (by positivity)
                  _ = 640 * (X : ℝ) ^ (3 : ℕ) := by ring
                  _ ≤ 640 * (X : ℝ) ^ (4 : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by decide)) (by norm_num)
              have h2 : ((2 ^ L_J g₂ : ℕ) : ℝ) ≤ 2048 * (X : ℝ) ^ (4 : ℕ) := by
                push_cast
                calc (2 : ℝ) ^ L_J g₂ ≤ 128 * (16 * (X : ℝ) ^ (3 : ℕ)) * (X : ℝ) := hJ.2.1.trans (by gcongr)
                  _ = 2048 * (X : ℝ) ^ (4 : ℕ) := by ring
              linarith only [h1, h2, show (0 : ℝ) ≤ (X : ℝ) ^ (4 : ℕ) by positivity]
            rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
            have hγ1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ ≤ 1 :=
              (mul_le_mul (hγu _ hqp.2.2.2.2.1) (hγu _ hqp.2.2.2.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hphi_n : ‖((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)))‖ =
                ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ)) := by
              rw [norm_mul, dispPhiS_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by positivity), abs_of_nonneg (dispPhi_nonneg _)]
            have hKM_n : ‖(((K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤ (K₁ : ℝ) / ((k₁ * s : ℕ) : ℝ) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (by exact_mod_cast Nat.le_mul_of_pos_left (k₁ * s) hfodd1)
            rw [hphi_n]
            have hh_le : ‖∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                if q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂ then
                  let M := k₁ * (g₂ * q.2.1 * q.2.2)
                  let N' : ZMod M := ((case2BNInt v_f a_eff q h₁ h₂ : ZMod M)) *
                    (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod M)
                  let F_j : ℤ → ℂ := fun j =>
                    𝓕 (dispPhiS : ℝ → ℂ) ((j : ℝ) * (K₁ : ℝ) / ((f_odd * M : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd M (j * (k₁ : ℤ)) *
                    kloostermanSum M (j : ZMod M) N'
                  W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    ((∑' j : ℤ, F_j j) - F_j 0 -
                      ∑ k_j ∈ Finset.range (L_J g₂ + 1), ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                        dyadPart k_j (j : ℝ) * (F_j (j : ℤ) + F_j (-(j : ℤ))))
                else 0‖ ≤
                (4 * B ^ 2 * Kw ^ 2) * (C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ))) := by
              calc _ ≤ ∑ _h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ _h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      (Kw ^ 2 * (C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) :=
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ => by
                      by_cases hne : q.1.2 * q.2.2 * h₁ ≠ q.1.1 * q.2.1 * h₂
                      · rw [ite_eq_left hne, norm_mul, norm_mul, RCLike.norm_conj]
                        have hw2 : ‖W_h (h₁ : ℝ)‖ * ‖W_h (h₂ : ℝ)‖ ≤ Kw ^ 2 := by
                          rw [sq]; exact mul_le_mul (hW0_bd _) (hW0_bd _) (norm_nonneg _) hKw
                        have ht := hTail (K₀ := K₁) (f₁ := f_odd) (M := k₁ * (g₂ * q.2.1 * q.2.2)) (L_J := L_J g₂) hK₁ hfodd1 hM_pos k₁
                          (((case2BNInt v_f a_eff q h₁ h₂ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                            (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ : ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                        have ht2 : C_tail * ((k₁ * s : ℕ) : ℝ) *
                              (((K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ)) * ((2 ^ L_J g₂ : ℕ) : ℝ))⁻¹ ^ (N_dec - 1) *
                              (((f_odd * (k₁ * s) : ℕ) : ℝ) / (K₁ : ℝ) + ((2 ^ L_J g₂ : ℕ) : ℝ)) ≤
                            C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)) := by
                          have hinv : (((K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ)) * ((2 ^ L_J g₂ : ℕ) : ℝ))⁻¹ ^ (N_dec - 1) ≤
                              (X : ℝ) ^ (-(30 : ℝ)) :=
                            (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) harg_ge) (N_dec - 1)).trans hXeps_inv
                          gcongr
                        exact mul_le_mul hw2 (ht.trans ht2) (norm_nonneg _) (sq_nonneg Kw)
                      · rw [ite_eq_right hne, norm_zero]; positivity))
                _ = ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ^ 2 *
                      (Kw ^ 2 * (C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) := by
                    simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ (2 * B) ^ 2 *
                      (Kw ^ 2 * (C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) := by
                    have hbc : ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ 2 * B :=
                      (by rw [Nat.card_Icc]; exact_mod_cast (by omega : ⌊2 * B⌋₊ + 1 - 1 ≤ ⌊2 * B⌋₊) :
                        ((Finset.Icc 1 ⌊2 * B⌋₊).card : ℝ) ≤ (⌊2 * B⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
                    gcongr
                _ = _ := by ring
            have hM_ne : ((k₁ * s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hcop.2.2
            have hnn_p : 0 ≤ (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) := mul_nonneg (by positivity) (dispPhi_nonneg _)
            have hmul1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
                ‖(((K₁ : ℝ) / ((f_odd * (k₁ * s) : ℕ) : ℝ) : ℝ) : ℂ)‖ ≤
                (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ((K₁ : ℝ) / ((k₁ * s : ℕ) : ℝ)) := by
              have h1 : ‖γ_u (g₁ * q.1.1, g₂ * q.2.1)‖ * ‖γ_u (g₁ * q.1.2, g₂ * q.2.2)‖ *
                  (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) ≤
                  (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) :=
                (mul_le_of_le_one_left hnn_p hγ1)
              exact mul_le_mul h1 hKM_n (norm_nonneg _) hnn_p
            calc _ ≤ ((((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) * ((K₁ : ℝ) / ((k₁ * s : ℕ) : ℝ))) *
                  ((4 * B ^ 2 * Kw ^ 2) * (C_tail * ((k₁ * s : ℕ) : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) :=
                  mul_le_mul hmul1 hh_le (norm_nonneg _) (mul_nonneg hnn_p (by positivity))
              _ = (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
                    ((4 * B ^ 2 * Kw ^ 2) * (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) := by
                  field_simp [hM_ne]
          · have h0 : dispPhiS ((k₁ : ℝ) / (K₁ : ℝ)) = 0 := by
              rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hk_mem, Complex.ofReal_zero]
            simp only [h0, mul_zero, zero_mul, norm_zero]
            exact mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (by positivity)
        · rw [dite_eq_right hcop, norm_zero]
          exact mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (by positivity)
      calc _ ≤ ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ _q ∈ case2QOf S_blk g₁ g₂,
              (((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
                ((4 * B ^ 2 * Kw ^ 2) * (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => hper_q k₁ hk₁ q hq))
        _ = (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ((K₁ : ℝ) / (k₁ : ℝ)) * dispPhi ((k₁ : ℝ) / (K₁ : ℝ))) *
              ((case2QOf S_blk g₁ g₂).card : ℝ) *
              ((4 * B ^ 2 * Kw ^ 2) * (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ)))) := by
            symm
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            have h12 := mul_le_mul_of_nonneg_right hsum_k1_wt (Nat.cast_nonneg ((case2QOf S_blk g₁ g₂).card))
            have h123 := mul_le_mul_of_nonneg_right h12
              (by positivity : 0 ≤ (4 * B ^ 2 * Kw ^ 2) * (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ))))
            linarith only [h123]
    have hsum_Q_le : (∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ((case2QOf S_blk g₁ g₂).card : ℝ)) ≤
        5184 * (X : ℝ) ^ (4 : ℕ) := by
      have hsq4 : (∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ) ^ 2)) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ) ^ 2)) ≤ 4 := by
        have h1 : ∑ g₁ ∈ case2G1Set R₁ g, (1 : ℝ) / (g₁ : ℝ) ^ 2 ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le_two _)
        have h2 : ∑ g₂ ∈ case2G2Set R₁ g d₀, (1 : ℝ) / (g₂ : ℝ) ^ 2 ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd _) fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le_two _)
        nlinarith only [h1, h2, Finset.sum_nonneg (s := case2G1Set R₁ g) (f := fun g₁ : ℕ => (1 : ℝ) / (g₁ : ℝ) ^ 2) (fun _ _ => by positivity),
          Finset.sum_nonneg (s := case2G2Set R₁ g d₀) (f := fun g₂ : ℕ => (1 : ℝ) / (g₂ : ℝ) ^ 2) (fun _ _ => by positivity)]
      have hR4 : (R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2) ≤ 16 * (X : ℝ) ^ (4 : ℕ) := by
        have hden : (1 : ℝ) ≤ (g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hg1)) (one_le_pow₀ (by exact_mod_cast hd01))
        exact (div_le_self (by positivity) hden).trans (by
          calc (R₁ : ℝ) ^ 4 ≤ (2 * (X : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le_2X 4
            _ = 16 * (X : ℝ) ^ (4 : ℕ) := by ring)
      calc _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
              81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2 * (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ => hQcard g₁ hg₁ g₂ hg₂
        _ = ((∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ) ^ 2)) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ) ^ 2))) *
              (81 * ((R₁ : ℝ) ^ 4 / ((g : ℝ) ^ 4 * (d₀ : ℝ) ^ 2))) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => by ring
        _ ≤ 4 * (81 * (16 * (X : ℝ) ^ (4 : ℕ))) := by gcongr
        _ = 5184 * (X : ℝ) ^ (4 : ℕ) := by ring
    have hTail_pow : (10 : ℝ) ^ (15 : ℕ) * (X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ)) ≤ (X : ℝ) ^ (-(ε / 20)) := by
      have h1 : (10 : ℝ) ^ (15 : ℕ) * (X : ℝ) ^ (16 : ℕ) ≤ (X : ℝ) ^ (29 : ℕ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by decide : 16 ≤ 18)) (by positivity)).trans hTail_dom
      calc (10 : ℝ) ^ (15 : ℕ) * (X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))
          ≤ (X : ℝ) ^ (29 : ℕ) * (X : ℝ) ^ (-(30 : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (X : ℝ) ^ (-(1 : ℝ)) := by rw [← Real.rpow_natCast _ 29, ← Real.rpow_add hXpos]; congr 1; norm_num
        _ ≤ (X : ℝ) ^ (-(ε / 20)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε, hε_le])
    calc _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
            (6 * (K₁ : ℝ)) * ((case2QOf S_blk g₁ g₂).card : ℝ) * (4 * B ^ 2 * Kw ^ 2) *
              (C_tail * (K₁ : ℝ) * (X : ℝ) ^ (-(30 : ℝ)) * (4096 * (X : ℝ) ^ (4 : ℕ))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₂ hg₂ => hper_g g₁ hg₁ g₂ hg₂))
      _ = (∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀, ((case2QOf S_blk g₁ g₂).card : ℝ)) *
            (98304 * C_tail * Kw ^ 2 * (K₁ : ℝ) ^ 2 * B ^ 2 * (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => by ring
      _ ≤ (5184 * (X : ℝ) ^ (4 : ℕ)) *
            (98304 * C_tail * Kw ^ 2 * (X : ℝ) ^ (2 : ℕ) * (64 * (X : ℝ) ^ (3 : ℕ)) ^ 2 *
              (X : ℝ) ^ (4 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))) := by gcongr
      _ = 2087354105856 * C_tail * Kw ^ 2 * ((X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))) := by ring
      _ ≤ 8 * C_tail * Kw ^ 2 * ((10 : ℝ) ^ (15 : ℕ) * (X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))) := by
          have hnn : 0 ≤ C_tail * Kw ^ 2 * ((X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ))) := by positivity
          have : (2087354105856 : ℝ) ≤ 8 * (10 : ℝ) ^ (15 : ℕ) := by norm_num
          nlinarith only [hnn, this]
      _ ≤ (8 * C_tail) * Kw ^ 2 * (X : ℝ) ^ (-(ε / 20)) := by
          calc 8 * C_tail * Kw ^ 2 * ((10 : ℝ) ^ (15 : ℕ) * (X : ℝ) ^ (16 : ℕ) * (X : ℝ) ^ (-(30 : ℝ)))
              ≤ 8 * C_tail * Kw ^ 2 * (X : ℝ) ^ (-(ε / 20)) := mul_le_mul_of_nonneg_left hTail_pow (by positivity)
            _ = (8 * C_tail) * Kw ^ 2 * (X : ℝ) ^ (-(ε / 20)) := by ring
      _ ≤ (256 * C_tail) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
          calc (8 * C_tail) * Kw ^ 2 * (X : ℝ) ^ (-(ε / 20))
              = (256 * C_tail) * Kw ^ 2 * (1 / 32 : ℝ) * (X : ℝ) ^ (-(ε / 20)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKR4_ge (by positivity)) (by positivity)
      _ ≤ (C_in2 / 4) * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
          have hC : 256 * C_tail ≤ C_in2 / 4 := by
            dsimp only [C_in2]
            have hnn : 0 ≤ 1 + Cdiv * (a.natAbs : ℝ) * (‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ + 1) := by positivity
            linarith only [hnn, hCtail_pos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg Kw)) (by positivity)) (by positivity)
  have hRHS_nn : 0 ≤ C_in2 * Kw ^ 2 * (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
      (X : ℝ) ^ (-(ε / 20)) := by positivity
  change ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h‖ +
    ‖case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h‖ +
    ‖case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h‖ ≤ _
  linarith only [hDiag_bd, hZero_bd, hTail_bd, hRHS_nn]

end
end Bfi47
