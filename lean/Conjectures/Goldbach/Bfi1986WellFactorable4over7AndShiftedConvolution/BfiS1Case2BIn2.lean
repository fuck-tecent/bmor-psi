import Mathlib
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.BfiS1Case2BIn2DiagZeroTail

/-!
Layer 2D Part 5C-2 (`BfiS1Case2BIn2`):
Complete Case 2B (`X^(49/100) ≤ K₁ ≤ 16 X^(1/2)`) inner smoothed square bound `case2B_in2_shell_bound`,
combining `case2B_in2_diag_zero_tail_bound` with the nonzero shell bound (`finset_fiber_bucket`
+ 2-piece `s_base` split + `case2B_in2_nonzero_pos_bound`).
-/

namespace Bfi47

open Finset ArithmeticFunction Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff ComplexConjugate Classical
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable section

set_option maxHeartbeats 1600000 in
/-- Complete Case 2B inner smoothed square bound on a single `(3/2)`-ratio cross-coprime sub-block `S_blk`
for FIXED `f_odd`:
`case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h ≤ C_in2 * Kw^2 * ((K₁^2 * R₁^4 * 2^{v_f}) / (g^3 * d₀ * f_odd)) * X^(-ε/20)`! -/
theorem case2B_in2_shell_bound {a : ℤ} {ε : ℝ}
    (ha : a ≠ 0) (hε : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∃ (C_in2 X₀ : ℝ), 0 < C_in2 ∧ Real.exp 2000 ≤ X₀ ∧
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
          case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h ≤
            C_in2 * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20)) := by
  obtain ⟨C_dzt, X₀_dzt, hCdzt_pos, _, hDzt⟩ := case2B_in2_diag_zero_tail_bound ha hε hε_le
  obtain ⟨C_nz, X₀_nz, hCnz_pos, _, hNz⟩ := case2B_in2_nonzero_pos_bound ha hε hε_le
  obtain ⟨Cdiv, hCdiv_pos, hDiv⟩ := exists_divisors_card_le_rpow (η := ε / 200) (by positivity)
  have ha_pos : 1 ≤ a.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ha)
  obtain ⟨v_a, a_odd, hva_eq, _, haodd1⟩ := nat_factor_two_part ha_pos
  have haodd_le : a_odd ≤ a.natAbs := by
    calc a_odd = 1 * a_odd := (one_mul a_odd).symm
      _ ≤ 2 ^ v_a * a_odd := Nat.mul_le_mul_right a_odd (Nat.one_le_pow v_a 2 (by decide))
      _ = a.natAbs := hva_eq.symm
  let C_in2 : ℝ := 4 * C_dzt + 10240 * C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) + 1
  have hev : ∀ᶠ x : ℝ in atTop,
      X₀_dzt ≤ x ∧ X₀_nz ≤ x ∧ Real.exp 2000 ≤ x ∧
      (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x ∧
      (Real.log x) ^ 3 ≤ x ^ (ε / 5) := by
    have h0 : ∀ᶠ x : ℝ in atTop, X₀_dzt ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop, X₀_nz ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2000 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (1024 * (a.natAbs : ℝ) + 1024) ^ (2 : ℕ) ≤ x := eventually_ge_atTop _
    have h4 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 3 ≤ x ^ (ε / 5) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < ε / 5 by positivity)).bound zero_lt_one
      filter_upwards [ho, eventually_ge_atTop (Real.exp 2000)] with x hx hx2000
      have hlog_pos : 0 < Real.log x := by
        have : 2000 ≤ Real.log x := by rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hx2000
        linarith only [this]
      have hxpos : 0 < x := (Real.exp_pos 2000).trans_le hx2000
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _), one_mul] at hx
      rwa [show (Real.log x) ^ (3 : ℕ) = (Real.log x) ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
    filter_upwards [h0, h1, h2, h3, h4] with x h0 h1 h2 h3 h4 using ⟨h0, h1, h2, h3, h4⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨C_in2, max X₀ (Real.exp 2000), by positivity, le_max_right _ _, ?_⟩
  intro X hX M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ v_f f_odd a_eff A₁ A₂ B Kw S_blk γ_u W_h
    hg1 hg2 hDg hd01 hd0F hd0R hfodd1 hfodd_odd hvf_f haeff_abs hA₁_lo hA₁_hi hA₂_lo hA₂_hi hB1 hB_hi hKw
    hSblk hScross hγu hWh_sm hWh_supp hWh_bd
  obtain ⟨hX_dzt, hX_nz, hX_exp, hX_a, hLog3_le⟩ := hX₀ (X : ℝ) ((le_max_left _ _).trans hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 2000) hX_exp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hX_exp]
  have hlX_2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp 2000]; exact Real.log_le_log (Real.exp_pos 2000) hX_exp
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by positivity
  have hfodd_pos : (0 : ℝ) < (f_odd : ℝ) := by positivity
  have hL₁_pos : (0 : ℝ) < (R₁ : ℝ) / (g : ℝ) := by positivity
  have hL₂_pos : (0 : ℝ) < (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) := by positivity
  have hDR_le_2X : (D₁ : ℝ) * (R₁ : ℝ) ≤ 2 * (X : ℝ) := by
    have h1 : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hD hR
    push_cast at h1 hDR_hi
    exact h1.trans (hDR_hi.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])).trans_eq (Real.rpow_one _)) (by norm_num)))
  have hR_le_2X : (R₁ : ℝ) ≤ 2 * (X : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hD₁ : (1 : ℝ) ≤ (D₁ : ℝ))).trans hDR_le_2X
  have hK_le_X : (K₁ : ℝ) ≤ (X : ℝ) := by
    have h1 : K₁ ≤ M₂ * K₂ := hK.trans (Nat.le_mul_of_pos_left K₂ (by omega : 0 < M₂))
    exact_mod_cast h1.trans hMK_hi
  have hf_le_4X : (f_odd : ℝ) ≤ 4 * (X : ℝ) := by
    have h1 : (f_odd : ℝ) ≤ (2 : ℝ) ^ v_f * (f_odd : ℝ) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    exact (h1.trans (hvf_f.trans (div_le_self (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hD₁ hg1) hd01)))).trans
      (by linarith only [hK_le_X])
  -- Sign decomposition of `a_eff`!
  set s_a : ℤ := if 0 < a_eff then 1 else -1
  have hsa : |s_a| = 1 := by unfold s_a; split_ifs <;> norm_num
  have haeff_ne : a_eff ≠ 0 := fun h0 => by
    have h0' : a_eff.natAbs = 0 := by simp [h0]
    omega
  have haeff_eq : a_eff = s_a * ((2 : ℕ) ^ v_a * a_odd : ℤ) := by
    have hnat : ((a_eff.natAbs : ℕ) : ℤ) = ((2 : ℕ) ^ v_a * a_odd : ℤ) := by
      rw [haeff_abs, hva_eq]; push_cast; rfl
    rw [← hnat]; unfold s_a
    by_cases hpos : 0 < a_eff
    · rw [ite_eq_left hpos, one_mul, Int.natAbs_of_nonneg hpos.le]
    · rw [ite_eq_right hpos, neg_one_mul]; omega
  let L_J (g₂ : ℕ) : ℕ := case2BLJ X R₁ g d₀ f_odd ε g₂
  have hJcut_bds : ∀ g₂ ∈ case2G2Set R₁ g d₀,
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
    have hhi : (2 : ℝ) ^ L_J g₂ ≤ 2 * arg := by
      have hfl1 : 1 ≤ ⌊arg⌋₊ := Nat.le_floor harg_ge1
      have hp := Nat.pow_log_le_self 2 (by omega : ⌊arg⌋₊ ≠ 0)
      have h2 : ((2 ^ L_J g₂ : ℕ) : ℝ) ≤ 2 * (⌊arg⌋₊ : ℝ) := by
        have hp' : 2 ^ L_J g₂ ≤ 2 * ⌊arg⌋₊ := by
          dsimp only [L_J, case2BLJ]; rw [pow_succ']; exact Nat.mul_le_mul_left 2 hp
        exact_mod_cast hp'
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
      have hln2' : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have h2' : (Nat.log 2 ⌊arg⌋₊ : ℝ) ≤ 8 * Real.log (X : ℝ) := by
        nlinarith only [h1, hln2', Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊arg⌋₊)]
      dsimp only [L_J, case2BLJ]; push_cast; linarith only [h2', hlX_2000]
    exact ⟨hhi128, hcard⟩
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
  have hsplit_4 := case2BIn2_eq_four_parts (R₁ := R₁) (g := g) (d₀ := d₀) (v_f := v_f) (L_J := L_J)
    (A₁ := A₁) (A₂ := A₂) (B := B) (γ_u := γ_u) (W_h := W_h)
    hK₁ hfodd1 haodd1 haeff_eq
    (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
    (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
    (fun x hx => (hSblk x hx).2.2.2.2.2.2) hScross
  have hDzt_bd := hDzt X hX_dzt M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
    hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
    hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
    g d₀ v_f f_odd a_eff A₁ A₂ B Kw S_blk γ_u W_h
    hg1 hg2 hDg hd01 hd0F hd0R hfodd1 hfodd_odd hvf_f haeff_abs hA₁_lo hA₁_hi hA₂_lo hA₂_hi hB1 hB_hi hKw
    hSblk hScross hγu hWh_sm hWh_supp hWh_bd
  -- PART 4: Nonzero shells bound via `finset_fiber_bucket` + 2-piece `s_base` split + `case2B_in2_nonzero_pos_bound`!
  have hNz_bd : ‖case2BIn2Nz R₁ g d₀ K₁ v_a v_f f_odd a_odd L_J s_a B S_blk γ_u W_h‖ ≤
      (C_in2 / 4) * Kw ^ 2 *
        (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
        (X : ℝ) ^ (-(ε / 20)) := by
    unfold case2BIn2Nz
    obtain ⟨hWhc_sm, hWhc_id⟩ := star_contDiff_and_iteratedDeriv hWh_sm
    have hWhc_supp : ∀ x ∉ Set.Icc (B / 2) (2 * B), starRingEnd ℂ (W_h x) = 0 := fun x hx => by rw [hWh_supp x hx, (starRingEnd ℂ).map_zero]
    have hWhc_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k (fun y => starRingEnd ℂ (W_h y)) x‖ ≤ Kw * B ^ (-(k : ℤ)) :=
      fun k hk x => by
        change ‖iteratedDeriv k (star ∘ W_h) x‖ ≤ _
        rw [hWhc_id k x]; exact hWh_bd k hk x
    set K_fib : ℕ := ⌊Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50)⌋₊ + 1
    have hKfib_le : (K_fib : ℝ) ≤ 2 * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50) := by
      have h1 : (1 : ℝ) ≤ Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50) := by
        have hCdiv1 : 1 ≤ Cdiv := by have := hDiv 1 le_rfl; simpa using this
        have h64 : (1 : ℝ) ≤ (64 : ℝ) ^ (ε / 100) := Real.one_le_rpow (by norm_num) (by positivity)
        have hXe : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 50) := Real.one_le_rpow hX1 (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCdiv1) h64) hXe
      dsimp only [K_fib]; push_cast
      have hfl := Nat.floor_le (by positivity : 0 ≤ Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50))
      linarith only [hfl, h1]
    have hper_g : ∀ g₁ ∈ case2G1Set R₁ g, ∀ g₂ ∈ case2G2Set R₁ g d₀,
        ∀ k_j ∈ Finset.range (L_J g₂ + 1), ∀ s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          ‖(∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
              if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0) +
          (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
              if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                      starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0)‖ ≤
          4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
              ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
            (X : ℝ) ^ (-(2 * ε / 5)) := by
      intro g₁ hg₁ g₂ hg₂ k_j hkj s_j hsj_m
      set Q := (case2QOf S_blk g₁ g₂).filter (fun q => f_odd.Coprime (g₂ * q.2.1 * q.2.2))
      have hfilt_eq (F_q : ((ℕ × ℕ) × (ℕ × ℕ)) → ℂ)
          (hzero : ∀ q ∈ case2QOf S_blk g₁ g₂, ¬ f_odd.Coprime (g₂ * q.2.1 * q.2.2) → F_q q = 0) :
          ∑ q ∈ case2QOf S_blk g₁ g₂, F_q q = ∑ q ∈ Q, F_q q :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot =>
          hzero q hq fun hc => hnot (Finset.mem_filter.mpr ⟨hq, hc⟩)).symm
      have hrew_Q1 : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) =
          ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ Q,
            if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0 := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [hfilt_eq _ (fun q _ hnc => dite_eq_right fun h => hnc (Nat.coprime_mul_iff_right.mp h.1).2)]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfs : f_odd.Coprime (g₂ * q.2.1 * q.2.2) := (Finset.mem_filter.mp hq).2
        by_cases hc : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
        · rw [dite_eq_left ⟨hc.1.mul_right hfs, hc.2⟩, dite_eq_left hc]
        · rw [dite_eq_right (fun h => hc ⟨(Nat.coprime_mul_iff_right.mp h.1).1, h.2⟩), dite_eq_right hc]
      have hrew_Q2 : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ case2QOf S_blk g₁ g₂,
            if hcop : f_odd.Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) =
          ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ Q,
            if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0 := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [hfilt_eq _ (fun q _ hnc => dite_eq_right fun h => hnc (Nat.coprime_mul_iff_right.mp h.1).2)]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hfs : f_odd.Coprime (g₂ * q.2.1 * q.2.2) := (Finset.mem_filter.mp hq).2
        by_cases hc : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
            k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0
        · rw [dite_eq_left ⟨hc.1.mul_right hfs, hc.2⟩, dite_eq_left hc]
        · rw [dite_eq_right (fun h => hc ⟨(Nat.coprime_mul_iff_right.mp h.1).1, h.2⟩), dite_eq_right hc]
      rw [hrew_Q1, hrew_Q2]
      by_cases hne : Q.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        have hq₀' := (Finset.mem_filter.mp hq₀).1
        have hqp₀ := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
          (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
          hScross hq₀'
        have hgb₀ := case2_box_geom_bounds hL₁_pos hL₂_pos hA₁_lo hA₁_hi hA₂_lo hA₂_hi
          hqp₀.1 hqp₀.2.2.1 hqp₀.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.2.1
          hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        set U₀ : ℕ := max 1 ⌊(A₁ * A₂) / ((g₁ : ℝ) * (g₂ : ℝ))⌋₊
        set R₀ : ℝ := max (g₁ : ℝ) (A₁ ^ 2 / (g₁ : ℝ))
        set S₀_base : ℝ := max (g₂ : ℝ) (A₂ ^ 2 / (g₂ : ℝ))
        have hg1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hg₁).1
        have hg2I := Finset.mem_Icc.mp (Finset.mem_filter.mp hg₂).1
        have hg1R : (g₁ : ℝ) ≤ 2 * (R₁ : ℝ) / (g : ℝ) :=
          (by exact_mod_cast hg1I.2 : (g₁ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / (g : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hg2R : (g₂ : ℝ) ≤ 2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)) :=
          (by exact_mod_cast hg2I.2 : (g₂ : ℝ) ≤ (⌊2 * (R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
        have hU_lo' : (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) ≤ (U₀ : ℝ) := by
          have h1 := hgb₀.2.2.2.2.2.1
          rwa [show ((R₁ : ℝ) / (g : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))) / (16 * (g₁ : ℝ) * (g₂ : ℝ)) =
            (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) by ring] at h1
        have hU_hi' : (U₀ : ℝ) ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) := by
          have h1 := hgb₀.2.2.2.2.2.2.1
          rwa [show 16 * ((R₁ : ℝ) / (g : ℝ) * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ)))) / ((g₁ : ℝ) * (g₂ : ℝ)) =
            16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ)) by ring] at h1
        have hR₀_lo' : (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (g₁ : ℝ)) ≤ R₀ := by
          have h1 := hgb₀.2.2.2.2.2.2.2.2.2.2.1
          rwa [show ((R₁ : ℝ) / (g : ℝ)) ^ 2 / (16 * (g₁ : ℝ)) = (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (g₁ : ℝ)) by ring] at h1
        have hR₀_hi' : R₀ ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (g₁ : ℝ)) := by
          have h1 := hgb₀.2.2.2.2.2.2.2.2.2.2.2.1
          rwa [show 16 * ((R₁ : ℝ) / (g : ℝ)) ^ 2 / (g₁ : ℝ) = 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (g₁ : ℝ)) by ring] at h1
        have hS₀_lo' : (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) ≤ S₀_base := by
          have h1 := hgb₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rwa [show ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) ^ 2 / (16 * (g₂ : ℝ)) =
            (R₁ : ℝ) ^ 2 / (16 * (g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) by ring] at h1
        have hS₀_hi' : S₀_base ≤ 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) := by
          have h1 := hgb₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rwa [show 16 * ((R₁ : ℝ) / ((g : ℝ) * (d₀ : ℝ))) ^ 2 / (g₂ : ℝ) =
            16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ)) by ring] at h1
        have hkj_le : (2 : ℝ) ^ k_j ≤ 128 * ((f_odd : ℝ) * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) ^ 2 * (g₂ : ℝ))) * (X : ℝ) ^ (ε / 200) :=
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkj))).trans
            (hJcut_bds g₂ hg₂).1
        have hsj : |s_j| = 1 := by
          rcases Finset.mem_insert.mp hsj_m with rfl | h2
          · norm_num
          · rw [Finset.mem_singleton.mp h2]; norm_num
        let π (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ := (q.1.2 * q.2.2, q.1.1 * q.2.1)
        have hQ_pos : ∀ q ∈ Q, 1 ≤ q.1.1 ∧ 1 ≤ q.1.2 ∧ 1 ≤ q.2.1 ∧ 1 ≤ q.2.2 := fun q hq => by
          have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
            (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
            hScross (Finset.mem_filter.mp hq).1
          exact ⟨hqp.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.2.2.1⟩
        have hfib_le : ∀ b : ℕ × ℕ, (Q.filter (fun q => π q = b)).card ≤ K_fib := by
          intro b
          by_cases hfb : (Q.filter (fun q => π q = b)).Nonempty
          · obtain ⟨q₁, hq₁⟩ := hfb
            obtain ⟨hq₁Q, hq₁b⟩ := Finset.mem_filter.mp hq₁
            have hqp₁ := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
              (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
              hScross (Finset.mem_filter.mp hq₁Q).1
            have hgb₁ := case2_box_geom_bounds hL₁_pos hL₂_pos hA₁_lo hA₁_hi hA₂_lo hA₂_hi
              hqp₁.1 hqp₁.2.2.1 hqp₁.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.2.1
              hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hb1_eq : q₁.1.2 * q₁.2.2 = b.1 := congrArg Prod.fst hq₁b
            have hb2_eq : q₁.1.1 * q₁.2.1 = b.2 := congrArg Prod.snd hq₁b
            have hb1_pos : 1 ≤ b.1 := hb1_eq ▸ hgb₁.1.trans hgb₁.2.1
            have hb2_pos : 1 ≤ b.2 := hb2_eq ▸ hgb₁.1.trans hgb₁.2.2.2.1
            have h4U_le : (4 * U₀ : ℝ) ≤ 64 * (X : ℝ) ^ (2 : ℕ) := by
              have hden : (1 : ℝ) ≤ (g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ) := by
                have : 1 ≤ g * g * d₀ * g₁ * g₂ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1 hg1) hd01) hqp₀.1) hqp₀.2.2.1
                exact_mod_cast (by simpa [sq, mul_assoc] using this : 1 ≤ g ^ 2 * d₀ * g₁ * g₂)
              have hR_leX : (R₁ : ℝ) ≤ (X : ℝ) := by
                have h1r : ((D₁ * R₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) :=
                  (by exact_mod_cast Nat.mul_le_mul hD hR : ((D₁ * R₁ : ℕ) : ℝ) ≤ ((D₂ * R₂ : ℕ) : ℝ)).trans hDR_hi
                have h2r : 2 * (X : ℝ) ^ ((4 : ℝ) / 7 - ε) ≤ (X : ℝ) := by
                  refine rpow_le_of_log_le (by positivity) hXpos ?_
                  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos]
                  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
                  have hεlX : 0 ≤ ε * Real.log (X : ℝ) := by positivity
                  linarith only [hlog2, hlX_2000, hεlX]
                exact (by exact_mod_cast Nat.le_mul_of_pos_left R₁ hD₁ : (R₁ : ℝ) ≤ ((D₁ * R₁ : ℕ) : ℝ)).trans (h1r.trans h2r)
              have hU_le16 : (U₀ : ℝ) ≤ 16 * (X : ℝ) ^ (2 : ℕ) :=
                hU_hi'.trans (by
                  calc 16 * (R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))
                      = 16 * ((R₁ : ℝ) ^ 2 / ((g : ℝ) ^ 2 * (d₀ : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) := by ring
                    _ ≤ 16 * (R₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) (by norm_num)
                    _ ≤ 16 * (X : ℝ) ^ (2 : ℕ) := by gcongr)
              linarith only [hU_le16]
            have hb1_le : (b.1 : ℝ) ≤ 64 * (X : ℝ) ^ (2 : ℕ) := by
              have h1u : b.1 ≤ 4 * U₀ := hb1_eq ▸ hgb₁.2.2.1
              exact (by exact_mod_cast h1u : (b.1 : ℝ) ≤ 4 * (U₀ : ℝ)).trans h4U_le
            have hb2_le : (b.2 : ℝ) ≤ 64 * (X : ℝ) ^ (2 : ℕ) := by
              have h2u : b.2 ≤ 4 * U₀ := hb2_eq ▸ hgb₁.2.2.2.2.1
              exact (by exact_mod_cast h2u : (b.2 : ℝ) ≤ 4 * (U₀ : ℝ)).trans h4U_le
            have hd_bd : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 64 * (X : ℝ) ^ (2 : ℕ) →
                (n.divisors.card : ℝ) ≤ Cdiv * (64 : ℝ) ^ (ε / 200) * (X : ℝ) ^ (ε / 100) := fun n hn1 hnle => by
              calc (n.divisors.card : ℝ) ≤ Cdiv * (n : ℝ) ^ (ε / 200) := hDiv n hn1
                _ ≤ Cdiv * (64 * (X : ℝ) ^ (2 : ℕ)) ^ (ε / 200) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnle (by positivity)) hCdiv_pos.le
                _ = Cdiv * (64 : ℝ) ^ (ε / 200) * (X : ℝ) ^ (ε / 100) := by
                    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 2,
                      ← Real.rpow_mul hXpos.le, ← mul_assoc]; congr 2; push_cast; ring
            have hcardR : (((Q.filter (fun q => π q = b)).card : ℕ) : ℝ) ≤
                Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50) := by
              have h1 := case2_prod_fiber_card_le Q hQ_pos b
              calc ((Q.filter (fun q => π q = b)).card : ℝ)
                  ≤ (b.1.divisors.card : ℝ) * (b.2.divisors.card : ℝ) := by exact_mod_cast h1
                _ ≤ (Cdiv * (64 : ℝ) ^ (ε / 200) * (X : ℝ) ^ (ε / 100)) *
                      (Cdiv * (64 : ℝ) ^ (ε / 200) * (X : ℝ) ^ (ε / 100)) :=
                    mul_le_mul (hd_bd b.1 hb1_pos hb1_le) (hd_bd b.2 hb2_pos hb2_le) (Nat.cast_nonneg _) (by positivity)
                _ = Cdiv ^ 2 * ((64 : ℝ) ^ (ε / 200) * (64 : ℝ) ^ (ε / 200)) *
                      ((X : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 100)) := by ring
                _ = Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50) := by
                    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 64), ← Real.rpow_add hXpos]
                    congr 2 <;> ring
            exact (Nat.le_floor hcardR).trans (Nat.le_succ _)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hfb, Finset.card_empty]; exact Nat.zero_le _
        obtain ⟨F_b, hFb_sub, hFb_inj, hFb_sum⟩ := finset_fiber_bucket Q π K_fib hfib_le
        have hbucket_bd : ∀ i : Fin K_fib,
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
              if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0‖ ≤
            2 * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5)) ∧
            ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
              if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                      starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0‖ ≤
            2 * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5)) := by
          intro i
          let Pairs_i := (F_b i).image π
          let q_inv (p : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
            if h : ∃ q ∈ F_b i, π q = p then Classical.choose h else ((1, 1), (1, 1))
          have hqinv_mem : ∀ p ∈ Pairs_i, q_inv p ∈ F_b i ∧ π (q_inv p) = p := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            have hex : ∃ q' ∈ F_b i, π q' = π q := ⟨q, hq, rfl⟩
            dsimp only [q_inv]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
          have hqinv_π : ∀ q ∈ F_b i, q_inv (π q) = q := fun q hq => by
            have hspec := hqinv_mem (π q) (Finset.mem_image_of_mem π hq)
            exact hFb_inj i hspec.1 hq hspec.2
          let r_f (p : ℕ × ℕ) : ℕ := g₁ * (q_inv p).1.1 * (q_inv p).1.2
          let s_base (p : ℕ × ℕ) : ℕ := g₂ * (q_inv p).2.1 * (q_inv p).2.2
          let w_p (p : ℕ × ℕ) : ℂ := γ_u (g₁ * (q_inv p).1.1, g₂ * (q_inv p).2.1) *
            starRingEnd ℂ (γ_u (g₁ * (q_inv p).1.2, g₂ * (q_inv p).2.2))
          have hP_props : ∀ p ∈ Pairs_i,
              U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
              Odd (r_f p) ∧ Odd (s_base p) ∧ (r_f p).Coprime (s_base p) ∧ f_odd.Coprime (s_base p) ∧
              r_f p * s_base p = (g₁ * g₂) * p.1 * p.2 ∧
              R₀ ≤ (r_f p : ℝ) ∧ (r_f p : ℝ) ≤ 16 * R₀ ∧
              S₀_base ≤ (s_base p : ℝ) ∧ (s_base p : ℝ) ≤ (9 / 4 : ℝ) * S₀_base ∧
              ‖w_p p‖ ≤ 1 := by
            intro p hp
            obtain ⟨hqm, hπeq⟩ := hqinv_mem p hp
            have hqQ := hFb_sub i hqm
            obtain ⟨hqQ', hfs⟩ := Finset.mem_filter.mp hqQ
            have hqp := case2QOf_props (R₁ := R₁) (g := g) (d₀ := d₀) (fun x hx => ⟨(hSblk x hx).1, (hSblk x hx).2.1⟩)
              (fun x hx => ⟨(hSblk x hx).2.2.1, (hSblk x hx).2.2.2.1, (hSblk x hx).2.2.2.2.1, (hSblk x hx).2.2.2.2.2.1⟩)
              hScross hqQ'
            have hgb := case2_box_geom_bounds hL₁_pos hL₂_pos hA₁_lo hA₁_hi hA₂_lo hA₂_hi
              hqp.1 hqp.2.2.1 hqp.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hst := case2_box_s_base_tight (lt_of_lt_of_le hL₂_pos hA₂_lo) hqp.2.2.1
              hqp.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hp1 : p.1 = (q_inv p).1.2 * (q_inv p).2.2 := (congrArg Prod.fst hπeq).symm
            have hp2 : p.2 = (q_inv p).1.1 * (q_inv p).2.1 := (congrArg Prod.snd hπeq).symm
            refine ⟨hp1 ▸ hgb.2.1, hp1 ▸ hgb.2.2.1, hp2 ▸ hgb.2.2.2.1, hp2 ▸ hgb.2.2.2.2.1,
              hp1 ▸ hp2 ▸ hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hqp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hfs,
              by dsimp only [r_f, s_base]; rw [hp1, hp2]; ring,
              hgb.2.2.2.2.2.2.2.2.1, hgb.2.2.2.2.2.2.2.2.2.1, hst.1, hst.2, ?_⟩
            dsimp only [w_p]; rw [norm_mul, RCLike.norm_conj]
            exact (mul_le_mul (hγu _ hqp.2.2.2.2.1) (hγu _ hqp.2.2.2.2.2.1) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          let P0 := Pairs_i.filter (fun p => (s_base p : ℝ) ≤ (3 / 2 : ℝ) * S₀_base)
          let P1 := Pairs_i.filter (fun p => (3 / 2 : ℝ) * S₀_base < (s_base p : ℝ))
          have hP_split : ∀ f : ℕ × ℕ → ℂ, ∑ p ∈ Pairs_i, f p = ∑ p ∈ P0, f p + ∑ p ∈ P1, f p := fun f => by
            have hd : Disjoint P0 P1 := Finset.disjoint_left.mpr fun p h0 h1 => by
              have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; linarith
            have hu : P0 ∪ P1 = Pairs_i := by
              ext p; simp only [P0, P1, Finset.mem_union, Finset.mem_filter]; constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h; by_cases hc : (s_base p : ℝ) ≤ (3 / 2 : ℝ) * S₀_base
                · exact Or.inl ⟨h, hc⟩
                · push Not at hc; exact Or.inr ⟨h, hc⟩
            rw [← hu, Finset.sum_union hd]
          have hpiece_bd : ∀ (P_sub : Finset (ℕ × ℕ)) (r_sub s_sub : ℕ × ℕ → ℕ) (w_sub : ℕ × ℕ → ℂ) (S_ref : ℝ),
              S₀_base ≤ S_ref → S_ref ≤ 2 * S₀_base →
              (∀ p ∈ P_sub,
                U₀ ≤ p.1 ∧ p.1 ≤ 4 * U₀ ∧ U₀ ≤ p.2 ∧ p.2 ≤ 4 * U₀ ∧ p.1.Coprime p.2 ∧
                Odd (r_sub p) ∧ Odd (s_sub p) ∧ (r_sub p).Coprime (s_sub p) ∧ f_odd.Coprime (s_sub p) ∧
                r_sub p * s_sub p = (g₁ * g₂) * p.1 * p.2 ∧
                R₀ ≤ (r_sub p : ℝ) ∧ (r_sub p : ℝ) ≤ 16 * R₀ ∧
                S_ref ≤ (s_sub p : ℝ) ∧ (s_sub p : ℝ) ≤ (3 / 2 : ℝ) * S_ref) →
              (∀ p ∈ P_sub, ‖w_sub p‖ ≤ 1) →
              ∀ (s_a' : ℤ) (W₁ W₂ : ℝ → ℂ),
                |s_a'| = 1 →
                ContDiff ℝ 4 W₁ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₁ x = 0) →
                (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₁ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
                ContDiff ℝ 4 W₂ → (∀ x ∉ Set.Icc (B / 2) (2 * B), W₂ x = 0) →
                (∀ k ≤ 4, ∀ x, ‖iteratedDeriv k W₂ x‖ ≤ Kw * B ^ (-(k : ℤ))) →
                ‖∑ k₁ ∈ Finset.Icc 1 (3 * K₁),
                  ∑ p ∈ P_sub,
                    if hcop : f_odd.Coprime k₁ ∧ (r_sub p).Coprime (k₁ * s_sub p) ∧ k₁ * s_sub p ≠ 0 then
                      letI : NeZero (k₁ * s_sub p) := ⟨hcop.2.2⟩
                      w_sub p *
                      ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                      (((K₁ : ℝ) / ((f_odd * (k₁ * s_sub p) : ℕ) : ℝ) : ℝ) : ℂ) *
                      ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                        𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_sub p) : ℕ) : ℝ)) *
                        s1InvPhaseBfi f_odd (k₁ * s_sub p) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                        dyadPart k_j (j : ℝ) *
                        ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                          if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                            W₁ (h₁ : ℝ) * W₂ (h₂ : ℝ) *
                            kloostermanSum (k₁ * s_sub p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_sub p))
                              ((((s_a' * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                  ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_sub p))) *
                                (↑(ZMod.unitOfCoprime (r_sub p) hcop.2.1)⁻¹ : ZMod (k₁ * s_sub p)))
                          else 0
                    else 0‖ ≤
                C_nz * Kw ^ 2 *
                  (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                    ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
                  (X : ℝ) ^ (-(2 * ε / 5)) := by
            intro P_sub r_sub s_sub w_sub S_ref hSr_lo hSr_hi hPprops hWprops s_a' W₁ W₂ hsa' hW1s hW1u hW1b hW2s hW2u hW2b
            exact hNz X hX_nz M₁ M₂ K₁ K₂ D₁ D₂ R₁ R₂
              hM₁ hM hM₂ hK₁ hK hK₂ hK_lo hK_hi hMK_lo hMK_hi
              hD₁ hD hD₂ hR₁ hR hR₂ hD_hi hR_hi hDR_lo hDR_hi
              g d₀ g₁ g₂ f_odd v_a v_f a_odd U₀ k_j s_a' s_j
              hg1 hg2 hDg hd01 hd0F hd0R hqp₀.1 hqp₀.2.1 hg1R hqp₀.2.2.1 hqp₀.2.2.2.1 hg2R
              hfodd1 hfodd_odd hvf_f haodd1 haodd_le hva_eq.symm hsa' hsj hgb₀.1 hU_lo' hU_hi'
              R₀ S₀_base S_ref B Kw
              hgb₀.2.2.2.2.2.2.2.1 hR₀_lo' hR₀_hi' hgb₀.2.2.2.2.2.2.2.2.2.2.2.2.1 hS₀_lo' hS₀_hi'
              hSr_lo hSr_hi hB1 hB_hi hkj_le hKw
              P_sub r_sub s_sub hPprops w_sub hWprops
              W₁ W₂ hW1s hW1u hW1b hW2s hW2u hW2b
          have hP0_rng : ∀ p ∈ P0, S₀_base ≤ (s_base p : ℝ) ∧ (s_base p : ℝ) ≤ (3 / 2 : ℝ) * S₀_base := fun p hp =>
            ⟨(hP_props p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2.2.2.2.1, (Finset.mem_filter.mp hp).2⟩
          have hP1_rng : ∀ p ∈ P1, (3 / 2 : ℝ) * S₀_base ≤ (s_base p : ℝ) ∧
              (s_base p : ℝ) ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) * S₀_base) := fun p hp =>
            ⟨(Finset.mem_filter.mp hp).2.le,
              (hP_props p (Finset.mem_filter.mp hp).1).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans_eq (by ring)⟩
          have hS0_ge : 0 < S₀_base := by linarith only [hgb₀.2.2.2.2.2.2.2.2.2.2.2.2.1]
          constructor
          · have hrew_pos :
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
                  if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                      k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                    letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                    (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                    ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                          W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                          kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                            ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                            ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                                  ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                              (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                                ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                        else 0
                  else 0) =
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ p ∈ P0,
                  if hcop : f_odd.Coprime k₁ ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
                    letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
                    w_p p * ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * s_base p) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_base p) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * s_base p) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                          W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                          kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                            ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                              (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                        else 0
                  else 0) +
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ p ∈ P1,
                  if hcop : f_odd.Coprime k₁ ∧ (r_f p).Coprime (k₁ * s_base p) ∧ k₁ * s_base p ≠ 0 then
                    letI : NeZero (k₁ * s_base p) := ⟨hcop.2.2⟩
                    w_p p * ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * s_base p) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_base p) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * s_base p) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                          W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                          kloostermanSum (k₁ * s_base p) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p))
                            ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p))) *
                              (↑(ZMod.unitOfCoprime (r_f p) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p)))
                        else 0
                  else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [← hP_split]; dsimp only [Pairs_i]; rw [Finset.sum_image (hFb_inj i)]
              refine Finset.sum_congr rfl fun q hq => ?_
              have heq := hqinv_π q hq
              let G : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q' =>
                if hcop : f_odd.Coprime k₁ ∧ (g₁ * q'.1.1 * q'.1.2).Coprime (k₁ * (g₂ * q'.2.1 * q'.2.2)) ∧
                    k₁ * (g₂ * q'.2.1 * q'.2.2) ≠ 0 then
                  letI : NeZero (k₁ * (g₂ * q'.2.1 * q'.2.2)) := ⟨hcop.2.2⟩
                  (γ_u (g₁ * q'.1.1, g₂ * q'.2.1) * starRingEnd ℂ (γ_u (g₁ * q'.1.2, g₂ * q'.2.2))) *
                  ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                  (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q'.2.1 * q'.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q'.2.1 * q'.2.2)) : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd (k₁ * (g₂ * q'.2.1 * q'.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                        W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                        kloostermanSum (k₁ * (g₂ * q'.2.1 * q'.2.2))
                          ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2)))
                          ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                              ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                                ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2)))) *
                            (↑(ZMod.unitOfCoprime (g₁ * q'.1.1 * q'.1.2) hcop.2.1)⁻¹ :
                              ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2))))
                      else 0
                else 0
              exact congrArg G heq.symm
            rw [hrew_pos]
            have h0 := hpiece_bd P0 r_f s_base w_p S₀_base le_rfl (by linarith only [hS0_ge])
              (fun p hp => by
                have hpr := hP_props p (Finset.filter_subset _ _ hp); have hsr := hP0_rng p hp
                exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.2.1, hsr.1, hsr.2⟩)
              (fun p hp => (hP_props p (Finset.filter_subset _ _ hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              s_a W_h (fun y => starRingEnd ℂ (W_h y)) hsa hWh_sm hWh_supp hWh_bd hWhc_sm hWhc_supp hWhc_bd
            have h1 := hpiece_bd P1 r_f s_base w_p ((3 / 2 : ℝ) * S₀_base) (by linarith only [hS0_ge]) (by linarith only [hS0_ge])
              (fun p hp => by
                have hpr := hP_props p (Finset.filter_subset _ _ hp); have hsr := hP1_rng p hp
                exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1, hpr.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.2.1, hsr.1, hsr.2⟩)
              (fun p hp => (hP_props p (Finset.filter_subset _ _ hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              s_a W_h (fun y => starRingEnd ℂ (W_h y)) hsa hWh_sm hWh_supp hWh_bd hWhc_sm hWhc_supp hWhc_bd
            exact (norm_add_le _ _).trans (by linarith only [h0, h1])
          · have hrew_neg :
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
                  if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                      k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                    letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                    (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                    ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                          starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                          kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                            ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                            ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                                  ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                              (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                                ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                        else 0
                  else 0) =
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ p ∈ P0.image Prod.swap,
                  if hcop : f_odd.Coprime k₁ ∧ (r_f p.swap).Coprime (k₁ * s_base p.swap) ∧ k₁ * s_base p.swap ≠ 0 then
                    letI : NeZero (k₁ * s_base p.swap) := ⟨hcop.2.2⟩
                    w_p p.swap * ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * s_base p.swap) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_base p.swap) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * s_base p.swap) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                          starRingEnd ℂ (W_h (h₁ : ℝ)) * W_h (h₂ : ℝ) *
                          kloostermanSum (k₁ * s_base p.swap) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p.swap))
                            ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p.swap))) *
                              (↑(ZMod.unitOfCoprime (r_f p.swap) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p.swap)))
                        else 0
                  else 0) +
                (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ p ∈ P1.image Prod.swap,
                  if hcop : f_odd.Coprime k₁ ∧ (r_f p.swap).Coprime (k₁ * s_base p.swap) ∧ k₁ * s_base p.swap ≠ 0 then
                    letI : NeZero (k₁ * s_base p.swap) := ⟨hcop.2.2⟩
                    w_p p.swap * ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                    (((K₁ : ℝ) / ((f_odd * (k₁ * s_base p.swap) : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                      𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_base p.swap) : ℕ) : ℝ)) *
                      s1InvPhaseBfi f_odd (k₁ * s_base p.swap) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                      dyadPart k_j (j : ℝ) *
                      ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                        if a_odd * p.1 * h₁ > a_odd * p.2 * h₂ then
                          starRingEnd ℂ (W_h (h₁ : ℝ)) * W_h (h₂ : ℝ) *
                          kloostermanSum (k₁ * s_base p.swap) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base p.swap))
                            ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                                ((a_odd * p.1 * h₁ - a_odd * p.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base p.swap))) *
                              (↑(ZMod.unitOfCoprime (r_f p.swap) hcop.2.1)⁻¹ : ZMod (k₁ * s_base p.swap)))
                        else 0
                  else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h),
                  Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), ← hP_split]
              dsimp only [Pairs_i]; rw [Finset.sum_image (hFb_inj i)]
              refine Finset.sum_congr rfl fun q hq => ?_
              have heq := hqinv_π q hq
              let G : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun q' =>
                if hcop : f_odd.Coprime k₁ ∧ (g₁ * q'.1.1 * q'.1.2).Coprime (k₁ * (g₂ * q'.2.1 * q'.2.2)) ∧
                    k₁ * (g₂ * q'.2.1 * q'.2.2) ≠ 0 then
                  letI : NeZero (k₁ * (g₂ * q'.2.1 * q'.2.2)) := ⟨hcop.2.2⟩
                  (γ_u (g₁ * q'.1.1, g₂ * q'.2.1) * starRingEnd ℂ (γ_u (g₁ * q'.1.2, g₂ * q'.2.2))) *
                  ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                  (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q'.2.1 * q'.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q'.2.1 * q'.2.2)) : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd (k₁ * (g₂ * q'.2.1 * q'.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * (q.1.1 * q.2.1) * h₁ > a_odd * (q.1.2 * q.2.2) * h₂ then
                        starRingEnd ℂ (W_h (h₁ : ℝ)) * W_h (h₂ : ℝ) *
                        kloostermanSum (k₁ * (g₂ * q'.2.1 * q'.2.2))
                          ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2)))
                          ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                              ((a_odd * (q.1.1 * q.2.1) * h₁ - a_odd * (q.1.2 * q.2.2) * h₂ : ℕ) : ℤ) : ℤ) :
                                ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2)))) *
                            (↑(ZMod.unitOfCoprime (g₁ * q'.1.1 * q'.1.2) hcop.2.1)⁻¹ :
                              ZMod (k₁ * (g₂ * q'.2.1 * q'.2.2))))
                      else 0
                else 0
              have hcomm : (if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                    k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                  letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                  (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                  ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                  (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                        starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                        kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                          ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                          ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                              ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                                ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                            (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                      else 0
                else 0) = G q := by
                dsimp only [G]; split_ifs
                · congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1; exact Finset.sum_comm
                · rfl
              have heq_rhs : G (q_inv (π q)) = (if hcop : f_odd.Coprime k₁ ∧
                    (r_f (π q).swap.swap).Coprime (k₁ * s_base (π q).swap.swap) ∧
                    k₁ * s_base (π q).swap.swap ≠ 0 then
                  letI : NeZero (k₁ * s_base (π q).swap.swap) := ⟨hcop.2.2⟩
                  w_p (π q).swap.swap * ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                  (((K₁ : ℝ) / ((f_odd * (k₁ * s_base (π q).swap.swap) : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                    𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * s_base (π q).swap.swap) : ℕ) : ℝ)) *
                    s1InvPhaseBfi f_odd (k₁ * s_base (π q).swap.swap) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                    dyadPart k_j (j : ℝ) *
                    ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                      if a_odd * (π q).swap.1 * h₁ > a_odd * (π q).swap.2 * h₂ then
                        starRingEnd ℂ (W_h (h₁ : ℝ)) * W_h (h₂ : ℝ) *
                        kloostermanSum (k₁ * s_base (π q).swap.swap) ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * s_base (π q).swap.swap))
                          ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                              ((a_odd * (π q).swap.1 * h₁ - a_odd * (π q).swap.2 * h₂ : ℕ) : ℤ) : ℤ) : ZMod (k₁ * s_base (π q).swap.swap))) *
                            (↑(ZMod.unitOfCoprime (r_f (π q).swap.swap) hcop.2.1)⁻¹ : ZMod (k₁ * s_base (π q).swap.swap)))
                      else 0
                else 0) := rfl
              exact hcomm.trans ((congrArg G heq.symm).trans heq_rhs)
            rw [hrew_neg]
            have hsa_neg : |-s_a| = 1 := by rw [abs_neg]; exact hsa
            have h0 := hpiece_bd (P0.image Prod.swap) (fun p => r_f p.swap) (fun p => s_base p.swap) (fun p => w_p p.swap)
              S₀_base le_rfl (by linarith only [hS0_ge])
              (fun p hp => by
                obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
                simp only [Prod.swap_swap]
                have hpr := hP_props p0 (Finset.filter_subset _ _ hp0); have hsr := hP0_rng p0 hp0
                exact ⟨hpr.2.2.1, hpr.2.2.2.1, hpr.1, hpr.2.1, hpr.2.2.2.2.1.symm, hpr.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1,
                  by rw [hpr.2.2.2.2.2.2.2.2.2.1]; simp only [Prod.fst_swap, Prod.snd_swap]; ring,
                  hpr.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.2.1, hsr.1, hsr.2⟩)
              (fun p hp => by
                obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp; simp only [Prod.swap_swap]
                exact (hP_props p0 (Finset.filter_subset _ _ hp0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              (-s_a) (fun y => starRingEnd ℂ (W_h y)) W_h hsa_neg hWhc_sm hWhc_supp hWhc_bd hWh_sm hWh_supp hWh_bd
            have h1 := hpiece_bd (P1.image Prod.swap) (fun p => r_f p.swap) (fun p => s_base p.swap) (fun p => w_p p.swap)
              ((3 / 2 : ℝ) * S₀_base) (by linarith only [hS0_ge]) (by linarith only [hS0_ge])
              (fun p hp => by
                obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
                simp only [Prod.swap_swap]
                have hpr := hP_props p0 (Finset.filter_subset _ _ hp0); have hsr := hP1_rng p0 hp0
                exact ⟨hpr.2.2.1, hpr.2.2.2.1, hpr.1, hpr.2.1, hpr.2.2.2.2.1.symm, hpr.2.2.2.2.2.1,
                  hpr.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.1,
                  by rw [hpr.2.2.2.2.2.2.2.2.2.1]; simp only [Prod.fst_swap, Prod.snd_swap]; ring,
                  hpr.2.2.2.2.2.2.2.2.2.2.1, hpr.2.2.2.2.2.2.2.2.2.2.2.1, hsr.1, hsr.2⟩)
              (fun p hp => by
                obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp; simp only [Prod.swap_swap]
                exact (hP_props p0 (Finset.filter_subset _ _ hp0)).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
              (-s_a) (fun y => starRingEnd ℂ (W_h y)) W_h hsa_neg hWhc_sm hWhc_supp hWhc_bd hWh_sm hWh_supp hWh_bd
            exact (norm_add_le _ _).trans (by linarith only [h0, h1])
        have hsp_pos : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ Q,
            if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                    W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) =
            ∑ i : Fin K_fib, ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
              if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.2 * q.2.2) * h₁ > a_odd * (q.1.1 * q.2.1) * h₂ then
                      W_h (h₁ : ℝ) * starRingEnd ℂ (W_h (h₂ : ℝ)) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.2 * q.2.2) * h₁ - a_odd * (q.1.1 * q.2.1) * h₂ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0 := by simp_rw [hFb_sum]; exact Finset.sum_comm
        have hsp_neg : (∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ Q,
            if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
              letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
              (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
              ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
              (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                dyadPart k_j (j : ℝ) *
                ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                  if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                    starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                    kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                      ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                      ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                          ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                        (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                          ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                  else 0
            else 0) =
            ∑ i : Fin K_fib, ∑ k₁ ∈ Finset.Icc 1 (3 * K₁), ∑ q ∈ F_b i,
              if hcop : f_odd.Coprime k₁ ∧ (g₁ * q.1.1 * q.1.2).Coprime (k₁ * (g₂ * q.2.1 * q.2.2)) ∧
                  k₁ * (g₂ * q.2.1 * q.2.2) ≠ 0 then
                letI : NeZero (k₁ * (g₂ * q.2.1 * q.2.2)) := ⟨hcop.2.2⟩
                (γ_u (g₁ * q.1.1, g₂ * q.2.1) * starRingEnd ℂ (γ_u (g₁ * q.1.2, g₂ * q.2.2))) *
                ((((K₁ : ℝ) / (k₁ : ℝ) : ℝ) : ℂ) * dispPhiS ((k₁ : ℝ) / (K₁ : ℝ))) *
                (((K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ j ∈ Finset.Icc 1 ⌊2 * (2 : ℝ) ^ k_j⌋₊,
                  𝓕 (dispPhiS : ℝ → ℂ) (((s_j : ℝ) * (j : ℝ)) * (K₁ : ℝ) / ((f_odd * (k₁ * (g₂ * q.2.1 * q.2.2)) : ℕ) : ℝ)) *
                  s1InvPhaseBfi f_odd (k₁ * (g₂ * q.2.1 * q.2.2)) ((s_j * (j : ℤ)) * (k₁ : ℤ)) *
                  dyadPart k_j (j : ℝ) *
                  ∑ h₁ ∈ Finset.Icc 1 ⌊2 * B⌋₊, ∑ h₂ ∈ Finset.Icc 1 ⌊2 * B⌋₊,
                    if a_odd * (q.1.1 * q.2.1) * h₂ > a_odd * (q.1.2 * q.2.2) * h₁ then
                      starRingEnd ℂ (W_h (h₂ : ℝ)) * W_h (h₁ : ℝ) *
                      kloostermanSum (k₁ * (g₂ * q.2.1 * q.2.2))
                        ((s_j * (j : ℤ) : ℤ) : ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))
                        ((((-s_a * ((2 : ℕ) ^ (v_a + v_f) : ℤ) *
                            ((a_odd * (q.1.1 * q.2.1) * h₂ - a_odd * (q.1.2 * q.2.2) * h₁ : ℕ) : ℤ) : ℤ) :
                              ZMod (k₁ * (g₂ * q.2.1 * q.2.2)))) *
                          (↑(ZMod.unitOfCoprime (g₁ * q.1.1 * q.1.2) hcop.2.1)⁻¹ :
                            ZMod (k₁ * (g₂ * q.2.1 * q.2.2))))
                    else 0
              else 0 := by simp_rw [hFb_sum]; exact Finset.sum_comm
        refine (norm_add_le _ _).trans ?_
        rw [hsp_pos, hsp_neg]
        have hp_le := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => (hbucket_bd i).1)
        have hn_le := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => (hbucket_bd i).2)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hp_le hn_le
        linarith only [hp_le, hn_le]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp only [Finset.sum_empty, Finset.sum_const_zero, add_zero, norm_zero]; positivity
    have hlog3_dom : (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (ε / 50) * (X : ℝ) ^ (-(2 * ε / 5)) ≤ (X : ℝ) ^ (-(ε / 20)) := by
      calc (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (ε / 50) * (X : ℝ) ^ (-(2 * ε / 5))
          ≤ (X : ℝ) ^ (ε / 5) * (X : ℝ) ^ (ε / 50) * (X : ℝ) ^ (-(2 * ε / 5)) := by gcongr
        _ = (X : ℝ) ^ (ε / 5 + ε / 50 + (-(2 * ε / 5))) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ (X : ℝ) ^ (-(ε / 20)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hε])
    calc _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
            ∑ _k_j ∈ Finset.range (L_J g₂ + 1), ∑ _s_j ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
              4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
                (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                  ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
                (X : ℝ) ^ (-(2 * ε / 5)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₁ hg₁ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun g₂ hg₂ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k_j hkj =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun s_j hsj => hper_g g₁ hg₁ g₂ hg₂ k_j hkj s_j hsj))))
      _ ≤ ∑ g₁ ∈ case2G1Set R₁ g, ∑ g₂ ∈ case2G2Set R₁ g d₀,
            (10 * Real.log (X : ℝ)) * 2 * (4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5))) := by
          refine Finset.sum_le_sum fun g₁ _ => Finset.sum_le_sum fun g₂ hg₂ => ?_
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hpair : (({(1 : ℤ), (-1 : ℤ)} : Finset ℤ).card : ℝ) = 2 := by
            rw [Finset.card_pair (by norm_num)]; norm_num
          rw [hpair]; have hLJ := (hJcut_bds g₂ hg₂).2
          have : (((L_J g₂ + 1 : ℕ) : ℝ) * (2 * (4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5))))) ≤
              (10 * Real.log (X : ℝ)) * (2 * (4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5)))) := mul_le_mul_of_nonneg_right hLJ (by positivity)
          linarith only [this, show (10 * Real.log (X : ℝ)) * (2 * (4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5)))) =
              (10 * Real.log (X : ℝ)) * 2 * (4 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) /
                ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ) * (g₁ : ℝ) * (g₂ : ℝ))) *
              (X : ℝ) ^ (-(2 * ε / 5))) by ring]
      _ = ((∑ g₁ ∈ case2G1Set R₁ g, (1 / (g₁ : ℝ))) * (∑ g₂ ∈ case2G2Set R₁ g d₀, (1 / (g₂ : ℝ)))) *
            (80 * (K_fib : ℝ) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              Real.log (X : ℝ) * (X : ℝ) ^ (-(2 * ε / 5))) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g₂ _ => by ring
      _ ≤ ((4 * Real.log (X : ℝ)) * (4 * Real.log (X : ℝ))) *
            (80 * (2 * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) * (X : ℝ) ^ (ε / 50)) * C_nz * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              Real.log (X : ℝ) * (X : ℝ) ^ (-(2 * ε / 5))) := by gcongr
      _ = (2560 * C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100)) * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            ((Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (ε / 50) * (X : ℝ) ^ (-(2 * ε / 5))) := by ring
      _ ≤ (2560 * C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100)) * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by gcongr
      _ ≤ (C_in2 / 4) * Kw ^ 2 *
            (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
            (X : ℝ) ^ (-(ε / 20)) := by
          have hC : 2560 * C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) ≤ C_in2 / 4 := by
            dsimp only [C_in2]
            have hnn1 : 0 ≤ C_dzt := hCdzt_pos.le
            have hnn2 : 0 ≤ C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) := by positivity
            linarith only [hnn1, hnn2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg Kw)) (by positivity)) (by positivity)
  -- Final assembly: `case2BIn2 = ‖(case2BIn2 : ℂ)‖ ≤ Diag + Zero + Tail + Nz`!
  have hnn_in2 : 0 ≤ case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h := by
    unfold case2BIn2
    exact Finset.sum_nonneg fun k₁ _ => by
      split_ifs
      · exact Finset.sum_nonneg fun k₂ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (dispPhi_nonneg _)) (dispPhi_nonneg _)) (sq_nonneg _)
      · exact le_rfl
  calc case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h
      = ‖((case2BIn2 K₁ v_f f_odd a_eff B S_blk γ_u W_h : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_in2]
    _ = ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h +
          case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h +
          case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h +
          case2BIn2Nz R₁ g d₀ K₁ v_a v_f f_odd a_odd L_J s_a B S_blk γ_u W_h‖ := by rw [hsplit_4]
    _ ≤ ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h‖ +
        ‖case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h‖ +
        ‖case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h‖ +
        ‖case2BIn2Nz R₁ g d₀ K₁ v_a v_f f_odd a_odd L_J s_a B S_blk γ_u W_h‖ := by
        have h1 := norm_add_le (case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h +
            case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h +
            case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h)
          (case2BIn2Nz R₁ g d₀ K₁ v_a v_f f_odd a_odd L_J s_a B S_blk γ_u W_h)
        have h2 := norm_add_le (case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h +
            case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h)
          (case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h)
        have h3 := norm_add_le (case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h)
          (case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h)
        linarith only [h1, h2, h3]
    _ ≤ (C_dzt + C_in2 / 4) * Kw ^ 2 *
          (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
          (X : ℝ) ^ (-(ε / 20)) := by
        have hDzt' : ‖case2BIn2Diag R₁ g d₀ K₁ f_odd B S_blk γ_u W_h‖ +
            ‖case2BIn2Zero R₁ g d₀ K₁ v_f f_odd a_eff B S_blk γ_u W_h‖ +
            ‖case2BIn2Tail R₁ g d₀ K₁ v_f f_odd L_J a_eff B S_blk γ_u W_h‖ ≤
            C_dzt * Kw ^ 2 *
              (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
              (X : ℝ) ^ (-(ε / 20)) := hDzt_bd
        linarith only [hDzt', hNz_bd]
    _ ≤ C_in2 * Kw ^ 2 *
          (((K₁ : ℝ) ^ 2 * (R₁ : ℝ) ^ 4 * (2 : ℝ) ^ v_f) / ((g : ℝ) ^ 3 * (d₀ : ℝ) * (f_odd : ℝ))) *
          (X : ℝ) ^ (-(ε / 20)) := by
        have hC : C_dzt + C_in2 / 4 ≤ C_in2 := by
          dsimp only [C_in2]
          have hnn : 0 ≤ C_nz * Cdiv ^ 2 * (64 : ℝ) ^ (ε / 100) := by positivity
          linarith only [hCdzt_pos, hnn]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg Kw)) (by positivity)) (by positivity)

end
end Bfi47
