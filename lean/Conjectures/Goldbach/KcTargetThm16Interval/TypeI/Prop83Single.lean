import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83

/-!
Proposition 8.3 main theorem (`KcThm16.TypeI.prop83_typeI_log`):
Assembles Steps 1–5 from `Prop83.lean`, `Prop83Helpers.lean`, `Lemma84.lean`, and `RealZeta.lean`
to evaluate `T1(F_log) - T2(F_log)` uniformly in `eta in [L^(-gamma0), 1/2]`, intervals
`J subset [eta N, (1 - eta) N]`, and admissible families `Family N k lam B0 theta2`.
-/

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-- Cardinality bound for `Pa.powersetCard r`: at most `Z ^ r` when `Pa subset Icc 1 Z`. -/
lemma powersetCard_le_pow {Pa : Finset ℕ} {Z : ℕ} (hPa : Pa.card ≤ Z) (r : ℕ) :
    (Pa.powersetCard r).card ≤ Z ^ r := by
  rw [Finset.card_powersetCard]
  calc Nat.choose Pa.card r ≤ Pa.card ^ r := Nat.choose_le_pow Pa.card r
    _ ≤ Z ^ r := Nat.pow_le_pow_left hPa r

/-- Cardinality bound for `Pa.powerset.filter (|T| <= R)`: at most `(R + 1) * Z ^ R` for `1 <= Z`. -/
lemma powerset_filter_card_le {Pa : Finset ℕ} {Z : ℕ} (hZ : 1 ≤ Z) (hPa : Pa.card ≤ Z) (R : ℕ) :
    (Pa.powerset.filter (fun T => T.card ≤ R)).card ≤ (R + 1) * Z ^ R := by
  have hbij : Pa.powerset.filter (fun T => T.card ≤ R) =
      (Finset.range (R + 1)).biUnion (fun r => Pa.powersetCard r) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro ⟨hsub, hle⟩; exact ⟨T.card, by omega, hsub, rfl⟩
    · rintro ⟨r, hr, hsub, rfl⟩; exact ⟨hsub, by omega⟩
  rw [hbij]
  calc ((Finset.range (R + 1)).biUnion (fun r => Pa.powersetCard r)).card
      ≤ ∑ r ∈ Finset.range (R + 1), (Pa.powersetCard r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range (R + 1), Z ^ R := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrR : r ≤ R := by have := Finset.mem_range.mp hr; omega
        exact (powersetCard_le_pow hPa r).trans (Nat.pow_le_pow_right hZ hrR)
    _ = (R + 1) * Z ^ R := by simp [Finset.sum_const]

set_option maxHeartbeats 2400000 in
/-- Single-multiplier Type I evaluation: Steps 1–5 combined for one `a in A`. -/
theorem prop83_single_a (hGRH : KcThm16.GRHHyp) (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {θ₂ ζ γ₀ A : ℝ} (hθ₂0 : 0 < θ₂) (hθζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hγ₀ : 0 < γ₀) (hA : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      let U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
      ∀ (a u₁ u₂ : ℕ), 1 ≤ a → (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) →
        Nat.Coprime a N → (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (2 * L ^ θ₂)) →
        L ^ (-γ₀) * (N : ℝ) ≤ (u₁ : ℝ) → u₁ ≤ u₂ → (u₂ : ℝ) ≤ (1 - L ^ (-γ₀)) * (N : ℝ) →
        let Ia := (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)
        |(T1a N a u₁ u₂ U₀ z - T2a N a u₁ u₂ U₀ z) -
          KcThm16.Sa N a * ∑ q ∈ Ia.filter Nat.Prime, Real.log (q : ℝ)| ≤
          ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) + (N : ℝ) ^ ((9 : ℝ) / 10) := by
  obtain ⟨C_grh, hC_grh, hgrh_w⟩ := grh_prog_Icc_weighted hGRH
  obtain ⟨N_B, hBval⟩ := Bval_approx_Econst hQ7f (lt_trans hθ₂0 hθζ) hζ1 (show 0 < A + 4 by linarith)
  obtain ⟨Bm, hMert⟩ := KcThm16RM.cm_mertens
  set Cm : ℝ := 3 * Real.exp ((3 / 2 : ℝ) * Bm)
  have hCm_pos : 0 < Cm := by positivity
  set C_R : ℝ := 2 * (A + 20)
  have hCR_pos : 0 < C_R := by positivity
  have hL_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hζ0 : 0 < ζ := lt_trans hθ₂0 hθζ
  -- Collect all asymptotic thresholds depending only on (theta2, zeta, gamma0, A, C_grh, Bm, N_B)
  have hev1 : ∀ᶠ N : ℕ in atTop,
      N_B ≤ N ∧ 16 ≤ N ∧ 10 ≤ Real.log (N : ℝ) ∧
      8 ≤ Real.exp (Real.log (N : ℝ) ^ ζ) ∧
      Real.exp (2 * Real.log (N : ℝ) ^ θ₂) ≤ Real.exp (Real.log (N : ℝ) ^ ζ) ∧
      10 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1 := eventually_ge_atTop N_B
    have h2 := eventually_ge_atTop (16 : ℕ)
    have h3 := hL_tend.eventually (eventually_ge_atTop (10 : ℝ))
    have h4 := ((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ0)).comp hL_tend).eventually
      (eventually_ge_atTop (8 : ℝ))
    have h5 : ∀ᶠ N : ℕ in atTop, 2 * Real.log (N : ℝ) ^ θ₂ ≤ Real.log (N : ℝ) ^ ζ := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr hθζ)).comp hL_tend).eventually (eventually_ge_atTop (2 : ℝ))
      filter_upwards [ho, hL_tend.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL1
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      calc 2 * Real.log (N : ℝ) ^ θ₂
          ≤ Real.log (N : ℝ) ^ (ζ - θ₂) * Real.log (N : ℝ) ^ θ₂ :=
            mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hLpos.le _)
        _ = Real.log (N : ℝ) ^ ζ := by rw [← Real.rpow_add hLpos, sub_add_cancel]
    have h6 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10 : ℝ))
    filter_upwards [h1, h2, h3, h4, h5, h6] with N h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, Real.exp_le_exp.mpr h5, h6⟩
  have hev2 : ∀ᶠ N : ℕ in atTop,
      Real.exp (3 * Real.log (N : ℝ) ^ θ₂) * Real.log (N : ℝ) ^ γ₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) ∧
      Real.exp (Real.log (N : ℝ) ^ ζ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      (N : ℝ) ^ ((1 : ℝ) / 10) ≤ Real.log (N : ℝ) ^ (-γ₀) * (N : ℝ) ∧
      Real.log (N : ℝ) ^ (-γ₀) < 1 / 2 ∧
      (Real.exp (Real.log (N : ℝ) ^ ζ)) ^ (⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1) ≤
        (N : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 : ∀ᶠ N : ℕ in atTop,
        3 * Real.log (N : ℝ) ^ θ₂ + γ₀ * Real.log (Real.log (N : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by
      have ho1 := ((tendsto_rpow_atTop (sub_pos.mpr (lt_trans hθζ hζ1))).comp hL_tend).eventually
        (eventually_ge_atTop (12 : ℝ))
      have ho2 := (isLittleO_log_rpow_atTop one_pos).bound (show (0 : ℝ) < 1 / (4 * γ₀) by positivity)
      filter_upwards [ho1, hL_tend.eventually (ho2.and (eventually_ge_atTop (3 : ℝ)))]
        with N h1 ⟨h2, hL3⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have h1' : 3 * Real.log (N : ℝ) ^ θ₂ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hLpos.le θ₂)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
        abs_of_pos (Real.log_pos (by linarith)), abs_of_pos hLpos] at h2
      have h2' : γ₀ * Real.log (Real.log (N : ℝ)) ≤ (1 / 4) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 hγ₀.le
        calc _ ≤ γ₀ * (1 / (4 * γ₀) * Real.log (N : ℝ)) := this
          _ = (1 / 4) * Real.log (N : ℝ) := by field_simp [hγ₀.ne']
      linarith
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ ζ ≤ (1 / 4 : ℝ) * Real.log (N : ℝ) := by
      have ho := ((tendsto_rpow_atTop (sub_pos.mpr hζ1)).comp hL_tend).eventually (eventually_ge_atTop (4 : ℝ))
      filter_upwards [ho, hL_tend.eventually (eventually_ge_atTop (2 : ℝ))] with N hN hL2
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hLpos.le ζ)
      dsimp only [Function.comp] at hmul
      rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
      linarith
    have h3 : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ γ₀ ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
      have ho := (isLittleO_log_rpow_rpow_atTop γ₀ (show (0 : ℝ) < 9 / 10 by norm_num)).bound one_pos
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (3 : ℝ)))]
        with N ⟨hN, hN3⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _),
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), one_mul] at hN
      exact hN
    have h4 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) < Real.log (N : ℝ) ^ γ₀ :=
      ((tendsto_rpow_atTop hγ₀).comp hL_tend).eventually (eventually_gt_atTop (2 : ℝ))
    have h5 : ∀ᶠ N : ℕ in atTop,
        (C_R * Real.log (Real.log (N : ℝ)) + 2) * Real.log (N : ℝ) ^ ζ ≤ (1 / 50 : ℝ) * Real.log (N : ℝ) := by
      have h1ζ : 0 < 1 - ζ := by linarith
      have ho1 := (isLittleO_log_rpow_atTop h1ζ).bound (show (0 : ℝ) < 1 / (100 * C_R) by positivity)
      have ho2 := ((tendsto_rpow_atTop h1ζ).comp hL_tend).eventually (eventually_ge_atTop (200 : ℝ))
      filter_upwards [ho2, hL_tend.eventually (ho1.and (eventually_ge_atTop (3 : ℝ)))]
        with N hb ⟨ha, hL3⟩
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos (by linarith)),
        abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at ha
      have hb' : 2 * Real.log (N : ℝ) ^ ζ ≤ (1 / 100 : ℝ) * Real.log (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hLpos.le ζ)
        dsimp only [Function.comp] at hmul
        rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at hmul
        linarith
      have hprod : Real.log (N : ℝ) ^ (1 - ζ) * Real.log (N : ℝ) ^ ζ = Real.log (N : ℝ) := by
        rw [← Real.rpow_add hLpos]; simp
      have ha' : C_R * Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) ^ ζ ≤ (1 / 100) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hCR_pos.le)
          (Real.rpow_nonneg hLpos.le ζ)
        calc C_R * Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) ^ ζ
            ≤ C_R * (1 / (100 * C_R) * Real.log (N : ℝ) ^ (1 - ζ)) * Real.log (N : ℝ) ^ ζ := this
          _ = (1 / 100) * (Real.log (N : ℝ) ^ (1 - ζ) * Real.log (N : ℝ) ^ ζ) := by field_simp [hCR_pos.ne']
          _ = (1 / 100) * Real.log (N : ℝ) := by rw [hprod]
      linarith
    filter_upwards [h1, h2, h3, h4, h5, eventually_ge_atTop (3 : ℕ), hL_tend.eventually (eventually_ge_atTop (2 : ℝ))]
      with N h1 h2 h3 h4 h5 hN3 hL2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · conv_lhs => arg 2; rw [Real.rpow_def_of_pos hLpos]
      rw [← Real.exp_add, Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr; linarith
    · rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    · have hN9 : (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [Real.rpow_neg hLpos.le, mul_comm, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos hLpos γ₀)]
      calc (N : ℝ) ^ ((1 : ℝ) / 10) * Real.log (N : ℝ) ^ γ₀
          ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (N : ℝ) := hN9
    · rw [Real.rpow_neg hLpos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hLpos γ₀) (by norm_num)]
      norm_num; exact h4
    · rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hNpos]
      apply Real.exp_le_exp.mpr
      have hceil : ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤
          C_R * Real.log (Real.log (N : ℝ)) + 2 := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_R * Real.log (Real.log (N : ℝ)) by
          exact mul_nonneg hCR_pos.le (Real.log_nonneg (by linarith)))
        push_cast; linarith
      calc ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ^ ζ
          ≤ (C_R * Real.log (Real.log (N : ℝ)) + 2) * Real.log (N : ℝ) ^ ζ :=
            mul_le_mul_of_nonneg_right hceil (Real.rpow_nonneg hLpos.le _)
        _ ≤ (1 / 50 : ℝ) * Real.log (N : ℝ) := h5
        _ = Real.log (N : ℝ) * ((1 : ℝ) / 50) := by ring
  have hev3 : ∀ᶠ N : ℕ in atTop,
      2 * Real.exp 1 * (Real.log (Real.log (N : ℝ)) + max Bm 0) /
        ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp (-1) ∧
      8 * Real.log (N : ℝ) ^ 3 / Real.exp (Real.log (N : ℝ) ^ ζ) ≤ (1 / 8) * Real.log (N : ℝ) ^ (-(A + 1)) ∧
      (40 + 40 * Cm) * Real.log (N : ℝ) ^ 6 *
        Real.exp (-(((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ))) ≤
        (1 / 4) * Real.log (N : ℝ) ^ (-(A + 1)) ∧
      (32 * (C_grh + 4) + 16) * (C_R * Real.log (Real.log (N : ℝ)) + 2) *
        Real.log (N : ℝ) ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
    have h1 : ∀ᶠ N : ℕ in atTop,
        2 * Real.exp 1 * (Real.log (Real.log (N : ℝ)) + max Bm 0) /
          ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ Real.exp (-1) := by
      have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
        Real.tendsto_log_atTop.comp hL_tend
      filter_upwards [hll.eventually (eventually_ge_atTop (max (max Bm 0 + 1) 1))] with N hllN
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
        have := le_max_right (max Bm 0 + 1) 1; linarith
      have hBm_le : max Bm 0 ≤ Real.log (Real.log (N : ℝ)) := by
        have := le_max_left (max Bm 0 + 1) 1; linarith
      have hden_ge : C_R * Real.log (Real.log (N : ℝ)) ≤
          ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (C_R * Real.log (Real.log (N : ℝ)))
        push_cast; linarith
      have hden_pos : (0 : ℝ) < ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hden_pos]
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : 1 / 3 < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he1
      have hCR_ge : 40 ≤ C_R := by dsimp only [C_R]; linarith
      have hmax_nn : 0 ≤ max Bm 0 := le_max_right Bm 0
      calc 2 * Real.exp 1 * (Real.log (Real.log (N : ℝ)) + max Bm 0)
          ≤ 2 * 3 * (2 * Real.log (Real.log (N : ℝ))) := by nlinarith only [he1, hll_pos, hBm_le, hmax_nn]
        _ = 12 * Real.log (Real.log (N : ℝ)) := by ring
        _ ≤ (1 / 3) * (40 * Real.log (Real.log (N : ℝ))) := by linarith only [hll_pos]
        _ ≤ Real.exp (-1) * (C_R * Real.log (Real.log (N : ℝ))) :=
            mul_le_mul he2.le (mul_le_mul_of_nonneg_right hCR_ge hll_pos.le)
              (by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp (-1) * ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hden_ge (Real.exp_pos _).le
    have h2 : ∀ᶠ N : ℕ in atTop,
        8 * Real.log (N : ℝ) ^ 3 / Real.exp (Real.log (N : ℝ) ^ ζ) ≤
          (1 / 8) * Real.log (N : ℝ) ^ (-(A + 1)) := by
      have ho := ((isLittleO_rpow_exp_pos_mul_atTop ((A + 4) / ζ) one_pos).comp_tendsto
        (tendsto_rpow_atTop hζ0)).bound (show (0 : ℝ) < 1 / 64 by norm_num)
      filter_upwards [hL_tend.eventually (ho.and (eventually_ge_atTop (2 : ℝ)))] with N ⟨hN, hL2⟩
      simp only [Function.comp, one_mul] at hN
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hLpos ζ) _),
        abs_of_pos (Real.exp_pos _), ← Real.rpow_mul hLpos.le,
        show ζ * ((A + 4) / ζ) = A + 4 by field_simp [hζ0.ne']] at hN
      rw [div_le_iff₀ (Real.exp_pos _), Real.rpow_neg hLpos.le,
        show (1 / 8 : ℝ) * (Real.log (N : ℝ) ^ (A + 1))⁻¹ * Real.exp (Real.log (N : ℝ) ^ ζ) =
          (1 / 8 * Real.exp (Real.log (N : ℝ) ^ ζ)) / Real.log (N : ℝ) ^ (A + 1) by ring,
        le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      have hL3 : Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (A + 1) = Real.log (N : ℝ) ^ (A + 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; congr 1; ring
      calc 8 * Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) ^ (A + 1)
          = 8 * Real.log (N : ℝ) ^ (A + 4) := by rw [← hL3]; ring
        _ ≤ 8 * ((1 / 64) * Real.exp (Real.log (N : ℝ) ^ ζ)) := by linarith
        _ = (1 / 8) * Real.exp (Real.log (N : ℝ) ^ ζ) := by ring
    have h3 : ∀ᶠ N : ℕ in atTop,
        (40 + 40 * Cm) * Real.log (N : ℝ) ^ 6 *
          Real.exp (-(((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ))) ≤
          (1 / 4) * Real.log (N : ℝ) ^ (-(A + 1)) := by
      filter_upwards [hL_tend.eventually (eventually_ge_atTop (max (4 * (40 + 40 * Cm)) 2))] with N hLbig
      have hL2 : 2 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hLbig
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      have hceil : C_R * Real.log (Real.log (N : ℝ)) ≤
          ((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (C_R * Real.log (Real.log (N : ℝ))); push_cast; linarith
      have hexp : Real.exp (-(((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ))) ≤
          Real.log (N : ℝ) ^ (-C_R) := by
        rw [Real.rpow_def_of_pos hLpos]
        apply Real.exp_le_exp.mpr; linarith
      have hLpow : Real.log (N : ℝ) ^ 6 * Real.log (N : ℝ) ^ (-C_R) ≤
          Real.log (N : ℝ) ^ (-1 : ℝ) * Real.log (N : ℝ) ^ (-(A + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        dsimp only [C_R]; push_cast; linarith
      have hC_le : (40 + 40 * Cm) * Real.log (N : ℝ) ^ (-1 : ℝ) ≤ 1 / 4 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hLpos]
        have := le_trans (le_max_left (4 * (40 + 40 * Cm)) 2) hLbig
        linarith
      calc (40 + 40 * Cm) * Real.log (N : ℝ) ^ 6 *
              Real.exp (-(((⌈C_R * Real.log (Real.log (N : ℝ))⌉₊ + 1 : ℕ) : ℝ)))
          ≤ (40 + 40 * Cm) * (Real.log (N : ℝ) ^ 6 * Real.log (N : ℝ) ^ (-C_R)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity)
        _ ≤ (40 + 40 * Cm) * (Real.log (N : ℝ) ^ (-1 : ℝ) * Real.log (N : ℝ) ^ (-(A + 1))) :=
            mul_le_mul_of_nonneg_left hLpow (by positivity)
        _ = ((40 + 40 * Cm) * Real.log (N : ℝ) ^ (-1 : ℝ)) * Real.log (N : ℝ) ^ (-(A + 1)) := by ring
        _ ≤ (1 / 4) * Real.log (N : ℝ) ^ (-(A + 1)) :=
            mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hLpos.le _)
    have h4 : ∀ᶠ N : ℕ in atTop,
        (32 * (C_grh + 4) + 16) * (C_R * Real.log (Real.log (N : ℝ)) + 2) *
          Real.log (N : ℝ) ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
      set K4 : ℝ := (32 * (C_grh + 4) + 16) * (C_R + 2)
      have ho := (isLittleO_log_rpow_rpow_atTop 6 (show (0 : ℝ) < 18 / 100 by norm_num)).bound
        (show (0 : ℝ) < 1 / K4 by positivity)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.and (eventually_ge_atTop (3 : ℝ))),
          hL_tend.eventually (eventually_ge_atTop (2 : ℝ))] with N ⟨hN, hN3⟩ hL2
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hLpos : 0 < Real.log (N : ℝ) := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
        abs_of_pos (Real.rpow_pos_of_pos hNpos _)] at hN
      have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
        (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
      have hfac : (32 * (C_grh + 4) + 16) * (C_R * Real.log (Real.log (N : ℝ)) + 2) *
            Real.log (N : ℝ) ^ 5 ≤ K4 * Real.log (N : ℝ) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 : C_R * Real.log (Real.log (N : ℝ)) + 2 ≤ (C_R + 2) * Real.log (N : ℝ) := by
          nlinarith only [hll_le, hL2, hCR_pos]
        have h2 : (32 * (C_grh + 4) + 16) * (C_R * Real.log (Real.log (N : ℝ)) + 2) ≤
            K4 * Real.log (N : ℝ) := by
          dsimp only [K4]; nlinarith only [h1, hC_grh]
        have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hLpos.le 5)
        calc _ ≤ K4 * Real.log (N : ℝ) * Real.log (N : ℝ) ^ 5 := h3
          _ = K4 * Real.log (N : ℝ) ^ 6 := by ring
      have hK4 : K4 * Real.log (N : ℝ) ^ (6 : ℝ) ≤ (N : ℝ) ^ ((18 : ℝ) / 100) := by
        have := mul_le_mul_of_nonneg_left hN (show 0 ≤ K4 by positivity)
        calc _ ≤ K4 * (1 / K4 * (N : ℝ) ^ ((18 : ℝ) / 100)) := this
          _ = (N : ℝ) ^ ((18 : ℝ) / 100) := by field_simp [(show 0 < K4 by positivity).ne']
      calc _ ≤ (N : ℝ) ^ ((18 : ℝ) / 100) * (N : ℝ) ^ ((72 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (hfac.trans hK4) (by positivity)
        _ = (N : ℝ) ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hNpos]; norm_num
    filter_upwards [h1, h2, h3, h4] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨N₀, fun N hN hEven => ?_⟩
  obtain ⟨⟨hNB, hN16, hL10, hz8, hexp_pf, hN10_10⟩,
          ⟨ha_sq, hz_q4, hU_u1, hLγ_half, hz_R0⟩,
          ⟨hq_le, hdeg_bd, heul_bd, hgrh_tot⟩⟩ := hN₀ N hN
  dsimp only
  set L := Real.log (N : ℝ)
  set z := Real.exp (L ^ ζ)
  set Z := ⌊z⌋₊
  set U₀ := ⌊(N : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  set R₀ := ⌈C_R * Real.log L⌉₊
  intro a u₁ u₂ ha1 ha_le hcop_aN ha_pf hu₁_lo hu12 hu₂_hi
  set Ia := (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < L := by linarith
  have hZ8 : 8 ≤ Z := Nat.le_floor hz8
  have hU₀_ge10 : 10 ≤ U₀ := Nat.le_floor hN10_10
  have hU₀_le_N : U₀ ≤ N := by
    have h1 : (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1.trans h2
  have hu₁_pos : 1 ≤ u₁ := by
    have : (10 : ℝ) ≤ (u₁ : ℝ) := hN10_10.trans (hU_u1.trans hu₁_lo)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (u₁ : ℝ))
  have hu₂_lt : u₂ < N := by
    have hpos : 0 < L ^ (-γ₀) * (N : ℝ) := by positivity
    have : (u₂ : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hU₀_le_u₁ : U₀ ≤ u₁ := by
    have : (U₀ : ℝ) ≤ (u₁ : ℝ) := (Nat.floor_le (by positivity)).trans (hU_u1.trans hu₁_lo)
    exact_mod_cast this
  -- Rewrite Ia = Finset.Icc q₁ q₂
  set q₁ := (N - u₂ + a - 1) / a
  set q₂ := (N - u₁) / a
  have hIa_eq : Ia = Finset.Icc q₁ q₂ := Ia_eq_Icc ha1 hu₁_pos hu₂_lt
  have hIa_raw : (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂) =
      Finset.Icc q₁ q₂ := hIa_eq
  rw [T1a_eq_qsum ha1 hu₁_pos hu₂_lt, T2a_eq_qsum ha1 hu₁_pos hu₂_lt]
  rw [hIa_eq]
  simp_rw [hIa_raw]
  -- Trivial case: Ia = empty (q2 < q1)
  by_cases hq12 : q₁ ≤ q₂
  swap
  · have hemp : Finset.Icc q₁ q₂ = ∅ := by
      ext q; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp]
    simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, zero_mul, Finset.sum_const_zero, sub_self, abs_zero]
    positivity
  -- Nonempty case: establish q1 > sqrt(N) > max(Z, U0^2), q2 <= N/a, a*q2 < N
  have hq₂_mem : q₂ ∈ Ia := by rw [hIa_eq]; exact Finset.mem_Icc.mpr ⟨hq12, le_rfl⟩
  have hq₁_mem : q₁ ∈ Ia := by rw [hIa_eq]; exact Finset.mem_Icc.mpr ⟨le_rfl, hq12⟩
  have haq₂ : a * q₂ < N := (Finset.mem_filter.mp hq₂_mem).2.1
  have hq₂_le_div : (q₂ : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < (a : ℝ)), mul_comm]
    exact_mod_cast haq₂.le
  have hq₁_ge_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (q₁ : ℝ) := by
    have h1 : N - u₂ ≤ a * q₁ := by
      have := (Finset.mem_filter.mp hq₁_mem).2.2.2; omega
    have h2 : L ^ (-γ₀) * (N : ℝ) ≤ (a : ℝ) * (q₁ : ℝ) := by
      have h1r : (N : ℝ) - (u₂ : ℝ) ≤ (a : ℝ) * (q₁ : ℝ) := by
        have := Nat.cast_le (α := ℝ).mpr h1
        rw [Nat.cast_sub hu₂_lt.le, Nat.cast_mul] at this; exact this
      linarith
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have hN_split : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h3 : (a : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ L ^ (-γ₀) * (N : ℝ) := by
      have hLγ_pos : 0 < L ^ γ₀ := Real.rpow_pos_of_pos hLpos γ₀
      rw [Real.rpow_neg hLpos.le, mul_comm (L ^ γ₀)⁻¹, ← div_eq_mul_inv,
        le_div_iff₀ hLγ_pos]
      calc (a : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * L ^ γ₀
          = ((a : ℝ) * L ^ γ₀) * (N : ℝ) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ (Real.exp (3 * L ^ θ₂) * L ^ γ₀) * (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ = (N : ℝ) := hN_split
    nlinarith only [h2, h3, ha_pos]
  have hq₁_gt_Z : Z < q₁ := by
    have hZ_le : (Z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := (Nat.floor_le (Real.exp_pos _).le).trans hz_q4
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) < (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    exact_mod_cast lt_of_le_of_lt hZ_le (lt_of_lt_of_le hlt hq₁_ge_sqrt)
  have hq₁_gt_Usq : U₀ * U₀ < q₁ := by
    have hU2 : ((U₀ * U₀ : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1 : (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
      rw [Nat.cast_mul]
      calc (U₀ : ℝ) * (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((1 : ℝ) / 10) :=
            mul_le_mul h1 h1 (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hNpos]; norm_num
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 5) < (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by norm_num)
    exact_mod_cast lt_of_le_of_lt hU2 (lt_of_lt_of_le hlt hq₁_ge_sqrt)
  have hq₂_ge2 : 2 ≤ q₂ := by omega
  have ha_pf_Z : ∀ p ∈ a.primeFactors, p ≤ Z := fun p hp =>
    Nat.le_floor ((ha_pf p hp).trans hexp_pf)
  -- Helper: any h <= U0^2 with ¬(h, N) = 1 has empty prime filter in Icc q1 q2
  have hnot_copN_empty : ∀ h : ℕ, 1 ≤ h → h ≤ U₀ * U₀ → ¬ Nat.Coprime h N →
      (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q) = ∅ := by
    intro h hh1 hhU hnc
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Nat.coprime_iff_gcd_eq_one] at hnc
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
    have hph : p ∣ h := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := hpg.trans (Nat.gcd_dvd_right _ _)
    have hpv : p ∣ N - a * q := hph.trans hq.2.2
    have haq : a * q ≤ N := (lt_of_le_of_lt (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hq.1).2) haq₂).le
    have hpaq : p ∣ a * q := by
      have hsub : a * q = N - (N - a * q) := by omega
      rw [hsub]; exact Nat.dvd_sub hpN hpv
    rcases hp.dvd_mul.mp hpaq with hpa | hpq
    · have := Nat.dvd_gcd hpa hpN; rw [hcop_aN.gcd_eq_one] at this; exact hp.not_dvd_one this
    · have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hpq
      have hple : p ≤ h := Nat.le_of_dvd hh1 hph
      have hqge : q₁ ≤ q := (Finset.mem_Icc.mp hq.1).1
      omega
  -- Common Pa bounds
  set Pa := (Finset.Icc 1 Z).filter (fun p => p.Prime ∧ ¬ p ∣ a * N)
  have hPa_card : Pa.card ≤ Z :=
    (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hPa_prim : ∀ p ∈ Pa, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hpr := hm.2.1
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
    have hpne2 : p ≠ 2 := fun h => by subst h; exact hm.2.2 (dvd_mul_of_dvd_right h2N a)
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hPa_inv_sum : ∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * (Real.log L + max Bm 0) := by
    have hsub : Pa ⊆ (Finset.Icc 1 Z).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have h1 : ∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 * ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      calc ∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ Pa, 2 * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
            rw [mul_one_div, div_le_div_iff₀ (by linarith only [hp3]) (by linarith only [hp3])]; linarith only [hp3]
        _ = 2 * ∑ p ∈ Pa, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ p ∈ (Finset.Icc 1 Z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
    have hM := hMert Z hZ8
    have hlogZ_le : Real.log (Z : ℝ) ≤ L ^ ζ :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
        (Real.log_exp _)
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
    have hll : Real.log (Real.log (Z : ℝ)) ≤ Real.log L := by
      have hLζ_le : L ^ ζ ≤ L := by
        calc L ^ ζ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hζ1.le
          _ = L := Real.rpow_one L
      exact Real.log_le_log hlogZ_pos (hlogZ_le.trans hLζ_le)
    have hBm_le : Bm ≤ max Bm 0 := le_max_left _ _
    linarith only [h1, hM, hll, hBm_le]
  have hPa_p_sum : ∑ p ∈ Pa, (1 : ℝ) / (p : ℝ) ≤ 2 * (Real.log L + max Bm 0) := by
    refine le_trans ?_ hPa_inv_sum
    refine Finset.sum_le_sum fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
    exact one_div_le_one_div_of_le (by linarith only [hp3]) (by linarith only [hp3])
  have hR0_exp_pow : (Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ)) ^ (R₀ + 1) ≤
      Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
    have hbase : Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ) ≤ Real.exp (-1) := by
      have heq : Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ) =
          2 * Real.exp 1 * (Real.log L + max Bm 0) / ((R₀ + 1 : ℕ) : ℝ) := by ring
      rw [heq]; exact hq_le
    have hnn : 0 ≤ Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ) := by
      have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      have hbm_nn : 0 ≤ max Bm 0 := le_max_right _ _
      positivity
    calc _ ≤ (Real.exp (-1)) ^ (R₀ + 1) := pow_le_pow_left₀ hnn hbase (R₀ + 1)
      _ = Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hVa_trunc : |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
        (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| ≤
      2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
    have hVa_eq : Va N a z = ∏ p ∈ Pa, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := rfl
    rw [hVa_eq]
    have hS_le : Real.exp 1 * (∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1)) / ((R₀ + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have h1 : Real.exp 1 * (∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1)) / ((R₀ + 1 : ℕ) : ℝ) ≤
          Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ) := by gcongr
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      have heq : Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ) =
          2 * Real.exp 1 * (Real.log L + max Bm 0) / ((R₀ + 1 : ℕ) : ℝ) := by ring
      linarith only [h1, h2, heq, hq_le]
    have heul := euler_prod_trunc_error Pa (fun p => (1 : ℝ) / ((p : ℝ) - 1))
      (fun p hp => by
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
        exact one_div_nonneg.mpr (by linarith only [h3])) R₀ hS_le
    refine heul.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc (Real.exp 1 * (∑ p ∈ Pa, (1 : ℝ) / ((p : ℝ) - 1)) / ((R₀ + 1 : ℕ) : ℝ)) ^ (R₀ + 1)
        ≤ (Real.exp 1 * (2 * (Real.log L + max Bm 0)) / ((R₀ + 1 : ℕ) : ℝ)) ^ (R₀ + 1) := by
          apply pow_le_pow_left₀
          · exact div_nonneg (mul_nonneg (Real.exp_pos 1).le (Finset.sum_nonneg fun p hp => by
              have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
              exact one_div_nonneg.mpr (by linarith only [h3]))) (by positivity)
          · gcongr
      _ ≤ Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := hR0_exp_pow
  have hPa_card_inv : ∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) ≤
      Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
    have hrew : ∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) =
        ∑ T ∈ Pa.powersetCard (R₀ + 1), ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun T _ => by rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hrew]
    have hpow := powersetCard_prod_le Pa (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (R₀ + 1)
    have hfac := factorial_ge_div_exp_pow (R₀ + 1)
    have hfac_pos : (0 : ℝ) < ((R₀ + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (R₀ + 1)
    have h1 : ∑ T ∈ Pa.powersetCard (R₀ + 1), ∏ p ∈ T, ((1 : ℝ) / (p : ℝ)) ≤
        (Real.exp 1 * (∑ p ∈ Pa, (1 : ℝ) / (p : ℝ)) / ((R₀ + 1 : ℕ) : ℝ)) ^ (R₀ + 1) := by
      have hdiv := (le_div_iff₀' hfac_pos).mpr hpow
      have h2 : (∑ p ∈ Pa, (1 : ℝ) / (p : ℝ)) ^ (R₀ + 1) / ((R₀ + 1).factorial : ℝ) ≤
          (∑ p ∈ Pa, (1 : ℝ) / (p : ℝ)) ^ (R₀ + 1) / (((R₀ + 1 : ℕ) : ℝ) / Real.exp 1) ^ (R₀ + 1) :=
        div_le_div_of_nonneg_left (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by positivity) hfac
      refine hdiv.trans (h2.trans_eq ?_)
      rw [div_pow, div_pow, div_div_eq_mul_div, mul_pow]; ring
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by gcongr) (R₀ + 1)).trans hR0_exp_pow)
  -- Bound |Pa.powersetCard (R0+1)| and |Pa.powerset.filter (|T| <= R0)| by N^(1/50) * (R0+1)
  have hZR_le : ((Z : ℝ) ^ (R₀ + 1)) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg Z) (Nat.floor_le (Real.exp_pos _).le) (R₀ + 1)).trans hz_R0
  have hcard_R1 : ((Pa.powersetCard (R₀ + 1)).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 : ((Pa.powersetCard (R₀ + 1)).card : ℝ) ≤ (Z : ℝ) ^ (R₀ + 1) := by
      exact_mod_cast powersetCard_le_pow hPa_card (R₀ + 1)
    exact h1.trans hZR_le
  have hcard_R0 : ((Pa.powerset.filter (fun T => T.card ≤ R₀)).card : ℝ) ≤
      ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 : ((Pa.powerset.filter (fun T => T.card ≤ R₀)).card : ℝ) ≤
        ((R₀ + 1 : ℕ) : ℝ) * (Z : ℝ) ^ R₀ := by
      exact_mod_cast powerset_filter_card_le (by omega : 1 ≤ Z) hPa_card R₀
    have h2 : (Z : ℝ) ^ R₀ ≤ (Z : ℝ) ^ (R₀ + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z)
      nlinarith only [this, pow_nonneg (Nat.cast_nonneg (α := ℝ) Z) R₀]
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hZR_le) (Nat.cast_nonneg _))
  -- Apply rough_prog_eval to T1 (every rough coprime d <= U0) and T2_cop (coprime rough d, l <= U0)
  have hsum_fH_abs : ∑ d ∈ Finset.Icc 1 U₀, |fH N Z d| ≤ Cm * L ^ 2 := by
    let P3 := (Finset.Icc 3 U₀).filter Nat.Prime
    have hP3 : ∀ q ∈ P3, q.Prime ∧ 3 ≤ q := fun q hq =>
      ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1⟩
    have hinvL : 0 < 1 / L := by positivity
    have hd_pow : ∀ d' ∈ Finset.Icc 1 U₀, (1 : ℝ) ≤ 3 * (d' : ℝ) ^ (-(1 / L)) := by
      intro d' hd'
      have hd1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd').1
      have hdN : (d' : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd').2.trans hU₀_le_N)
      have h1 : (d' : ℝ) ^ (1 / L) ≤ 3 := by
        calc (d' : ℝ) ^ (1 / L) ≤ (N : ℝ) ^ (1 / L) := Real.rpow_le_rpow (by linarith) hdN hinvL.le
          _ = Real.exp (L * (1 / L)) := Real.rpow_def_of_pos hNpos _
          _ = Real.exp 1 := by rw [mul_one_div_cancel hLpos.ne']
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]; exact h1
    have hs1 : ∑ d' ∈ Finset.Icc 1 U₀, |fH N Z d'| ≤
        3 * ∑ d' ∈ (Finset.Icc 1 U₀).filter (fun d' => d'.primeFactors ⊆ P3),
          |fH N Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
      calc ∑ d' ∈ Finset.Icc 1 U₀, |fH N Z d'|
          ≤ ∑ d' ∈ Finset.Icc 1 U₀, |fH N Z d'| * (3 * (d' : ℝ) ^ (-(1 / L))) :=
            Finset.sum_le_sum fun d' hd' => by
              simpa using mul_le_mul_of_nonneg_left (hd_pow d' hd') (abs_nonneg (fH N Z d'))
        _ = 3 * ∑ d' ∈ Finset.Icc 1 U₀, |fH N Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 3 * ∑ d' ∈ (Finset.Icc 1 U₀).filter (fun d' => d'.primeFactors ⊆ P3),
              |fH N Z d'| * (d' : ℝ) ^ (-(1 / L)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun d' hd' => ?_
            by_cases hpf : d'.primeFactors ⊆ P3
            · rw [if_pos hpf]
            · rw [if_neg hpf]
              have hnot : ¬ isRoughCop N Z d' := by
                intro hrc; apply hpf; intro q hq
                have hqpr := Nat.prime_of_mem_primeFactors hq
                have hqgt := hrc.2.1 q hq
                have hqle := Nat.le_of_dvd (by have := hrc.1; omega) (Nat.dvd_of_mem_primeFactors hq)
                exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqle.trans (Finset.mem_Icc.mp hd').2⟩, hqpr⟩
              simp [fH, hnot]
    have hs2 : ∏ q ∈ P3, (1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)) ≤
        Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) := by
      have hfac : ∀ q ∈ P3, 1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1) ≤
          Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) := by
        intro q hq
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP3 q hq).2
        have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
        have hqpow : (q : ℝ) ^ (-(1 / L)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hq3]) (neg_nonpos.mpr hinvL.le)
        have h1 : (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1) ≤ (3 / 2 : ℝ) * (1 / (q : ℝ)) := by
          calc (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)
              ≤ 1 / ((q : ℝ) - 1) := div_le_div_of_nonneg_right hqpow (by linarith)
            _ ≤ (3 / 2 : ℝ) * (1 / (q : ℝ)) := by
                rw [mul_one_div, div_le_div_iff₀ (by linarith only [hq3]) hq_pos]
                linarith only [hq3]
        calc 1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1)
            ≤ 1 + (3 / 2 : ℝ) * (1 / (q : ℝ)) := by linarith
          _ ≤ Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) := by
              linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * (1 / (q : ℝ)))]
      have hP3sub : P3 ⊆ (Finset.Icc 1 U₀).filter Nat.Prime := by
        intro q hq; rw [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
        exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
      have hmU := hMert U₀ (by omega : 8 ≤ U₀)
      have hlogU_le : Real.log (U₀ : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < U₀)) (by exact_mod_cast hU₀_le_N)
      have hlogU_pos : 0 < Real.log (U₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U₀))
      have hll : Real.log (Real.log (U₀ : ℝ)) ≤ Real.log L := Real.log_le_log hlogU_pos hlogU_le
      calc ∏ q ∈ P3, (1 + (q : ℝ) ^ (-(1 / L)) / ((q : ℝ) - 1))
          ≤ ∏ q ∈ P3, Real.exp ((3 / 2 : ℝ) * (1 / (q : ℝ))) :=
            Finset.prod_le_prod₀ (fun q hq => by
              have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP3 q hq).2
              have : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [this]
              positivity) hfac
        _ = Real.exp (∑ q ∈ P3, (3 / 2 : ℝ) * (1 / (q : ℝ))) := (Real.exp_sum P3 _).symm
        _ ≤ Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) := by
            apply Real.exp_le_exp.mpr
            rw [← Finset.mul_sum]
            have hsum_le : ∑ q ∈ P3, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log (U₀ : ℝ)) + Bm :=
              (Finset.sum_le_sum_of_subset_of_nonneg hP3sub (fun _ _ _ => by positivity)).trans hmU
            linarith
    have hs3 : 3 * Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) ≤ Cm * L ^ 2 := by
      have hexp : Real.exp ((3 / 2 : ℝ) * (Real.log L + Bm)) =
          Real.exp ((3 / 2 : ℝ) * Bm) * L ^ ((3 / 2 : ℝ)) := by
        rw [mul_add, Real.exp_add, mul_comm ((3 / 2 : ℝ)) (Real.log L),
          ← Real.rpow_def_of_pos hLpos]; ring
      rw [hexp]
      have hL32 : L ^ ((3 / 2 : ℝ)) ≤ L ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      dsimp only [Cm]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hL32 (by positivity)
    exact (hs1.trans (mul_le_mul_of_nonneg_left
      ((sum_abs_fH_rpow_le N Z U₀ P3 hP3 hinvL).trans hs2) (by norm_num))).trans hs3
  have hT1_main_err :
      |∑ d ∈ Finset.Icc 1 U₀, ((μ d : ℤ) : ℝ) * RzR z d *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d ∣ N - a * q),
            RzR z ((N - a * q) / d) * Real.log (((N - a * q) / d : ℕ) : ℝ) * Real.log (q : ℝ)) -
        Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀,
            fH N Z d * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ))| ≤
      2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
      (U₀ : ℝ) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) +
      (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
        (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 +
      2 * Cm * L ^ 4 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
    -- Match main term sum by swapping q and d, and apply rough_prog_eval per d
    have hmain_swap : Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀,
            fH N Z d * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ((μ d : ℤ) : ℝ) * ((Va N a z / (Nat.totient d : ℝ)) *
            ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) * Real.log (q : ℝ)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Va N a z * (Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀,
            fH N Z d * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ))) =
          ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
            ((μ d : ℤ) : ℝ) * (Va N a z / (Nat.totient d : ℝ)) *
              ((Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) * Real.log (q : ℝ)) := by
        intro q _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold fH; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
    have hlhs_filt : ∑ d ∈ Finset.Icc 1 U₀, ((μ d : ℤ) : ℝ) * RzR z d *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d ∣ N - a * q),
            RzR z ((N - a * q) / d) * Real.log (((N - a * q) / d : ℕ) : ℝ) * Real.log (q : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), ((μ d : ℤ) : ℝ) *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d ∣ N - a * q),
            RzR z ((N - a * q) / d) * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) * Real.log (q : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdU : d ≤ U₀ := (Finset.mem_Icc.mp hd).2
      rw [RzR_eq_iff_Z (Real.exp_pos _).le]
      by_cases hrc : isRoughCop N Z d
      · rw [if_pos hrc, if_pos hrc.2.1, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun q hq => ?_
        have hhd := (Finset.mem_filter.mp hq).2.2
        have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hv_pos : 1 ≤ N - a * q := by
          have := lt_of_le_of_lt (Nat.mul_le_mul_left a hqle) haq₂; omega
        have hcast_div : (((N - a * q) / d : ℕ) : ℝ) = ((N - a * q : ℕ) : ℝ) / (d : ℝ) := by
          rw [eq_div_iff (by exact_mod_cast (by omega : d ≠ 0) : (d : ℝ) ≠ 0)]
          exact_mod_cast (Nat.div_mul_cancel hhd)
        rw [hcast_div, Real.log_div (by exact_mod_cast (by omega : N - a * q ≠ 0))
          (by exact_mod_cast (by omega : d ≠ 0))]
      · rw [if_neg hrc]
        by_cases hr : ∀ p ∈ d.primeFactors, Z < p
        · have hnc : ¬ Nat.Coprime d N := fun hc => hrc ⟨hd1, hr, hc⟩
          have hd_le_sq : d ≤ U₀ * U₀ := hdU.trans (Nat.le_mul_of_pos_right U₀ (by omega))
          rw [hnot_copN_empty d hd1 hd_le_sq hnc, Finset.sum_empty, mul_zero]
        · rw [if_neg hr, mul_zero, zero_mul]
    rw [hlhs_filt, hmain_swap, ← Finset.sum_sub_distrib]
    -- Apply rough_prog_eval to each d in filtered range
    have hper_d : ∀ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
        |((μ d : ℤ) : ℝ) *
            (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d ∣ N - a * q),
              RzR z ((N - a * q) / d) * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) * Real.log (q : ℝ)) -
          ((μ d : ℤ) : ℝ) * ((Va N a z / (Nat.totient d : ℝ)) *
            ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) * Real.log (q : ℝ))| ≤
        (L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
          L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50)) +
        (((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) +
        (|fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L ^ 2)) := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hrc := (Finset.mem_filter.mp hd).2
      rw [← mul_sub, abs_mul]
      let wd : ℕ → ℝ := fun q => Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)
      have hwd_bd : ∀ q ∈ Finset.Icc q₁ q₂, 0 ≤ wd q ∧ wd q ≤ L := by
        intro q hq
        have hqIa : q ∈ Ia := by rw [hIa_eq]; exact hq
        have hu1_le : u₁ ≤ N - a * q := (Finset.mem_filter.mp hqIa).2.2.1
        have hd_le_v : d ≤ N - a * q := hdI.2.trans (hU₀_le_u₁.trans hu1_le)
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdI.1
        have hv_le_N : N - a * q ≤ N := Nat.sub_le N _
        dsimp only [wd]
        constructor
        · have h1 : (d : ℝ) ≤ ((N - a * q : ℕ) : ℝ) := by exact_mod_cast hd_le_v
          linarith only [Real.log_le_log hd_pos h1]
        · have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdI.1)
          have hlogv_le : Real.log ((N - a * q : ℕ) : ℝ) ≤ L :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < N - a * q)) (by exact_mod_cast hv_le_N)
          linarith only [hlogd_nn, hlogv_le]
      have hwd_anti : ∀ q ∈ Finset.Icc q₁ (q₂ - 1), wd (q + 1) ≤ wd q := by
        intro q hq
        have hq1_le : q + 1 ≤ q₂ := by have := (Finset.mem_Icc.mp hq).2; omega
        have hv1_pos : 1 ≤ N - a * (q + 1) := by
          have := lt_of_le_of_lt (Nat.mul_le_mul_left a hq1_le) haq₂; omega
        have hv_mono : N - a * (q + 1) ≤ N - a * q := Nat.sub_le_sub_left (Nat.mul_le_mul_left a (Nat.le_succ q)) N
        dsimp only [wd]
        have h1 : (0 : ℝ) < ((N - a * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hv1_pos
        have h2 : ((N - a * (q + 1) : ℕ) : ℝ) ≤ ((N - a * q : ℕ) : ℝ) := by exact_mod_cast hv_mono
        linarith only [Real.log_le_log h1 h2]
      have hcop_da : Nat.Coprime d a := by
        refine Nat.coprime_of_dvd fun p hp hpd hpa => ?_
        have h1 := hrc.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
        have h2 := ha_pf_Z p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
        omega
      have heval := rough_prog_eval (R₀ := R₀) (by linarith only [hz8] : 2 ≤ z) rfl hEven ha1 hcop_aN
        hdI.1 hrc.2.1 hrc.2.2 hcop_da hq₁_gt_Z hq12 hq₂_ge2 haq₂ wd hLpos.le hwd_bd hwd_anti
        (fun m c hm hcm => hgrh_w m c q₁ q₂ wd L hm hcm (by omega) hq12 hq₂_ge2 hwd_bd hwd_anti)
      -- Bound the 3 terms of heval using our Pa bounds and multiply by |mu d| <= 1 (keeping |mu d| on term 3 for |fH d|!)
      have hmu1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hterm1 : L * L * (((q₂ : ℝ) / (d : ℝ)) *
            (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
            ((Pa.powersetCard (R₀ + 1)).card : ℝ)) ≤
          L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
            L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
        have h1 := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hPa_card_inv (show 0 ≤ (q₂ : ℝ) / (d : ℝ) by positivity))
          hcard_R1) (mul_nonneg hLpos.le hLpos.le)
        exact h1.trans_eq (by ring)
      have hterm2 : ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) *
              (Real.log (2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 ≤
          ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
        have hpt : ∀ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) *
              (Real.log (2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 ≤
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
          intro T hT
          have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hTle := (Finset.mem_filter.mp hT).2
          have hTprod : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) := by
            have h1 : ∏ p ∈ T, p ≤ Z ^ T.card := by
              calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, Z := Finset.prod_le_prod' fun p hp =>
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub hp)).1).2
                _ = Z ^ T.card := Finset.prod_const Z
            have h2 : (Z : ℝ) ^ T.card ≤ (Z : ℝ) ^ (R₀ + 1) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Z)) (by omega)
            have h3 : (N : ℝ) ^ ((1 : ℝ) / 50) ≤ (N : ℝ) := by
              calc _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
                _ = (N : ℝ) := Real.rpow_one _
            exact (by exact_mod_cast h1 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (Z : ℝ) ^ T.card).trans
              (h2.trans (hZR_le.trans h3))
          have harg : 2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ) ≤ (N : ℝ) ^ 4 := by
            rw [Nat.cast_mul]
            have hdN : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hdI.2.trans hU₀_le_N)
            have hqN : (q₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q₂ ≤ N by nlinarith only [ha1, haq₂])
            have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
            calc 2 * ((d : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ)) * (q₂ : ℝ)
                ≤ (N : ℝ) * ((N : ℝ) * (N : ℝ)) * (N : ℝ) := by gcongr
              _ = (N : ℝ) ^ 4 := by ring
          have hlog_bd : Real.log (2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ)) ≤ 4 * L := by
            have hpos : 0 < 2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ) := by
              have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' fun p hp => (hPa_prim p (hTsub hp)).1.one_le
              have h1 : (0 : ℝ) < ((d * ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdI.1 hTpos
              have h2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
              positivity
            calc _ ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log hpos harg
              _ = 4 * L := by rw [Real.log_pow]; push_cast; rfl
          have hlog_nn : 0 ≤ Real.log (2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ)) := by
            apply Real.log_nonneg
            have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' fun p hp => (hPa_prim p (hTsub hp)).1.one_le
            have hdT1 : (1 : ℝ) ≤ ((d * ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hdI.1 hTpos
            have hq22 : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_ge2
            nlinarith only [hdT1, hq22]
          gcongr
        calc _ ≤ ((Pa.powerset.filter (fun T => T.card ≤ R₀)).card : ℝ) *
              ((C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) := by
              simpa [Finset.sum_const] using Finset.sum_le_sum hpt
          _ ≤ (((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50)) *
              ((C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_R0 (by positivity)
          _ = _ := by ring
      have hqsum_le : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, wd q * Real.log (q : ℝ) ≤
          (q₂ : ℝ) * L ^ 2 := by
        calc _ ≤ ∑ _q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, L ^ 2 := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqI := (Finset.mem_filter.mp hq).1
              have hqpr := (Finset.mem_filter.mp hq).2
              have hqN : q ≤ N := by have hle := (Finset.mem_Icc.mp hqI).2; nlinarith only [hle, ha1, haq₂]
              have hlogq : Real.log (q : ℝ) ≤ L :=
                Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast hqN)
              have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqpr.one_le)
              calc wd q * Real.log (q : ℝ) ≤ L * L := mul_le_mul (hwd_bd q hqI).2 hlogq hlogq_nn hLpos.le
                _ = L ^ 2 := (sq L).symm
          _ = (((Finset.Icc q₁ q₂).filter Nat.Prime).card : ℝ) * L ^ 2 := by simp [Finset.sum_const]
          _ ≤ (q₂ : ℝ) * L ^ 2 := by
              gcongr
              exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      have hterm3 : |((μ d : ℤ) : ℝ)| *
            ((1 / (Nat.totient d : ℝ)) *
              |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
                (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
              (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, wd q * Real.log (q : ℝ))) ≤
          |fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L ^ 2) := by
        have hfH_abs : |fH N Z d| = |((μ d : ℤ) : ℝ)| * (1 / (Nat.totient d : ℝ)) := by
          have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdI.1
          unfold fH; rw [if_pos hrc, abs_div, abs_of_pos hphi_pos, div_eq_mul_inv, one_div]
        rw [hfH_abs, ← mul_assoc, ← mul_assoc]
        have hqnn : 0 ≤ ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, wd q * Real.log (q : ℝ) :=
          Finset.sum_nonneg fun q hq => mul_nonneg (hwd_bd q (Finset.mem_filter.mp hq).1).1
            (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
        have hfac_nn : 0 ≤ |((μ d : ℤ) : ℝ)| * (1 / (Nat.totient d : ℝ)) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hVa_trunc hfac_nn) hqsum_le hqnn (by positivity)
      have hcomb := mul_le_mul_of_nonneg_left heval (abs_nonneg ((μ d : ℤ) : ℝ))
      simp only [mul_add] at hcomb
      have ha_bd : |((μ d : ℤ) : ℝ)| *
            (L * L * (((q₂ : ℝ) / (d : ℝ)) *
              (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
              ((Pa.powersetCard (R₀ + 1)).card : ℝ))) ≤
          L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
            L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
        calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmu1 (by positivity)
          _ = _ := one_mul _
          _ ≤ _ := hterm1
      have hb_bd : |((μ d : ℤ) : ℝ)| *
            (∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
              (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) *
                (Real.log (2 * ((d * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2) ≤
          ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
        calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmu1 (Finset.sum_nonneg fun _ _ => by positivity)
          _ = _ := one_mul _
          _ ≤ _ := hterm2
      linarith only [hcomb, ha_bd, hb_bd, hterm3]
    -- Sum hper_d over d in [1, U0]
    have hharm_U0 : ∑ d ∈ Finset.Icc 1 U₀, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
      have h1 := harmonic_Icc_le_one_add_log (by omega : 1 ≤ U₀)
      have h2 : Real.log (U₀ : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < U₀)) (by exact_mod_cast hU₀_le_N)
      linarith only [h1, h2, hL10]
    have hsub_d : (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d) ⊆ Finset.Icc 1 U₀ :=
      Finset.filter_subset _ _
    have hcard_d : (((Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d)).card : ℝ) ≤ (U₀ : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
            ((L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
              L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50)) +
            (((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) +
            (|fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L ^ 2))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_d)
      _ ≤ 2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
          (U₀ : ℝ) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) +
          (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 +
          2 * Cm * L ^ 4 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
          simp only [Finset.sum_add_distrib]
          have hs_a : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) ≤
              2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
            have hrew : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                  L ^ 2 * ((q₂ : ℝ) / (d : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) =
                (L ^ 2 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) *
                  ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), (1 : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hrew]
            calc _ ≤ (L ^ 2 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * (2 * L) :=
                  mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity)).trans hharm_U0)
                    (by positivity)
              _ = _ := by ring
          have hs_b : ∑ _d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) ≤ (U₀ : ℝ) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right hcard_d (by positivity)
          have hs_c : ∑ _d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
                  (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤
              (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
                (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have := mul_le_mul_of_nonneg_right hcard_d
              (show 0 ≤ ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
                (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 by positivity)
            linarith only [this]
          have hs_d : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                |fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L ^ 2) ≤
              2 * Cm * L ^ 4 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
            have hrew : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
                  |fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L ^ 2) =
                (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) * ((q₂ : ℝ) * L ^ 2)) *
                  ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), |fH N Z d| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            rw [hrew]
            calc _ ≤ (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) * ((q₂ : ℝ) * L ^ 2)) * (Cm * L ^ 2) :=
                  mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => abs_nonneg _)).trans hsum_fH_abs)
                    (by positivity)
              _ = _ := by ring
          linarith only [hs_a, hs_b, hs_c, hs_d]
  -- Step 1 + Steps 2–3 for T2a (split into coprime and non-coprime parts)
  have hT2_split : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀,
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ) =
      (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => Nat.Coprime d ℓ),
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)) +
      (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hT2_deg := T2a_degenerate_le (by omega) (by linarith) rfl (by omega) hU₀_le_N
    ha1 hcop_aN ha_pf_Z hq12 hq₁_gt_Usq haq₂
  dsimp only at hT2_deg
  -- Evaluate T2_cop via rough_prog_eval with w = 1
  have hT2_cop_err :
      |∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => Nat.Coprime d ℓ),
          ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
            RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)) -
        Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
            ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              Λ ℓ / (Nat.totient ℓ : ℝ)| ≤
      4 * (q₂ : ℝ) * L ^ 4 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
      ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) +
      ((U₀ : ℝ) ^ 2) * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
        (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 +
      12 * Cm * L ^ 5 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
    -- Rewrite both sides as sum over (d, l) with isRoughCop N Z d and isRoughCop (d*N) Z l
    have hmain_swap2 : Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
            ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              Λ ℓ / (Nat.totient ℓ : ℝ) =
        ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            ((μ d : ℤ) : ℝ) * Λ ℓ * ((Va N a z / (Nat.totient (d * ℓ) : ℝ)) *
              ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Va N a z * (Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
            ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              Λ ℓ / (Nat.totient ℓ : ℝ)) =
          ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
            ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              ((μ d : ℤ) : ℝ) * Λ ℓ * (Va N a z / (Nat.totient (d * ℓ) : ℝ)) *
                ((1 : ℝ) * Real.log (q : ℝ)) := by
        intro q _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hrc : isRoughCop N Z d
        · rw [if_pos hrc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          have hrc_ℓ := (Finset.mem_filter.mp hℓ).2
          have hcop_dℓ : Nat.Coprime d ℓ := (Nat.coprime_mul_iff_right.mp hrc_ℓ.2.2).1.symm
          unfold fH; rw [if_pos hrc, Nat.totient_mul hcop_dℓ, Nat.cast_mul]; ring
        · rw [if_neg hrc]; unfold fH; rw [if_neg hrc, zero_mul, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
    have hlhs_filt2 : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => Nat.Coprime d ℓ),
          ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
            RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            ((μ d : ℤ) : ℝ) * Λ ℓ *
            (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
              RzR z ((N - a * q) / (d * ℓ)) * (1 : ℝ) * Real.log (q : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdU : d ≤ U₀ := (Finset.mem_Icc.mp hd).2
      by_cases hrc_d : isRoughCop N Z d
      · rw [if_pos hrc_d, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hℓU : ℓ ≤ U₀ := (Finset.mem_Icc.mp hℓ).2
        rw [RzR_eq_iff_Z (Real.exp_pos _).le]
        by_cases hrc_ℓ : isRoughCop (d * N) Z ℓ
        · have hcop_dℓ : Nat.Coprime d ℓ := (Nat.coprime_mul_iff_right.mp hrc_ℓ.2.2).1.symm
          have hcop_ℓN : Nat.Coprime ℓ N := (Nat.coprime_mul_iff_right.mp hrc_ℓ.2.2).2
          have hrc_dℓ : isRoughCop N Z (d * ℓ) := isRoughCop_mul_iff.mpr ⟨hrc_d, ⟨hℓ1, hrc_ℓ.2.1, hcop_ℓN⟩⟩
          rw [if_pos hcop_dℓ, if_pos hrc_ℓ, if_pos hrc_dℓ.2.1, mul_one]
          congr 1; refine Finset.sum_congr rfl fun q _ => by ring
        · rw [if_neg hrc_ℓ]
          by_cases hcop_dℓ : Nat.Coprime d ℓ
          · rw [if_pos hcop_dℓ]
            by_cases hr_dℓ : ∀ p ∈ (d * ℓ).primeFactors, Z < p
            · have hr_ℓ : ∀ p ∈ ℓ.primeFactors, Z < p := fun p hp =>
                hr_dℓ p (by rw [Nat.primeFactors_mul (by omega) (by omega)]; exact Finset.mem_union_right _ hp)
              have hnc_ℓN : ¬ Nat.Coprime ℓ N := fun hc =>
                hrc_ℓ ⟨hℓ1, hr_ℓ, Nat.coprime_mul_iff_right.mpr ⟨hcop_dℓ.symm, hc⟩⟩
              have hnc_dℓN : ¬ Nat.Coprime (d * ℓ) N := fun hc => hnc_ℓN (Nat.coprime_mul_iff_left.mp hc).2
              rw [hnot_copN_empty (d * ℓ) (Nat.mul_pos hd1 hℓ1) (Nat.mul_le_mul hdU hℓU) hnc_dℓN,
                Finset.sum_empty, mul_zero]
            · rw [if_neg hr_dℓ, mul_zero, zero_mul]
          · rw [if_neg hcop_dℓ]
      · rw [if_neg hrc_d]
        refine Finset.sum_eq_zero fun ℓ hℓ => ?_
        have hℓI := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
        rw [RzR_eq_iff_Z (Real.exp_pos _).le]
        by_cases hr_dℓ : ∀ p ∈ (d * ℓ).primeFactors, Z < p
        · have hr_d : ∀ p ∈ d.primeFactors, Z < p := fun p hp =>
            hr_dℓ p (by rw [Nat.primeFactors_mul (by omega) (by omega)]; exact Finset.mem_union_left _ hp)
          have hnc_dN : ¬ Nat.Coprime d N := fun hc => hrc_d ⟨hd1, hr_d, hc⟩
          have hnc_dℓN : ¬ Nat.Coprime (d * ℓ) N := fun hc => hnc_dN (Nat.coprime_mul_iff_left.mp hc).1
          rw [hnot_copN_empty (d * ℓ) (Nat.mul_pos hd1 hℓI.1) (Nat.mul_le_mul hdU hℓI.2) hnc_dℓN,
            Finset.sum_empty, mul_zero]
        · rw [if_neg hr_dℓ, mul_zero, zero_mul]
    rw [hlhs_filt2, hmain_swap2, ← Finset.sum_sub_distrib]
    -- Apply rough_prog_eval to each (d, l) with w = 1 and B = 1
    have hper_dℓ : ∀ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
        ∀ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
        |((μ d : ℤ) : ℝ) * Λ ℓ *
            (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
              RzR z ((N - a * q) / (d * ℓ)) * (1 : ℝ) * Real.log (q : ℝ)) -
          ((μ d : ℤ) : ℝ) * Λ ℓ * ((Va N a z / (Nat.totient (d * ℓ) : ℝ)) *
            ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ))| ≤
        (Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
          L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50)) +
        (L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) +
        (|fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L)) := by
      intro d hd ℓ hℓ
      have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hrc_d := (Finset.mem_filter.mp hd).2
      have hℓI := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
      have hrc_ℓ := (Finset.mem_filter.mp hℓ).2
      have hcop_dℓ : Nat.Coprime d ℓ := (Nat.coprime_mul_iff_right.mp hrc_ℓ.2.2).1.symm
      have hcop_ℓN : Nat.Coprime ℓ N := (Nat.coprime_mul_iff_right.mp hrc_ℓ.2.2).2
      have hrc_dℓ : isRoughCop N Z (d * ℓ) := isRoughCop_mul_iff.mpr ⟨hrc_d, ⟨hℓI.1, hrc_ℓ.2.1, hcop_ℓN⟩⟩
      have hcop_dℓa : Nat.Coprime (d * ℓ) a := by
        refine Nat.coprime_of_dvd fun p hp hpdl hpa => ?_
        have h1 := hrc_dℓ.2.1 p (Nat.mem_primeFactors.mpr ⟨hp, hpdl, by have := hrc_dℓ.1; omega⟩)
        have h2 := ha_pf_Z p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩); omega
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hLam_le : Λ ℓ ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hℓI.1) (by exact_mod_cast (hℓI.2.trans hU₀_le_N)))
      have hmu1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have heval := rough_prog_eval (R₀ := R₀) (by linarith only [hz8] : 2 ≤ z) rfl hEven ha1 hcop_aN
        hrc_dℓ.1 hrc_dℓ.2.1 hrc_dℓ.2.2 hcop_dℓa hq₁_gt_Z hq12 hq₂_ge2 haq₂ (fun _ => (1 : ℝ)) zero_le_one
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => le_rfl)
        (fun m c hm hcm => hgrh_w m c q₁ q₂ (fun _ => (1 : ℝ)) 1 hm hcm (by omega) hq12 hq₂_ge2
          (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => le_rfl))
      have hterm1 : 1 * L * (((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) *
            (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
            ((Pa.powersetCard (R₀ + 1)).card : ℝ)) ≤
          L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
            L * (N : ℝ) ^ ((1 : ℝ) / 50) := by
        have h1 := mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hPa_card_inv (show 0 ≤ (q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) by positivity))
          hcard_R1) hLpos.le
        rw [one_mul]; exact h1.trans_eq (by ring)
      have hterm2 : ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (C_grh + 4) * 1 * Real.sqrt (q₂ : ℝ) *
              (Real.log (2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 ≤
          ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
        have hpt : ∀ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (C_grh + 4) * 1 * Real.sqrt (q₂ : ℝ) *
              (Real.log (2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 ≤
            (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
          intro T hT
          have hTsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
          have hTle := (Finset.mem_filter.mp hT).2
          have hTprod : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) := by
            have h1 : ∏ p ∈ T, p ≤ Z ^ T.card :=
              (Finset.prod_le_prod' fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub hp)).1).2).trans_eq
                (Finset.prod_const Z)
            have h2 : (Z : ℝ) ^ T.card ≤ (Z : ℝ) ^ (R₀ + 1) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ Z)) (by omega)
            have h3 : (N : ℝ) ^ ((1 : ℝ) / 50) ≤ (N : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)).trans_eq (Real.rpow_one _)
            exact (by exact_mod_cast h1 : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (Z : ℝ) ^ T.card).trans (h2.trans (hZR_le.trans h3))
          have hdl_le_N : ((d * ℓ : ℕ) : ℝ) ≤ (N : ℝ) := by
            have h1 : (d * ℓ : ℕ) ≤ U₀ * U₀ := Nat.mul_le_mul hdI.2 hℓI.2
            have h2 : (U₀ : ℝ) * (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
              have hu := Nat.floor_le (show 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 10) by positivity)
              calc (U₀ : ℝ) * (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((1 : ℝ) / 10) :=
                    mul_le_mul hu hu (Nat.cast_nonneg _) (by positivity)
                _ = (N : ℝ) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hNpos]; norm_num
            have h3 : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)).trans_eq (Real.rpow_one _)
            exact (by exact_mod_cast h1 : ((d * ℓ : ℕ) : ℝ) ≤ (U₀ : ℝ) * (U₀ : ℝ)).trans (h2.trans h3)
          have harg : 2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ) ≤ (N : ℝ) ^ 4 := by
            rw [Nat.cast_mul]
            have hqN : (q₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q₂ ≤ N by nlinarith only [ha1, haq₂])
            have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
            calc 2 * (((d * ℓ : ℕ) : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ)) * (q₂ : ℝ)
                ≤ (N : ℝ) * ((N : ℝ) * (N : ℝ)) * (N : ℝ) := by gcongr
              _ = (N : ℝ) ^ 4 := by ring
          have hlog_bd : Real.log (2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ)) ≤ 4 * L := by
            have hpos : 0 < 2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ) := by
              have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' fun p hp => (hPa_prim p (hTsub hp)).1.one_le
              have h1 : (0 : ℝ) < ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hrc_dℓ.1 hTpos
              have h2 : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
              positivity
            calc _ ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log hpos harg
              _ = 4 * L := by rw [Real.log_pow]; push_cast; rfl
          have hlog_nn : 0 ≤ Real.log (2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ)) := by
            apply Real.log_nonneg
            have hTpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' fun p hp => (hPa_prim p (hTsub hp)).1.one_le
            have hdT1 : (1 : ℝ) ≤ ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hrc_dℓ.1 hTpos
            have hq22 : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂_ge2
            nlinarith only [hdT1, hq22]
          rw [mul_one]; gcongr
        calc _ ≤ ((Pa.powerset.filter (fun T => T.card ≤ R₀)).card : ℝ) *
              ((C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) := by
              simpa [Finset.sum_const] using Finset.sum_le_sum hpt
          _ ≤ (((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50)) *
              ((C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) :=
              mul_le_mul_of_nonneg_right hcard_R0 (by positivity)
          _ = _ := by ring
      have hqsum_le : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ) ≤
          (q₂ : ℝ) * L := by
        calc _ ≤ ∑ _q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, L := by
              refine Finset.sum_le_sum fun q hq => ?_
              rw [one_mul]
              have hqN : q ≤ N := by have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2; nlinarith only [hle, ha1, haq₂]
              exact Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hq).2.pos) (by exact_mod_cast hqN)
          _ = (((Finset.Icc q₁ q₂).filter Nat.Prime).card : ℝ) * L := by simp [Finset.sum_const]
          _ ≤ (q₂ : ℝ) * L := by gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      have hterm3 : |((μ d : ℤ) : ℝ)| * Λ ℓ *
            ((1 / (Nat.totient (d * ℓ) : ℝ)) *
              |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
                (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
              (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ))) ≤
          |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L) := by
        have hrew : |((μ d : ℤ) : ℝ)| * Λ ℓ * (1 / (Nat.totient (d * ℓ) : ℝ)) =
            |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) := by
          have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdI.1
          unfold fH; rw [if_pos hrc_d, abs_div, abs_of_pos hphi_pos,
            Nat.totient_mul hcop_dℓ, Nat.cast_mul]; ring
        have hnn : 0 ≤ |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) :=
          mul_nonneg (abs_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
        have hqnn : 0 ≤ ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ) :=
          Finset.sum_nonneg fun q hq => by rw [one_mul]; exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le)
        calc |((μ d : ℤ) : ℝ)| * Λ ℓ *
                ((1 / (Nat.totient (d * ℓ) : ℝ)) *
                  |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
                    (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
                  (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ)))
            = (|fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ))) *
                |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
                  (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
                (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, (1 : ℝ) * Real.log (q : ℝ)) := by
              rw [← hrew]; ring
          _ ≤ (|fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ))) *
                (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L) := by gcongr
      have hcomb := mul_le_mul_of_nonneg_left heval
        (mul_nonneg (abs_nonneg ((μ d : ℤ) : ℝ)) (ArithmeticFunction.vonMangoldt_nonneg (n := ℓ)))
      simp only [mul_add] at hcomb
      have ha_bd : |((μ d : ℤ) : ℝ)| * Λ ℓ *
            (1 * L * (((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) *
              (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
              ((Pa.powersetCard (R₀ + 1)).card : ℝ))) ≤
          Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
            L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
        have h1 : |((μ d : ℤ) : ℝ)| * Λ ℓ ≤ Λ ℓ := by
          calc _ ≤ 1 * Λ ℓ := mul_le_mul_of_nonneg_right hmu1 ArithmeticFunction.vonMangoldt_nonneg
            _ = Λ ℓ := one_mul _
        have h2 := mul_le_mul h1 hterm1 (by positivity) ArithmeticFunction.vonMangoldt_nonneg
        have h3 : Λ ℓ * (L * (N : ℝ) ^ ((1 : ℝ) / 50)) ≤ L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
          calc _ ≤ L * (L * (N : ℝ) ^ ((1 : ℝ) / 50)) := mul_le_mul_of_nonneg_right hLam_le (by positivity)
            _ = _ := by ring
        linarith only [h2, h3]
      have hb_bd : |((μ d : ℤ) : ℝ)| * Λ ℓ *
            (∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
              (C_grh + 4) * 1 * Real.sqrt (q₂ : ℝ) *
                (Real.log (2 * ((d * ℓ * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2) ≤
          L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
        have h1 : |((μ d : ℤ) : ℝ)| * Λ ℓ ≤ L := by
          calc _ ≤ 1 * L := mul_le_mul hmu1 hLam_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
            _ = L := one_mul L
        have h2 := mul_le_mul h1 hterm2 (Finset.sum_nonneg fun _ _ => by positivity) hLpos.le
        linarith only [h2]
      linarith only [hcomb, ha_bd, hb_bd, hterm3]
    -- Sum hper_dℓ over d and l
    have hharm_U0 : ∑ k ∈ Finset.Icc 1 U₀, (1 : ℝ) / (k : ℝ) ≤ 2 * L := by
      have h1 := harmonic_Icc_le_one_add_log (by omega : 1 ≤ U₀)
      have h2 : Real.log (U₀ : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < U₀)) (by exact_mod_cast hU₀_le_N)
      linarith only [h1, h2, hL10]
    have hsum_Lam_div : ∑ ℓ ∈ Finset.Icc 1 U₀, Λ ℓ / (ℓ : ℝ) ≤ 2 * L ^ 2 := by
      calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 U₀, L * ((1 : ℝ) / (ℓ : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓI := Finset.mem_Icc.mp hℓ
            have hLℓ : Λ ℓ ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hℓI.1) (by exact_mod_cast (hℓI.2.trans hU₀_le_N)))
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hLℓ (Nat.cast_nonneg _)
        _ = L * ∑ ℓ ∈ Finset.Icc 1 U₀, (1 : ℝ) / (ℓ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hharm_U0 hLpos.le
        _ = 2 * L ^ 2 := by ring
    have hsum_Lam_phi : ∑ ℓ ∈ Finset.Icc 1 U₀, Λ ℓ / (Nat.totient ℓ : ℝ) ≤ 6 * L ^ 2 := by
      calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 U₀, 2 * L * ((1 : ℝ) / (ℓ : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓI := Finset.mem_Icc.mp hℓ
            have hLℓ : Λ ℓ ≤ L := ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hℓI.1) (by exact_mod_cast (hℓI.2.trans hU₀_le_N)))
            by_cases h0 : Λ ℓ = 0
            · rw [h0, zero_div]; positivity
            · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff ℓ).mp
                (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0)
              have hphi : ((p ^ k : ℕ) : ℝ) / 2 ≤ (Nat.totient (p ^ k) : ℝ) := by
                rw [Nat.totient_prime_pow hp hk]
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
                have hpk : ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
                  rw [← pow_succ, show k - 1 + 1 = k by omega]; push_cast; rfl
                rw [hpk, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
                nlinarith only [hp2, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (k - 1)]
              have hphi_pos : (0 : ℝ) < (Nat.totient (p ^ k) : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
              have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
              rw [div_le_iff₀ hphi_pos]
              calc Λ (p ^ k) ≤ L := hLℓ
                _ = (2 * L * (1 / ((p ^ k : ℕ) : ℝ))) * (((p ^ k : ℕ) : ℝ) / 2) := by field_simp [hpk_pos.ne']
                _ ≤ (2 * L * (1 / ((p ^ k : ℕ) : ℝ))) * (Nat.totient (p ^ k) : ℝ) :=
                    mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = 2 * L * ∑ ℓ ∈ Finset.Icc 1 U₀, (1 : ℝ) / (ℓ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * L * (2 * L) := mul_le_mul_of_nonneg_left hharm_U0 (by positivity)
        _ ≤ 6 * L ^ 2 := by nlinarith only [sq_nonneg L]
    refine le_trans (b := ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
      ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
        ((Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
          L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50)) +
        (L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) +
        (|fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L)))) ?_ ?_
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ => hper_dℓ d hd ℓ hℓ)
    have hsub_d : (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d) ⊆ Finset.Icc 1 U₀ := Finset.filter_subset _ _
    have hcard_U : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 U₀ → (s.card : ℝ) ≤ (U₀ : ℝ) := fun s hs => by
      exact_mod_cast (Finset.card_le_card hs).trans (by simp [Nat.card_Icc])
    simp only [Finset.sum_add_distrib]
    have hs1 : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) ≤
        4 * (q₂ : ℝ) * L ^ 4 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) ≤
          ((q₂ : ℝ) * L * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((1 : ℝ) / (d : ℝ)) * (2 * L ^ 2) := by
        intro d _
        have hrew : ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ)) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) =
            ((q₂ : ℝ) * L * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((1 : ℝ) / (d : ℝ)) *
              ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ), Λ ℓ / (ℓ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_mul]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans hsum_Lam_div)
          (by positivity)
      calc _ ≤ ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
              ((q₂ : ℝ) * L * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((1 : ℝ) / (d : ℝ)) * (2 * L ^ 2) :=
            Finset.sum_le_sum h1
        _ = (2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) *
              ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity)).trans hharm_U0)
              (by positivity)
        _ = 4 * (q₂ : ℝ) * L ^ 4 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by ring
    have hs2 : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ _ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) ≤ ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
      calc _ ≤ ∑ _d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
              ((U₀ : ℝ) * (L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50))) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_U _ (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (U₀ : ℝ) * ((U₀ : ℝ) * (L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_U _ hsub_d) (by positivity)
        _ = ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by ring
    have hs3 : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ _ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤
        ((U₀ : ℝ) ^ 2) * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
      set K := L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
        (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2
      have hK_nn : 0 ≤ K := by positivity
      calc _ ≤ ∑ _d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), ((U₀ : ℝ) * K) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_U _ (Finset.filter_subset _ _)) hK_nn
        _ ≤ (U₀ : ℝ) * ((U₀ : ℝ) * K) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_U _ hsub_d) (by positivity)
        _ = _ := by dsimp only [K]; ring
    have hs4 : ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L) ≤
        12 * Cm * L ^ 5 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d),
          ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
            |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L) ≤
          (|fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L)) * (6 * L ^ 2) := by
        intro d _
        have hrew : ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              |fH N Z d| * (Λ ℓ / (Nat.totient ℓ : ℝ)) * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L) =
            (|fH N Z d| * (2 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * ((q₂ : ℝ) * L)) *
              ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ), Λ ℓ / (Nat.totient ℓ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))).trans hsum_Lam_phi)
          (by positivity)
      calc _ ≤ (12 * L ^ 3 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) *
              ∑ d ∈ (Finset.Icc 1 U₀).filter (fun d => isRoughCop N Z d), |fH N Z d| := by
            refine (Finset.sum_le_sum h1).trans_eq ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (12 * L ^ 3 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) * (Cm * L ^ 2) :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => abs_nonneg _)).trans hsum_fH_abs)
              (by positivity)
        _ = 12 * Cm * L ^ 5 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) := by ring
    linarith only [hs1, hs2, hs3, hs4]
  -- Step 5: replace Va * sum log q * Bval(N - a*q) with Sa * sum log q
  have hBval_diff :
      |Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) -
        KcThm16.Sa N a * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ)| ≤
      (q₂ : ℝ) * L ^ (-(A + 3)) := by
    have hVa_E : Va N a z * Econst N z = KcThm16.Sa N a :=
      Va_mul_Econst_eq_Sa (by omega) hEven (by linarith) ha1 hcop_aN
        (fun p hp => (ha_pf p hp).trans hexp_pf)
    have hVa_le1 : 0 ≤ Va N a z ∧ Va N a z ≤ 1 := by
      unfold Va
      constructor
      · refine Finset.prod_nonneg fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
        have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · calc ∏ p ∈ Pa, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤ ∏ _p ∈ Pa, (1 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
              · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
                have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPa_prim p hp).2
                have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr (by linarith only [hp3])
                linarith only [this]
          _ = 1 := Finset.prod_const_one
    rw [← hVa_E, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg hVa_le1.1,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum_err : |∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          (Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Econst N z * Real.log (q : ℝ))| ≤
        (q₂ : ℝ) * L ^ (-(A + 3)) := by
      calc _ ≤ ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              |Real.log (q : ℝ) * (Bval N Z U₀ U₀ (N - a * q) - Econst N z)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun q _ => by congr 1; ring
        _ ≤ ∑ _q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, L * L ^ (-(A + 4)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqI := (Finset.mem_filter.mp hq).1
            have hqpr := (Finset.mem_filter.mp hq).2
            have hqle := (Finset.mem_Icc.mp hqI).2
            have hv1 : 1 ≤ N - a * q := by have := lt_of_le_of_lt (Nat.mul_le_mul_left a hqle) haq₂; omega
            have hvN : N - a * q ≤ N := Nat.sub_le N _
            have hlogq : Real.log (q : ℝ) ≤ L :=
              Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast (show q ≤ N by nlinarith only [hqle, ha1, haq₂]))
            have hB := hBval N hNB (N - a * q) hv1 hvN
            rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hqpr.one_le))]
            exact mul_le_mul hlogq hB (abs_nonneg _) hLpos.le
        _ = (((Finset.Icc q₁ q₂).filter Nat.Prime).card : ℝ) * (L * L ^ (-(A + 4))) := by simp [Finset.sum_const]
        _ ≤ (q₂ : ℝ) * (L * L ^ (-(A + 4))) := by
            gcongr; exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
        _ = (q₂ : ℝ) * L ^ (-(A + 3)) := by
            congr 1; conv_lhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add hLpos]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right hVa_le1.2 (abs_nonneg _)).trans (by rw [one_mul]; exact hsum_err)
  -- Check exact algebraic combination of T1 main - T2 main = Va * sum log q * Bval
  have hBval_comb :
      Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀,
            fH N Z d * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ)) -
      Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
            ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
              Λ ℓ / (Nat.totient ℓ : ℝ) =
      Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; unfold Bval
    refine Finset.sum_congr rfl fun d _ => by ring
  -- Combine all error terms into (N / a) * L^(-(A + 1)) + N^(9/10)
  have hErr_q2 : 4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) +
      (2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        2 * Cm * L ^ 4 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        4 * (q₂ : ℝ) * L ^ 4 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        12 * Cm * L ^ 5 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) +
      (q₂ : ℝ) * L ^ (-(A + 3)) ≤ ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) := by
    have hZ_half : z / 2 ≤ (Z : ℝ) := by
      have hlt : z < (Z : ℝ) + 1 := Nat.lt_floor_add_one z
      linarith only [hlt, hz8]
    have hp1 : 4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) ≤ (q₂ : ℝ) * ((1 / 8) * L ^ (-(A + 1))) := by
      have h1 : 4 * L ^ 3 / (Z : ℝ) ≤ 8 * L ^ 3 / z := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < Z)) (Real.exp_pos _)]
        nlinarith only [hZ_half, pow_nonneg hLpos.le 3]
      calc 4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) = (q₂ : ℝ) * (4 * L ^ 3 / (Z : ℝ)) := by ring
        _ ≤ (q₂ : ℝ) * (8 * L ^ 3 / z) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ (q₂ : ℝ) * ((1 / 8) * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_left hdeg_bd (Nat.cast_nonneg _)
    have hp2 : 2 * (q₂ : ℝ) * L ^ 3 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        2 * Cm * L ^ 4 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        4 * (q₂ : ℝ) * L ^ 4 * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) +
        12 * Cm * L ^ 5 * (q₂ : ℝ) * Real.exp (-((R₀ + 1 : ℕ) : ℝ)) ≤
        (q₂ : ℝ) * ((1 / 4) * L ^ (-(A + 1))) := by
      have hL_ge1 : (1 : ℝ) ≤ L := by linarith only [hL10]
      have hL36 : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
      have hL46 : L ^ 4 ≤ L ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
      have hL56 : L ^ 5 ≤ L ^ 6 := pow_le_pow_right₀ hL_ge1 (by omega)
      have hsum_c : 2 * L ^ 3 + 2 * Cm * L ^ 4 + 4 * L ^ 4 + 12 * Cm * L ^ 5 ≤ (40 + 40 * Cm) * L ^ 6 := by
        nlinarith only [hL36, hL46, hL56, hCm_pos, pow_nonneg hLpos.le 6]
      calc _ = (q₂ : ℝ) * ((2 * L ^ 3 + 2 * Cm * L ^ 4 + 4 * L ^ 4 + 12 * Cm * L ^ 5) *
              Real.exp (-((R₀ + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (q₂ : ℝ) * ((40 + 40 * Cm) * L ^ 6 * Real.exp (-((R₀ + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_c (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ ≤ (q₂ : ℝ) * ((1 / 4) * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_left heul_bd (Nat.cast_nonneg _)
    have hp3 : (q₂ : ℝ) * L ^ (-(A + 3)) ≤ (q₂ : ℝ) * ((1 / 4) * L ^ (-(A + 1))) := by
      have h1 : L ^ (-(A + 3)) ≤ (1 / 4) * L ^ (-(A + 1)) := by
        rw [show -(A + 3) = -(A + 1) + (-2) by ring, Real.rpow_add hLpos,
          Real.rpow_neg hLpos.le (2 : ℝ), Real.rpow_two, mul_comm]
        have : (L ^ 2)⁻¹ ≤ 1 / 4 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith only [hL10])
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    calc _ ≤ (q₂ : ℝ) * L ^ (-(A + 1)) := by
          have hqL_nn : 0 ≤ (q₂ : ℝ) * L ^ (-(A + 1)) := by positivity
          linarith only [hp1, hp2, hp3, hqL_nn]
      _ ≤ ((N : ℝ) / (a : ℝ)) * L ^ (-(A + 1)) := mul_le_mul_of_nonneg_right hq₂_le_div (by positivity)
  have hErr_N910 :
      ((U₀ : ℝ) ^ 2) * L ^ 2 +
      (U₀ : ℝ) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) +
      (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
        (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 +
      ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) +
      ((U₀ : ℝ) ^ 2) * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
        (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤ (N : ℝ) ^ ((9 : ℝ) / 10) := by
    have hU_le : (U₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
    have hU2_le : (U₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := by
      calc (U₀ : ℝ) ^ 2 = (U₀ : ℝ) * (U₀ : ℝ) := sq _
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 10) * (N : ℝ) ^ ((1 : ℝ) / 10) := mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
        _ = (N : ℝ) ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hNpos]; norm_num
    have hU_le_U2 : (U₀ : ℝ) ≤ (U₀ : ℝ) ^ 2 := by
      have hU1 : (1 : ℝ) ≤ (U₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ U₀)
      nlinarith only [hU1]
    have hsq_q2 : Real.sqrt (q₂ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show q₂ ≤ N by nlinarith only [ha1, haq₂]))
    have hN72 : (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 50) * (N : ℝ) ^ ((1 : ℝ) / 2) =
        (N : ℝ) ^ ((72 : ℝ) / 100) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
    have hR0_le : ((R₀ + 1 : ℕ) : ℝ) ≤ C_R * Real.log L + 2 := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_R * Real.log L by
        exact mul_nonneg hCR_pos.le (Real.log_nonneg (by linarith)))
      push_cast; linarith
    have hN72_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hN50_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hL_ge1 : (1 : ℝ) ≤ L := by linarith
    have hCR_ge1 : (1 : ℝ) ≤ C_R * Real.log L + 2 := by
      have : 0 ≤ C_R * Real.log L := mul_nonneg hCR_pos.le (Real.log_nonneg (by linarith)); linarith
    have ht_grh : (U₀ : ℝ) ^ 2 * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤
        16 * (C_grh + 4) * (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by
      have hL35 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL_ge1 (by omega)
      calc _ = 16 * (C_grh + 4) * ((R₀ + 1 : ℕ) : ℝ) * L ^ 3 *
              ((U₀ : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) * Real.sqrt (q₂ : ℝ)) := by ring
        _ ≤ 16 * (C_grh + 4) * (C_R * Real.log L + 2) * L ^ 5 *
              ((N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 50) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 16 * (C_grh + 4) * (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by rw [hN72]
    have ht_grh1 : (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
          (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤
        16 * (C_grh + 4) * (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by
      have h1 : (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 ≤
          (U₀ : ℝ) ^ 2 * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
            (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 := by
        have hrew : (U₀ : ℝ) * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * L * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 =
            (U₀ : ℝ) * (L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) := by ring
        have hrew2 : (U₀ : ℝ) ^ 2 * L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2 =
            (U₀ : ℝ) ^ 2 * (L * ((R₀ + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 50) *
              (C_grh + 4) * Real.sqrt (q₂ : ℝ) * (4 * L) ^ 2) := by ring
        rw [hrew, hrew2]; exact mul_le_mul_of_nonneg_right hU_le_U2 (by positivity)
      exact h1.trans ht_grh
    have ht_small : ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) ≤
        (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by
      have hL25 : L ^ 2 ≤ L ^ 5 := pow_le_pow_right₀ hL_ge1 (by omega)
      calc ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50)
          = 1 * L ^ 2 * ((U₀ : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) * 1) := by ring
        _ ≤ (C_R * Real.log L + 2) * L ^ 5 *
              ((N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((1 : ℝ) / 50) * (N : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
        _ = (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by rw [hN72]
    have ht_small0 : ((U₀ : ℝ) ^ 2) * L ^ 2 ≤ ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
      simpa using mul_le_mul_of_nonneg_left hN72_ge1 (show 0 ≤ ((U₀ : ℝ) ^ 2) * L ^ 2 by positivity)
    have ht_small1 : (U₀ : ℝ) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) ≤
        ((U₀ : ℝ) ^ 2) * L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) := by
      have := mul_le_mul_of_nonneg_right hU_le_U2 (show 0 ≤ L ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 50) by positivity)
      linarith only [this]
    have hnn_base : 0 ≤ (C_R * Real.log L + 2) * L ^ 5 * (N : ℝ) ^ ((72 : ℝ) / 100) := by positivity
    linarith only [ht_grh, ht_grh1, ht_small, ht_small0, ht_small1, hnn_base, hgrh_tot]
  -- Final triangle inequality for single a
  set X1 := ∑ d ∈ Finset.Icc 1 U₀, ((μ d : ℤ) : ℝ) * RzR z d *
    ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d ∣ N - a * q),
      RzR z ((N - a * q) / d) * Real.log (((N - a * q) / d : ℕ) : ℝ) * Real.log (q : ℝ)
  set M1 := Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
    Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀,
      fH N Z d * (Real.log ((N - a * q : ℕ) : ℝ) - Real.log (d : ℝ))
  set X2c := ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => Nat.Coprime d ℓ),
    ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
    ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
      RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)
  set X2d := ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
    ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
    ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
      RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)
  set M2 := Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
    Real.log (q : ℝ) * ∑ d ∈ Finset.Icc 1 U₀, fH N Z d *
      ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => isRoughCop (d * N) Z ℓ),
        Λ ℓ / (Nat.totient ℓ : ℝ)
  set Target := KcThm16.Sa N a * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ)
  rw [hT2_split]
  have hdeq : X1 - (X2c + X2d) - Target =
      (X1 - M1) - (X2c - M2) - X2d + ((M1 - M2) - Target) := by ring
  rw [hdeq, hBval_comb]
  have htri1 : |(X1 - M1) - (X2c - M2) - X2d +
        (Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Target)| ≤
      |X1 - M1| + |X2c - M2| + |X2d| +
        |Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
          Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Target| := by
    calc _ ≤ |(X1 - M1) - (X2c - M2) - X2d| +
            |Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Target| := abs_add_le _ _
      _ ≤ |(X1 - M1) - (X2c - M2)| + |X2d| +
            |Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Target| := by
            linarith only [abs_sub ((X1 - M1) - (X2c - M2)) X2d]
      _ ≤ |X1 - M1| + |X2c - M2| + |X2d| +
            |Va N a z * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime,
              Real.log (q : ℝ) * Bval N Z U₀ U₀ (N - a * q) - Target| := by
            linarith only [abs_sub (X1 - M1) (X2c - M2)]
  have hT2_deg' : |X2d| ≤ 4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) + ((U₀ : ℝ) ^ 2) * L ^ 2 := hT2_deg
  linarith only [htri1, hT1_main_err, hT2_cop_err, hT2_deg', hBval_diff, hErr_q2, hErr_N910]

end

end KcThm16.TypeI
