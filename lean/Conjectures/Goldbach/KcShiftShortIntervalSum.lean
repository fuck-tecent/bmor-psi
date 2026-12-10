import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier

/-!
# Sum over the multiplier set on short intervals (`k = 8`, `γ = 1/5`, `D = 1/5`)

Formalizes Theorem 1.7(i) of Karalis--Cleveland (fixed-shift paper v4) with `k = 8`,
`γ = 1/5`, `D = 1/5`: using the sharp Type-II estimate `Cor73Sharp` from
`Conjectures.Goldbach.KcShiftSevenPrimeMultiplier` and the multiplier-mass lower bound from
`Conjectures.Goldbach.KcShiftLem72MultiplierMass`.
-/

set_option maxHeartbeats 800000 in
open Filter in
theorem Conjectures.Goldbach.KcShiftShortIntervalSum : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; ∃ B₃ : ℝ, 2 ≤ B₃ ∧ ∀ B : ℝ, B₃ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∀ c₁ : ℝ, 0 < c₁ → ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ x → c₁ * x / (Real.log x) ^ (1 / 5 : ℝ) ≤ v - u → |(∑ a ∈ mset 8 B x, Rw x N a u v) - (v - u) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ))| ≤ C * (Real.log x) ^ (-(1 / 10 : ℝ)) * (v - u) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ))) := by
  classical
  intro mult mset S Sa Rw
  let θ₂ : ℝ := 1 / 1000
  let ζ : ℝ := 999 / 1000
  let ι : ℝ := 99 / 100
  let ϱ : ℝ := 995 / 1000
  let Cpar : ℝ := 1 / 1000
  let Epar : ℝ := 59 / 10
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar 8
  let B₃ : ℝ := max 2 B₀
  refine ⟨B₃, le_max_left 2 B₀, ?_⟩
  intro B hB N hN hNe c₁ hc₁
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₀) hB
  have hB₀B : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  have hθ₂0 : 0 < θ₂ := by dsimp [θ₂]; norm_num
  have hθ₂h : θ₂ < 1 / 2 := by dsimp [θ₂]; norm_num
  have hθ₂ζ : θ₂ < ζ := by dsimp [θ₂, ζ]; norm_num
  have hζ1 : ζ < 1 := by dsimp [ζ]; norm_num
  have hι0 : 0 < ι := by dsimp [ι]; norm_num
  have hθιϱ : θ₂ + ι < ϱ := by dsimp [θ₂, ι, ϱ]; norm_num
  have hϱ1 : ϱ < 1 - θ₂ := by dsimp [θ₂, ϱ]; norm_num
  have hCp0 : 0 < Cpar := by dsimp [Cpar]; norm_num
  have hEp0 : 0 < Epar := by dsimp [Epar]; norm_num
  have hF0 : Epar + 4 * Cpar - 2 * ζ > 0 := by dsimp [Epar, Cpar, ζ]; norm_num
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * ((8 : ℕ) : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι]; norm_num
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * ((8 : ℕ) : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι, ϱ]; norm_num
  obtain ⟨C₀, hC₀, x₁, hx₁3, hCor73⟩ := KcShiftSharp.cor73Sharp
    θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hι0 hθιϱ hϱ1 Cpar Epar hCp0 hEp0 hF0 8 (by omega) h2F hFϱ
    1 one_pos N hN hNe
  obtain ⟨Cm, _, x₂, hx₂3, hMass⟩ := Conjectures.Goldbach.KcShiftLem72MultiplierMass
    8 (by omega) B hB2 N hN hNe
  let K_scl : ℝ := (((7 : ℝ) ^ (8 : ℕ) - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_scl_pos : 0 < K_scl := by dsimp [K_scl]; positivity
  have h77_pos : (0 : ℝ) < (7 : ℝ) ^ 7 * B := by positivity
  have hev_lam8 : ∀ᶠ L : ℝ in Filter.atTop, (7 : ℝ) ^ 7 * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ 7 * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL h77_pos.le
    have hcan : (7 : ℝ) ^ 7 * B * (1 / ((7 : ℝ) ^ 7 * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [h77_pos.ne']
    linarith only [hmul, hcan]
  have hev_err1 : ∀ᶠ L : ℝ in Filter.atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) ≤ 1 / 2 := by
    have ht := (KcShiftSevenPrimeMultiplierProof.rpow_neg_mul_log_sq_tendsto
      (show (0 : ℝ) < 151 / 1000 by norm_num)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    have hlt := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hlt] with L hL
    linarith only [hL]
  have hev_err2 : ∀ᶠ L : ℝ in Filter.atTop, C₀ * L ^ (-(7 / 10 : ℝ)) ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun L : ℝ => C₀ * L ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℝ => L ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa using h1.const_mul C₀
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with L hL
    exact hL.le
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 ≤ L ∧ (7 : ℝ) ^ 7 * B * Real.log L ≤ L ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) ≤ 1 / 2 ∧
      C₀ * L ^ (-(7 / 10 : ℝ)) ≤ 1 / 2 :=
    (eventually_ge_atTop (Real.exp 1)).and (hev_lam8.and (hev_err1.and hev_err2))
  have hev_Lx := Real.tendsto_log_atTop.eventually hev_L
  obtain ⟨x₃, hx₃⟩ := eventually_atTop.mp hev_Lx
  let x₀ : ℝ := max (max (max x₁ x₂) x₃) (Real.exp 4)
  let C : ℝ := (2 : ℝ) ^ (8 : ℕ) / c₁
  refine ⟨C, by dsimp [C]; positivity, x₀, ?_, ?_⟩
  · have hx₁_le : x₁ ≤ x₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith only [hx₁3, hx₁_le]
  intro x hx u v hu huv hv hlen
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hxe2 : Real.exp 2 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hxe4
  obtain ⟨hLe1, hlam8_le, herr1, herr2⟩ := hx₃ x hx3
  let L : ℝ := Real.log x
  have hL4 : 4 ≤ L := by
    rw [show L = Real.log x from rfl, Real.le_log_iff_exp_le hxpos]; exact hxe4
  have hL0 : 0 < L := by linarith only [hL4]
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe1
  let lam : ℕ → ℝ := fun i => (7 : ℝ) ^ (i - 1) * B * Real.log L
  have hlam1 : B₀ * Real.log L ≤ lam 1 := by
    dsimp [lam]
    simp only [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hB₀B (by linarith only [hlogL1])
  have hlam8 : lam 8 ≤ L ^ θ₂ := hlam8_le
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < 8 → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hi8
    dsimp [lam]
    have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    rw [hi_eq]
    exact le_of_eq (by ring)
  have hAset_eq := KcShiftSevenPrimeMultiplierProof.mset_eq_Aset (k := 8) (by omega) hB2 hxe2
  have hcor := (hCor73 x hx1 lam hlam1 hlam8 hlam_step).2 u v hu huv hv
  have hmass := (hMass x hx2).2.2.1
  dsimp only at hcor hmass hAset_eq
  rw [hAset_eq] at hcor
  have hScl_le : ((∑ i ∈ Finset.Icc 1 8, lam i) / Real.log 2 + 3) ≤ K_scl * Real.log L := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 8, lam i =
        (((7 : ℝ) ^ (8 : ℕ) - 1) * B / 6) * Real.log L := by
      have hfactor : ∑ i ∈ Finset.Icc 1 8, lam i =
          (∑ i ∈ Finset.Icc 1 8, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [lam]; ring
      rw [hfactor, KcShiftSevenPrimeMultiplierProof.sum_seven_pow_Icc]
      ring
    rw [hsum_eq]
    dsimp [K_scl]
    have h1 : (((7 : ℝ) ^ (8 : ℕ) - 1) * B / 6) * Real.log L / Real.log 2 =
        (((7 : ℝ) ^ (8 : ℕ) - 1) * B / 6) / Real.log 2 * Real.log L := by ring
    rw [h1]
    nlinarith only [hlogL1]
  have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -(3 / 10 : ℝ) + -(151 / 1000 : ℝ) := by
    dsimp [Cpar, Epar]; norm_num
  have hLpow1 : L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) = L ^ (-(3 / 10 : ℝ)) * L ^ (-(151 / 1000 : ℝ)) := by
    rw [hexp_eq, Real.rpow_add hL0]
  have hLpow2 : L ^ (-(1 : ℝ)) = L ^ (-(3 / 10 : ℝ)) * L ^ (-(7 / 10 : ℝ)) := by
    rw [← Real.rpow_add hL0]
    congr 1; norm_num
  have hbase_err : |(∑ a ∈ mset 8 B x, Rw x N a u v) -
      (v - u) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ))| ≤ x * L ^ (-(3 / 10 : ℝ)) := by
    have hterm1 : ((∑ i ∈ Finset.Icc 1 8, lam i) / Real.log 2 + 3) * x *
        L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L ≤
        x * L ^ (-(3 / 10 : ℝ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) := by
      rw [hLpow1]
      have hnn : 0 ≤ x * (L ^ (-(3 / 10 : ℝ)) * L ^ (-(151 / 1000 : ℝ))) * Real.log L := by positivity
      calc ((∑ i ∈ Finset.Icc 1 8, lam i) / Real.log 2 + 3) * x *
              (L ^ (-(3 / 10 : ℝ)) * L ^ (-(151 / 1000 : ℝ))) * Real.log L
          = ((∑ i ∈ Finset.Icc 1 8, lam i) / Real.log 2 + 3) *
              (x * (L ^ (-(3 / 10 : ℝ)) * L ^ (-(151 / 1000 : ℝ))) * Real.log L) := by ring
        _ ≤ (K_scl * Real.log L) *
              (x * (L ^ (-(3 / 10 : ℝ)) * L ^ (-(151 / 1000 : ℝ))) * Real.log L) :=
            mul_le_mul_of_nonneg_right hScl_le hnn
        _ = x * L ^ (-(3 / 10 : ℝ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) := by ring
    have hterm2 : x * L ^ (-(1 : ℝ)) = x * L ^ (-(3 / 10 : ℝ)) * L ^ (-(7 / 10 : ℝ)) := by
      rw [hLpow2]; ring
    have hcomb : C₀ * (((∑ i ∈ Finset.Icc 1 8, lam i) / Real.log 2 + 3) * x *
          L ^ ((5 / 2 : ℝ) - Cpar - Epar / 2) * Real.log L + x * L ^ (-(1 : ℝ))) ≤
        x * L ^ (-(3 / 10 : ℝ)) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) +
          C₀ * L ^ (-(7 / 10 : ℝ))) := by
      have hadd := add_le_add hterm1 hterm2.le
      have hmul := mul_le_mul_of_nonneg_left hadd hC₀.le
      have hring : C₀ * (x * L ^ (-(3 / 10 : ℝ)) * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) +
            x * L ^ (-(3 / 10 : ℝ)) * L ^ (-(7 / 10 : ℝ))) =
          x * L ^ (-(3 / 10 : ℝ)) * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) +
            C₀ * L ^ (-(7 / 10 : ℝ))) := by ring
      exact hmul.trans_eq hring
    have hsum_le1 : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(151 / 1000 : ℝ)))) +
        C₀ * L ^ (-(7 / 10 : ℝ)) ≤ 1 := by linarith only [herr1, herr2]
    have hnn_xL : 0 ≤ x * L ^ (-(3 / 10 : ℝ)) := by positivity
    have hfinal := mul_le_mul_of_nonneg_left hsum_le1 hnn_xL
    rw [mul_one] at hfinal
    exact le_trans hcor (le_trans hcomb hfinal)
  have hLneg : L ^ (-(3 / 10 : ℝ)) = L ^ (-(1 / 10 : ℝ)) * (L ^ (1 / 5 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
    congr 1; norm_num
  have hxL_le : x * L ^ (-(3 / 10 : ℝ)) ≤ (1 / c₁) * L ^ (-(1 / 10 : ℝ)) * (v - u) := by
    have h1 : x / L ^ (1 / 5 : ℝ) ≤ (v - u) / c₁ := by
      rw [le_div_iff₀ hc₁]
      have hlen' : x / L ^ (1 / 5 : ℝ) * c₁ = c₁ * x / L ^ (1 / 5 : ℝ) := by ring
      linarith only [hlen, hlen']
    have h2 : x * L ^ (-(3 / 10 : ℝ)) = L ^ (-(1 / 10 : ℝ)) * (x / L ^ (1 / 5 : ℝ)) := by
      rw [hLneg, div_eq_mul_inv]; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le (-(1 / 10 : ℝ)))
    have h4 : L ^ (-(1 / 10 : ℝ)) * ((v - u) / c₁) = (1 / c₁) * L ^ (-(1 / 10 : ℝ)) * (v - u) := by ring
    linarith only [h3, h4]
  have hmass_1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ)) := by
    have h28 : (2 : ℝ) ^ (-((8 : ℕ) : ℝ)) = ((2 : ℝ) ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [h28] at hmass
    have h28_pos : (0 : ℝ) < (2 : ℝ) ^ (8 : ℕ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmass h28_pos.le
    rw [mul_inv_cancel₀ h28_pos.ne'] at hmul
    exact hmul
  have hnn_vu : 0 ≤ (1 / c₁) * L ^ (-(1 / 10 : ℝ)) * (v - u) := by
    have : 0 ≤ v - u := by linarith only [huv]
    positivity
  have hstep2 : (1 / c₁) * L ^ (-(1 / 10 : ℝ)) * (v - u) ≤
      C * L ^ (-(1 / 10 : ℝ)) * (v - u) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hmass_1 hnn_vu
    have hEq : (1 / c₁) * L ^ (-(1 / 10 : ℝ)) * (v - u) *
          ((2 : ℝ) ^ (8 : ℕ) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ))) =
        C * L ^ (-(1 / 10 : ℝ)) * (v - u) * (∑ a ∈ mset 8 B x, Sa N a / (a : ℝ)) := by
      dsimp [C]; ring
    linarith only [hmul, hEq]
  exact le_trans hbase_err (le_trans hxL_le hstep2)
