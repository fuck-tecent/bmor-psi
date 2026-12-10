import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier

/-!
# Weighted Hardy--Littlewood asymptotic at a fixed shift (`k ≥ 7`)

Formalizes Theorem 1.1 (display (1.1), first equality) combined with Theorem 1.17(i) of
Karalis--Cleveland (fixed-shift paper v4) for every `k ≥ 7`, using `Cor73Sharp` from
`Conjectures.Goldbach.KcShiftSevenPrimeMultiplier` and `KcShiftLem72MultiplierMass`.
-/

set_option maxHeartbeats 800000 in
open Filter in
theorem Conjectures.Goldbach.KcShiftWeightedHlAsymptoticV2 : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; ∀ k : ℕ, 7 ≤ k → ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → |(∑ a ∈ mset k B x, Rw x N a 0 x) - x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ))| ≤ ε * (x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ)))) := by
  classical
  intro mult mset S Sa Rw k hk
  let θ₂ : ℝ := 1 / 1000
  let ζ : ℝ := 999 / 1000
  let ι : ℝ := 99 / 100
  let ϱ : ℝ := 995 / 1000
  let Cpar : ℝ := 1 / 1000
  let Epar : ℝ := 543 / 100
  let B₀ : ℝ := KcShiftSharp.B071S θ₂ ζ ι ϱ Cpar Epar k
  let B₁ : ℝ := max 2 B₀
  refine ⟨B₁, le_max_left 2 B₀, ?_⟩
  intro B hB N hN hNe ε hε
  have hB2 : 2 ≤ B := le_trans (le_max_left 2 B₀) hB
  have hB₀B : B₀ ≤ B := le_trans (le_max_right 2 B₀) hB
  have hk7R : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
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
  have h2F : 2 * (Epar + 4 * Cpar - 2 * ζ) < ι * (k : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι]; linarith only [hk7R]
  have hFϱ : (Epar + 4 * Cpar - 2 * ζ) + ϱ < ι * (k : ℝ) := by
    dsimp [Epar, Cpar, ζ, ι, ϱ]; linarith only [hk7R]
  obtain ⟨C₀, hC₀, x₁, hx₁3, hCor73⟩ := KcShiftSharp.cor73Sharp
    θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hι0 hθιϱ hϱ1 Cpar Epar hCp0 hEp0 hF0 k (by omega) h2F hFϱ
    1 one_pos N hN hNe
  obtain ⟨Cm, _, x₂, hx₂3, hMass⟩ := Conjectures.Goldbach.KcShiftLem72MultiplierMass
    k (by omega) B hB2 N hN hNe
  let K_scl : ℝ := (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 + 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7k_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hK_scl_pos : 0 < K_scl := by
    dsimp [K_scl]
    have hnum : 0 ≤ ((7 : ℝ) ^ k - 1) * B / 6 := by nlinarith only [h7k_ge1, hB2]
    have hdiv : 0 ≤ (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 := div_nonneg hnum hlog2_pos.le
    linarith only [hdiv]
  have h7km1_pos : (0 : ℝ) < (7 : ℝ) ^ (k - 1) * B := by
    have : (0 : ℝ) < (7 : ℝ) ^ (k - 1) := by positivity
    nlinarith only [this, hB2]
  have hev_lamk : ∀ᶠ L : ℝ in Filter.atTop, (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ := by
    have h := (isLittleO_log_rpow_atTop hθ₂0).bound
      (show (0 : ℝ) < 1 / ((7 : ℝ) ^ (k - 1) * B) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have hL0 : 0 < L := by linarith only [hL1]
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),
      Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _)] at hL
    have hmul := mul_le_mul_of_nonneg_left hL h7km1_pos.le
    have hcan : (7 : ℝ) ^ (k - 1) * B * (1 / ((7 : ℝ) ^ (k - 1) * B) * L ^ θ₂) = L ^ θ₂ := by
      field_simp [h7km1_pos.ne']
    linarith only [hmul, hcan]
  let δ_tar : ℝ := ε * (2 : ℝ) ^ (-(k : ℝ)) / 2
  have hδ_pos : 0 < δ_tar := by dsimp [δ_tar]; positivity
  have hev_err1 : ∀ᶠ L : ℝ in Filter.atTop,
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) ≤ δ_tar := by
    have ht := (KcShiftSevenPrimeMultiplierProof.rpow_neg_mul_log_sq_tendsto
      (show (0 : ℝ) < 27 / 125 by norm_num)).const_mul (C₀ * K_scl)
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hδ_pos)] with L hL
    linarith only [hL]
  have hev_err2 : ∀ᶠ L : ℝ in Filter.atTop, C₀ * L ^ (-(1 : ℝ)) ≤ δ_tar := by
    have ht : Filter.Tendsto (fun L : ℝ => C₀ * L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℝ => L ^ (-(1 : ℝ))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop one_pos
      simpa using h1.const_mul C₀
    filter_upwards [ht.eventually (gt_mem_nhds hδ_pos)] with L hL
    linarith only [hL]
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 1 ≤ L ∧ (7 : ℝ) ^ (k - 1) * B * Real.log L ≤ L ^ θ₂ ∧
      C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) ≤ δ_tar ∧
      C₀ * L ^ (-(1 : ℝ)) ≤ δ_tar :=
    (eventually_ge_atTop (Real.exp 1)).and (hev_lamk.and (hev_err1.and hev_err2))
  have hev_Lx := Real.tendsto_log_atTop.eventually hev_L
  obtain ⟨x₃, hx₃⟩ := eventually_atTop.mp hev_Lx
  let x₀ : ℝ := max (max (max x₁ x₂) x₃) (Real.exp 4)
  refine ⟨x₀, ?_, ?_⟩
  · have hx₁_le : x₁ ≤ x₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    linarith only [hx₁3, hx₁_le]
  intro x hx
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe4 : Real.exp 4 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hxe4
  have hxe2 : Real.exp 2 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hxe4
  obtain ⟨hLe1, hlamk_le, herr1, herr2⟩ := hx₃ x hx3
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
  have hlamk : lam k ≤ L ^ θ₂ := hlamk_le
  have hlam_step : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1) := by
    intro i hi1 hik
    dsimp [lam]
    have hi_eq : (7 : ℝ) ^ i = 7 * (7 : ℝ) ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [pow_succ']
    rw [hi_eq]
    exact le_of_eq (by ring)
  have hAset_eq := KcShiftSevenPrimeMultiplierProof.mset_eq_Aset (k := k) (by omega) hB2 hxe2
  have hcor := (hCor73 x hx1 lam hlam1 hlamk hlam_step).2 0 x le_rfl hxpos.le le_rfl
  have hmass := (hMass x hx2).2.2.1
  dsimp only at hcor hmass hAset_eq
  rw [hAset_eq, sub_zero] at hcor
  have hScl_le : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) ≤ K_scl * Real.log L := by
    have hsum_eq : ∑ i ∈ Finset.Icc 1 k, lam i =
        (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L := by
      have hfactor : ∑ i ∈ Finset.Icc 1 k, lam i =
          (∑ i ∈ Finset.Icc 1 k, (7 : ℝ) ^ (i - 1)) * (B * Real.log L) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [lam]; ring
      rw [hfactor, KcShiftSevenPrimeMultiplierProof.sum_seven_pow_Icc]
      ring
    rw [hsum_eq]
    dsimp [K_scl]
    have h1 : (((7 : ℝ) ^ k - 1) * B / 6) * Real.log L / Real.log 2 =
        (((7 : ℝ) ^ k - 1) * B / 6) / Real.log 2 * Real.log L := by ring
    rw [h1]
    nlinarith only [hlogL1]
  have hexp_eq : (5 / 2 : ℝ) - Cpar - Epar / 2 = -(27 / 125 : ℝ) := by
    dsimp [Cpar, Epar]; norm_num
  rw [hexp_eq] at hcor
  have hterm1 : ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
      L ^ (-(27 / 125 : ℝ)) * Real.log L ≤
      x * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) := by
    have hnn : 0 ≤ x * L ^ (-(27 / 125 : ℝ)) * Real.log L := by positivity
    calc ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x * L ^ (-(27 / 125 : ℝ)) * Real.log L
        = ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * (x * L ^ (-(27 / 125 : ℝ)) * Real.log L) := by ring
      _ ≤ (K_scl * Real.log L) * (x * L ^ (-(27 / 125 : ℝ)) * Real.log L) :=
          mul_le_mul_of_nonneg_right hScl_le hnn
      _ = x * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) := by ring
  have hcomb : C₀ * (((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * x *
        L ^ (-(27 / 125 : ℝ)) * Real.log L + x * L ^ (-(1 : ℝ))) ≤
      x * (C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) + C₀ * L ^ (-(1 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hterm1 (x * L ^ (-(1 : ℝ)))) hC₀.le
    linarith only [hmul]
  have hsum_le : C₀ * (K_scl * ((Real.log L) ^ 2 * L ^ (-(27 / 125 : ℝ)))) + C₀ * L ^ (-(1 : ℝ)) ≤
      ε * (2 : ℝ) ^ (-(k : ℝ)) := by
    dsimp [δ_tar] at herr1 herr2
    linarith only [herr1, herr2]
  have hstep1 := mul_le_mul_of_nonneg_left hsum_le hxpos.le
  have hstep2 : x * (ε * (2 : ℝ) ^ (-(k : ℝ))) ≤
      ε * (x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ ε * x by positivity)
    linarith only [hmul]
  exact le_trans hcor (le_trans hcomb (le_trans hstep1 hstep2))
