import Mathlib

open Filter

private theorem granvilleBandFloor {N a Z α δ : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hZ : a * N ≤ Z)
    (hδ₁ : δ + δ ≤ 1) (hδ₂ : δ + δ ≤ 2 * α)
    (hS : 2 ≤ N ^ δ) (haS : 2 ≤ a * N ^ δ) :
    N ^ δ ≤ (⌊min Z (N ^ (2 * α))⌋₊ : ℝ) := by
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hS₀ : 0 ≤ N ^ δ := Real.rpow_nonneg hN₀.le _
  have hsq : N ^ δ * N ^ δ ≤ N := by
    rw [← Real.rpow_add hN₀]
    exact (Real.rpow_le_rpow_of_exponent_le hN hδ₁).trans (Real.rpow_one N).le
  have hcut : 2 * N ^ δ ≤ min Z (N ^ (2 * α)) := by
    apply le_min
    · calc
        _ ≤ a * N ^ δ * N ^ δ := mul_le_mul_of_nonneg_right haS hS₀
        _ = a * (N ^ δ * N ^ δ) := mul_assoc _ _ _
        _ ≤ a * N := mul_le_mul_of_nonneg_left hsq ha.le
        _ ≤ Z := hZ
    · refine (mul_le_mul_of_nonneg_right hS hS₀).trans ?_
      rw [← Real.rpow_add hN₀]
      exact Real.rpow_le_rpow_of_exponent_le hN hδ₂
  linarith only [hS, hcut, Nat.lt_floor_add_one (min Z (N ^ (2 * α)))]

private theorem granvilleBandPower {L N δ M : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hLN : L ≤ 4 * Real.log N)
    (hM : 4 * M ≤ δ * L ^ (1 / 4 : ℝ)) :
    M * L ^ (3 / 4 : ℝ) ≤ δ * Real.log N := by
  have h := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hL.le (3 / 4 : ℝ))
  rw [mul_assoc δ, ← Real.rpow_add hL, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
    Real.rpow_one] at h
  linarith only [h, mul_le_mul_of_nonneg_left hLN hδ.le]

theorem Conjectures.Goldbach.GranvillePrimeBandParameters : (by
  classical
  exact ∀ (α a b c d Q T K : ℝ) (R₀ : ℕ),
    0 < α → 0 < a → a ≤ b → 0 < c → c ≤ d → 1 ≤ Q →
    Filter.Eventually (fun N : ℝ =>
      ∀ Z τ : ℝ, a * N ≤ Z → Z ≤ b * N → c * N ^ 2 ≤ |τ| → |τ| ≤ d * N ^ 2 →
      let R : ℕ := ⌈N ^ 3⌉₊
      let Y : ℕ := ⌊Real.exp ((Real.log (R : ℝ)) ^ (3 / 4 : ℝ))⌋₊
      let U : ℕ := ⌊min Z (N ^ (2 * α))⌋₊
      R₀ ≤ R ∧ 2 ≤ Y ∧ 1 ≤ Real.log (Y : ℝ) ∧ Y ≤ U ∧
      K ≤ Real.log (Real.log (U : ℝ)) - Real.log (Real.log (Y : ℝ)) ∧
      Q ≤ (Real.log (R : ℝ)) ^ (1 / 125 : ℝ) ∧
      max T 2 ≤ |τ| - Z ∧ |τ| + Z ≤ 6 * (R : ℝ)) Filter.atTop) := by
  intro α a b c d Q T K R₀ hα ha hab hc _hcd _hQ
  let δ := min 1 (2 * α) / 2
  let M := max 1 (Real.exp K)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (lt_min zero_lt_one (by positivity)) (by norm_num)
  have hδ₁ : δ + δ ≤ 1 := by
    dsimp [δ]
    linarith only [min_le_left (1 : ℝ) (2 * α)]
  have hδ₂ : δ + δ ≤ 2 * α := by
    dsimp [δ]
    linarith only [min_le_right (1 : ℝ) (2 * α)]
  have tR : Tendsto (fun N : ℝ => ⌈N ^ 3⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0))
  have tL : Tendsto (fun N : ℝ => Real.log (⌈N ^ 3⌉₊ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tR)
  have tP := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tL
  have tY := tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp tP)
  have tLY := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tY)
  have tQ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 125)).comp tL
  have tM := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tL).const_mul_atTop hδ
  have tS := tendsto_rpow_atTop hδ
  have tc : Tendsto (fun N : ℝ => c * N) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [tR.eventually_ge_atTop R₀, tY.eventually_ge_atTop 2,
    tLY.eventually_ge_atTop 1, tQ.eventually_ge_atTop Q, tL.eventually_gt_atTop 0,
    tM.eventually_ge_atTop (4 * M), tS.eventually_ge_atTop 2,
    (tS.const_mul_atTop ha).eventually_ge_atTop 2, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (max T 2), tc.eventually_ge_atTop (b + 1),
    eventually_ge_atTop (d + b)] with N hR hY hLY hq hL hM hS haS hN hT hcb hdb
  intro Z τ hZ hZ' hτ hτ'
  let R : ℕ := ⌈N ^ 3⌉₊
  let L := Real.log (R : ℝ)
  let Y : ℕ := ⌊Real.exp (L ^ (3 / 4 : ℝ))⌋₊
  let U : ℕ := ⌊min Z (N ^ (2 * α))⌋₊
  change 0 < L at hL
  change 1 ≤ Real.log (Y : ℝ) at hLY
  change b + 1 ≤ c * N at hcb
  have hN₁ : 1 ≤ N := by linarith only [hN]
  have hN₀ : 0 < N := zero_lt_one.trans_le hN₁
  have hN₃ : 1 ≤ N ^ 3 := one_le_pow₀ hN₁
  have hR₃ : N ^ 3 ≤ (R : ℝ) := Nat.le_ceil _
  have hR₄ : (R : ℝ) ≤ N ^ 4 := by
    have hceil : (R : ℝ) < N ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hceil, hN₃, mul_le_mul_of_nonneg_right hN (pow_nonneg hN₀.le 3)]
  have hLN : L ≤ 4 * Real.log N := by
    have h := Real.log_le_log ((zero_lt_one.trans_le hN₃).trans_le hR₃) hR₄
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hSU : N ^ δ ≤ (U : ℝ) := granvilleBandFloor hN₁ ha hZ hδ₁ hδ₂ hS haS
  have hPU : M * L ^ (3 / 4 : ℝ) ≤ Real.log (U : ℝ) := by
    have hu := Real.log_le_log (Real.rpow_pos_of_pos hN₀ δ) hSU
    rw [Real.log_rpow hN₀] at hu
    exact (granvilleBandPower hL hδ hLN hM).trans hu
  have hY₀ : 0 < (Y : ℝ) := by
    have hy : 2 ≤ Y := hY
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hy)
  have hLY' : Real.log (Y : ℝ) ≤ L ^ (3 / 4 : ℝ) :=
    (Real.log_le_iff_le_exp hY₀).mpr (Nat.floor_le (Real.exp_pos _).le)
  have hLY₀ : 0 < Real.log (Y : ℝ) := zero_lt_one.trans_le hLY
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hMU : M * Real.log (Y : ℝ) ≤ Real.log (U : ℝ) :=
    (mul_le_mul_of_nonneg_left hLY' (zero_le_one.trans hM₁)).trans hPU
  refine ⟨hR, hY, hLY, ?_, ?_, hq, ?_, ?_⟩
  · have hU₀ := (Real.rpow_pos_of_pos hN₀ δ).trans_le hSU
    have hle : Real.log (Y : ℝ) ≤ Real.log (U : ℝ) :=
      (le_mul_of_one_le_left hLY₀.le hM₁).trans hMU
    exact_mod_cast (Real.log_le_log_iff hY₀ hU₀).mp hle
  · have hK : Real.exp K * Real.log (Y : ℝ) ≤ Real.log (U : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_right 1 (Real.exp K)) hLY₀.le).trans hMU
    have h := Real.log_le_log (mul_pos (Real.exp_pos K) hLY₀) hK
    rw [Real.log_mul (Real.exp_pos K).ne' hLY₀.ne', Real.log_exp] at h
    exact le_sub_iff_add_le.mpr h
  · linarith only [hτ, hZ', hT, mul_le_mul_of_nonneg_right hcb hN₀.le]
  · have hb := ha.trans_le hab
    have hN₂ : N ≤ N ^ 2 := by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hN₁ hN₀.le
    linarith only [hτ', hZ', hR₃, hN₃, mul_le_mul_of_nonneg_left hN₂ hb.le,
      mul_le_mul_of_nonneg_right hdb (sq_nonneg N)]
