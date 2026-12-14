import Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.ShortIntervalsAndLinnik
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.BombieriVinogradovPrimeCounting

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

open Finset Filter
open LixiangAnalyticNumberTheory.PrimeDistribution

namespace PrimeGaps

noncomputable def bombieriVinogradovError (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) -
    primeCountingReal x / (q.totient : ℝ)|

def BombieriVinogradov : Prop :=
  ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, bombieriVinogradovError x q ≤ c * x / (Real.log x) ^ A

private theorem pi_eq_piAP_one (x : ℝ) : primeCountingReal x = piAP x 1 0 :=
  (Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge x).2

private theorem piZMod_eq_piAP (x : ℝ) {q : ℕ} (hq : 1 ≤ q) (a : (ZMod q)ˣ) :
    (Real.primeCountingZMod x q (a : ZMod q) : ℝ) = piAP x q (a : ZMod q).val := by
  haveI : NeZero q := ⟨by omega⟩
  simpa only [Real.primeCountingZMod_def, ZMod.natCast_zmod_val] using
    (Conjectures.EmberEdisonNumberTheory.AxiommathPrimeCountingBridge x).1 q (a : ZMod q).val

private theorem piAP_nonneg_le {x : ℝ} (hx : 0 ≤ x) (q a : ℕ) :
    0 ≤ piAP x q a ∧ piAP x q a ≤ x + 1 := by
  unfold piAP primeCountingAP
  refine ⟨by positivity, ?_⟩
  have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun p => p.Prime ∧ Nat.ModEq q p a)).card ≤ ⌊x⌋₊ + 1 := by
    rw [← card_range (⌊x⌋₊ + 1)]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hp).1).2)
  exact (by exact_mod_cast hcard : _ ≤ (⌊x⌋₊ : ℝ) + 1).trans
    (add_le_add_left (Nat.floor_le hx) 1)

private theorem error_le_small {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    bombieriVinogradovError x q ≤ 2 * (x + 1) := by
  unfold bombieriVinogradovError
  apply ciSup_le
  intro a
  rw [piZMod_eq_piAP x hq a, pi_eq_piAP_one]
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hπ := piAP_nonneg_le hx q (a : ZMod q).val
  have hπ1 := piAP_nonneg_le hx 1 0
  have hdiv0 := div_nonneg hπ1.1 (zero_le_one.trans hφ)
  have hdiv := (div_le_self hπ1.1 hφ).trans hπ1.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sum_error_le_small {x T η : ℝ} (hx : 3 ≤ x) (hxT : x ≤ T)
    (hη : 0 ≤ η) :
    ∑ q ∈ Finset.Icc 1 ⌊x ^ η⌋₊, bombieriVinogradovError x q ≤
      (T ^ η + 1) * (2 * (T + 1)) := by
  let S := Finset.Icc 1 ⌊x ^ η⌋₊
  have hcard : S.card ≤ ⌊x ^ η⌋₊ + 1 := by
    rw [← card_range (⌊x ^ η⌋₊ + 1)]
    apply card_le_card
    intro q hq
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hq).2)
  have hcard' : (S.card : ℝ) ≤ T ^ η + 1 :=
    (by exact_mod_cast hcard : _ ≤ (⌊x ^ η⌋₊ : ℝ) + 1).trans
      (add_le_add_left ((Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
        (Real.rpow_le_rpow (by linarith) hxT hη)) _)
  calc
    ∑ q ∈ S, bombieriVinogradovError x q ≤ ∑ _ ∈ S, 2 * (T + 1) := by
      apply sum_le_sum
      intro q hq
      exact (error_le_small (by linarith) (mem_Icc.mp hq).1).trans (by linarith)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard' (by linarith)

private theorem sum_error_mono {x θ η : ℝ} (hx : 1 ≤ x) (hθη : θ ≤ η) :
    ∑ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, bombieriVinogradovError x q ≤
    ∑ q ∈ Finset.Icc 1 ⌊x ^ η⌋₊, bombieriVinogradovError x q := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    have hb := mem_Icc.mp hq
    exact mem_Icc.mpr ⟨hb.1, hb.2.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hθη))⟩
  · intro q hq _
    have hb : BddAbove (Set.range (fun a : (ZMod q)ˣ =>
        |(Real.primeCountingZMod x q (a : ZMod q) : ℝ) - primeCountingReal x / (q.totient : ℝ)|)) := by
      letI : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      exact (Set.finite_range _).bddAbove
    exact (abs_nonneg _).trans (le_ciSup hb 1)

private theorem error_le_main_term {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    bombieriVinogradovError x q ≤
      maximalPiAPError x q + maximalPiAPError x 1 / (q.totient : ℝ) := by
  apply ciSup_le
  intro a
  rw [piZMod_eq_piAP x hq a, pi_eq_piAP_one]
  have hxx : x ∈ Set.Icc (2 : ℝ) x := ⟨hx, le_rfl⟩
  have hres := abs_piAP_sub_le_maximalPiAPError hxx hq (ZMod.val_coe_unit_coprime a)
  have hprime := abs_piAP_sub_le_maximalPiAPError hxx (q := 1) (a := 0)
    (by decide) (by decide)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hprime
  calc
    _ = |(piAP x q (a : ZMod q).val - logIntegral x / (q.totient : ℝ)) +
          ((logIntegral x - piAP x 1 0) / (q.totient : ℝ))| := by
      congr 1
      rw [sub_div]
      ring
    _ ≤ |piAP x q (a : ZMod q).val - logIntegral x / (q.totient : ℝ)| +
        |piAP x 1 0 - logIntegral x| / (q.totient : ℝ) := by
      have hφ0 : 0 ≤ (q.totient : ℝ) := by positivity
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_div, abs_of_nonneg hφ0, abs_sub_comm (logIntegral x) (piAP x 1 0)]
    _ ≤ _ := add_le_add hres (div_le_div_of_nonneg_right hprime (Nat.cast_nonneg _))

private theorem sum_error_le_tail {x η C : ℝ} {k : ℕ} (hx : 4 ≤ x)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hC : 0 < C) (H : ℝ) (hH : 0 < H)
    (hHbound : ∀ N : ℕ, ∑ q ∈ Finset.Icc 1 N, (q.totient : ℝ)⁻¹ ≤ H * Real.log (N + 2))
    (hBV : ∑ q ∈ Finset.Icc 1 ⌊x ^ η⌋₊, maximalPiAPError x q ≤
      C * x / (Real.log x) ^ k) :
    ∑ q ∈ Finset.Icc 1 ⌊x ^ η⌋₊, bombieriVinogradovError x q ≤
      (C * x / (Real.log x) ^ k) * (1 + 2 * H * Real.log x) := by
  let S := Finset.Icc 1 ⌊x ^ η⌋₊
  have hx1 : 1 ≤ x := by linarith
  have hQ1 : 1 ≤ x ^ η := Real.one_le_rpow hx1 hη
  have herr0 (q : ℕ) (hq : 1 ≤ q) : 0 ≤ maximalPiAPError x q :=
    (abs_nonneg _).trans (abs_piAP_sub_le_maximalPiAPError (y := x)
      ⟨by linarith, le_rfl⟩ hq (Nat.coprime_one_left q))
  have hq1 : 1 ∈ S := mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hQ1)⟩
  have hE1 : maximalPiAPError x 1 ≤ C * x / (Real.log x) ^ k :=
    (single_le_sum (f := maximalPiAPError x) (fun q hq => herr0 q (mem_Icc.mp hq).1) hq1).trans hBV
  have hQx : x ^ η ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 hη1).trans_eq (Real.rpow_one _)
  have hNlog : Real.log ((⌊x ^ η⌋₊ : ℕ) + 2 : ℝ) ≤ 2 * Real.log x := by
    have hN := (Nat.floor_le (Real.rpow_nonneg (by linarith) η)).trans hQx
    have hlogpow : Real.log (x ^ (2 : ℕ)) = 2 * Real.log x := by
      simpa only [Nat.cast_ofNat] using Real.log_pow x 2
    rw [← hlogpow]
    apply Real.log_le_log (by positivity)
    nlinarith only [hN, hx, mul_nonneg (show 0 ≤ x - 4 by linarith) (show 0 ≤ x by linarith)]
  have hsum : ∑ q ∈ S, (q.totient : ℝ)⁻¹ ≤ 2 * H * Real.log x := by
    calc
      _ ≤ H * Real.log ((⌊x ^ η⌋₊ : ℕ) + 2 : ℝ) := hHbound _
      _ ≤ H * (2 * Real.log x) := mul_le_mul_of_nonneg_left hNlog hH.le
      _ = _ := by ring
  calc
    ∑ q ∈ S, bombieriVinogradovError x q ≤
        ∑ q ∈ S, (maximalPiAPError x q + maximalPiAPError x 1 / (q.totient : ℝ)) :=
      sum_le_sum fun q hq => error_le_main_term (by linarith) (mem_Icc.mp hq).1
    _ = (∑ q ∈ S, maximalPiAPError x q) +
        maximalPiAPError x 1 * ∑ q ∈ S, (q.totient : ℝ)⁻¹ := by
      simp only [sum_add_distrib, div_eq_mul_inv, mul_sum]
    _ ≤ C * x / (Real.log x) ^ k + (C * x / (Real.log x) ^ k) * (2 * H * Real.log x) := by
      have hRHS : 0 ≤ C * x / (Real.log x) ^ k :=
        div_nonneg (mul_nonneg hC.le (by linarith)) (pow_nonneg (Real.log_nonneg hx1) _)
      exact add_le_add hBV (mul_le_mul hE1 hsum
        (sum_nonneg fun q _ => by positivity) hRHS)
    _ = _ := by ring

private theorem eventually_q_le {η : ℝ} (hη : η < 1 / 2) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, x ^ η ≤ Real.sqrt x / (Real.log x) ^ (k + 12) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((k + 12 : ℕ) : ℝ)
    (show 0 < 1 / 2 - η by linarith)).bound one_pos
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℝ)] with x he hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at he
  apply (le_div_iff₀ (pow_pos hlog0 _)).mpr
  calc
    _ ≤ x ^ η * x ^ (1 / 2 - η) := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hx0.le _)
    _ = Real.sqrt x := by rw [← Real.rpow_add hx0, show η + (1 / 2 - η) = 1 / 2 by ring, Real.sqrt_eq_rpow]

private theorem tail_scale {x C H A : ℝ} {k : ℕ} (hx : 4 ≤ x) (hlog : 1 ≤ Real.log x)
    (hC : 0 < C) (hH : 0 < H) (hk : A + 1 ≤ (k : ℝ)) :
    (C * x / (Real.log x) ^ k) * (1 + 2 * H * Real.log x) ≤
      (C * (1 + 2 * H)) * x / (Real.log x) ^ A := by
  have hL : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hp : (Real.log x) ^ A * Real.log x ≤ (Real.log x) ^ k := by
    calc
      _ = (Real.log x) ^ (A + 1) := by rw [Real.rpow_add hL, Real.rpow_one]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog hk
  have hprod : 0 < (Real.log x) ^ A * Real.log x := by positivity
  calc
    _ ≤ (C * x / ((Real.log x) ^ A * Real.log x)) * ((1 + 2 * H) * Real.log x) := by
      apply mul_le_mul (div_le_div_of_nonneg_left (by positivity) hprod hp)
      · nlinarith only [hlog]
      · positivity
      · positivity
    _ = _ := by field_simp <;> ring

theorem bombieriVinogradov_of_zero_density : BombieriVinogradov := by
  intro θ hθ A hA
  let η := max θ 0
  have hθη : θ ≤ η := le_max_left _ _
  have hη0 : 0 ≤ η := le_max_right _ _
  have hη : η < 1 / 2 := max_lt hθ (by norm_num)
  let k := ⌈A + 1⌉₊
  have hk : A + 1 ≤ (k : ℝ) := Nat.le_ceil _
  obtain ⟨C, hC, hBV⟩ := Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity k
  obtain ⟨H, hH, hHbound⟩ := sum_inv_totient_le_mul_log
  obtain ⟨t, ht⟩ := eventually_atTop.mp (eventually_q_le hη k)
  let T := max t (max 4 (Real.exp 1))
  have hTt : t ≤ T := le_max_left _ _
  have hT4 : 4 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTexp : Real.exp 1 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  let D := (T ^ η + 1) * (2 * (T + 1))
  have hD : 0 < D := by dsimp [D]; positivity
  let C₀ := D * (Real.log T) ^ A
  let C₁ := C * (1 + 2 * H)
  have hC₀ : 0 < C₀ := mul_pos hD (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₁ (le_max_right _ _), ?_⟩
  intro x hx
  apply (sum_error_mono (by linarith) hθη).trans
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxT : x ≤ T
  · apply (sum_error_le_small hx hxT hη0).trans
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogx A)).mpr
    have hp : (Real.log x) ^ A ≤ (Real.log T) ^ A :=
      Real.rpow_le_rpow hlogx.le (Real.log_le_log (by linarith) hxT) (by linarith)
    calc
      D * (Real.log x) ^ A ≤ C₀ := mul_le_mul_of_nonneg_left hp hD.le
      _ ≤ max C₀ C₁ := le_max_left _ _
      _ ≤ max C₀ C₁ * x := by nlinarith only [mul_nonneg (hC₁.le.trans (le_max_right C₀ C₁)) (show 0 ≤ x - 1 by linarith)]
  · have hxT' := le_of_lt (lt_of_not_ge hxT)
    have hx4 := hT4.trans hxT'
    have hQ := ht x (hTt.trans hxT')
    have hxlog : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (hTexp.trans hxT')
    have hb := hBV x (x ^ η) hx4 (Real.one_le_rpow (by linarith) hη0) hQ
    change ∑ q ∈ Finset.Icc 1 ⌊x ^ η⌋₊, maximalPiAPError x q ≤ C * x / (Real.log x) ^ k at hb
    apply (sum_error_le_tail hx4 hη0 (by linarith) hC H hH hHbound hb).trans
    apply (tail_scale hx4 hxlog hC hH hk).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (by positivity)) (by positivity)

end PrimeGaps
