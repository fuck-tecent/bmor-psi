import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1FundAnalytic
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1FundSieve

/-!
`Part1Harman`: Small-`q` GRH prime AP lower bound (`q ≤ x^{1/2 - ε}`), exact Buchstab–Harman
combinatorial tree identity on prime subsets, leaf classification, and pure-kernel rational grid
upper bound on the dropped regions (`Drop 2A + Drop 2B + Drop 4 + Gap_even + Gap1B_excess ≤ 0.81 x / log x`).
-/

namespace MaynardPascadi.Part1Harman

open Finset Filter Set Real Complex
open scoped BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Part1Fund

noncomputable section

/-! ### 1. GRH prime AP lower bound for all `1 ≤ q ≤ x^{1/2 - ε}` (zero exceptions) -/

/-- General-`ε` GRH prime AP lower bound: for any `0 < ε ≤ 1 / 4`, for all sufficiently large `x`,
every modulus `1 ≤ q ≤ ⌊x^{1/2 - ε}⌋₊` and every coprime `a` satisfies
`(1 / 2) * x / (φ(q) * log x) ≤ π(x; q, a)`. -/
theorem grh_small_q_prime_lower_of_eps {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    ∃ x₀ : ℝ, 100 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ q ∈ Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) - ε)⌋₊,
        ∀ (a : ℤ), Nat.Coprime (Int.natAbs a) q →
          (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
            (((Finset.Icc 1 ⌊x⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
  obtain ⟨C_p, hC_p, hAP⟩ := grh_prime_Icc_ap_error
  obtain ⟨C_pi, hC_pi, hPI⟩ := grh_pi_Icc_bounds
  have htend : Filter.Tendsto (fun x : ℝ =>
      (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x ^ ε)
        Filter.atTop (nhds 0) := by
      have h1 := isLittleO_log_rpow_rpow_atTop (3 : ℝ) hε
      refine h1.tendsto_div_nhds_zero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x _
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε ∧
        (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε ≤
          (27 * (C_p + C_pi + 10)) * ((Real.log x) ^ 3 / x ^ ε) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hx, Real.exp_one_lt_d9])
      have hlog2x : Real.log (2 * x ^ 2) ≤ 3 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        push_cast; linarith only [hlog2, hlogx]
      have hcub : (Real.log (2 * x ^ 2)) ^ 3 ≤ 27 * (Real.log x) ^ 3 := by
        have h3 := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hx])) hlog2x 3
        linarith only [h3]
      have hxp : 0 < x ^ ε := Real.rpow_pos_of_pos (by positivity) _
      have hlog2x_nn : 0 ≤ Real.log (2 * x ^ 2) := Real.log_nonneg (by nlinarith only [hx])
      refine ⟨by positivity, ?_⟩
      calc (C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε
          ≤ (C_p + C_pi + 10) * (27 * (Real.log x) ^ 3) / x ^ ε :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub (by linarith only [hC_p, hC_pi])) hxp.le
        _ = (27 * (C_p + C_pi + 10)) * ((Real.log x) ^ 3 / x ^ ε) := by ring
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (by simpa using hsub.const_mul (27 * (C_p + C_pi + 10)))
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 10) (by norm_num)
  refine ⟨max (max X₁ 10000) (Real.exp 20), by
    have h1 : (10000 : ℝ) ≤ max X₁ 10000 := le_max_right X₁ 10000
    have h2 : max X₁ 10000 ≤ max (max X₁ 10000) (Real.exp 20) := le_max_left _ _
    linarith only [h1, h2], ?_⟩
  intro x hx q hq a ha
  have hx10 : 10000 ≤ x := le_trans (le_trans (le_max_right X₁ 10000) (le_max_left _ _)) hx
  have hxX1 : X₁ ≤ x := le_trans (le_trans (le_max_left X₁ 10000) (le_max_left _ _)) hx
  have hxe20 : Real.exp 20 ≤ x := le_trans (le_max_right _ _) hx
  have hlogx_ge : (20 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le (by positivity)).mpr hxe20
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hq_le : (q : ℝ) ≤ x ^ (((1 : ℝ) / 2) - ε) :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  set L : ℕ := ⌊Real.sqrt x⌋₊
  set U : ℕ := ⌊x⌋₊
  have hL2 : 2 ≤ L := Nat.le_floor (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num; linarith only [hx10])
  have hLU : L ≤ U := Nat.floor_mono (by rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hx10])
  have hU_le_x : (U : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hL_le_sq : (L : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  set b : ℕ := (a % (q : ℤ)).toNat
  have hb_cast : (b : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))
  have hbcop : Nat.Coprime b q := by
    have ha_mod : IsCoprime (a % (q : ℤ)) (q : ℤ) := by
      have haZ : IsCoprime a (q : ℤ) := by
        have h1 : IsCoprime (a.natAbs : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr ha
        rcases Int.natAbs_eq a with hpos | hneg
        · rwa [← hpos] at h1
        · obtain ⟨u, v, huv⟩ := h1
          exact ⟨-u, v, by linear_combination huv - u * hneg⟩
      have hmod : a = (q : ℤ) * (a / (q : ℤ)) + a % (q : ℤ) := (Int.mul_ediv_add_emod a (q : ℤ)).symm
      obtain ⟨u, v, huv⟩ := haZ
      exact ⟨u, v + u * (a / (q : ℤ)), by linear_combination huv - u * hmod⟩
    rw [← hb_cast] at ha_mod; exact Nat.isCoprime_iff_coprime.mp ha_mod
  have hfilt_sub : (Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a)) := by
    intro p hp
    obtain ⟨hpI, hpr, hmod⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hpI).1; omega, (Finset.mem_Icc.mp hpI).2⟩,
      hpr, ?_⟩
    have : NeZero q := ⟨by omega⟩
    rw [int_dvd_sub_iff_zmod_eq]
    have hpz : (p : ZMod q) = (b : ZMod q) := (ZMod.natCast_eq_natCast_iff' p b q).mpr hmod
    have hbz : (b : ZMod q) = (a : ZMod q) := by
      rw [← Int.cast_natCast, hb_cast, ZMod.intCast_mod]
    exact hpz.trans hbz
  have hcard_ge : (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℤ) ∣ ((p : ℤ) - a))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hfilt_sub
  have hAP_bd := abs_le.mp (hAP q b L U hq1 hbcop hL2 hLU)
  have hPI_lo := (hPI L U hL2 hLU).1
  have hU_ge : x - 1 ≤ (U : ℝ) := by linarith only [Nat.lt_floor_add_one x]
  have hsqx : Real.sqrt x ≤ x / 100 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hx10]
  have hUL_ge : 98 / 100 * x ≤ (U : ℝ) - (L : ℝ) := by linarith only [hU_ge, hL_le_sq, hsqx, hx10]
  have hlogU_le : Real.log (U : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (show 0 < U by omega)) hU_le_x
  have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < U by omega))
  have hmain : (98 / 100 : ℝ) * x / Real.log x ≤ ((U : ℝ) - (L : ℝ)) / Real.log (U : ℝ) :=
    div_le_div₀ (by linarith only [hUL_ge, hx10]) hUL_ge hlogU_pos hlogU_le
  have hqU_le : 2 * (q : ℝ) * (U : ℝ) ≤ 2 * x ^ 2 := by
    have hq_x : (q : ℝ) ≤ x := hq_le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) |>.trans_eq (Real.rpow_one x)
    nlinarith only [hq_x, hU_le_x, hx10]
  have h2U_le : 2 * (U : ℝ) ≤ 2 * x ^ 2 := by nlinarith only [hU_le_x, hx10]
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlog_qU : Real.log (2 * (q : ℝ) * (U : ℝ)) ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by positivity) hqU_le
  have hlog_2U : Real.log (2 * (U : ℝ)) ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by positivity) h2U_le
  have hlog_qU_nn : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) := by
    apply Real.log_nonneg
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hUR : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
    nlinarith only [hqR, hUR]
  have hlog_2U_nn : 0 ≤ Real.log (2 * (U : ℝ)) := by
    apply Real.log_nonneg
    have hUR : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
    linarith only [hUR]
  have hlog2x2_nn : 0 ≤ Real.log (2 * x ^ 2) := Real.log_nonneg (by nlinarith only [hx10])
  have hlogx_le2 : Real.log x ≤ Real.log (2 * x ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith only [hx10])
  have hsqU_le : Real.sqrt (U : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hU_le_x
  have hsmall := hX₁ x hxX1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hx_mul : (q : ℝ) * Real.sqrt x = (q : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
  have hq_sqx : (q : ℝ) * Real.sqrt x ≤ x / x ^ ε := by
    rw [hx_mul, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)]
    calc (q : ℝ) * x ^ ((1 : ℝ) / 2) * x ^ ε
        ≤ x ^ (((1 : ℝ) / 2) - ε) * x ^ ((1 : ℝ) / 2) * x ^ ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le (by positivity)) (by positivity)
      _ = x ^ ((((1 : ℝ) / 2) - ε) + (1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ = x := by ring_nf; exact Real.rpow_one x
  have herr_tot : (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 +
      C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ)) *
      ((Nat.totient q : ℝ) * Real.log x) ≤ (1 / 10 : ℝ) * x := by
    have h1 : C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 * ((Nat.totient q : ℝ) * Real.log x) ≤
        C_p * ((q : ℝ) * Real.sqrt x) * (Real.log (2 * x ^ 2)) ^ 3 := by
      have hl : (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 * Real.log x ≤ (Real.log (2 * x ^ 2)) ^ 3 := by
        have hsq := pow_le_pow_left₀ hlog_qU_nn hlog_qU 2
        have h3 := mul_le_mul hsq hlogx_le2 (by positivity) (by positivity)
        linarith only [h3]
      calc _ = C_p * ((Nat.totient q : ℝ) * Real.sqrt (U : ℝ)) * ((Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 * Real.log x) := by ring
        _ ≤ C_p * ((q : ℝ) * Real.sqrt x) * (Real.log (2 * x ^ 2)) ^ 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hphi_le hsqU_le (Real.sqrt_nonneg _) (by positivity)) hC_p.le)
              hl (by positivity) (by positivity)
    have h2 : C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) * ((Nat.totient q : ℝ) * Real.log x) ≤
        C_pi * ((q : ℝ) * Real.sqrt x) * (Real.log (2 * x ^ 2)) ^ 3 := by
      have hcan : C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) * ((Nat.totient q : ℝ) * Real.log x) =
          C_pi * Real.sqrt (U : ℝ) * ((Real.log (2 * (U : ℝ))) ^ 2 * Real.log x) := by field_simp [hphi_pos.ne']
      rw [hcan]
      have hl : (Real.log (2 * (U : ℝ))) ^ 2 * Real.log x ≤ (Real.log (2 * x ^ 2)) ^ 3 := by
        have hsq := pow_le_pow_left₀ hlog_2U_nn hlog_2U 2
        have h3 := mul_le_mul hsq hlogx_le2 (by positivity) (by positivity)
        linarith only [h3]
      have hsq1 : Real.sqrt (U : ℝ) ≤ (q : ℝ) * Real.sqrt x := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc Real.sqrt (U : ℝ) ≤ 1 * Real.sqrt x := by rw [one_mul]; exact hsqU_le
          _ ≤ (q : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hq1R (Real.sqrt_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hC_pi.le) hl (by positivity) (by positivity)
    have h3 : (C_p + C_pi) * ((q : ℝ) * Real.sqrt x) * (Real.log (2 * x ^ 2)) ^ 3 ≤
        ((C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε) * x := by
      have hc : (C_p + C_pi) * ((q : ℝ) * Real.sqrt x) * (Real.log (2 * x ^ 2)) ^ 3 ≤
          (C_p + C_pi + 10) * (x / x ^ ε) * (Real.log (2 * x ^ 2)) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hq_sqx (by positivity) (by positivity)) (by positivity)
      have heq : (C_p + C_pi + 10) * (x / x ^ ε) * (Real.log (2 * x ^ 2)) ^ 3 =
          ((C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε) * x := by ring
      linarith only [hc, heq]
    have h4 : ((C_p + C_pi + 10) * (Real.log (2 * x ^ 2)) ^ 3 / x ^ ε) * x ≤ (1 / 10 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hsmall.le (by positivity)
    linarith only [h1, h2, h3, h4]
  have hcard_mul : (1 / 2 : ℝ) * x ≤
      (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) *
        ((Nat.totient q : ℝ) * Real.log x) := by
    have hpi_div : ((98 / 100 : ℝ) * x / Real.log x - C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2) /
        (Nat.totient q : ℝ) ≤
        (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hPI_lo, hmain]) hphi_pos.le
    have hlo1 : (98 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
        (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 +
          C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ)) ≤
        (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) := by
      have hdiv : ((98 / 100 : ℝ) * x / Real.log x - C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2) /
          (Nat.totient q : ℝ) =
          (98 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) -
          C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 / (Nat.totient q : ℝ) := by
        field_simp [hphi_pos.ne', (show Real.log x ≠ 0 by linarith)]
      linarith only [hAP_bd.1, hpi_div, hdiv]
    have hmul := mul_le_mul_of_nonneg_right hlo1 (by positivity : 0 ≤ (Nat.totient q : ℝ) * Real.log x)
    have hcan : (98 / 100 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) * ((Nat.totient q : ℝ) * Real.log x) =
        (98 / 100 : ℝ) * x := div_mul_cancel₀ _ (by positivity)
    linarith only [hmul, hcan, herr_tot, hx10]
  have hfin : (1 / 2 : ℝ) * x / ((Nat.totient q : ℝ) * Real.log x) ≤
      (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr hcard_mul
  exact hfin.trans hcard_ge

/-! ### 2. Analytic prime/Mertens helper bounds for the Harman drop grid -/

/-- Trapezoid upper bound `log(1 + t) ≤ (t / 2) * (1 + 1 / (1 + t))` for `t ≥ 0`. -/
lemma log_one_add_le_trapezoid {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ (t / 2) * (1 + 1 / (1 + t)) := by
  let f : ℝ → ℝ := fun s => (s / 2) * (1 + 1 / (1 + s)) - Real.log (1 + s)
  have hf_diff : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt f ((s / (1 + s)) ^ 2 / 2) s := by
    intro s hs
    have hs1 : (1 : ℝ) + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 : HasDerivAt (fun s : ℝ => 1 + 1 / (1 + s)) (-(1 / (1 + s) ^ 2)) s := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
      have hb := ha.inv hs1
      simpa [one_div, neg_div] using hb.const_add 1
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + s)) s := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
      simpa [one_div] using ha.log hs1
    have hprod := (h1.mul h2).sub h3
    convert hprod using 1
    field_simp [hs1]; ring
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s hs => (hf_diff s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hf_diff s (interior_subset hs)).deriv]; positivity
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0 hf0; linarith only [h0, hf0]

/-- Corollary: `log((r + 1) / r) ≤ (2 r + 1) / (2 r (r + 1))` for `1 ≤ r`. -/
lemma log_succ_div_le_trapezoid {r : ℕ} (hr : 1 ≤ r) :
    Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ (2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1 : (((r + 1 : ℕ) : ℝ) / (r : ℝ)) = 1 + 1 / (r : ℝ) := by push_cast; field_simp [hrpos.ne']
  rw [h1]
  refine (log_one_add_le_trapezoid (by positivity : 0 ≤ 1 / (r : ℝ))).trans_eq ?_
  field_simp [hrpos.ne', (show (r : ℝ) + 1 ≠ 0 by positivity)]; ring

/-- Sharp GRH upper bound `π(U) ≤ (1005 / 1000) * U / log U` uniformly for `⌊x^{1/10}⌋₊ ≤ U ≤ ⌊x⌋₊`. -/
theorem pi_Icc_upper_logU :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ U : ℕ, ⌊x ^ ((1 : ℝ) / 10)⌋₊ ≤ U → U ≤ ⌊x⌋₊ →
        (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
          (1005 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
  obtain ⟨C_pi, hC_pi, hPI⟩ := grh_pi_Icc_bounds
  -- For `U ≥ x^{1/10}`, splitting at `M = ⌊U / (log x)^2⌋₊` gives `U / log M + U / (log x)^2 + C_pi √U (log 2U)^2`
  have ht1 : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    exact (h1.comp Real.tendsto_log_atTop).congr' (by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      simp [Real.rpow_one])
  have ht2 : Filter.Tendsto (fun x : ℝ => (C_pi + 1) * (Real.log (2 * x)) ^ 3 / x ^ ((1 : ℝ) / 20))
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).tendsto_div_nhds_zero
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_pi + 1) * (Real.log (2 * x)) ^ 3 / x ^ ((1 : ℝ) / 20) ∧
        (C_pi + 1) * (Real.log (2 * x)) ^ 3 / x ^ ((1 : ℝ) / 20) ≤
          8 * (C_pi + 1) * ((Real.log x) ^ (3 : ℝ) / x ^ ((1 : ℝ) / 20)) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hx, Real.exp_one_lt_d9])
      have hlog2x : Real.log (2 * x) ≤ 2 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        linarith only [Real.log_two_lt_d9, hlogx]
      have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      have h3 := pow_le_pow_left₀ hlog2x_nn hlog2x 3
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine ⟨by positivity, ?_⟩
      calc (C_pi + 1) * (Real.log (2 * x)) ^ 3 / x ^ ((1 : ℝ) / 20)
          ≤ (C_pi + 1) * (2 * Real.log x) ^ 3 / x ^ ((1 : ℝ) / 20) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
        _ = 8 * (C_pi + 1) * ((Real.log x) ^ 3 / x ^ ((1 : ℝ) / 20)) := by ring
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (by simpa using h1.const_mul (8 * (C_pi + 1)))
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp ht1) (1 / 100000) (by norm_num)
  obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ht2) (1 / 100000) (by norm_num)
  refine ⟨max (max X₁ X₂) (Real.exp 20000), by
    have h1 : (10000 : ℝ) ≤ Real.exp 20000 := by
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
      exact h10.trans (Real.exp_le_exp.mpr (by norm_num))
    exact h1.trans (le_max_right _ _), ?_⟩
  intro x hx U hUlo hUhi
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ _)) hx
  have hxe : Real.exp 20000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (20000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hx10_ge : Real.exp 2000 ≤ x ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hxpos]; apply Real.exp_le_exp.mpr; linarith
  have hU_ge_real : x ^ ((1 : ℝ) / 10) / 2 ≤ (U : ℝ) := by
    have h1 : x ^ ((1 : ℝ) / 10) - 1 ≤ (⌊x ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 10))]
    have h2 : (⌊x ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ (U : ℝ) := by exact_mod_cast hUlo
    have h3 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := (by linarith only [Real.add_one_le_exp (2000 : ℝ)] : (2 : ℝ) ≤ Real.exp 2000).trans hx10_ge
    linarith only [h1, h2, h3]
  have hU_le_x : (U : ℝ) ≤ x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le hxpos.le)
  have hUpos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (by positivity) hU_ge_real
  have hlogU_ge : (1900 : ℝ) ≤ Real.log (U : ℝ) := by
    have h1 : Real.exp 1900 ≤ (U : ℝ) := by
      have h2e : (2 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
      have hmul : Real.exp 1900 * 2 ≤ Real.exp 2000 := by
        calc Real.exp 1900 * 2 ≤ Real.exp 1900 * Real.exp 100 := mul_le_mul_of_nonneg_left h2e (Real.exp_pos _).le
          _ = Real.exp 2000 := by rw [← Real.exp_add]; norm_num
      linarith only [hmul, hx10_ge, hU_ge_real]
    exact (Real.le_log_iff_exp_le hUpos).mpr h1
  have hlogU_le_logx : Real.log (U : ℝ) ≤ Real.log x := Real.log_le_log hUpos hU_le_x
  have hlogU_ge_20 : Real.log x / 20 ≤ Real.log (U : ℝ) := by
    have h1 : Real.log (x ^ ((1 : ℝ) / 10) / 2) ≤ Real.log (U : ℝ) := Real.log_le_log (by positivity) hU_ge_real
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos] at h1
    linarith only [h1, Real.log_two_lt_d9, hlogx]
  set M : ℕ := ⌊(U : ℝ) / (Real.log x) ^ 2⌋₊
  have hloglog := hX₁ x hx1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))] at hloglog
  have h2small := hX₂ x hx2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have : 1 ≤ 2 * x := by linarith only [Real.add_one_le_exp (20000 : ℝ), hxe]
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.log_nonneg this) 3)) (by positivity))] at h2small
  have hU_div_log2 : (10 : ℝ) ≤ (U : ℝ) / (Real.log x) ^ 2 := by
    have hl2 : (Real.log x) ^ 2 ≤ x ^ ((1 : ℝ) / 20) := by
      have hlog_le : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hxpos (by linarith)
      have hcub : (Real.log x) ^ 2 ≤ (C_pi + 1) * (Real.log (2 * x)) ^ 3 := by
        have hsq := pow_le_pow_left₀ (by linarith) hlog_le 2
        have h1 : (Real.log (2 * x)) ^ 2 ≤ (Real.log (2 * x)) ^ 3 := by
          have hge1 : (1 : ℝ) ≤ Real.log (2 * x) := by linarith
          nlinarith only [hge1, sq_nonneg (Real.log (2 * x))]
        nlinarith [hC_pi]
      have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp h2small.le
      nlinarith
    have hsq : x ^ ((1 : ℝ) / 20) * x ^ ((1 : ℝ) / 20) = x ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hx20 : (20 : ℝ) ≤ x ^ ((1 : ℝ) / 20) := by
      rw [Real.rpow_def_of_pos hxpos]
      exact (by linarith only [Real.add_one_le_exp (1000 : ℝ)] : (20 : ℝ) ≤ Real.exp 1000).trans
        (Real.exp_le_exp.mpr (by linarith))
    rw [le_div_iff₀ (by positivity)]
    calc 10 * (Real.log x) ^ 2 ≤ 10 * x ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_left hl2 (by norm_num)
      _ ≤ (x ^ ((1 : ℝ) / 20) / 2) * x ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ ((1 : ℝ) / 10) / 2 := by linarith only [hsq]
      _ ≤ (U : ℝ) := hU_ge_real
  have hM2 : 2 ≤ M := Nat.le_floor (by linarith only [hU_div_log2])
  have hMU : M ≤ U := by
    have : (M : ℝ) ≤ (U : ℝ) := (Nat.floor_le (by positivity)).trans (div_le_self hUpos.le (by nlinarith))
    exact_mod_cast this
  have hM_ge : (U : ℝ) / (2 * (Real.log x) ^ 2) ≤ (M : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((U : ℝ) / (Real.log x) ^ 2)
    have h2 : (U : ℝ) / (2 * (Real.log x) ^ 2) = ((U : ℝ) / (Real.log x) ^ 2) / 2 := by ring
    linarith only [h1, hU_div_log2, h2]
  have hlogM_ge : Real.log (U : ℝ) * (998 / 1000 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : Real.log ((U : ℝ) / (2 * (Real.log x) ^ 2)) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) hM_ge
    rw [Real.log_div hUpos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have hll : 2 * Real.log (Real.log x) ≤ (1 / 50000 : ℝ) * Real.log x := by
      have := (div_le_iff₀ (by linarith : 0 < Real.log x)).mp hloglog.le; linarith
    have hx20 : Real.log x ≤ 20 * Real.log (U : ℝ) := by linarith only [hlogU_ge_20]
    have hl2 : Real.log 2 ≤ (1 / 1000 : ℝ) * Real.log (U : ℝ) := by linarith only [Real.log_two_lt_d9, hlogU_ge]
    linarith only [h1, hll, hx20, hl2, hlogU_ge]
  -- Split `Icc 1 U` into `Icc 1 M` and `Icc (M + 1) U`!
  have hsplit_card : (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) ≤
      (M : ℝ) + (((Finset.Icc (M + 1) U).filter Nat.Prime).card : ℝ) := by
    have hsub : (Finset.Icc 1 U).filter Nat.Prime ⊆ Finset.Icc 1 M ∪ (Finset.Icc (M + 1) U).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      have := Finset.mem_Icc.mp hpI
      by_cases hle : p ≤ M
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨this.1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, this.2⟩, hpr⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  have hPI_hi := (hPI M U hM2 hMU).2
  have hM_le_small : (M : ℝ) ≤ (1 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
    have h1 : (M : ℝ) ≤ (U : ℝ) / (Real.log x) ^ 2 := Nat.floor_le (by positivity)
    have h2 : (U : ℝ) / (Real.log x) ^ 2 ≤ (1 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have h3 : (1000 : ℝ) * Real.log (U : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogU_le_logx, hlogx]
      nlinarith only [h3, hUpos]
    exact h1.trans h2
  have hmain_hi : ((U : ℝ) - (M : ℝ)) / Real.log (M : ℝ) ≤ (1003 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
    have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge, hlogU_ge]
    calc ((U : ℝ) - (M : ℝ)) / Real.log (M : ℝ)
        ≤ (U : ℝ) / Real.log (M : ℝ) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M]) hlogM_pos.le
      _ ≤ (U : ℝ) / (Real.log (U : ℝ) * (998 / 1000 : ℝ)) :=
          div_le_div_of_nonneg_left hUpos.le (by positivity) hlogM_ge
      _ ≤ (1003 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith only [hUpos, hlogU_ge]
  have herr_hi : C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 ≤
      (1 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    have hlog2U_le : Real.log (2 * (U : ℝ)) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) (by linarith only [hU_le_x])
    have hlogU_le2 : Real.log (U : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log hUpos (by linarith only [hU_le_x])
    have hlog2U_nn : 0 ≤ Real.log (2 * (U : ℝ)) := Real.log_nonneg (by linarith only [hU_ge_real, hx10_ge, Real.add_one_le_exp (2000 : ℝ)])
    have hcub : (Real.log (2 * (U : ℝ))) ^ 2 * Real.log (U : ℝ) ≤ (Real.log (2 * x)) ^ 3 := by
      have hsq := pow_le_pow_left₀ hlog2U_nn hlog2U_le 2
      have h3 := mul_le_mul hsq hlogU_le2 (by linarith) (by positivity)
      linarith only [h3]
    have hsqU : (U : ℝ) / Real.sqrt (U : ℝ) = Real.sqrt (U : ℝ) := by
      have : Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) = (U : ℝ) := Real.mul_self_sqrt hUpos.le
      field_simp [(Real.sqrt_pos.mpr hUpos).ne']; linarith only [this]
    have hsq_ge : x ^ ((1 : ℝ) / 20) / 2 ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) hUpos.le]
      have h1 : (x ^ ((1 : ℝ) / 20)) ^ 2 = x ^ ((1 : ℝ) / 10) := by
        rw [sq, ← Real.rpow_add hxpos]; norm_num
      have h2 : (x ^ ((1 : ℝ) / 20) / 2) ^ 2 = x ^ ((1 : ℝ) / 10) / 4 := by
        calc (x ^ ((1 : ℝ) / 20) / 2) ^ 2 = (x ^ ((1 : ℝ) / 20)) ^ 2 / 4 := by ring
          _ = x ^ ((1 : ℝ) / 10) / 4 := by rw [h1]
      linarith only [h2, hU_ge_real, Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 10)]
    have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 20))).mp h2small.le
    calc C_pi * Real.sqrt (U : ℝ) * (Real.log (2 * (U : ℝ))) ^ 2 * Real.log (U : ℝ)
        ≤ (C_pi + 1) * Real.sqrt (U : ℝ) * (Real.log (2 * x)) ^ 3 := by
          calc _ = C_pi * Real.sqrt (U : ℝ) * ((Real.log (2 * (U : ℝ))) ^ 2 * Real.log (U : ℝ)) := by ring
            _ ≤ (C_pi + 1) * Real.sqrt (U : ℝ) * (Real.log (2 * x)) ^ 3 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hcub (by positivity) (by positivity)
      _ = ((C_pi + 1) * (Real.log (2 * x)) ^ 3) * Real.sqrt (U : ℝ) := by ring
      _ ≤ ((1 / 100000 : ℝ) * x ^ ((1 : ℝ) / 20)) * Real.sqrt (U : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _)
      _ ≤ ((2 / 100000 : ℝ) * Real.sqrt (U : ℝ)) * Real.sqrt (U : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsq_ge]) (Real.sqrt_nonneg _)
      _ = (2 / 100000 : ℝ) * (Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ)) := by ring
      _ = (2 / 100000 : ℝ) * (U : ℝ) := by rw [Real.mul_self_sqrt hUpos.le]
      _ ≤ (1 / 1000 : ℝ) * (U : ℝ) := by linarith only [hUpos]
  have hsum : (1 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) +
      (1003 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) +
      (1 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) =
      (1005 / 1000 : ℝ) * (U : ℝ) / Real.log (U : ℝ) := by ring
  linarith only [hsplit_card, hPI_hi, hM_le_small, hmain_hi, herr_hi, hsum]

/-- GRH Mertens trapezoid upper bound on grid intervals `(⌊x^{r/100}⌋₊, ⌊x^{(r+1)/100}⌋₊]` for `14 ≤ r ≤ 100`. -/
theorem mertens_grid_upper :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ r : ℕ, 14 ≤ r → r ≤ 100 →
        ∑ p ∈ (Finset.Icc (⌊x ^ ((r : ℝ) / 100)⌋₊ + 1) ⌊x ^ (((r + 1 : ℕ) : ℝ) / 100)⌋₊).filter Nat.Prime,
            (1 / (p : ℝ)) ≤
          (1002 / 1000 : ℝ) * ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))) := by
  obtain ⟨C_M, hC_M, hMert⟩ := grh_mertens_Icc_upper
  have htend : Filter.Tendsto (fun x : ℝ => (C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / x ^ ((1 : ℝ) / 20))
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) Filter.atTop (nhds 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)).tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x _
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hbound : ∀ᶠ x : ℝ in Filter.atTop,
        0 ≤ (C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / x ^ ((1 : ℝ) / 20) ∧
        (C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / x ^ ((1 : ℝ) / 20) ≤
          9 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) := by
      filter_upwards [Filter.eventually_ge_atTop (10 : ℝ)] with x hx
      have hlogx : (1 : ℝ) ≤ Real.log x :=
        (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [hx, Real.exp_one_lt_d9])
      have hlog2x : Real.log (2 * x ^ 2) ≤ 3 * Real.log x := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith only [Real.log_two_lt_d9, hlogx]
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) hlog2x 2
      refine ⟨by positivity, ?_⟩
      calc (C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / x ^ ((1 : ℝ) / 20)
          ≤ (C_M + 10) * (3 * Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
        _ = 9 * (C_M + 10) * ((Real.log x) ^ 2 / x ^ ((1 : ℝ) / 20)) := by ring
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
      (by simpa using hsub.const_mul (9 * (C_M + 10)))
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp htend) (1 / 100000000) (by norm_num)
  refine ⟨max X₁ (Real.exp 20000), by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact (h10.trans (Real.exp_le_exp.mpr (by norm_num))).trans (le_max_right _ _), ?_⟩
  intro x hx r hr14 hr100
  have hx1 : X₁ ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 20000 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hlogx : (20000 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hx1 : (1 : ℝ) ≤ x := by linarith only [Real.add_one_le_exp (20000 : ℝ), hxe]
  set L : ℕ := ⌊x ^ ((r : ℝ) / 100)⌋₊
  set U : ℕ := ⌊x ^ (((r + 1 : ℕ) : ℝ) / 100)⌋₊
  have hr_ge : (14 / 100 : ℝ) ≤ (r : ℝ) / 100 := by
    have hrR : (14 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr14
    linarith only [hrR]
  have hxr_ge : x ^ ((1 : ℝ) / 10) ≤ x ^ ((r : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx10_ge : Real.exp 2000 ≤ x ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hxpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hL3 : 3 ≤ L := Nat.le_floor (by linarith only [Real.add_one_le_exp (2000 : ℝ), hx10_ge, hxr_ge])
  have hLU : L ≤ U := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith))
  have hL_ge : x ^ ((r : ℝ) / 100) / 2 ≤ (L : ℝ) := by
    have h1 := Nat.lt_floor_add_one (x ^ ((r : ℝ) / 100))
    have h2 : (2 : ℝ) ≤ x ^ ((r : ℝ) / 100) := by linarith only [Real.add_one_le_exp (2000 : ℝ), hx10_ge, hxr_ge]
    linarith only [h1, h2]
  have hU_le : (U : ℝ) ≤ x ^ (((r + 1 : ℕ) : ℝ) / 100) := Nat.floor_le (by positivity)
  have hU_le_x2 : 2 * (U : ℝ) ≤ 2 * x ^ 2 := by
    have hle : x ^ (((r + 1 : ℕ) : ℝ) / 100) ≤ x ^ (2 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hrR : (r : ℝ) ≤ 100 := by exact_mod_cast hr100
      push_cast; linarith only [hrR]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
    linarith only [hU_le, hle]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlogU_le : Real.log (U : ℝ) ≤ (((r + 1 : ℕ) : ℝ) / 100) * Real.log x := by
    calc Real.log (U : ℝ) ≤ Real.log (x ^ (((r + 1 : ℕ) : ℝ) / 100)) := Real.log_le_log hUpos hU_le
      _ = (((r + 1 : ℕ) : ℝ) / 100) * Real.log x := Real.log_rpow hxpos _
  have hlogL_ge : ((r : ℝ) / 100) * Real.log x - Real.log 2 ≤ Real.log (L : ℝ) := by
    calc ((r : ℝ) / 100) * Real.log x - Real.log 2
        = Real.log (x ^ ((r : ℝ) / 100) / 2) := by rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos]
      _ ≤ Real.log (L : ℝ) := Real.log_le_log (by positivity) hL_ge
  have hlogL_pos : 0 < Real.log (L : ℝ) := by
    have h1 : (2800 : ℝ) ≤ ((r : ℝ) / 100) * Real.log x := by nlinarith only [hr_ge, hlogx]
    linarith only [hlogL_ge, h1, Real.log_two_lt_d9]
  -- `Real.log U / Real.log L ≤ ((r + 1) / r) * (1 + 1 / 2000)`!
  have hratio : Real.log (U : ℝ) / Real.log (L : ℝ) ≤ (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 1 / 2000 : ℝ) := by
    have hden : ((r : ℝ) / 100) * Real.log x * (2000 / 2001 : ℝ) ≤ Real.log (L : ℝ) := by
      have h1 : (2800 : ℝ) ≤ ((r : ℝ) / 100) * Real.log x := by nlinarith only [hr_ge, hlogx]
      linarith only [hlogL_ge, h1, Real.log_two_lt_d9]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    calc Real.log (U : ℝ) / Real.log (L : ℝ)
        ≤ ((((r + 1 : ℕ) : ℝ) / 100) * Real.log x) / (((r : ℝ) / 100) * Real.log x * (2000 / 2001 : ℝ)) :=
          div_le_div₀ (by positivity) hlogU_le (by positivity) hden
      _ = (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (2001 / 2000 : ℝ) := by
          field_simp [hrpos.ne', (show Real.log x ≠ 0 by linarith)]
      _ = (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 1 / 2000 : ℝ) := by ring
  -- Bound `log(log U / log L) ≤ log((r+1)/r) + 1/2000` (Wait: `1/2000` vs `0.002 * (1/100) = 2/100000`!!
  -- Use `log(L) ≥ (r/100) log x - 1/L` since `L > x^{r/100} - 1` ⇒ `log L ≥ (r/100) log x - 2 / x^{1/10}`!)
  have hlogL_tight : ((r : ℝ) / 100) * Real.log x - 2 / x ^ ((1 : ℝ) / 10) ≤ Real.log (L : ℝ) := by
    have hL1 : x ^ ((r : ℝ) / 100) - 1 ≤ (L : ℝ) := by linarith only [Nat.lt_floor_add_one (x ^ ((r : ℝ) / 100))]
    have hinv : Real.log (x ^ ((r : ℝ) / 100)) - Real.log (L : ℝ) ≤ 2 / x ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_div (by positivity) hLpos.ne']
      have hle : x ^ ((r : ℝ) / 100) / (L : ℝ) ≤ 1 + 2 / x ^ ((1 : ℝ) / 10) := by
        rw [div_le_iff₀ hLpos]
        have h1 : x ^ ((r : ℝ) / 100) - (L : ℝ) ≤ 1 := by linarith only [hL1]
        have h2 : (1 : ℝ) ≤ (L : ℝ) * (2 / x ^ ((1 : ℝ) / 10)) := by
          have : x ^ ((1 : ℝ) / 10) / 2 ≤ (L : ℝ) := (div_le_div_of_nonneg_right hxr_ge (by norm_num)).trans hL_ge
          have hpos : (0 : ℝ) < x ^ ((1 : ℝ) / 10) := by positivity
          calc (1 : ℝ) = (x ^ ((1 : ℝ) / 10) / 2) * (2 / x ^ ((1 : ℝ) / 10)) := by field_simp [hpos.ne']
            _ ≤ (L : ℝ) * (2 / x ^ ((1 : ℝ) / 10)) := mul_le_mul_of_nonneg_right this (by positivity)
        linarith only [h1, h2]
      calc Real.log (x ^ ((r : ℝ) / 100) / (L : ℝ))
          ≤ Real.log (1 + 2 / x ^ ((1 : ℝ) / 10)) := Real.log_le_log (by positivity) hle
        _ ≤ 2 / x ^ ((1 : ℝ) / 10) := by linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 / x ^ ((1 : ℝ) / 10))]
    rw [Real.log_rpow hxpos] at hinv; linarith only [hinv]
  have hsmall := hX₁ x (le_trans (le_max_left _ _) hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hsqrtL_ge : x ^ ((1 : ℝ) / 20) / 2 ≤ Real.sqrt (L : ℝ) := by
    rw [Real.le_sqrt (by positivity) hLpos.le]
    have h1 : (x ^ ((1 : ℝ) / 20)) ^ 2 = x ^ ((1 : ℝ) / 10) := by rw [sq, ← Real.rpow_add hxpos]; norm_num
    have h2 : (x ^ ((1 : ℝ) / 20) / 2) ^ 2 = x ^ ((1 : ℝ) / 10) / 4 := by rw [div_pow, h1]; norm_num
    linarith only [h2, hxr_ge, hL_ge, Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 10)]
  have herr_M : C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ) ≤ 2 / 100000000 := by
    have hlog2U : Real.log (2 * (U : ℝ)) ≤ Real.log (2 * x ^ 2) := Real.log_le_log (by positivity) hU_le_x2
    have hlog2U_nn : 0 ≤ Real.log (2 * (U : ℝ)) := by
      apply Real.log_nonneg
      have hU3 : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 3 ≤ U by omega)
      linarith only [hU3]
    have hsq := pow_le_pow_left₀ hlog2U_nn hlog2U 2
    calc C_M * (Real.log (2 * (U : ℝ))) ^ 2 / Real.sqrt (L : ℝ)
        ≤ (C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / (x ^ ((1 : ℝ) / 20) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul (by linarith) hsq (by positivity) (by positivity)) (by positivity) hsqrtL_ge
      _ = 2 * ((C_M + 10) * (Real.log (2 * x ^ 2)) ^ 2 / x ^ ((1 : ℝ) / 20)) := by ring
      _ ≤ 2 / 100000000 := by linarith only [hsmall]
  have herr_L : Real.log (Real.log (U : ℝ) / Real.log (L : ℝ)) ≤
      Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) + 2 / 100000000 := by
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hden_ge : ((r : ℝ) / 100) * Real.log x - 2 / x ^ ((1 : ℝ) / 10) ≥
        ((r : ℝ) / 100) * Real.log x * (1 - 1 / 100000000) := by
      have h1 : 2 / x ^ ((1 : ℝ) / 10) ≤ (1 / 100000000 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (200000000 : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
          have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have h20 : (200000000 : ℝ) ≤ Real.exp 20 := by
            rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            calc (200000000 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
              _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he 20
          exact (h20.trans (Real.exp_le_exp.mpr (by norm_num))).trans hx10_ge
        linarith
      have h2 : (1 : ℝ) ≤ ((r : ℝ) / 100) * Real.log x := by nlinarith only [hr_ge, hlogx]
      nlinarith only [h1, h2]
    have hrat2 : Real.log (U : ℝ) / Real.log (L : ℝ) ≤
        (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 2 / 100000000 : ℝ) := by
      calc Real.log (U : ℝ) / Real.log (L : ℝ)
          ≤ ((((r + 1 : ℕ) : ℝ) / 100) * Real.log x) / (((r : ℝ) / 100) * Real.log x * (1 - 1 / 100000000 : ℝ)) :=
            div_le_div₀ (by positivity) hlogU_le (by positivity) (hden_ge.trans hlogL_tight)
        _ = (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 / (1 - 1 / 100000000 : ℝ)) := by
            field_simp [hrpos.ne', (show Real.log x ≠ 0 by linarith)]
        _ ≤ (((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 2 / 100000000 : ℝ) :=
            mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    calc Real.log (Real.log (U : ℝ) / Real.log (L : ℝ))
        ≤ Real.log ((((r + 1 : ℕ) : ℝ) / (r : ℝ)) * (1 + 2 / 100000000 : ℝ)) :=
          Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < U by omega))) hlogL_pos) hrat2
      _ = Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) + Real.log (1 + 2 / 100000000 : ℝ) :=
          Real.log_mul (by positivity) (by norm_num)
      _ ≤ Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) + 2 / 100000000 := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 2 / 100000000)]
  have htrap := log_succ_div_le_trapezoid (show 1 ≤ r by omega)
  have hmain := hMert L U hL3 hLU
  have htrap_ge : (1 / 200 : ℝ) ≤ (2 * (r : ℝ) + 1) / (2 * (r : ℝ) * ((r : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hrle : (r : ℝ) ≤ 100 := by exact_mod_cast hr100
    have hrge : (14 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr14
    nlinarith only [hrle, hrge]
  linarith only [hmain, herr_M, herr_L, htrap, htrap_ge]

/-! ### 3. Exact Buchstab–Harman combinatorial tree identity on prime subsets -/

/-- Indicator of `P⁻(n) > z` (all prime factors of `n` strictly exceed `z`). -/
def roughInd (z n : ℕ) : ℝ := if ∀ p ∈ n.primeFactors, z < p then 1 else 0

lemma roughInd_nonneg (z n : ℕ) : 0 ≤ roughInd z n := by unfold roughInd; split_ifs <;> norm_num

lemma roughInd_le_one (z n : ℕ) : roughInd z n ≤ 1 := by unfold roughInd; split_ifs <;> norm_num

/-- On `(⌊√x⌋₊, ⌊x⌋₊]`, `roughInd ⌊√x⌋₊ n` is the exact prime indicator. -/
lemma roughInd_sqrt_eq_prime {x : ℝ} (hx : 4 ≤ x) {n : ℕ}
    (hn : n ∈ Finset.Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊) :
    roughInd ⌊Real.sqrt x⌋₊ n = if n.Prime then 1 else 0 := by
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  have hsq_ge2 : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith)
  unfold roughInd
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left]
    intro p hpm
    have heq : p = n := by
      have h1 := Nat.mem_primeFactors.mp hpm
      exact (hp.eq_one_or_self_of_dvd p h1.2.1).resolve_left h1.1.ne_one
    omega
  · rw [ite_eq_right hp, ite_eq_right]
    intro hall
    have hmin_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_mem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hmin_pr, Nat.minFac_dvd n, by omega⟩
    have hgt : ⌊Real.sqrt x⌋₊ < n.minFac := hall n.minFac hmin_mem
    have hsq : n.minFac ^ 2 ≤ n := by
      have h1 := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      exact h1
    have hR1 : Real.sqrt x < (n.minFac : ℝ) := by
      have : (⌊Real.sqrt x⌋₊ : ℝ) + 1 ≤ (n.minFac : ℝ) := by exact_mod_cast hgt
      linarith only [this, Nat.lt_floor_add_one (Real.sqrt x)]
    have hR2 : x < (n.minFac : ℝ) ^ 2 := by
      have hsqR : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      nlinarith only [hR1, hsqR, Real.sqrt_nonneg x]
    have hR3 : (n.minFac : ℝ) ^ 2 ≤ x :=
      (by exact_mod_cast hsq : (n.minFac : ℝ) ^ 2 ≤ (n : ℝ)).trans
        ((by exact_mod_cast hn2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith)))
    linarith only [hR2, hR3]

/-- Exact single-step Buchstab identity: for `n ≥ 1` and `z₀ ≤ y`,
`roughInd y n = roughInd z₀ n - ∑_{p ∈ (z₀, y] prime, p ∣ n} roughInd (p - 1) (n / p)`. -/
theorem buchstab_step {z₀ y n : ℕ} (hzy : z₀ ≤ y) (hn : 1 ≤ n) :
    roughInd y n = roughInd z₀ n -
      ∑ p ∈ (Finset.Icc (z₀ + 1) y).filter Nat.Prime,
        if p ∣ n then roughInd (p - 1) (n / p) else 0 := by
  by_cases h1 : ∀ p ∈ n.primeFactors, y < p
  · have h2 : ∀ p ∈ n.primeFactors, z₀ < p := fun p hp => lt_of_le_of_lt hzy (h1 p hp)
    have hsum0 : (∑ p ∈ (Finset.Icc (z₀ + 1) y).filter Nat.Prime,
        if p ∣ n then roughInd (p - 1) (n / p) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ite_eq_right fun hdvd => ?_
      obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
      have hlt := h1 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩)
      have := (Finset.mem_Icc.mp hpI).2; omega
    rw [hsum0, sub_zero]; unfold roughInd; rw [ite_eq_left h1, ite_eq_left h2]
  · by_cases h2 : ∀ p ∈ n.primeFactors, z₀ < p
    · -- `n` has a smallest prime factor `q = n.minFac ∈ (z₀, y]`, which is the UNIQUE nonzero term!
      have hne1 : n ≠ 1 := by
        intro heq; subst heq; exact h1 fun p hp => by simp at hp
      set q := n.minFac
      have hq_pr : q.Prime := Nat.minFac_prime hne1
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_mem_pf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩
      have hq_gt : z₀ < q := h2 q hq_mem_pf
      have hq_le : q ≤ y := by
        push_neg at h1; obtain ⟨p, hpm, hpy⟩ := h1
        have hp_pr := (Nat.mem_primeFactors.mp hpm).1
        have hp_dvd := (Nat.mem_primeFactors.mp hpm).2.1
        exact (Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd).trans hpy
      have hq_mem : q ∈ (Finset.Icc (z₀ + 1) y).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le⟩, hq_pr⟩
      have hsum1' : (∑ p ∈ (Finset.Icc (z₀ + 1) y).filter Nat.Prime,
          if p ∣ n then roughInd (p - 1) (n / p) else 0) = 1 := by
        rw [Finset.sum_eq_single q]
        · rw [ite_eq_left hq_dvd]; unfold roughInd; rw [ite_eq_left]
          intro r hr
          obtain ⟨hr_pr, hr_dvd, _⟩ := Nat.mem_primeFactors.mp hr
          have hr_dvd_n : r ∣ n := dvd_trans hr_dvd (Nat.div_dvd_of_dvd hq_dvd)
          have := Nat.minFac_le_of_dvd hr_pr.two_le hr_dvd_n
          have := hq_pr.two_le; omega
        · intro p hp hne
          by_cases hdvd : p ∣ n
          · rw [ite_eq_left hdvd]; unfold roughInd; rw [ite_eq_right]
            intro hall
            have hp_pr := (Finset.mem_filter.mp hp).2
            have hq_le_p : q ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hdvd
            have hq_lt_p : q < p := lt_of_le_of_ne hq_le_p (Ne.symm hne)
            have hq_cop_p : q.Coprime p := (Nat.coprime_primes hq_pr hp_pr).mpr (Ne.symm hne)
            have hq_dvd_div : q ∣ n / p := by
              have hmul : q ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hdvd]; exact hq_dvd
              exact hq_cop_p.dvd_of_dvd_mul_left hmul
            have hdiv_pos : n / p ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp_pr.pos)
            have hgt := hall q (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_div, hdiv_pos⟩)
            omega
          · exact ite_eq_right hdvd
        · intro hnot; exact absurd hq_mem hnot
      rw [hsum1']; unfold roughInd; rw [ite_eq_right h1, ite_eq_left h2, sub_self]
    · -- `n` has a prime factor `r ≤ z₀`, so BOTH `roughInd y n = 0`, `roughInd z₀ n = 0`, and every sum term is `0`!
      push_neg at h2; obtain ⟨r, hrm, hrz⟩ := h2
      obtain ⟨hr_pr, hr_dvd, _⟩ := Nat.mem_primeFactors.mp hrm
      have hsum0 : (∑ p ∈ (Finset.Icc (z₀ + 1) y).filter Nat.Prime,
          if p ∣ n then roughInd (p - 1) (n / p) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases hdvd : p ∣ n
        · rw [ite_eq_left hdvd]; unfold roughInd; rw [ite_eq_right]
          intro hall
          obtain ⟨hpI, hp_pr⟩ := Finset.mem_filter.mp hp
          have hp_gt : z₀ < p := by have := (Finset.mem_Icc.mp hpI).1; omega
          have hr_ne_p : r ≠ p := by omega
          have hr_cop_p : r.Coprime p := (Nat.coprime_primes hr_pr hp_pr).mpr hr_ne_p
          have hr_dvd_div : r ∣ n / p :=
            hr_cop_p.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hdvd]; exact hr_dvd)
          have hdiv_pos : n / p ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hn hdvd) hp_pr.pos)
          have hgt := hall r (Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_div, hdiv_pos⟩)
          omega
        · exact ite_eq_right hdvd
      rw [hsum0, sub_zero]; unfold roughInd; rw [ite_eq_right h1, ite_eq_right (fun h => by have := h r hrm; omega)]

/-- Product of all elements in a finset `S`. -/
def subsetProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- Removing the minimum element of a nonempty finset `S`. -/
def subsetParent (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then S.erase (S.min' h) else ∅

lemma subsetParent_card_lt {S : Finset ℕ} (hS : S.Nonempty) :
    (subsetParent S).card < S.card := by
  unfold subsetParent; rw [dite_eq_left hS]
  exact Finset.card_erase_lt_of_mem (Finset.min'_mem S hS)

/-- Inductive unfolding predicate for the Harman Buchstab tree on subsets of primes in `(z₀, Y_a]`. -/
def IsUnfolded (Y_a Y_b : ℕ) (S : Finset ℕ) : Prop :=
  if h : S.Nonempty then
    IsUnfolded Y_a Y_b (subsetParent S) ∧ subsetProd S ≤ Y_a ∧
      (Odd S.card ∨ subsetProd S * S.min' h ≤ Y_b)
  else True
termination_by S.card
decreasing_by exact subsetParent_card_lt h

/-- Leaf predicate: `S` is nonempty, its parent is unfolded, and `S` itself is NOT unfolded. -/
def IsLeaf (Y_a Y_b : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ IsUnfolded Y_a Y_b (subsetParent S) ∧ ¬ IsUnfolded Y_a Y_b S

lemma isUnfolded_empty (Y_a Y_b : ℕ) : IsUnfolded Y_a Y_b ∅ := by
  unfold IsUnfolded; simp

lemma isUnfolded_nonempty_iff {Y_a Y_b : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    IsUnfolded Y_a Y_b S ↔
      IsUnfolded Y_a Y_b (subsetParent S) ∧ subsetProd S ≤ Y_a ∧
        (Odd S.card ∨ subsetProd S * S.min' hS ≤ Y_b) := by
  conv_lhs => unfold IsUnfolded
  rw [dite_eq_left hS]

lemma subsetParent_insert_min {S : Finset ℕ} {p : ℕ} (hmin : ∀ q ∈ S, p < q) :
    subsetParent (insert p S) = S ∧ (insert p S).min' (Finset.insert_nonempty p S) = p := by
  have hp_not : p ∉ S := fun hm => lt_irrefl p (hmin p hm)
  have hmin_eq : (insert p S).min' (Finset.insert_nonempty p S) = p := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_insert_self p S)
    · refine Finset.le_min' _ _ _ fun q hq => ?_
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · exact le_rfl
      · exact (hmin q hqS).le
  refine ⟨?_, hmin_eq⟩
  unfold subsetParent
  rw [dite_eq_left (Finset.insert_nonempty p S), hmin_eq, Finset.erase_insert hp_not]

/-- Exact Harman Buchstab tree identity on `P_a := (Icc (z₀ + 1) Y_a).filter Nat.Prime`! -/
theorem harman_tree_identity {z₀ Y_a Y_b n : ℕ} (hz : z₀ ≤ Y_a) (hn : 1 ≤ n) :
    let P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
    roughInd Y_a n =
      (∑ S ∈ P_a.powerset.filter (IsUnfolded Y_a Y_b),
        (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd z₀ (n / subsetProd S) else 0)) +
      (∑ S ∈ P_a.powerset.filter (IsLeaf Y_a Y_b),
        (-1 : ℝ) ^ S.card * (if h : S.Nonempty then
          if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0
        else 0)) := by
  dsimp only
  set P_a := (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime
  set Unf := P_a.powerset.filter (IsUnfolded Y_a Y_b)
  set Leaves := P_a.powerset.filter (IsLeaf Y_a Y_b)
  let nodeVal : Finset ℕ → ℝ := fun S =>
    (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then
      roughInd (if h : S.Nonempty then S.min' h - 1 else Y_a) (n / subsetProd S) else 0)
  -- For every unfolded `S`, `buchstab_step` expands `nodeVal S` into its `z₀`-part plus children `insert p S`!
  have hexpand : ∀ S ∈ Unf,
      nodeVal S =
        (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd z₀ (n / subsetProd S) else 0) +
        ∑ p ∈ P_a.filter (fun p => ∀ q ∈ S, p < q), nodeVal (insert p S) := by
    intro S hS
    have hSP : S ⊆ P_a := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    dsimp only [nodeVal]
    by_cases hdvd : subsetProd S ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      set y_S : ℕ := if h : S.Nonempty then S.min' h - 1 else Y_a
      have hzy : z₀ ≤ y_S := by
        dsimp only [y_S]; split_ifs with hne
        · have hmem := hSP (Finset.min'_mem S hne)
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1; omega
        · exact hz
      have hprod_pos : 1 ≤ subsetProd S := by
        unfold subsetProd; exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSP hp)).2.pos
      have hdiv_pos : 1 ≤ n / subsetProd S := Nat.div_pos (Nat.le_of_dvd hn hdvd) hprod_pos
      have hb := buchstab_step hzy hdiv_pos
      rw [hb, mul_sub]
      have hfilt_eq : P_a.filter (fun p => ∀ q ∈ S, p < q) = (Finset.Icc (z₀ + 1) y_S).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, P_a, y_S]
        split_ifs with hne
        · constructor
          · rintro ⟨⟨⟨h1, _⟩, hpr⟩, hlt⟩
            have hlt_min := hlt (S.min' hne) (Finset.min'_mem S hne)
            exact ⟨⟨h1, by omega⟩, hpr⟩
          · rintro ⟨⟨h1, h2⟩, hpr⟩
            have hmin_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hSP (Finset.min'_mem S hne))).1).2
            refine ⟨⟨⟨h1, by omega⟩, hpr⟩, fun q hq => ?_⟩
            have := Finset.min'_le S q hq; omega
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          subst hSe; simp
      rw [hfilt_eq]
      have hneg_sum : -((-1 : ℝ) ^ S.card * ∑ p ∈ (Finset.Icc (z₀ + 1) y_S).filter Nat.Prime,
            if p ∣ n / subsetProd S then roughInd (p - 1) ((n / subsetProd S) / p) else 0) =
          ∑ p ∈ (Finset.Icc (z₀ + 1) y_S).filter Nat.Prime,
            (-1 : ℝ) ^ (insert p S).card * (if subsetProd (insert p S) ∣ n then
              roughInd (if h : (insert p S).Nonempty then (insert p S).min' h - 1 else Y_a) (n / subsetProd (insert p S))
            else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hlt_all : ∀ q ∈ S, p < q := (Finset.mem_filter.mp (hfilt_eq.symm ▸ hp)).2
        have hp_not : p ∉ S := fun hm => lt_irrefl p (hlt_all p hm)
        have hmin_ins := (subsetParent_insert_min hlt_all).2
        have hcard_ins : (insert p S).card = S.card + 1 := Finset.card_insert_of_notMem hp_not
        have hprod_ins : subsetProd (insert p S) = p * subsetProd S := Finset.prod_insert hp_not
        have hdvd_iff : subsetProd (insert p S) ∣ n ↔ p ∣ n / subsetProd S := by
          rw [hprod_ins, mul_comm]; exact Nat.dvd_div_iff_mul_dvd hdvd |>.symm
        have hdiv_eq : n / subsetProd (insert p S) = (n / subsetProd S) / p := by
          rw [hprod_ins, mul_comm, Nat.div_div_eq_div_mul]
        rw [hcard_ins, pow_succ, dite_eq_left (Finset.insert_nonempty p S), hmin_ins, hdiv_eq]
        by_cases hpd : p ∣ n / subsetProd S
        · rw [ite_eq_left hpd, ite_eq_left (hdvd_iff.mpr hpd)]; ring
        · rw [ite_eq_right hpd, ite_eq_right (fun h => hpd (hdvd_iff.mp h))]; ring
      linarith only [hneg_sum]
    · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero, zero_add]
      symm; refine Finset.sum_eq_zero fun p hp => ?_
      have hlt_all : ∀ q ∈ S, p < q := (Finset.mem_filter.mp hp).2
      have hp_not : p ∉ S := fun hm => lt_irrefl p (hlt_all p hm)
      have hprod_ins : subsetProd (insert p S) = p * subsetProd S := Finset.prod_insert hp_not
      have hndvd : ¬ subsetProd (insert p S) ∣ n := fun h => hdvd (dvd_trans ⟨p, by rw [mul_comm]; exact hprod_ins⟩ h)
      rw [ite_eq_right hndvd, mul_zero]
  -- Telescoping: `∑_{S ∈ Unf} ∑_{p < min S} nodeVal (insert p S) = ∑_{T ∈ (Unf \ {∅}) ∪ Leaves} nodeVal T`!
  set Children := Unf.erase ∅ ∪ Leaves
  have hdisj : Disjoint (Unf.erase ∅) Leaves := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    exact (Finset.mem_filter.mp hT2).2.2.2 (Finset.mem_filter.mp (Finset.mem_erase.mp hT1).2).2
  have hteles : (∑ S ∈ Unf, ∑ p ∈ P_a.filter (fun p => ∀ q ∈ S, p < q), nodeVal (insert p S)) =
      ∑ T ∈ Children, nodeVal T := by
    trans (∑ sp ∈ Unf.sigma (fun S => P_a.filter (fun p => ∀ q ∈ S, p < q)), nodeVal (insert sp.2 sp.1))
    · exact Finset.sum_sigma' _ _ (fun S p => nodeVal (insert p S))
    refine Finset.sum_bij (fun sp _ => insert sp.2 sp.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨S, p⟩ hsp
      obtain ⟨hS, hp⟩ := Finset.mem_sigma.mp hsp
      obtain ⟨hSP, hSunf⟩ := Finset.mem_filter.mp hS
      obtain ⟨hpP, hlt⟩ := Finset.mem_filter.mp hp
      have hinsP : insert p S ∈ P_a.powerset := Finset.mem_powerset.mpr (Finset.insert_subset hpP (Finset.mem_powerset.mp hSP))
      have hpar := (subsetParent_insert_min hlt).1
      by_cases hu : IsUnfolded Y_a Y_b (insert p S)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨Finset.insert_ne_empty p S, Finset.mem_filter.mpr ⟨hinsP, hu⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hinsP, Finset.insert_nonempty p S, hpar.symm ▸ hSunf, hu⟩)
    · rintro ⟨S₁, p₁⟩ h1 ⟨S₂, p₂⟩ h2 heq
      have hlt1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2
      have hlt2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2
      dsimp only at heq hlt1 hlt2
      have h1' := subsetParent_insert_min hlt1
      have h2' := subsetParent_insert_min hlt2
      have hp_eq : p₁ = p₂ := by rw [← h1'.2, ← h2'.2]; congr 1
      have hS_eq : S₁ = S₂ := by rw [← h1'.1, ← h2'.1, heq]
      exact Sigma.ext hS_eq (heq_of_eq hp_eq)
    · intro T hT
      have hT_ne : T.Nonempty := by
        rcases Finset.mem_union.mp hT with h1 | h2
        · exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h1).1
        · exact (Finset.mem_filter.mp h2).2.1
      have hTP : T ⊆ P_a := by
        rcases Finset.mem_union.mp hT with h1 | h2
        · exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).1
        · exact Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hpar_unf : IsUnfolded Y_a Y_b (subsetParent T) := by
        rcases Finset.mem_union.mp hT with h1 | h2
        · exact ((isUnfolded_nonempty_iff hT_ne).mp (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2).1
        · exact (Finset.mem_filter.mp h2).2.2.1
      set p := T.min' hT_ne
      set S := subsetParent T
      have hS_eq : S = T.erase p := by dsimp only [S]; unfold subsetParent; rw [dite_eq_left hT_ne]
      refine ⟨⟨S, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (by rw [hS_eq]; exact (Finset.erase_subset p T).trans hTP), hpar_unf⟩,
        Finset.mem_filter.mpr ⟨hTP (Finset.min'_mem T hT_ne), fun q hq => ?_⟩⟩, ?_⟩
      · rw [hS_eq] at hq
        obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
        exact lt_of_le_of_ne (Finset.min'_le T q hqT) (Ne.symm hne)
      · rw [hS_eq]; exact Finset.insert_erase (Finset.min'_mem T hT_ne)
  have hempty_mem : (∅ : Finset ℕ) ∈ Unf :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isUnfolded_empty Y_a Y_b⟩
  have hsum_Unf : ∑ S ∈ Unf, nodeVal S =
      (∑ S ∈ Unf, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd z₀ (n / subsetProd S) else 0)) +
      (∑ T ∈ Unf.erase ∅, nodeVal T) + (∑ T ∈ Leaves, nodeVal T) := by
    calc ∑ S ∈ Unf, nodeVal S
        = ∑ S ∈ Unf, ((-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd z₀ (n / subsetProd S) else 0) +
            ∑ p ∈ P_a.filter (fun p => ∀ q ∈ S, p < q), nodeVal (insert p S)) := Finset.sum_congr rfl hexpand
      _ = (∑ S ∈ Unf, (-1 : ℝ) ^ S.card * (if subsetProd S ∣ n then roughInd z₀ (n / subsetProd S) else 0)) +
            ∑ T ∈ Children, nodeVal T := by rw [Finset.sum_add_distrib, hteles]
      _ = _ := by rw [Finset.sum_union hdisj]; ring
  have hsplit_0 : ∑ S ∈ Unf, nodeVal S = nodeVal ∅ + ∑ T ∈ Unf.erase ∅, nodeVal T :=
    (Finset.add_sum_erase Unf nodeVal hempty_mem).symm
  have hnode0 : nodeVal ∅ = roughInd Y_a n := by
    dsimp only [nodeVal]; simp [subsetProd]
  have hleaves_eq : ∑ T ∈ Leaves, nodeVal T =
      ∑ S ∈ Leaves, (-1 : ℝ) ^ S.card * (if h : S.Nonempty then
        if subsetProd S ∣ n then roughInd (S.min' h - 1) (n / subsetProd S) else 0 else 0) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne := (Finset.mem_filter.mp hS).2.1
    dsimp only [nodeVal]; rw [dite_eq_left hne, dite_eq_left hne]
  linarith only [hsum_Unf, hsplit_0, hnode0, hleaves_eq]

/-! ### 4. Leaf classification: every non-Type-II, non-Gap leaf is even of size 2 or 4! -/

/-- Every leaf `S ∈ Leaves` with `subsetProd S > Y_b` or `(subsetProd S ≤ Y_a ∧ subsetProd S * min S > Y_b)`
has `Even S.card`, and for `Y_a = ⌊x^{3/7 + 6δ}⌋₊`, `Y_b = ⌊x^{4/7 - 6δ}⌋₊` (`0 < δ ≤ 10⁻⁸`, `x ≥ exp 100`),
necessarily `S.card = 2 ∨ S.card = 4`! -/
theorem leaf_drop_even_and_card {z₀ Y_a Y_b : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ (Finset.Icc (z₀ + 1) Y_a).filter Nat.Prime)
    (hLeaf : IsLeaf Y_a Y_b S)
    (hDrop : Y_b < subsetProd S ∨ (subsetProd S ≤ Y_a ∧ Y_b < subsetProd S * S.min' hLeaf.1)) :
    Even S.card := by
  by_contra hnot_even
  have hodd : Odd S.card := Nat.not_even_iff_odd.mp hnot_even
  obtain ⟨hne, hpar_unf, hnot_unf⟩ := hLeaf
  have hpar_eq : subsetParent S = S.erase (S.min' hne) := by unfold subsetParent; rw [dite_eq_left hne]
  have hpar_even : Even (subsetParent S).card := by
    rw [hpar_eq, Finset.card_erase_of_mem (Finset.min'_mem S hne)]
    obtain ⟨k, hk⟩ := hodd; refine ⟨k, ?_⟩; omega
  have hprod_le_Yb : subsetProd S ≤ Y_b := by
    by_cases hpar_ne : (subsetParent S).Nonempty
    · have hpar_prop := (isUnfolded_nonempty_iff hpar_ne).mp hpar_unf
      have hpar_mul : subsetProd (subsetParent S) * (subsetParent S).min' hpar_ne ≤ Y_b :=
        hpar_prop.2.2.resolve_left (Nat.not_odd_iff_even.mpr hpar_even)
      have hmin_lt : S.min' hne < (subsetParent S).min' hpar_ne := by
        have hm : (subsetParent S).min' hpar_ne ∈ S.erase (S.min' hne) :=
          hpar_eq ▸ Finset.min'_mem (subsetParent S) hpar_ne
        exact lt_of_le_of_ne (Finset.min'_le S _ (Finset.mem_erase.mp hm).2) (Ne.symm (Finset.mem_erase.mp hm).1)
      have hprod_eq : subsetProd S = subsetProd (subsetParent S) * S.min' hne := by
        unfold subsetProd; rw [hpar_eq, mul_comm]; exact (Finset.mul_prod_erase S id (Finset.min'_mem S hne)).symm
      rw [hprod_eq]
      exact (Nat.mul_le_mul_left _ hmin_lt.le).trans hpar_mul
    · -- `subsetParent S = ∅` ⇒ `S = {p}` with `p ≤ Y_a` ⇒ `IsUnfolded S`!
      have hpar_e : S.erase (S.min' hne) = ∅ := by rw [← hpar_eq]; exact Finset.not_nonempty_iff_eq_empty.mp hpar_ne
      have hS_sing : S = {S.min' hne} := by
        set m := S.min' hne
        calc S = insert m (S.erase m) := (Finset.insert_erase (Finset.min'_mem S hne)).symm
          _ = insert m ∅ := by rw [hpar_e]
          _ = {m} := rfl
      have hp_le : subsetProd S ≤ Y_a := by
        rw [hS_sing]; unfold subsetProd; rw [Finset.prod_singleton]
        exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub (Finset.min'_mem S hne))).1).2
      exact absurd ((isUnfolded_nonempty_iff hne).mpr ⟨hpar_unf, hp_le, Or.inl hodd⟩) hnot_unf
  rcases hDrop with hgt | ⟨hle, _⟩
  · omega
  · exact hnot_unf ((isUnfolded_nonempty_iff hne).mpr ⟨hpar_unf, hle, Or.inl hodd⟩)

/-- For `Y_a = ⌊x^{3/7 + 6δ}⌋₊`, `Y_b = ⌊x^{4/7 - 6δ}⌋₊` (`0 < δ ≤ 10⁻⁸`, `x ≥ exp 100`),
every `S ∈ Leaves_Drop` satisfies `S.card = 2 ∨ S.card = 4` (and if `S.card = 4`, then `subsetProd S > Y_b`
and every `p ∈ S` satisfies `x^{1/7 - 12δ} / 2 < p ≤ x^{1/7 + 30δ} * 4`)! -/
theorem leaf_drop_card_2_or_4 {x δ : ℝ} {z₀ : ℕ}
    (hx : Real.exp 100 ≤ x) (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8)
    {S : Finset ℕ} (hS_sub : S ⊆ (Finset.Icc (z₀ + 1) ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊).filter Nat.Prime)
    (hLeaf : IsLeaf ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ S)
    (hDrop : ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < subsetProd S ∨
      (subsetProd S ≤ ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊ ∧
        ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < subsetProd S * S.min' hLeaf.1)) :
    S.card = 2 ∨ (S.card = 4 ∧ ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊ < subsetProd S) := by
  set Y_a := ⌊x ^ ((3 : ℝ) / 7 + 6 * δ)⌋₊
  set Y_b := ⌊x ^ ((4 : ℝ) / 7 - 6 * δ)⌋₊
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (100 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have heven := leaf_drop_even_and_card hS_sub hLeaf hDrop
  have hcard_ge2 : 2 ≤ S.card := by
    obtain ⟨k, hk⟩ := heven
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hLeaf.1
    omega
  have hne : S.Nonempty := hLeaf.1
  have hpar_eq : subsetParent S = S.erase (S.min' hne) := by unfold subsetParent; rw [dite_eq_left hne]
  have hpar_ne : (subsetParent S).Nonempty := by
    rw [← Finset.card_pos, hpar_eq, Finset.card_erase_of_mem (Finset.min'_mem S hne)]; omega
  have hpar_le_Ya : subsetProd (subsetParent S) ≤ Y_a := ((isUnfolded_nonempty_iff hpar_ne).mp hLeaf.2.1).2.1
  have hprod_eq : subsetProd S = subsetProd (subsetParent S) * S.min' hne := by
    unfold subsetProd; rw [hpar_eq, mul_comm]; exact (Finset.mul_prod_erase S id (Finset.min'_mem S hne)).symm
  -- First rule out `S.card ≥ 4` with `subsetProd S ≤ Y_a` and `subsetProd S * min S > Y_b`:
  have hno_4_small : ∀ (h4 : 4 ≤ S.card), ¬ (subsetProd S ≤ Y_a ∧ Y_b < subsetProd S * S.min' hLeaf.1) := by
    intro h4 ⟨hle, hgt⟩
    -- `(min S)^4 ≤ subsetProd S ≤ Y_a ≤ x^{3/7 + 6δ}`, so `min S ≤ x^{(3/7 + 6δ)/4}` and `prod * min ≤ x^{5/4 * (3/7 + 6δ)} < x^{0.54} < Y_b`!
    have hmin_pow : (S.min' hLeaf.1) ^ S.card ≤ subsetProd S := by
      unfold subsetProd
      calc (S.min' hLeaf.1) ^ S.card = ∏ _p ∈ S, S.min' hLeaf.1 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => Finset.min'_le S p hp
    have hmin_pow4 : (S.min' hLeaf.1) ^ 4 ≤ Y_a :=
      (Nat.pow_le_pow_right (Finset.mem_filter.mp (hS_sub (Finset.min'_mem S hLeaf.1))).2.pos h4).trans
        (hmin_pow.trans hle)
    have hmin_R : (S.min' hLeaf.1 : ℝ) ≤ x ^ (((3 : ℝ) / 7 + 6 * δ) / 4) := by
      have h1 : ((S.min' hLeaf.1 : ℝ) ^ 4) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
        (by exact_mod_cast hmin_pow4 : ((S.min' hLeaf.1 : ℝ) ^ 4) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
      have h2 : (x ^ (((3 : ℝ) / 7 + 6 * δ) / 4)) ^ 4 = x ^ ((3 : ℝ) / 7 + 6 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      rw [← h2] at h1
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    have hprod_R : (subsetProd S : ℝ) * (S.min' hLeaf.1 : ℝ) ≤ x ^ ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) := by
      have h1 : (subsetProd S : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
        (by exact_mod_cast hle : (subsetProd S : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
      calc _ ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ (((3 : ℝ) / 7 + 6 * δ) / 4) :=
            mul_le_mul h1 hmin_R (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hYb_gt : x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (subsetProd S : ℝ) * (S.min' hLeaf.1 : ℝ) := by
      have h1 : (Y_b : ℝ) + 1 ≤ (subsetProd S : ℝ) * (S.min' hLeaf.1 : ℝ) := by exact_mod_cast hgt
      linarith only [h1, Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ))]
    have hgap : x ^ ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) + 1 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
      have hratio : x ^ ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) * 2 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
        rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc Real.exp (Real.log x * ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ))) * 2
            ≤ Real.exp (Real.log x * ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ))) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (Real.log x * ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log x * ((4 : ℝ) / 7 - 6 * δ)) := Real.exp_le_exp.mpr (by nlinarith)
      have hx1 : (1 : ℝ) ≤ x ^ ((5 / 4 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) :=
        Real.one_le_rpow (by linarith only [Real.add_one_le_exp (100 : ℝ), hx]) (by positivity)
      linarith only [hratio, hx1]
    linarith only [hprod_R, hYb_gt, hgap]
  -- Next rule out `S.card ≥ 6` completely!
  have hno_6 : ¬ 6 ≤ S.card := by
    intro h6
    have hgt : Y_b < subsetProd S := hDrop.resolve_right (hno_4_small (by omega))
    -- `(min S)^5 ≤ subsetProd (parent S) ≤ Y_a`, so `subsetProd S = prod(parent) * min ≤ x^{6/5 * (3/7 + 6δ)} < x^{0.52} < Y_b`!
    have hpar_card : 5 ≤ (subsetParent S).card := by
      rw [hpar_eq, Finset.card_erase_of_mem (Finset.min'_mem S hLeaf.1)]; omega
    have hmin_pow : (S.min' hLeaf.1) ^ (subsetParent S).card ≤ subsetProd (subsetParent S) := by
      unfold subsetProd
      calc (S.min' hLeaf.1) ^ (subsetParent S).card = ∏ _p ∈ subsetParent S, S.min' hLeaf.1 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ subsetParent S, p := Finset.prod_le_prod' fun p hp =>
            Finset.min'_le S p (by rw [hpar_eq] at hp; exact (Finset.mem_erase.mp hp).2)
    have hmin_pow5 : (S.min' hLeaf.1) ^ 5 ≤ Y_a :=
      (Nat.pow_le_pow_right (Finset.mem_filter.mp (hS_sub (Finset.min'_mem S hLeaf.1))).2.pos hpar_card).trans
        (hmin_pow.trans hpar_le_Ya)
    have hmin_R : (S.min' hLeaf.1 : ℝ) ≤ x ^ (((3 : ℝ) / 7 + 6 * δ) / 5) := by
      have h1 : ((S.min' hLeaf.1 : ℝ) ^ 5) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
        (by exact_mod_cast hmin_pow5 : ((S.min' hLeaf.1 : ℝ) ^ 5) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
      have h2 : (x ^ (((3 : ℝ) / 7 + 6 * δ) / 5)) ^ 5 = x ^ ((3 : ℝ) / 7 + 6 * δ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; push_cast; ring
      rw [← h2] at h1
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    have hprod_R : (subsetProd S : ℝ) ≤ x ^ ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) := by
      rw [hprod_eq, Nat.cast_mul]
      have h1 : (subsetProd (subsetParent S) : ℝ) ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) :=
        (by exact_mod_cast hpar_le_Ya : (subsetProd (subsetParent S) : ℝ) ≤ (Y_a : ℝ)).trans (Nat.floor_le (by positivity))
      calc _ ≤ x ^ ((3 : ℝ) / 7 + 6 * δ) * x ^ (((3 : ℝ) / 7 + 6 * δ) / 5) :=
            mul_le_mul h1 hmin_R (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) := by rw [← Real.rpow_add hxpos]; congr 1; ring
    have hYb_gt : x ^ ((4 : ℝ) / 7 - 6 * δ) - 1 < (subsetProd S : ℝ) := by
      have h1 : (Y_b : ℝ) + 1 ≤ (subsetProd S : ℝ) := by exact_mod_cast hgt
      linarith only [h1, Nat.lt_floor_add_one (x ^ ((4 : ℝ) / 7 - 6 * δ))]
    have hgap : x ^ ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) + 1 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
      have hratio : x ^ ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) * 2 ≤ x ^ ((4 : ℝ) / 7 - 6 * δ) := by
        rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        calc Real.exp (Real.log x * ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ))) * 2
            ≤ Real.exp (Real.log x * ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ))) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (Real.log x * ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log x * ((4 : ℝ) / 7 - 6 * δ)) := Real.exp_le_exp.mpr (by nlinarith)
      have hx1 : (1 : ℝ) ≤ x ^ ((6 / 5 : ℝ) * ((3 : ℝ) / 7 + 6 * δ)) :=
        Real.one_le_rpow (by linarith only [Real.add_one_le_exp (100 : ℝ), hx]) (by positivity)
      linarith only [hratio, hx1]
    linarith only [hprod_R, hYb_gt, hgap]
  obtain ⟨k, hk⟩ := heven
  have hk_cases : S.card = 2 ∨ S.card = 4 := by omega
  rcases hk_cases with h2 | h4
  · exact Or.inl h2
  · exact Or.inr ⟨h4, hDrop.resolve_right (hno_4_small (by omega))⟩

end
end MaynardPascadi.Part1Harman
