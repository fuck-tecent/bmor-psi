import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.SingularSeries
import Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.MajorArcs

namespace Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic

open Finset Filter MeasureTheory
open scoped BigOperators Topology
open GoldbachMajorArc

noncomputable section

private lemma minor_arc_cube_bound {N : ℕ} (hN : 2 ≤ N) (A_set : Set ℝ)
    (hA : MeasurableSet A_set) {U : ℝ} (hU : 0 ≤ U)
    (hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A_set → ‖primeSum N t‖ ≤ U) :
    ‖∫ t in (0 : ℝ)..1,
        A_setᶜ.indicator (fun t => (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)) t‖ ≤
      U * (((N : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2) := by
  let F : ℝ → ℂ := fun t => (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)
  have hS_cont : Continuous (primeSum N) := continuous_primeSum' N
  have hF_cont : Continuous F :=
    (hS_cont.pow 3).mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  have hF_norm_ind : IntervalIntegrable (A_setᶜ.indicator (fun t => ‖F t‖)) volume 0 1 :=
    ⟨(hF_cont.norm.intervalIntegrable 0 1).1.indicator hA.compl,
      (hF_cont.norm.intervalIntegrable 0 1).2.indicator hA.compl⟩
  have hSq_int : IntervalIntegrable (fun t => ‖primeSum N t‖ ^ 2) volume 0 1 :=
    (hS_cont.norm.pow 2).intervalIntegrable 0 1
  have hSq_ind : IntervalIntegrable (A_setᶜ.indicator (fun t => ‖primeSum N t‖ ^ 2)) volume 0 1 :=
    ⟨hSq_int.1.indicator hA.compl, hSq_int.2.indicator hA.compl⟩
  have hRhs_ind : IntervalIntegrable (fun t => U * A_setᶜ.indicator (fun t => ‖primeSum N t‖ ^ 2) t)
      volume 0 1 :=
    hSq_ind.const_mul U
  calc ‖∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖A_setᶜ.indicator F t‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ t in (0 : ℝ)..1, A_setᶜ.indicator (fun t => ‖F t‖) t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        by_cases ht : t ∈ A_setᶜ <;> simp [ht]
    _ ≤ ∫ t in (0 : ℝ)..1, U * A_setᶜ.indicator (fun t => ‖primeSum N t‖ ^ 2) t := by
        refine intervalIntegral.integral_mono_on zero_le_one hF_norm_ind hRhs_ind fun t ht => ?_
        by_cases hta : t ∈ A_setᶜ
        · rw [Set.indicator_of_mem hta, Set.indicator_of_mem hta]
          have hnormF : ‖F t‖ = ‖primeSum N t‖ ^ 3 := by
            dsimp only [F]
            rw [norm_mul, norm_pow, norm_phase', mul_one]
          rw [hnormF]
          have hle : ‖primeSum N t‖ ≤ U := hsup t ht hta
          calc ‖primeSum N t‖ ^ 3 = ‖primeSum N t‖ ^ 2 * ‖primeSum N t‖ := by ring
            _ ≤ ‖primeSum N t‖ ^ 2 * U :=
                mul_le_mul_of_nonneg_left hle (sq_nonneg _)
            _ = U * ‖primeSum N t‖ ^ 2 := by ring
        · rw [Set.indicator_of_notMem hta, Set.indicator_of_notMem hta, mul_zero]
    _ = U * ∫ t in (0 : ℝ)..1, A_setᶜ.indicator (fun t => ‖primeSum N t‖ ^ 2) t :=
        intervalIntegral.integral_const_mul U _
    _ ≤ U * ∫ t in (0 : ℝ)..1, ‖primeSum N t‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hU
        refine intervalIntegral.integral_mono_on zero_le_one hSq_ind hSq_int fun t _ => ?_
        by_cases hta : t ∈ A_setᶜ
        · rw [Set.indicator_of_mem hta]
        · rw [Set.indicator_of_notMem hta]; positivity
    _ = U * ∑ k ∈ range (N + 1), (primeWeight k) ^ 2 := by rw [finite_parseval_primeSum N]
    _ ≤ U * (((N : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_primeWeight_sq_le hN) hU

private lemma nat_log_two_ge_half_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log (N : ℝ) / 2 ≤ (Nat.log 2 (N + 2) : ℝ) := by
  have hlt : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)
  have hN_le : (N : ℝ) ≤ ((2 ^ (Nat.log 2 (N + 2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2 ^ (Nat.log 2 (N + 2) + 1) by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_le := Real.log_le_log hN_pos hN_le
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
  have hk1 : 1 ≤ Nat.log 2 (N + 2) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hk1R : (1 : ℝ) ≤ (Nat.log 2 (N + 2) : ℝ) := by exact_mod_cast hk1
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast at hlog_le
  have hstep : ((Nat.log 2 (N + 2) : ℝ) + 1) * Real.log 2 ≤
      (2 * (Nat.log 2 (N + 2) : ℝ)) * 1 :=
    mul_le_mul (by linarith) hlog2_le hlog2_nn (by linarith)
  linarith

private lemma log_ge_one_of_ge_nine {N : ℕ} (hN : 9 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h1 : Real.exp 1 ≤ (N : ℝ) := by
    have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1

private lemma asymptotic_for_large (A : ℝ) (hA : 0 < A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 9 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |rep3 N - ((1 : ℝ) / 2) * singSeries N * ((N : ℝ) ^ 2)| ≤
          C₁ * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
  let m : ℕ := ⌈A + 3⌉₊ + 8
  let B : ℕ := 2 * m
  have hB_pos : 0 < B := by dsimp only [B, m]; omega
  have hB_eq : B = 2 * ⌈A + 3⌉₊ + 16 := by dsimp only [B, m]; omega
  let K : ℕ := 3 * B + ⌈A⌉₊ + 1
  obtain ⟨N_min, hN_min⟩ := GoldbachEstermann.uniformMinorSum (A + 3) (by linarith)
  obtain ⟨M, hM_pos, hpref_ev⟩ := GoldbachMajorArc.Polylog.uniform_prefix_error B K hB_pos
  have henv_lim := (GoldbachMajorArc.Polylog.envelope_saving B K M).const_mul (384 * (4 : ℝ) ^ (3 * B))
  rw [mul_zero] at henv_lim
  have hsep_lim : Tendsto (fun N : ℕ =>
      (2 * (4 : ℝ) ^ (2 * B)) * ((Real.log (N : ℝ)) ^ (2 * B) / (N : ℝ))) atTop (nhds 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop ((2 * B : ℕ) : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 * (4 : ℝ) ^ (2 * B))
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one, mul_zero] using h
  have hlin_lim : Tendsto (fun N : ℕ =>
      36864 * ((Real.log (N : ℝ)) ^ A / (N : ℝ))) atTop (nhds 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop A zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (36864 : ℝ)
    simpa only [Function.comp_def, Real.rpow_one, mul_zero] using h
  have hev : ∀ᶠ N : ℕ in atTop,
      9 ≤ N ∧
      N_min ≤ N ∧
      (∀ q a : ℕ, 0 < q → q ≤ GoldbachMajorArc.Polylog.cutoff B N →
        prefixError N ((a : ℝ) / q) (unitMean q a) ≤
          (q : ℝ) * GoldbachMajorArc.Polylog.errorEnvelope B K M N) ∧
      (384 * (4 : ℝ) ^ (3 * B)) *
        ((Real.log (N : ℝ)) ^ K * GoldbachMajorArc.Polylog.errorEnvelope B K M N / (N : ℝ)) < 1 ∧
      (2 * (4 : ℝ) ^ (2 * B)) * ((Real.log (N : ℝ)) ^ (2 * B) / (N : ℝ)) < 1 ∧
      36864 * ((Real.log (N : ℝ)) ^ A / (N : ℝ)) < 1 := by
    filter_upwards [eventually_ge_atTop (9 : ℕ), eventually_ge_atTop N_min, hpref_ev,
      henv_lim.eventually_lt_const zero_lt_one, hsep_lim.eventually_lt_const zero_lt_one,
      hlin_lim.eventually_lt_const zero_lt_one] with N h9 hmin hp he hs hl
    exact ⟨h9, hmin, hp, he, hs, hl⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let C₁ : ℝ := 4608 * (2 : ℝ) ^ m + 4
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁, hC₁_pos, max N₀ 9, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨h9, hmin, hpref, henv, hsep_lt, hlin_lt⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := log_ge_one_of_ge_nine h9
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogA_pos : 0 < (Real.log (N : ℝ)) ^ A := Real.rpow_pos_of_pos hlog_pos A
  let Q : ℕ := GoldbachMajorArc.Polylog.cutoff B N
  have hQ_ge1 : 1 ≤ Q := by
    unfold Q GoldbachMajorArc.Polylog.cutoff
    have hk1 : 1 ≤ Nat.log 2 (N + 2) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ 1 ≤ N + 2 by omega)
    exact Nat.one_le_pow B _ hk1
  have hQ_le : (Q : ℝ) ≤ (4 * Real.log (N : ℝ)) ^ B :=
    GoldbachMajorArc.Polylog.cutoff_le_log B (by omega)
  have hsep : 2 * Q ^ 2 < N := by
    have h1 : (2 * Q ^ 2 : ℝ) ≤ (2 * (4 : ℝ) ^ (2 * B)) * (Real.log (N : ℝ)) ^ (2 * B) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
      have hrew : ((4 * Real.log (N : ℝ)) ^ B) ^ 2 = (4 : ℝ) ^ (2 * B) * (Real.log (N : ℝ)) ^ (2 * B) := by
        rw [← pow_mul, mul_pow, Nat.mul_comm B 2]
      rw [hrew] at hsq
      linarith
    have h2 : (2 * (4 : ℝ) ^ (2 * B)) * (Real.log (N : ℝ)) ^ (2 * B) < (N : ℝ) := by
      rw [← mul_div_assoc, div_lt_one hN_pos] at hsep_lt
      exact hsep_lt
    exact_mod_cast (h1.trans_lt h2)
  let E : ℝ := GoldbachMajorArc.Polylog.errorEnvelope B K M N
  have hE_nn : 0 ≤ E := by
    dsimp only [E]
    unfold GoldbachMajorArc.Polylog.errorEnvelope
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  let F : ℝ → ℂ := fun t => (primeSum N t) ^ 3 * phase (-(N : ℝ) * t)
  have hF_cont : Continuous F :=
    ((continuous_primeSum' N).pow 3).mul (continuous_phase'.comp (continuous_const.mul continuous_id))
  let A_set : Set ℝ := GoldbachBlockGeometry.arcs Q N
  have hA_meas : MeasurableSet A_set := GoldbachEstermann.measurable_block_arcs Q N
  have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split hA_meas
    (hF_cont.intervalIntegrable 0 1)
  have hfull : (∫ t in (0 : ℝ)..1, F t) = (rep3 N : ℂ) := integral_primeSum_cube N
  -- Major arc bound
  have hmaj := major_arc_approx (Q := Q) (N := N) (E := E) (by omega) hQ_ge1 hsep hE_nn hpref
  -- Minor arc bound
  have hmin_bound : ‖∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t‖ ≤
      2 * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    let U : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 3))
    have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A_set → ‖primeSum N t‖ ≤ U := by
      intro t ht hnot
      have hm := (hN_min N hmin t ht (by simpa only [A_set, Q, hB_eq,
        GoldbachBlockGeometry.arcs, GoldbachBlockGeometry.width,
        GoldbachMajorArc.Polylog.cutoff] using hnot)).2
      exact hm
    have hmc := minor_arc_cube_bound (by omega) A_set hA_meas hU_nn hsup
    have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have hlog_pow : (Real.log (N : ℝ)) ^ (-(A + 3)) * (Real.log (N : ℝ)) ^ 2 =
        1 / (Real.log (N : ℝ)) ^ (A + 1) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hlog_pos]
      have hexp : -(A + 3) + ((2 : ℕ) : ℝ) = -(A + 1) := by push_cast; ring
      rw [hexp, Real.rpow_neg hlog_pos.le, one_div]
    have hlog_mono : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (A + 1) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)
    calc ‖∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t‖
        ≤ U * (((N : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2) := hmc
      _ ≤ U * ((2 * (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1_le (sq_nonneg _)) hU_nn
      _ = 2 * ((N : ℝ) ^ 2) * ((Real.log (N : ℝ)) ^ (-(A + 3)) * (Real.log (N : ℝ)) ^ 2) := by
          dsimp only [U]; ring
      _ = 2 * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (A + 1) := by
          rw [hlog_pow]; ring
      _ ≤ 2 * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hlogA_pos hlog_mono
  -- Bound the three major-arc error terms in terms of N^2 / (log N)^A
  have hterm_pref : 384 * (Q : ℝ) ^ 3 * (N : ℝ) * E ≤
      ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ (4 : ℝ) ^ (3 * B) * (Real.log (N : ℝ)) ^ (3 * B) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
      have h2 : ((4 * Real.log (N : ℝ)) ^ B) ^ 3 =
          (4 : ℝ) ^ (3 * B) * (Real.log (N : ℝ)) ^ (3 * B) := by
        rw [← pow_mul, mul_pow, Nat.mul_comm B 3]
      rwa [h2] at h1
    have hlogK_split : (Real.log (N : ℝ)) ^ K =
        (Real.log (N : ℝ)) ^ (3 * B) * (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1) := by
      dsimp only [K]
      rw [Nat.add_assoc, pow_add]
    have hlog_geA : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1) := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) (⌈A⌉₊ + 1)]
      refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
      have hc : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
      push_cast
      linarith
    have hpow_pos : 0 < (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1) := pow_pos hlog_pos _
    calc 384 * (Q : ℝ) ^ 3 * (N : ℝ) * E
        ≤ 384 * ((4 : ℝ) ^ (3 * B) * (Real.log (N : ℝ)) ^ (3 * B)) * (N : ℝ) * E := by
          have hnn : 0 ≤ (N : ℝ) * E := mul_nonneg hN_pos.le hE_nn
          have := mul_le_mul_of_nonneg_left hQ3 (by norm_num : (0 : ℝ) ≤ 384)
          have := mul_le_mul_of_nonneg_right this hnn
          linarith
      _ = ((384 * (4 : ℝ) ^ (3 * B)) * ((Real.log (N : ℝ)) ^ K * E / (N : ℝ))) *
            (((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1)) := by
          rw [hlogK_split]
          field_simp [hN_pos.ne', hpow_pos.ne']
      _ ≤ 1 * (((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1)) :=
          mul_le_mul_of_nonneg_right henv.le (by positivity)
      _ = ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ (⌈A⌉₊ + 1) := one_mul _
      _ ≤ ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) hlogA_pos hlog_geA
  have hterm_sqrtQ : 4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) ≤
      (4608 * (2 : ℝ) ^ m) * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hsqrtQ_eq : Real.sqrt (Q : ℝ) = (Nat.log 2 (N + 2) : ℝ) ^ m := by
      have hQ_sq : (Q : ℝ) = ((Nat.log 2 (N + 2) : ℝ) ^ m) ^ 2 := by
        unfold Q GoldbachMajorArc.Polylog.cutoff
        dsimp only [B]
        rw [Nat.cast_pow, ← pow_mul, Nat.mul_comm m 2]
      rw [hQ_sq, Real.sqrt_sq (by positivity)]
    have hlow := nat_log_two_ge_half_log (by omega : 2 ≤ N)
    have hpow_low : (Real.log (N : ℝ)) ^ m / (2 : ℝ) ^ m ≤ Real.sqrt (Q : ℝ) := by
      rw [hsqrtQ_eq, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hlow m
    have hlogA_le_m : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ m := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) m]
      refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
      have hc : A + 3 ≤ (⌈A + 3⌉₊ : ℝ) := Nat.le_ceil (A + 3)
      dsimp only [m]
      push_cast
      linarith
    have hden_le : (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ m ≤ Real.sqrt (Q : ℝ) :=
      (div_le_div_of_nonneg_right hlogA_le_m (by positivity)).trans hpow_low
    have hden_pos : 0 < (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ m := by positivity
    calc 4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ)
        ≤ 4608 * ((N : ℝ) ^ 2) / ((Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ m) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ = (4608 * (2 : ℝ) ^ m) * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
          field_simp [hlogA_pos.ne']
  have hterm_lin : 36864 * (N : ℝ) ≤ ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have h1 : 36864 * (Real.log (N : ℝ)) ^ A < (N : ℝ) := by
      rw [← mul_div_assoc, div_lt_one hN_pos] at hlin_lt
      exact hlin_lt
    rw [le_div_iff₀ hlogA_pos]
    nlinarith [hN_pos]
  -- Combine major and minor arc bounds
  have hcomb_complex : ‖(rep3 N : ℂ) - (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      C₁ * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hrep_eq : (rep3 N : ℂ) - (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ) =
        (GoldbachBlockGeometry.majorContribution Q N F -
          (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)) +
        (∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t) := by
      have hmaj_def : GoldbachBlockGeometry.majorContribution Q N F =
          ∫ t in (0 : ℝ)..1, A_set.indicator F t := rfl
      rw [hmaj_def, ← hfull, ← hsplit]
      ring
    rw [hrep_eq]
    calc ‖(GoldbachBlockGeometry.majorContribution Q N F -
            (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)) +
          (∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t)‖
        ≤ ‖GoldbachBlockGeometry.majorContribution Q N F -
            (((1 / 2 : ℝ) * singSeries N * ((N : ℝ) ^ 2) : ℝ) : ℂ)‖ +
          ‖∫ t in (0 : ℝ)..1, A_setᶜ.indicator F t‖ := norm_add_le _ _
      _ ≤ (384 * (Q : ℝ) ^ 3 * (N : ℝ) * E +
            4608 * ((N : ℝ) ^ 2) / Real.sqrt (Q : ℝ) +
            36864 * (N : ℝ)) +
          (2 * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := add_le_add hmaj hmin_bound
      _ ≤ (((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A +
            (4608 * (2 : ℝ) ^ m) * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A +
            ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) +
          (2 * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := by
            linarith [hterm_pref, hterm_sqrtQ, hterm_lin]
      _ = C₁ * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
          dsimp only [C₁]; ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcomb_complex
  exact hcomb_complex

end

end Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic

theorem Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 9 ≤ N → N % 2 = 1 →
      ∃ S3 : ℝ, (1 : ℝ) / 2 ≤ S3 ∧ S3 ≤ 4 ∧
        Filter.Tendsto
          (fun Y : ℕ =>
            Finset.prod ((Finset.Icc 2 Y).filter Nat.Prime) (fun p : ℕ =>
              if p ∣ N then 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)
              else 1 + 1 / (((p - 1 : ℕ) : ℝ) ^ 3)))
          Filter.atTop (nhds S3) ∧
        |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p1 : ℕ =>
            Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p2 : ℕ =>
              if p1 + p2 + 2 ≤ N ∧ Nat.Prime (N - p1 - p2)
              then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) * Real.log ((N - p1 - p2 : ℕ) : ℝ)
              else 0))) -
          ((1 : ℝ) / 2) * S3 * ((N : ℝ) ^ 2)| ≤
          C * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := by
  classical
  intro A hA
  obtain ⟨C₁, hC₁, N₀, hN₀_9, hlarge⟩ :=
    Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.asymptotic_for_large A hA
  have hlogN₀_nn : 0 ≤ Real.log (N₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N₀ by omega))
  let C_small : ℝ := ((Real.log (N₀ : ℝ)) ^ 3 + 2) * (Real.log (N₀ : ℝ)) ^ A + 1
  let C : ℝ := max C₁ C_small
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN9 hNodd => ?_⟩
  have hnd2 : ¬ 2 ∣ N := by omega
  obtain ⟨hS_lo, hS_hi⟩ := Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries_bounds_odd hnd2
  refine ⟨Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N, hS_lo, hS_hi, ?_, ?_⟩
  · convert Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.tendsto_eulerPartial N using 1
    funext Y
    unfold Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.eulerPartial
      Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.localFactor
    convert rfl
  · suffices hmain : |Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3 N -
        ((1 : ℝ) / 2) * Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N *
          ((N : ℝ) ^ 2)| ≤ C * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A by
      convert hmain using 2
      unfold Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3
      convert rfl
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogA_pos : 0 < (Real.log (N : ℝ)) ^ A := Real.rpow_pos_of_pos hlogN_pos A
    by_cases hbig : N₀ ≤ N
    · calc |Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3 N -
              ((1 : ℝ) / 2) * Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N *
                ((N : ℝ) ^ 2)|
          ≤ C₁ * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := hlarge N hbig
        _ ≤ C * ((N : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hlogA_pos.le
    · have hN_le : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_not_ge hbig)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) := Real.log_le_log hN_pos hN_le
      obtain ⟨hrep_nn, hrep_le⟩ :=
        Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3_bounds (by omega : 2 ≤ N)
      have hmain_nn : 0 ≤ ((1 : ℝ) / 2) *
          Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N * ((N : ℝ) ^ 2) := by
        positivity
      have hmain_le : ((1 : ℝ) / 2) *
          Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N * ((N : ℝ) ^ 2) ≤
          2 * ((N : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (N : ℝ)]
      have habs_le : |Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3 N -
          ((1 : ℝ) / 2) * Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N *
            ((N : ℝ) ^ 2)| ≤ ((N : ℝ) ^ 2) * ((Real.log (N : ℝ)) ^ 3 + 2) := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (N : ℝ)]
      have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N₀ : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlogN_pos.le hlog_le 3
      have hlogA_le : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N₀ : ℝ)) ^ A :=
        Real.rpow_le_rpow hlogN_pos.le hlog_le hA.le
      have hC_ge : ((Real.log (N : ℝ)) ^ 3 + 2) * (Real.log (N : ℝ)) ^ A ≤ C := by
        have h1 : ((Real.log (N : ℝ)) ^ 3 + 2) * (Real.log (N : ℝ)) ^ A ≤
            ((Real.log (N₀ : ℝ)) ^ 3 + 2) * (Real.log (N₀ : ℝ)) ^ A :=
          mul_le_mul (by linarith) hlogA_le hlogA_pos.le (by positivity)
        have h2 : C_small ≤ C := le_max_right _ _
        dsimp only [C_small] at h2
        linarith
      rw [le_div_iff₀ hlogA_pos]
      calc |Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.rep3 N -
              ((1 : ℝ) / 2) * Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic.singSeries N *
                ((N : ℝ) ^ 2)| * (Real.log (N : ℝ)) ^ A
          ≤ (((N : ℝ) ^ 2) * ((Real.log (N : ℝ)) ^ 3 + 2)) * (Real.log (N : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right habs_le hlogA_pos.le
        _ = (((Real.log (N : ℝ)) ^ 3 + 2) * (Real.log (N : ℝ)) ^ A) * ((N : ℝ) ^ 2) := by ring
        _ ≤ C * ((N : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
