import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P098

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.MainB5.
Source SHA256 4e69b05b32fc2c857fa734428bbc0aa3a0a91fb14ace89ded0a25adee00b6a14; Git blob d2af7ef0e677169c96e74e775d78d0b852bf1113.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Proof of `B5Stmt` (KOTM): `V_a B(v) = S_a(N) + O(L^(-A))`

Fork of `KcSatheTarget.TIM.tiMain_proof` with `x` real, `z = exp((log x)^ζ')`, `U = x^(1/10)`,
and the prime set `P0 z 1 1 = {p ≤ z}` (the coprimality to `a N` is absorbed in `V_a` and in
`E_z`, see `VaZ_mul_EzM` and `EzM_close`).
-/

namespace KcShiftP71.TypeI.B5

open Finset Filter
open scoped BigOperators Classical
open KcSatheTarget KcSatheTarget.TIM

noncomputable section

lemma VaZ_bounds (z : ℝ) (N : ℤ) (a : ℕ) : 0 ≤ VaZ z N a ∧ VaZ z N a ≤ 1 := by
  unfold VaZ
  constructor
  · apply Finset.prod_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).2.1
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  · apply prod_le_one_real
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).2.1
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have h1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro p hp
      have hpP := (Finset.mem_filter.mp hp).2.1
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have h0 : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg <;> linarith
      linarith

lemma Rz_eq_ite (z : ℝ) (hz : 0 ≤ z) (d : ℕ) (hd : 1 ≤ d) :
    Rz z d = if coP (P0 z 1 1) d then 1 else 0 := by
  have hiff := coP_P0_iff_pos (N := 1) (m := 1) hz hd (by norm_num)
  have hR := Rz_eq_one_iff z (show d ≠ 0 by omega)
  by_cases hc : coP (P0 z 1 1) d
  · rw [if_pos hc]
    exact hR.mpr fun p hp hpd => (hiff.mp hc).1 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)
  · rw [if_neg hc]
    rcases Rz_eq_zero_or_one z d with h | h
    · exact h
    · exfalso; apply hc
      refine hiff.mpr ⟨fun p hp => hR.mp h p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp), Nat.coprime_one_right d⟩

set_option maxHeartbeats 1000000 in
theorem b5_proof : B5Stmt := by
  intro ζ hζ0 hζ1 A hA N hN hNe
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨C1, hC1, hPiPb⟩ := PiP_Pz_bound
  obtain ⟨Lz, hLz1, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ζ one_pos hζ0
  obtain ⟨Ls, hLs1, hLs⟩ := ev_rpow_le_exp_rpow (A + 7) (1 / 100) (1 - ζ) (by norm_num) (by linarith)
  obtain ⟨Lv, hLv1, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (1 / 1000) 1 (by norm_num) one_pos
  set Lmax : ℝ := max (max (max 200 (2 ^ (1 / ζ))) (max Lz Ls)) (max Lv (N.natAbs : ℝ))
  set Ctot : ℝ := 64 * Kc * C1 + 100 + 2 * C1
  refine ⟨Ctot, by positivity, Real.exp Lmax, ?_, ?_⟩
  · have h1 : (200:ℝ) ≤ Lmax := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h2 := Real.add_one_le_exp Lmax
    linarith
  intro x hx a ha1 hcop hapf n hn1 hnx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hLbig : Lmax ≤ L := by
    rw [hLdef, ← Real.log_exp Lmax]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL200 : 200 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hLbig
  have hL_pow : 2 ^ (1 / ζ) ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hLbig
  have hL_Ls : Ls ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hLbig
  have hL_Lv : Lv ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hL_N : (N.natAbs : ℝ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  have hLz2 : 2 ≤ L ^ ζ := by
    calc (2 : ℝ) = (2 ^ (1 / ζ)) ^ ζ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hζ0.ne', Real.rpow_one]
      _ ≤ L ^ ζ := Real.rpow_le_rpow (by positivity) hL_pow hζ0.le
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hLA6 : L ≤ L ^ (A + 6) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hz4 : 4 ≤ z := by linarith
  have hlogz : Real.log z = L ^ ζ := by rw [hzdef, Real.log_exp]
  -- `V_a E_z = S_a(N)` and `E_z ≈ ∏_(p ≤ z) (1-1/p)⁻¹`
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_primeFactors hp)
    have : (p:ℝ) ≤ N.natAbs := by exact_mod_cast this
    linarith
  have hSa : VaZ z N a * EzM z N.natAbs = Sa N a := by
    apply VaZ_mul_EzM z (by linarith) N hN hNe a (by omega) hcop
    intro p hp
    rw [Nat.primeFactors_mul (by omega) hN0, mem_union] at hp
    rcases hp with hp | hp
    · exact hapf p hp
    · exact hNz p hp
  set P := P0 z 1 1 with hPdef
  have hEz := EzM_close z hz4 N.natAbs hN0 hNz
  -- the cut-off `U`
  set U : ℕ := Nat.floor (x ^ (1 / 10 : ℝ)) with hUdef
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at h
    linarith
  have hU_le_x : (U : ℝ) ≤ x := by
    have h1 : x ^ (1 / 10 : ℝ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hU2_le_x : ((U * U : ℕ) : ℝ) ≤ x := by
    have hUle : (U : ℝ) ≤ x ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ x ^ (1 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_le_mul hUle hUle (by positivity) (by positivity)
      _ = x ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  have hlog_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → Real.log (d : ℝ) ≤ L := fun d hd hdx =>
    Real.log_le_log (by exact_mod_cast hd) hdx
  have hω_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdx
    have h1 := card_primeFactors_le_log d (by omega)
    have h2 := hlog_le d hd hdx
    have h3 : 4 * L ≤ z := by
      have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hb : L ^ (2 : ℝ) = L * L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hb] at ha; nlinarith
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdx hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdx)
    have h2 := card_primeFactors_le_log d (by omega)
    have h3 := hlog_le d hd hdx
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hdx : ∀ d ∈ Finset.Icc 1 U, (d : ℝ) ≤ x := fun d hd =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2) hU_le_x
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) hU_le_x
    linarith
  have hcoP : ∀ d, 1 ≤ d → (coP P d ↔ ∀ p ∈ d.primeFactors, z < (p : ℝ)) := by
    intro d hd
    rw [coP_P0_iff_pos (N := 1) (m := 1) (by linarith) hd (by norm_num)]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.coprime_one_right d⟩⟩
  have hnuz : ∀ d, 1 ≤ d → nuz z d = if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro d hd
    unfold nuz
    rw [Rz_eq_ite z (by linarith) d hd]
    split_ifs <;> simp
  -- Step 1
  have hS1_diff : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U| ≤ 8 * L ^ 2 / z := by
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz z d / (d.totient : ℝ) - (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| * |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (hdx d hd) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco, zero_div, zero_div, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  -- Step 2
  have hS2_diff : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
      8 * L ^ 3 / z := by
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz z d / (d.totient : ℝ) * Real.log (d : ℝ) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL := hlog_le d hd1 (hdx d hd)
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) * Real.log (d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hlogd0]
        calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ (1 * L) * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul (mul_le_mul hmu hlogdL hlogd0 zero_le_one)
                (htot d hd1 (hdx d hd) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco]; simp only [zero_div, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  -- Step 3
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 U,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 U, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl := hlog_le l hl1 (hdx l hl)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_U hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (if coP P (d * l) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
        else 0) := by
      unfold TP
      rw [hLamSum, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      have hco_mul : coP P (d * l) ↔ coP P d ∧ coP P l := by
        unfold coP
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        simp only [Finset.mem_union]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases hdP : coP P d <;> by_cases hlP : coP P l
      · have hdl : coP P (d * l) := hco_mul.mpr ⟨hdP, hlP⟩
        rw [if_pos hdP, if_pos hlP, if_pos hdl]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h => hlP (hco_mul.mp h).2
        rw [if_neg hlP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 U,
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ)) -
          (∑ l ∈ Finset.Icc 1 U,
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0))| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 U,
          |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : ((d * l : ℕ) : ℝ) ≤ x :=
          le_trans (by exact_mod_cast Nat.mul_le_mul hdU hlU) hU2_le_x
        rw [Rz_eq_ite z (by linarith) (d * l) hdl1]
        by_cases hco : coP P (d * l)
        · rw [if_pos hco, if_pos hco, mul_one]
          have hr := (hcoP (d * l) hdl1).mp hco
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log (hlog_le l hl1 (hdx l hl))
          have heq : (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                (Nat.totient (d * l) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ) =
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                (1 / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hΛ0]
          calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
                |(1 : ℝ) / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)|
              ≤ (1 * L) * ((4 * L / z) / ((d * l : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul hmu hΛL hΛ0 zero_le_one)
                  (htot (d * l) hdl1 hdlx hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [if_neg hco, if_neg hco]; simp only [mul_zero, zero_div, sub_zero, abs_zero]
          positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 U,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_U (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  -- Step 4: the core estimate
  set σ : ℝ := 1 / (4 * L ^ ζ) with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  have hσz : σ * Real.log z ≤ 1 / 4 := by
    rw [hlogz, hσdef]; field_simp; norm_num
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ)) with hVdef
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : x ^ (1 / 25 : ℝ) ≤ (V : ℝ) := by
    have hxlam_ge : (4 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have h1 : 2 ≤ L * (1 / 100) := by linarith
      have h2 := Real.add_one_le_exp (L * (1 / 100) / 2)
      have h3 : (L * (1 / 100) / 2 + 1) ^ 2 ≤ Real.exp (L * (1 / 100)) := by
        calc (L * (1 / 100) / 2 + 1) ^ 2 ≤ (Real.exp (L * (1 / 100) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (L * (1 / 100)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hU_ge : x ^ (1 / 10 : ℝ) / 2 ≤ (U : ℝ) := by
      have h1 : x ^ (1 / 10 : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1:ℝ) / 100 ≤ 1 / 10 by norm_num)
        linarith
      linarith
    have hsqrt_ge : 2 * x ^ (1 / 25 : ℝ) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * x ^ (1 / 25 : ℝ)) ^ 2 = 4 * x ^ (2 / 25 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast (x ^ (1 / 25 : ℝ)), ← Real.rpow_mul hxpos.le]
        norm_num
      rw [hpow]
      have hstep : 4 * x ^ (2 / 25 : ℝ) ≤ x ^ (1 / 100 : ℝ) * x ^ (2 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_right hxlam_ge (by positivity)
      have hstep2 : x ^ (1 / 100 : ℝ) * x ^ (2 / 25 : ℝ) = x ^ (9 / 100 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hstep3 : 2 * x ^ (9 / 100 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x ^ (1 / 100 : ℝ) by linarith)
          (show 0 ≤ x ^ (9 / 100 : ℝ) by positivity)
        rw [← Real.rpow_add hxpos] at hmul
        convert hmul using 2; norm_num
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ x ^ (1 / 25 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow hx1 (by norm_num)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ C1 * L ^ 3 := by
    have h1 := hPiPb z σ hz4 hσ_pos hσz
    have h2 : Real.log z ^ 3 ≤ L ^ 3 := by
      rw [hlogz]
      apply pow_le_pow_left₀ (by positivity)
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC1.le)
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ (x ^ (1 / 25 : ℝ)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb : (x ^ (1 / 25 : ℝ)) ^ (-(1 : ℝ) / 40) = (Real.exp ((1 / 1000) * L))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((1 / 1000) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ (x ^ (1 / 25 : ℝ)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb : (x ^ (1 / 25 : ℝ)) ^ (-σ) = (Real.exp ((1 / 100) * L ^ (1 - ζ)))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ζ)⁻¹ = L ^ (1 - ζ) := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (1 / 25 * -(1 / (4 * L ^ ζ))) = -((1 / 100) * (L * (L ^ ζ)⁻¹)) := by ring
          _ = -((1 / 100) * L ^ (1 - ζ)) := by rw [hLpow]
      rw [hb] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((1 / 100) * L ^ (1 - ζ)))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * C1 * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) = 2 * Kc * C1 * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ (3 : ℝ))
          = 2 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * C1 * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) hU_le_x
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) =
        4 * Kc * C1 * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3)
          = 4 * Kc * C1 * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * C1 * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  -- Step 5: assemble
  set y : ℝ := Real.log (n : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.log_nonneg (by exact_mod_cast hn1)
  have hyL : y ≤ L := Real.log_le_log (by exact_mod_cast hn1) hnx
  have hBp_split : Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1 =
      y * ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U) -
      ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold Bp
    have hlin : (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ))) =
        y * (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) -
        (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; rw [hydef]; ring
    rw [hlin]; ring
  have hL_pow_le : ∀ k : ℕ, (k : ℝ) ≤ 6 → L ^ k / z ≤ L ^ (-A) := by
    intro k hk
    have h1 : L ^ (A + (k : ℝ)) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ k = L ^ (-A) * L ^ (A + (k : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hBp_err : |Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1| ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
    rw [hBp_split]
    have ha1 : |y * ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
        8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
            ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * C1 * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * C1 * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * C1 * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * C1 * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * C1 * L ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c + d - e| ≤ |a - b - c + d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_add_le (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
        4 * Kc * C1 * L ^ (-A) ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * C1) ≤ (64 * Kc * C1 + 100) := by
        have : 0 ≤ Kc * C1 := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
            4 * Kc * C1 * L ^ (-A)
          = (32 + 10 * Kc * C1) * L ^ (-A) := by ring
        _ ≤ (64 * Kc * C1 + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _) (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  -- `|E_z - ∏_(p ≤ z) (1-1/p)⁻¹| ≤ 2 C1 L^(-A)`
  have hPiP1 : PiP P 1 ≤ C1 * L ^ 3 := le_trans (PiP_one_le P σ hσ_pos hσ_lt1) hPiP_le
  have hEz_err : |PiP P 1 - EzM z N.natAbs| ≤ 2 * C1 * L ^ (-A) := by
    rw [abs_sub_comm]
    refine le_trans hEz ?_
    calc PiP P 1 * (2 / z) ≤ (C1 * L ^ 3) * (2 / z) :=
          mul_le_mul_of_nonneg_right hPiP1 (by positivity)
      _ = 2 * C1 * (L ^ 3 / z) := by ring
      _ ≤ 2 * C1 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by positivity)
  have hVa := VaZ_bounds z N a
  rw [← hSa]
  have hsplit_fin : VaZ z N a * Bp z (x ^ (1 / 10 : ℝ)) n - VaZ z N a * EzM z N.natAbs =
      VaZ z N a * ((Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1) + (PiP P 1 - EzM z N.natAbs)) := by ring
  rw [hsplit_fin, abs_mul, abs_of_nonneg hVa.1]
  calc VaZ z N a * |(Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1) + (PiP P 1 - EzM z N.natAbs)|
      ≤ 1 * ((64 * Kc * C1 + 100) * L ^ (-A) + 2 * C1 * L ^ (-A)) :=
        mul_le_mul hVa.2 ((abs_add_le _ _).trans (add_le_add hBp_err hEz_err)) (abs_nonneg _)
          zero_le_one
    _ = Ctot * L ^ (-A) := by ring

/- The same Type I Euler calculation with its shift condition exposed before N. -/
set_option maxHeartbeats 1000000 in
theorem b5_uniform_small_shift :
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ A : ℝ, 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.exp (Real.log x ^ ζ) →
    ∀ a : ℕ, 1 ≤ a → Nat.Coprime a N.natAbs →
      (∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (Real.log x ^ ζ)) →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      |VaZ (Real.exp (Real.log x ^ ζ)) N a *
          Bp (Real.exp (Real.log x ^ ζ)) (x ^ (1 / 10 : ℝ)) n - Sa N a| ≤
        C * Real.log x ^ (-A) := by
  intro ζ hζ0 hζ1 A hA
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨C1, hC1, hPiPb⟩ := PiP_Pz_bound
  obtain ⟨Lz, hLz1, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ζ one_pos hζ0
  obtain ⟨Ls, hLs1, hLs⟩ := ev_rpow_le_exp_rpow (A + 7) (1 / 100) (1 - ζ) (by norm_num) (by linarith)
  obtain ⟨Lv, hLv1, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (1 / 1000) 1 (by norm_num) one_pos
  set Lmax : ℝ := max (max (max 200 (2 ^ (1 / ζ))) (max Lz Ls)) (max Lv 1)
  set Ctot : ℝ := 64 * Kc * C1 + 100 + 2 * C1
  refine ⟨Ctot, by positivity, Real.exp Lmax, ?_, ?_⟩
  · have h1 : (200:ℝ) ≤ Lmax := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have h2 := Real.add_one_le_exp Lmax
    linarith
  intro x hx N hN hNe hNsmall a ha1 hcop hapf n hn1 hnx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hLbig : Lmax ≤ L := by
    rw [hLdef, ← Real.log_exp Lmax]; exact Real.log_le_log (Real.exp_pos _) hx
  have hL200 : 200 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hLbig
  have hL_pow : 2 ^ (1 / ζ) ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hLbig
  have hL_Ls : Ls ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hLbig
  have hL_Lv : Lv ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set z : ℝ := Real.exp (L ^ ζ) with hzdef
  have hLz2 : 2 ≤ L ^ ζ := by
    calc (2 : ℝ) = (2 ^ (1 / ζ)) ^ ζ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hζ0.ne', Real.rpow_one]
      _ ≤ L ^ ζ := Real.rpow_le_rpow (by positivity) hL_pow hζ0.le
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hLA6 : L ≤ L ^ (A + 6) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hz4 : 4 ≤ z := by linarith
  have hlogz : Real.log z = L ^ ζ := by rw [hzdef, Real.log_exp]
  have hNzBound : (N.natAbs : ℝ) ≤ z := by
    simpa only [hzdef, hLdef] using hNsmall
  -- `V_a E_z = S_a(N)` and `E_z ≈ ∏_(p ≤ z) (1-1/p)⁻¹`
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) (Nat.dvd_of_mem_primeFactors hp)
    have : (p:ℝ) ≤ N.natAbs := by exact_mod_cast this
    exact this.trans hNzBound
  have hSa : VaZ z N a * EzM z N.natAbs = Sa N a := by
    apply VaZ_mul_EzM z (by linarith) N hN hNe a (by omega) hcop
    intro p hp
    rw [Nat.primeFactors_mul (by omega) hN0, mem_union] at hp
    rcases hp with hp | hp
    · exact hapf p hp
    · exact hNz p hp
  set P := P0 z 1 1 with hPdef
  have hEz := EzM_close z hz4 N.natAbs hN0 hNz
  -- the cut-off `U`
  set U : ℕ := Nat.floor (x ^ (1 / 10 : ℝ)) with hUdef
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at h
    linarith
  have hU_le_x : (U : ℝ) ≤ x := by
    have h1 : x ^ (1 / 10 : ℝ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact le_trans (Nat.floor_le (by positivity)) h1
  have hU2_le_x : ((U * U : ℕ) : ℝ) ≤ x := by
    have hUle : (U : ℝ) ≤ x ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ x ^ (1 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_le_mul hUle hUle (by positivity) (by positivity)
      _ = x ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one _
  have hlog_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → Real.log (d : ℝ) ≤ L := fun d hd hdx =>
    Real.log_le_log (by exact_mod_cast hd) hdx
  have hω_le : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdx
    have h1 := card_primeFactors_le_log d (by omega)
    have h2 := hlog_le d hd hdx
    have h3 : 4 * L ≤ z := by
      have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hb : L ^ (2 : ℝ) = L * L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hb] at ha; nlinarith
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ x → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdx hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdx)
    have h2 := card_primeFactors_le_log d (by omega)
    have h3 := hlog_le d hd hdx
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hdx : ∀ d ∈ Finset.Icc 1 U, (d : ℝ) ≤ x := fun d hd =>
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hd).2) hU_le_x
  have hH_U : ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    have h1 := sum_inv_Icc_le U
    have h2 : Real.log (U : ℝ) ≤ L := by
      by_cases hU0 : U = 0
      · rw [hU0]; simp; linarith
      · exact Real.log_le_log (by positivity) hU_le_x
    linarith
  have hcoP : ∀ d, 1 ≤ d → (coP P d ↔ ∀ p ∈ d.primeFactors, z < (p : ℝ)) := by
    intro d hd
    rw [coP_P0_iff_pos (N := 1) (m := 1) (by linarith) hd (by norm_num)]
    exact ⟨fun h => h.1, fun h => ⟨h, Nat.coprime_one_right d⟩⟩
  have hnuz : ∀ d, 1 ≤ d → nuz z d = if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro d hd
    unfold nuz
    rw [Rz_eq_ite z (by linarith) d hd]
    split_ifs <;> simp
  -- Step 1
  have hS1_diff : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U| ≤ 8 * L ^ 2 / z := by
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz z d / (d.totient : ℝ) - (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| * |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (hdx d hd) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco, zero_div, zero_div, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  -- Step 2
  have hS2_diff : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
      8 * L ^ 3 / z := by
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |nuz z d / (d.totient : ℝ) * Real.log (d : ℝ) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL := hlog_le d hd1 (hdx d hd)
      rw [hnuz d hd1]
      by_cases hco : coP P d
      · rw [if_pos hco]
        have hr := (hcoP d hd1).mp hco
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) * Real.log (d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
              (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg hlogd0]
        calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
              |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ (1 * L) * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul (mul_le_mul hmu hlogdL hlogd0 zero_le_one)
                (htot d hd1 (hdx d hd) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [if_neg hco]; simp only [zero_div, zero_mul, sub_zero, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  -- Step 3
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 U,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 U, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl := hlog_le l hl1 (hdx l hl)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_U hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (if coP P (d * l) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
        else 0) := by
      unfold TP
      rw [hLamSum, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l hl
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      have hco_mul : coP P (d * l) ↔ coP P d ∧ coP P l := by
        unfold coP
        rw [Nat.primeFactors_mul (by omega) (by omega)]
        simp only [Finset.mem_union]
        exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
          fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
      by_cases hdP : coP P d <;> by_cases hlP : coP P l
      · have hdl : coP P (d * l) := hco_mul.mpr ⟨hdP, hlP⟩
        rw [if_pos hdP, if_pos hlP, if_pos hdl]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h => hlP (hco_mul.mp h).2
        rw [if_neg hlP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [if_neg hdP, if_neg hdl]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 U,
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ)) -
          (∑ l ∈ Finset.Icc 1 U,
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0))| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 U,
          |(ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
              ((d * l).totient : ℝ) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlU⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlx : ((d * l : ℕ) : ℝ) ≤ x :=
          le_trans (by exact_mod_cast Nat.mul_le_mul hdU hlU) hU2_le_x
        rw [Rz_eq_ite z (by linarith) (d * l) hdl1]
        by_cases hco : coP P (d * l)
        · rw [if_pos hco, if_pos hco, mul_one]
          have hr := (hcoP (d * l) hdl1).mp hco
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log (hlog_le l hl1 (hdx l hl))
          have heq : (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l /
                (Nat.totient (d * l) : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ) =
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                (1 / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_nonneg hΛ0]
          calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt l *
                |(1 : ℝ) / (Nat.totient (d * l) : ℝ) - 1 / ((d * l : ℕ) : ℝ)|
              ≤ (1 * L) * ((4 * L / z) / ((d * l : ℕ) : ℝ)) :=
                mul_le_mul (mul_le_mul hmu hΛL hΛ0 zero_le_one)
                  (htot (d * l) hdl1 hdlx hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [if_neg hco, if_neg hco]; simp only [mul_zero, zero_div, sub_zero, abs_zero]
          positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 U,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ∑ l ∈ Finset.Icc 1 U, (1 : ℝ) / (l : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_U (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  -- Step 4: the core estimate
  set σ : ℝ := 1 / (4 * L ^ ζ) with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  have hσz : σ * Real.log z ≤ 1 / 4 := by
    rw [hlogz, hσdef]; field_simp; norm_num
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ)) with hVdef
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : x ^ (1 / 25 : ℝ) ≤ (V : ℝ) := by
    have hxlam_ge : (4 : ℝ) ≤ x ^ (1 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have h1 : 2 ≤ L * (1 / 100) := by linarith
      have h2 := Real.add_one_le_exp (L * (1 / 100) / 2)
      have h3 : (L * (1 / 100) / 2 + 1) ^ 2 ≤ Real.exp (L * (1 / 100)) := by
        calc (L * (1 / 100) / 2 + 1) ^ 2 ≤ (Real.exp (L * (1 / 100) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (L * (1 / 100)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hU_ge : x ^ (1 / 10 : ℝ) / 2 ≤ (U : ℝ) := by
      have h1 : x ^ (1 / 10 : ℝ) - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1:ℝ) / 100 ≤ 1 / 10 by norm_num)
        linarith
      linarith
    have hsqrt_ge : 2 * x ^ (1 / 25 : ℝ) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * x ^ (1 / 25 : ℝ)) ^ 2 = 4 * x ^ (2 / 25 : ℝ) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast (x ^ (1 / 25 : ℝ)), ← Real.rpow_mul hxpos.le]
        norm_num
      rw [hpow]
      have hstep : 4 * x ^ (2 / 25 : ℝ) ≤ x ^ (1 / 100 : ℝ) * x ^ (2 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_right hxlam_ge (by positivity)
      have hstep2 : x ^ (1 / 100 : ℝ) * x ^ (2 / 25 : ℝ) = x ^ (9 / 100 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hstep3 : 2 * x ^ (9 / 100 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x ^ (1 / 100 : ℝ) by linarith)
          (show 0 ≤ x ^ (9 / 100 : ℝ) by positivity)
        rw [← Real.rpow_add hxpos] at hmul
        convert hmul using 2; norm_num
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ x ^ (1 / 25 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow hx1 (by norm_num)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ C1 * L ^ 3 := by
    have h1 := hPiPb z σ hz4 hσ_pos hσz
    have h2 : Real.log z ^ 3 ≤ L ^ 3 := by
      rw [hlogz]
      apply pow_le_pow_left₀ (by positivity)
      conv_rhs => rw [← Real.rpow_one L]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC1.le)
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ (x ^ (1 / 25 : ℝ)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb : (x ^ (1 / 25 : ℝ)) ^ (-(1 : ℝ) / 40) = (Real.exp ((1 / 1000) * L))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((1 / 1000) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ (x ^ (1 / 25 : ℝ)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb : (x ^ (1 / 25 : ℝ)) ^ (-σ) = (Real.exp ((1 / 100) * L ^ (1 - ζ)))⁻¹ := by
        rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ζ)⁻¹ = L ^ (1 - ζ) := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (1 / 25 * -(1 / (4 * L ^ ζ))) = -((1 / 100) * (L * (L ^ ζ)⁻¹)) := by ring
          _ = -((1 / 100) * L ^ (1 - ζ)) := by rw [hLpow]
      rw [hb] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((1 / 100) * L ^ (1 - ζ)))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * C1 * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) = 2 * Kc * C1 * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (C1 * L ^ (3 : ℝ))
          = 2 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * C1 * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) hU_le_x
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3) =
        4 * Kc * C1 * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (C1 * L ^ 3)
          = 4 * Kc * C1 * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * C1 * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * C1 * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  -- Step 5: assemble
  set y : ℝ := Real.log (n : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.log_nonneg (by exact_mod_cast hn1)
  have hyL : y ≤ L := Real.log_le_log (by exact_mod_cast hn1) hnx
  have hBp_split : Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1 =
      y * ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U) -
      ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
        (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
          ((d * l).totient : ℝ)) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold Bp
    have hlin : (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * (Real.log (n : ℝ) - Real.log (d : ℝ))) =
        y * (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) -
        (∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; rw [hydef]; ring
    rw [hlin]; ring
  have hL_pow_le : ∀ k : ℕ, (k : ℝ) ≤ 6 → L ^ k / z ≤ L ^ (-A) := by
    intro k hk
    have h1 : L ^ (A + (k : ℝ)) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ k = L ^ (-A) * L ^ (A + (k : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (k : ℝ)) = (k : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hBp_err : |Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1| ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
    rw [hBp_split]
    have ha1 : |y * ((∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ)) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ Finset.Icc 1 U, nuz z d / (d.totient : ℝ) * Real.log (d : ℝ)) - TlP P U| ≤
        8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rz z (d * l) /
            ((d * l).totient : ℝ)) - LamSum * TP P U| ≤ 16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * C1 * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * C1 * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * C1 * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * C1 * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * C1 * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * C1 * L ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c + d - e| ≤ |a - b - c + d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_add_le (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
        4 * Kc * C1 * L ^ (-A) ≤ (64 * Kc * C1 + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * C1) ≤ (64 * Kc * C1 + 100) := by
        have : 0 ≤ Kc * C1 := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * C1 * L ^ (-A) +
            4 * Kc * C1 * L ^ (-A)
          = (32 + 10 * Kc * C1) * L ^ (-A) := by ring
        _ ≤ (64 * Kc * C1 + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _) (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  -- `|E_z - ∏_(p ≤ z) (1-1/p)⁻¹| ≤ 2 C1 L^(-A)`
  have hPiP1 : PiP P 1 ≤ C1 * L ^ 3 := le_trans (PiP_one_le P σ hσ_pos hσ_lt1) hPiP_le
  have hEz_err : |PiP P 1 - EzM z N.natAbs| ≤ 2 * C1 * L ^ (-A) := by
    rw [abs_sub_comm]
    refine le_trans hEz ?_
    calc PiP P 1 * (2 / z) ≤ (C1 * L ^ 3) * (2 / z) :=
          mul_le_mul_of_nonneg_right hPiP1 (by positivity)
      _ = 2 * C1 * (L ^ 3 / z) := by ring
      _ ≤ 2 * C1 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by positivity)
  have hVa := VaZ_bounds z N a
  rw [← hSa]
  have hsplit_fin : VaZ z N a * Bp z (x ^ (1 / 10 : ℝ)) n - VaZ z N a * EzM z N.natAbs =
      VaZ z N a * ((Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1) + (PiP P 1 - EzM z N.natAbs)) := by ring
  rw [hsplit_fin, abs_mul, abs_of_nonneg hVa.1]
  calc VaZ z N a * |(Bp z (x ^ (1 / 10 : ℝ)) n - PiP P 1) + (PiP P 1 - EzM z N.natAbs)|
      ≤ 1 * ((64 * Kc * C1 + 100) * L ^ (-A) + 2 * C1 * L ^ (-A)) :=
        mul_le_mul hVa.2 ((abs_add_le _ _).trans (add_le_add hBp_err hEz_err)) (abs_nonneg _)
          zero_le_one
    _ = Ctot * L ^ (-A) := by ring

end

end KcShiftP71.TypeI.B5

end SourcePart001

