import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Fork.MainF

/-! Fork (owner KTc3) of `Sec10/TypeI/TypeIMain.lean` importing `Fork.MainF` (no clash with Lemma 10.9).
Block (c) (owner TypeIAsm): two-cutoff main-term asymptotic (Steps 4-5 of Proposition 8.3).

Adapts `KcSatheTarget.TIM.tiMain_proof` (origin/main) from a single cutoff `Ucut` to two
arbitrary cutoffs `U = ⌊N^u⌋₊`, `W = ⌊N^w⌋₊` with `0 < u`, `0 < w`, `u + w < 1/2`, and
identifies `KcSatheTarget.SNe N m` with `KcThm114.Sa N m` when `Even N` and `Nat.Coprime m N`. -/

namespace KcSec10.TypeI

open Finset Filter
open scoped BigOperators Classical
open KcSatheTarget KcSatheTarget.TIM

/-- Two-cutoff Type I main-term kernel `D_m(y)` with cutoffs `U` and `W`. -/
noncomputable def DmUV (ζ : ℝ) (N m U W : ℕ) (y : ℝ) : ℝ :=
  (∑ d ∈ Finset.Icc 1 U, feT ζ N m d * (y - Real.log (d : ℝ))) -
  ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 W,
    if Nat.Coprime (d * l) (m * N) then
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
        Rr (zcut ζ N) (d * l) / (Nat.totient (d * l) : ℝ)
    else 0

/-- For `Even N` and `Nat.Coprime m N`, `KcSatheTarget.SNe N m = KcThm114.Sa N m`. -/
theorem SNe_eq_Sa (N m : ℕ) (hEven : Even N) (hcop : Nat.Coprime m N) :
    SNe N m = KcThm114.Sa N m := by
  have hevNm : Even (N * m) := hEven.mul_right m
  unfold SNe Sstar KcThm114.Sa KcThm114.Sing
  rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hcop, hevNm⟩ h)]
  have hN : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    rw [Finset.prod_filter]
  have hm : rhoFn m = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    unfold rhoFn
    apply Finset.prod_congr _ (fun _ _ => rfl)
    apply Finset.filter_true_of_mem
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h2N
      rw [hcop.gcd_eq_one] at h1
      omega
    have := hpP.two_le
    omega
  rw [hN, hm]
  unfold C2
  ring

set_option maxHeartbeats 1200000 in
/-- Two-cutoff version of `KcSatheTarget.TIM.tiMain_proof`:
`|Vz ζ N m * DmUV ζ N m ⌊N^u⌋₊ ⌊N^w⌋₊ y - KcThm114.Sa N m| ≤ C * (log N)^(-A)`. -/
theorem dmUV_asymp (u w : ℝ) (hu : 0 < u) (hw : 0 < w) (huw : u + w < 1 / 2)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ m : ℕ, 1 ≤ m → Nat.Coprime m N → m ≤ N →
      ∀ y : ℝ, 0 ≤ y → y ≤ Real.log (N : ℝ) →
        |Vz ζ N m * DmUV ζ N m ⌊(N : ℝ) ^ u⌋₊ ⌊(N : ℝ) ^ w⌋₊ y - KcThm114.Sa N m| ≤
          C * Real.log (N : ℝ) ^ (-A) := by
  obtain ⟨Kc, hKc, hcore⟩ := core_bound
  obtain ⟨Cp, hCp, Np, hPiP⟩ := PiP_P0_bound ζ hζ0 hζ1
  obtain ⟨Lz, hLz1, hLz⟩ := ev_rpow_le_exp_rpow (A + 6) 1 ζ one_pos hζ0
  obtain ⟨Ls, hLs1, hLs⟩ := ev_rpow_le_exp_rpow (A + 7) (u / 10) (1 - ζ) (by positivity) (by linarith)
  obtain ⟨Lv, hLv1, hLv⟩ := ev_rpow_le_exp_rpow (A + 7) (u / 100) 1 (by positivity) one_pos
  obtain ⟨Nu, hNu⟩ := ev_log_ge_real
    (max (max 16 (2 ^ (1 / ζ))) (max (max Lz Ls) (max Lv (20 / u))))
  set Ctot : ℝ := 500 * Real.exp 6 + 64 * Kc * Cp + 100
  refine ⟨Ctot, by positivity, max (max Np Nu) 4, ?_⟩
  intro N hN hEven m hm hcop hmN_le y hy0 hyL
  have hNp' : Np ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNu' : Nu ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hLbig := hNu N hNu'
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hL_pow : 2 ^ (1 / ζ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLbig
  have hL_Lz : Lz ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_Ls : Ls ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_Lv : Lv ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL_u : 20 / u ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hLbig)
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set z : ℝ := zcut ζ N with hzdef
  have hLz2 : 2 ≤ L ^ ζ := by
    calc (2 : ℝ) = (2 ^ (1 / ζ)) ^ ζ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hζ0.ne', Real.rpow_one]
      _ ≤ L ^ ζ := Real.rpow_le_rpow (by positivity) hL_pow hζ0.le
  have hz_ge : L ^ (A + 6) ≤ z := by
    have := hLz L hL_Lz
    rwa [one_mul] at this
  have hz4 : 4 ≤ z := by
    have h1 : L ^ (6 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (4 : ℝ) ≤ L ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (2 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
      norm_num at this; linarith
    linarith
  have heven : Even (N * m) := hEven.mul_right m
  have hmN0 : m * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  set U : ℕ := ⌊(N : ℝ) ^ u⌋₊ with hUdef
  set W : ℕ := ⌊(N : ℝ) ^ w⌋₊ with hWdef
  set P := P0 z N m with hPdef
  have hU_le_N : U ≤ N := by
    have h1 : (N : ℝ) ^ u ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hW_le_N : W ≤ N := by
    have h1 : (N : ℝ) ^ w ≤ (N : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hUW_le_N : U * W ≤ N := by
    have hUle : (U : ℝ) ≤ (N : ℝ) ^ u := Nat.floor_le (by positivity)
    have hWle : (W : ℝ) ≤ (N : ℝ) ^ w := Nat.floor_le (by positivity)
    have h1 : ((U * W : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      calc (U : ℝ) * (W : ℝ) ≤ (N : ℝ) ^ u * (N : ℝ) ^ w :=
            mul_le_mul hUle hWle (by positivity) (by positivity)
        _ = (N : ℝ) ^ (u + w) := by rw [← Real.rpow_add hNpos]
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  -- Totient error bound
  have hω_le : ∀ d : ℕ, 1 ≤ d → d ≤ N → (d.primeFactors.card : ℝ) ≤ z / 2 := by
    intro d hd hdN
    have h1 := card_primeFactors_le_log d (by omega)
    have h2 : Real.log (d : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hdN)
    have h3 : 4 * L ≤ z := by
      have ha : L ^ (2 : ℝ) ≤ L ^ (A + 6) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hb : L ^ (2 : ℝ) = L * L := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      rw [hb] at ha; nlinarith
    linarith
  have htot : ∀ d : ℕ, 1 ≤ d → d ≤ N → (∀ p ∈ d.primeFactors, z < (p : ℝ)) →
      |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)| ≤ (4 * L / z) / (d : ℝ) := by
    intro d hd hdN hr
    have h1 := inv_totient_sub_inv_le z (by linarith) d hd hr (hω_le d hd hdN)
    have h2 := card_primeFactors_le_log d (by omega)
    have h3 : Real.log (d : ℝ) ≤ L := Real.log_le_log (by positivity) (by exact_mod_cast hdN)
    have h4 : 2 * (d.primeFactors.card : ℝ) / z ≤ 4 * L / z :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact le_trans h1 (div_le_div_of_nonneg_right h4 (by positivity))
  have hH_le : ∀ M : ℕ, M ≤ N → ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 2 * L := by
    intro M hMN
    have h1 := sum_inv_Icc_le M
    have h2 : Real.log (M : ℝ) ≤ L := by
      by_cases hM0 : M = 0
      · rw [hM0]; simp; linarith
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hMN)
    linarith
  have hH_U := hH_le U hU_le_N
  have hH_W := hH_le W hW_le_N
  -- Step 1: Compare `∑_{d ≤ U} feT` with `TP P U`
  have hS1_diff : |(∑ d ∈ Finset.Icc 1 U, feT ζ N m d) - TP P U| ≤ 8 * L ^ 2 / z := by
    unfold TP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |feT ζ N m d - (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) / (d : ℝ)| ≤
          (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      unfold feT
      rw [nuz_eq_Rr_mul_mu ζ N d hd1]
      by_cases hco : coP P d
      · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hd1 hmN0).mp hco
        rw [ite_eq_left_iff.mpr (fun h => absurd hcd h),
          ite_eq_left_iff.mpr (fun h => absurd hco h)]
        have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
        rw [← hzdef, hRr, one_mul]
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
        have heq : (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) -
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
            (ArithmeticFunction.moebius d : ℝ) * (1 / (Nat.totient d : ℝ) - 1 / (d : ℝ)) := by ring
        rw [heq, abs_mul]
        calc |(ArithmeticFunction.moebius d : ℝ)| * |(1 : ℝ) / (Nat.totient d : ℝ) - 1 / (d : ℝ)|
            ≤ 1 * ((4 * L / z) / (d : ℝ)) :=
              mul_le_mul hmu (htot d hd1 (le_trans hdU hU_le_N) hr) (abs_nonneg _) zero_le_one
          _ = (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hco), zero_div, sub_zero]
        have h0 : (if Nat.Coprime d (m * N) then
            Rr z d * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) else 0) = 0 := by
          split_ifs with hcd
          · have hnr : ¬ (∀ p ∈ d.primeFactors, z < (p : ℝ)) := fun hr =>
              hco ((coP_P0_iff_pos (by linarith) hd1 hmN0).mpr ⟨hr, hcd⟩)
            have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hnr)
            rw [hRr0, zero_mul, zero_div]
          · rfl
        rw [← hzdef, h0, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 2 / z := by ring
  -- Step 2: Compare `∑_{d ≤ U} feT * log d` with `TlP P U`
  have hS2_diff : |(∑ d ∈ Finset.Icc 1 U, feT ζ N m d * Real.log (d : ℝ)) - TlP P U| ≤
      8 * L ^ 3 / z := by
    unfold TlP
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |feT ζ N m d * Real.log (d : ℝ) -
          (if coP P d then (ArithmeticFunction.moebius d : ℝ) else 0) * Real.log (d : ℝ) / (d : ℝ)| ≤
          (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      have hlogdL : Real.log (d : ℝ) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast le_trans hdU hU_le_N)
      unfold feT
      rw [nuz_eq_Rr_mul_mu ζ N d hd1]
      by_cases hco : coP P d
      · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hd1 hmN0).mp hco
        rw [ite_eq_left_iff.mpr (fun h => absurd hcd h),
          ite_eq_left_iff.mpr (fun h => absurd hco h)]
        have hRr : Rr z d = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
        rw [← hzdef, hRr, one_mul]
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
                (htot d hd1 (le_trans hdU hU_le_N) hr) (abs_nonneg _) (by positivity)
          _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hco), zero_mul, zero_div, sub_zero]
        have h0 : (if Nat.Coprime d (m * N) then
            Rr z d * (ArithmeticFunction.moebius d : ℝ) / (Nat.totient d : ℝ) else 0) = 0 := by
          split_ifs with hcd
          · have hnr : ¬ (∀ p ∈ d.primeFactors, z < (p : ℝ)) := fun hr =>
              hco ((coP_P0_iff_pos (by linarith) hd1 hmN0).mpr ⟨hr, hcd⟩)
            have hRr0 : Rr z d = 0 := by unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hnr)
            rw [hRr0, zero_mul, zero_div]
          · rfl
        rw [← hzdef, h0, zero_mul, abs_zero]; positivity
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (4 * L ^ 2 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * L ^ 2 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 8 * L ^ 3 / z := by ring
  -- Step 3: Compare the double sum (`d ≤ U, l ≤ W`) with `LamSum * TP P U`
  set LamSum : ℝ := ∑ l ∈ Finset.Icc 1 W,
      (if coP P l then ArithmeticFunction.vonMangoldt l else 0) / (l : ℝ) with hLamSum
  have hLamSum_bounds : 0 ≤ LamSum ∧ LamSum ≤ 2 * L ^ 2 := by
    constructor
    · apply Finset.sum_nonneg; intro l _
      split_ifs
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
      · simp
    · calc LamSum ≤ ∑ l ∈ Finset.Icc 1 W, L * ((1 : ℝ) / (l : ℝ)) := by
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hl1, hlW⟩ := Finset.mem_Icc.mp hl
            split_ifs
            · have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := l)
              have hlogl : Real.log (l : ℝ) ≤ L :=
                Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlW hW_le_N)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (le_trans hΛ hlogl) (Nat.cast_nonneg _)
            · rw [zero_div]; positivity
        _ = L * ∑ l ∈ Finset.Icc 1 W, (1 : ℝ) / (l : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ L * (2 * L) := mul_le_mul_of_nonneg_left hH_W hL0.le
        _ = 2 * L ^ 2 := by ring
  have hS3_diff : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 W,
        (if Nat.Coprime (d * l) (m * N) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
            Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) -
        LamSum * TP P U| ≤ 16 * L ^ 4 / z := by
    have hprod_eq : LamSum * TP P U = ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 W,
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
        rw [ite_eq_left_iff.mpr (fun h => absurd hdP h),
          ite_eq_left_iff.mpr (fun h => absurd hlP h),
          ite_eq_left_iff.mpr (fun h => absurd hdl h)]
        push_cast; ring
      · have hdl : ¬ coP P (d * l) := fun h => hlP (hco_mul.mp h).2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hlP),
          ite_eq_right_iff.mpr (fun h => absurd h hdl)]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdP),
          ite_eq_right_iff.mpr (fun h => absurd h hdl)]; simp
      · have hdl : ¬ coP P (d * l) := fun h => hdP (hco_mul.mp h).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hdP),
          ite_eq_right_iff.mpr (fun h => absurd h hdl)]; simp
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ d ∈ Finset.Icc 1 U,
        |(∑ l ∈ Finset.Icc 1 W,
            (if Nat.Coprime (d * l) (m * N) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) -
          (∑ l ∈ Finset.Icc 1 W,
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0))| ≤ (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd1, hdU⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hinner : ∀ l ∈ Finset.Icc 1 W,
          |(if Nat.Coprime (d * l) (m * N) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0) -
            (if coP P (d * l) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l : ℕ) : ℝ)
            else 0)| ≤ (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
        intro l hl
        obtain ⟨hl1, hlW⟩ := Finset.mem_Icc.mp hl
        have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hdlN : d * l ≤ N := le_trans (Nat.mul_le_mul hdU hlW) hUW_le_N
        by_cases hco : coP P (d * l)
        · obtain ⟨hr, hcd⟩ := (coP_P0_iff_pos (by linarith) hdl1 hmN0).mp hco
          rw [ite_eq_left_iff.mpr (fun h => absurd hcd h),
            ite_eq_left_iff.mpr (fun h => absurd hco h)]
          have hRr : Rr z (d * l) = 1 := by unfold Rr; exact ite_eq_left_iff.mpr (fun h => absurd hr h)
          rw [hRr, mul_one]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := abs_moebius_le_one d
          have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt l := ArithmeticFunction.vonMangoldt_nonneg
          have hΛL : ArithmeticFunction.vonMangoldt l ≤ L :=
            le_trans ArithmeticFunction.vonMangoldt_le_log
              (Real.log_le_log (by positivity) (by exact_mod_cast le_trans hlW hW_le_N))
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
                  (htot (d * l) hdl1 hdlN hr) (abs_nonneg _) (by positivity)
            _ = (4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (l : ℝ)) := by
                push_cast; ring
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hco), sub_zero]
          have h0 : (if Nat.Coprime (d * l) (m * N) then
              (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
                Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0) = 0 := by
            split_ifs with hcd
            · have hnr : ¬ (∀ p ∈ (d * l).primeFactors, z < (p : ℝ)) := fun hr =>
                hco ((coP_P0_iff_pos (by linarith) hdl1 hmN0).mpr ⟨hr, hcd⟩)
              have hRr0 : Rr z (d * l) = 0 := by
                unfold Rr; exact ite_eq_right_iff.mpr (fun h => absurd h hnr)
              rw [hRr0, mul_zero, zero_div]
            · rfl
          rw [h0, abs_zero]; positivity
      calc _ ≤ ∑ l ∈ Finset.Icc 1 W,
            ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / (l : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * ∑ l ∈ Finset.Icc 1 W, (1 : ℝ) / (l : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((4 * L ^ 2 / z) * ((1 : ℝ) / (d : ℝ))) * (2 * L) :=
            mul_le_mul_of_nonneg_left hH_W (by positivity)
        _ = (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := by ring
    calc _ ≤ ∑ d ∈ Finset.Icc 1 U, (8 * L ^ 3 / z) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (8 * L ^ 3 / z) * ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (8 * L ^ 3 / z) * (2 * L) := mul_le_mul_of_nonneg_left hH_U (by positivity)
      _ = 16 * L ^ 4 / z := by ring
  -- Step 4: Bound `|TP P U|` and `|TlP P U + PiP P 1|` via `core_bound`
  set σ : ℝ := 1 / (4 * L ^ ζ) with hσdef
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt1 : σ < 1 := by
    rw [hσdef, div_lt_one (by positivity)]; linarith
  set V : ℕ := Nat.floor (Real.sqrt (U : ℝ)) with hVdef
  have hVV : V * V ≤ U := by
    have h1 : ((V * V : ℕ) : ℝ) ≤ (U : ℝ) := by
      push_cast
      have hle : (V : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      calc (V : ℝ) * (V : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul hle hle (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hV_ge : (N : ℝ) ^ (2 * u / 5) ≤ (V : ℝ) := by
    have hNu_ge : (4 : ℝ) ≤ (N : ℝ) ^ (u / 10) := by
      rw [Real.rpow_def_of_pos hNpos]
      have h1 : 2 ≤ L * (u / 10) := by
        rw [div_le_iff₀ hu] at hL_u; linarith
      have h2 := Real.add_one_le_exp (L * (u / 10) / 2)
      have h3 : (L * (u / 10) / 2 + 1) ^ 2 ≤ Real.exp (L * (u / 10)) := by
        calc (L * (u / 10) / 2 + 1) ^ 2 ≤ (Real.exp (L * (u / 10) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2 2
          _ = Real.exp (L * (u / 10)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith
    have hU_ge : (N : ℝ) ^ u / 2 ≤ (U : ℝ) := by
      have h1 : (N : ℝ) ^ u - 1 < (U : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (N : ℝ) ^ u := by
        have := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1)
          (show u / 10 ≤ u by linarith)
        linarith
      linarith
    have hsqrt_ge : 2 * (N : ℝ) ^ (2 * u / 5) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      have hpow : (2 * (N : ℝ) ^ (2 * u / 5)) ^ 2 = 4 * (N : ℝ) ^ (4 * u / 5) := by
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← Real.rpow_natCast ((N : ℝ) ^ (2 * u / 5)), ← Real.rpow_mul hNpos.le]
        congr 2; push_cast; ring
      rw [hpow]
      have hstep : 4 * (N : ℝ) ^ (4 * u / 5) ≤ (N : ℝ) ^ (u / 10) * (N : ℝ) ^ (4 * u / 5) :=
        mul_le_mul_of_nonneg_right hNu_ge (by positivity)
      have hstep2 : (N : ℝ) ^ (u / 10) * (N : ℝ) ^ (4 * u / 5) = (N : ℝ) ^ (9 * u / 10) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hstep3 : 2 * (N : ℝ) ^ (9 * u / 10) ≤ (N : ℝ) ^ u := by
        have hmul := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (N : ℝ) ^ (u / 10) by linarith)
          (show 0 ≤ (N : ℝ) ^ (9 * u / 10) by positivity)
        rw [← Real.rpow_add hNpos] at hmul
        convert hmul using 2; ring
      linarith
    have hVlt := Nat.sub_one_lt_floor (Real.sqrt (U : ℝ))
    have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (2 * u / 5) := Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)
    linarith
  have hV1 : 1 ≤ V := by
    have h1 : (1 : ℝ) ≤ (V : ℝ) := le_trans (Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)) hV_ge
    exact_mod_cast h1
  obtain ⟨hTP, hTlP⟩ := hcore P σ hσ_pos hσ_lt1 U V hV1 hVV
  have hPiP_le : PiP P (1 - σ) ≤ Cp * L ^ 3 := hPiP N hNp' m hm hmN_le
  have hV_decay : (V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ) ≤ 2 * L ^ (-(A + 7)) := by
    have h1 : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-(1 : ℝ) / 40) ≤ ((N : ℝ) ^ (2 * u / 5)) ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by norm_num)
      have hb : ((N : ℝ) ^ (2 * u / 5)) ^ (-(1 : ℝ) / 40) = (Real.exp ((u / 100) * L))⁻¹ := by
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos, ← Real.exp_neg]
        congr 1; rw [← hLdef]; ring
      rw [hb] at ha
      have hc := hLv L hL_Lv
      rw [Real.rpow_one] at hc
      have hd : (Real.exp ((u / 100) * L))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    have h2 : (V : ℝ) ^ (-σ) ≤ L ^ (-(A + 7)) := by
      have ha : (V : ℝ) ^ (-σ) ≤ ((N : ℝ) ^ (2 * u / 5)) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hV_ge (by linarith)
      have hb : ((N : ℝ) ^ (2 * u / 5)) ^ (-σ) = (Real.exp ((u / 10) * L ^ (1 - ζ)))⁻¹ := by
        rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos, ← Real.exp_neg]
        congr 1
        rw [← hLdef, hσdef]
        have hLpow : L * (L ^ ζ)⁻¹ = L ^ (1 - ζ) := by
          rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_one, Real.rpow_neg hL0.le]
        calc L * (2 * u / 5 * -(1 / (4 * L ^ ζ))) = -((u / 10) * (L * (L ^ ζ)⁻¹)) := by ring
          _ = -((u / 10) * L ^ (1 - ζ)) := by rw [hLpow]
      rw [hb] at ha
      have hc := hLs L hL_Ls
      have hd : (Real.exp ((u / 10) * L ^ (1 - ζ)))⁻¹ ≤ L ^ (-(A + 7)) := by
        rw [Real.rpow_neg hL0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hL0 _) hc
      exact le_trans ha hd
    linarith
  have hTP_le : |TP P U| ≤ 2 * Kc * Cp * L ^ (-(A + 4)) := by
    have h1 : Kc * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) * PiP P (1 - σ) ≤
        Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      exact mul_le_mul_of_nonneg_left hV_decay (by linarith)
    have h2 : Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) = 2 * Kc * Cp * L ^ (-(A + 4)) := by
      rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast]
      calc Kc * (2 * L ^ (-(A + 7))) * (Cp * L ^ (3 : ℝ))
          = 2 * Kc * Cp * (L ^ (-(A + 7)) * L ^ (3 : ℝ)) := by ring
        _ = 2 * Kc * Cp * L ^ (-(A + 4)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  have hTlP_le : |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-(A + 3)) := by
    have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
      have h2 : Real.log (U : ℝ) ≤ L := by
        by_cases hU0 : U = 0
        · rw [hU0]; simp; linarith
        · exact Real.log_le_log (by positivity) (by exact_mod_cast hU_le_N)
      linarith
    have h1 : Kc * (1 + Real.log (U : ℝ)) * ((V : ℝ) ^ (-(1 : ℝ) / 40) + (V : ℝ) ^ (-σ)) *
          PiP P (1 - σ) ≤
        Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) := by
      apply mul_le_mul _ hPiP_le (PiP_nonneg P (1 - σ) (by linarith)) (by positivity)
      apply mul_le_mul _ hV_decay (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlogU (by linarith)
    have h2 : Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3) =
        4 * Kc * Cp * L ^ (-(A + 3)) := by
      have hL4 : L * L ^ 3 = L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc Kc * (2 * L) * (2 * L ^ (-(A + 7))) * (Cp * L ^ 3)
          = 4 * Kc * Cp * (L ^ (-(A + 7)) * (L * L ^ 3)) := by ring
        _ = 4 * Kc * Cp * (L ^ (-(A + 7)) * L ^ (4 : ℝ)) := by rw [hL4]
        _ = 4 * Kc * Cp * L ^ (-(A + 3)) := by rw [← Real.rpow_add hL0]; congr 2; ring
    linarith
  -- Step 5: Bound `|Vz * PiP P 1 - SNe N m|`
  have hEuler_diff : |Vz ζ N m * PiP P 1 - SNe N m| ≤ 500 * Real.exp 6 * L ^ (-A) := by
    have hVeq := Vz_mul_PiP_eq ζ N m hN1 hm hcop heven
    have hSNe_eq : SNe N m =
        2 * C2 * ((∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          rhoFn m) := by
      unfold SNe Sstar
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hcop, heven⟩ h)]
      ring
    have hmN_fac : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        rhoFn m = ∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      unfold rhoFn
      rw [Nat.primeFactors_mul (by omega) (by omega), Finset.filter_union,
        Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors), mul_comm]
    rw [hVeq, hSNe_eq, hmN_fac]
    have hsub : 2 * (∏ p ∈ P.filter (fun p => 2 < p), tC p) *
          (∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) -
        2 * C2 *
          (∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        2 * (∏ p ∈ P.filter (fun p => 2 < p), tC p - C2) *
          (∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
      ring
    rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hprod_nn : 0 ≤ ∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      apply Finset.prod_nonneg; intro p hp
      have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      apply div_nonneg <;> linarith
    rw [abs_of_nonneg hprod_nn]
    have hC2diff := prod_tC_sub_C2_le z (by linarith) N m hmN0
    have hrho := rho_prod_le (m * N) (by nlinarith)
    have hlogmN : Real.log ((m * N : ℕ) : ℝ) ≤ 2 * L := by
      have hmNle : ((m * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [Nat.cast_mul, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmN_le) (by positivity)
      have hpos : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hmN0)
      have h := Real.log_le_log hpos hmNle
      rw [Real.log_pow] at h; simpa using h
    have hrho_L : ∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 125 * Real.exp 6 * L ^ 3 := by
      have h1 : 2 * Real.log ((m * N : ℕ) : ℝ) + 1 ≤ 5 * L := by linarith
      have h2 : (2 * Real.log ((m * N : ℕ) : ℝ) + 1) ^ 3 ≤ (5 * L) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      calc _ ≤ Real.exp 6 * (5 * L) ^ 3 := le_trans hrho (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        _ = 125 * Real.exp 6 * L ^ 3 := by ring
    have hZinv : 1 / ((Nat.floor z : ℝ) - 1) ≤ 2 / z := by
      have hfl : z - 1 < (Nat.floor z : ℝ) := Nat.sub_one_lt_floor z
      have hden : z / 2 ≤ (Nat.floor z : ℝ) - 1 := by linarith
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hL3z' : L ^ 3 / z ≤ L ^ (-A) := by
      have h1 : L ^ (A + 3) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
      rw [div_le_iff₀ (by linarith)]
      have h2 : L ^ 3 = L ^ (-A) * L ^ (A + 3) := by
        rw [← Real.rpow_add hL0, show -A + (A + 3) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
    calc 2 * |∏ p ∈ P.filter (fun p => 2 < p), tC p - C2| *
          (∏ p ∈ (m * N).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ 2 * (2 / z) * (125 * Real.exp 6 * L ^ 3) := by
          apply mul_le_mul _ hrho_L hprod_nn (by positivity)
          exact mul_le_mul_of_nonneg_left (le_trans hC2diff hZinv) (by norm_num)
      _ = 500 * Real.exp 6 * (L ^ 3 / z) := by ring
      _ ≤ 500 * Real.exp 6 * L ^ (-A) := mul_le_mul_of_nonneg_left hL3z' (by positivity)
  -- Step 6: Combine all bounds
  have hDm_split : DmUV ζ N m U W y - PiP P 1 =
      y * ((∑ d ∈ Finset.Icc 1 U, feT ζ N m d) - TP P U) -
      ((∑ d ∈ Finset.Icc 1 U, feT ζ N m d * Real.log (d : ℝ)) - TlP P U) -
      ((∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 W,
        (if Nat.Coprime (d * l) (m * N) then
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
            Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) - LamSum * TP P U) +
      (y - LamSum) * TP P U - (TlP P U + PiP P 1) := by
    unfold DmUV
    have hlin : (∑ d ∈ Finset.Icc 1 U, feT ζ N m d * (y - Real.log (d : ℝ))) =
        y * (∑ d ∈ Finset.Icc 1 U, feT ζ N m d) -
        (∑ d ∈ Finset.Icc 1 U, feT ζ N m d * Real.log (d : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [hlin, ← hzdef]; ring
  have hL_pow_le : ∀ j : ℕ, (j : ℝ) ≤ 6 → L ^ j / z ≤ L ^ (-A) := by
    intro j hj
    have h1 : L ^ (A + (j : ℝ)) ≤ z := le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hz_ge
    rw [div_le_iff₀ (by linarith)]
    have h2 : L ^ j = L ^ (-A) * L ^ (A + (j : ℝ)) := by
      rw [← Real.rpow_add hL0, show -A + (A + (j : ℝ)) = (j : ℝ) by ring, Real.rpow_natCast]
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL0.le _)
  have hDm_err : |DmUV ζ N m U W y - PiP P 1| ≤ (64 * Kc * Cp + 100) * L ^ (-A) := by
    rw [hDm_split]
    have ha1 : |y * ((∑ d ∈ Finset.Icc 1 U, feT ζ N m d) - TP P U)| ≤ 8 * L ^ (-A) := by
      rw [abs_mul, abs_of_nonneg hy0]
      calc y * |(∑ d ∈ Finset.Icc 1 U, feT ζ N m d) - TP P U|
          ≤ L * (8 * L ^ 2 / z) := mul_le_mul hyL hS1_diff (abs_nonneg _) hL0.le
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha2 : |(∑ d ∈ Finset.Icc 1 U, feT ζ N m d * Real.log (d : ℝ)) - TlP P U| ≤
        8 * L ^ (-A) := by
      calc _ ≤ 8 * L ^ 3 / z := hS2_diff
        _ = 8 * (L ^ 3 / z) := by ring
        _ ≤ 8 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 3 (by norm_num)) (by norm_num)
    have ha3 : |(∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 W,
          (if Nat.Coprime (d * l) (m * N) then
            (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l *
              Rr z (d * l) / (Nat.totient (d * l) : ℝ) else 0)) - LamSum * TP P U| ≤
        16 * L ^ (-A) := by
      calc _ ≤ 16 * L ^ 4 / z := hS3_diff
        _ = 16 * (L ^ 4 / z) := by ring
        _ ≤ 16 * L ^ (-A) := mul_le_mul_of_nonneg_left (hL_pow_le 4 (by norm_num)) (by norm_num)
    have ha4 : |(y - LamSum) * TP P U| ≤ 6 * Kc * Cp * L ^ (-A) := by
      rw [abs_mul]
      have hyLam : |y - LamSum| ≤ 3 * L ^ 2 := by
        rw [abs_le]
        have hLL : L ≤ L ^ 2 := by nlinarith
        constructor <;> linarith [hLamSum_bounds.1, hLamSum_bounds.2]
      calc |y - LamSum| * |TP P U|
          ≤ (3 * L ^ 2) * (2 * Kc * Cp * L ^ (-(A + 4))) :=
            mul_le_mul hyLam hTP_le (abs_nonneg _) (by positivity)
        _ = 6 * Kc * Cp * (L ^ 2 * L ^ (-(A + 4))) := by ring
        _ ≤ 6 * Kc * Cp * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL0]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have ha5 : |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-A) := by
      calc |TlP P U + PiP P 1| ≤ 4 * Kc * Cp * L ^ (-(A + 3)) := hTlP_le
        _ ≤ 4 * Kc * Cp * L ^ (-A) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
    have htri : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      calc |a - b - c + d - e| ≤ |a - b - c + d| + |e| := abs_sub _ _
        _ ≤ |a - b - c| + |d| + |e| := by linarith [abs_add_le (a - b - c) d]
        _ ≤ |a - b| + |c| + |d| + |e| := by linarith [abs_sub (a - b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_sub a b]
    have hLneg0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0.le _
    have hsum5 : 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * Cp * L ^ (-A) +
        4 * Kc * Cp * L ^ (-A) ≤ (64 * Kc * Cp + 100) * L ^ (-A) := by
      have hcoef : (32 + 10 * Kc * Cp) ≤ (64 * Kc * Cp + 100) := by
        have : 0 ≤ Kc * Cp := by positivity
        linarith
      calc 8 * L ^ (-A) + 8 * L ^ (-A) + 16 * L ^ (-A) + 6 * Kc * Cp * L ^ (-A) +
            4 * Kc * Cp * L ^ (-A)
          = (32 + 10 * Kc * Cp) * L ^ (-A) := by ring
        _ ≤ (64 * Kc * Cp + 100) * L ^ (-A) := mul_le_mul_of_nonneg_right hcoef hLneg0
    exact le_trans (htri _ _ _ _ _) (le_trans (add_le_add (add_le_add (add_le_add (add_le_add ha1 ha2) ha3) ha4) ha5) hsum5)
  rw [← SNe_eq_Sa N m hEven hcop]
  have hVz_b := Vz_bounds ζ N m
  have hsplit_fin : Vz ζ N m * DmUV ζ N m U W y - SNe N m =
      Vz ζ N m * (DmUV ζ N m U W y - PiP P 1) + (Vz ζ N m * PiP P 1 - SNe N m) := by ring
  rw [hsplit_fin]
  calc |Vz ζ N m * (DmUV ζ N m U W y - PiP P 1) + (Vz ζ N m * PiP P 1 - SNe N m)|
      ≤ |Vz ζ N m * (DmUV ζ N m U W y - PiP P 1)| + |Vz ζ N m * PiP P 1 - SNe N m| := abs_add_le _ _
    _ ≤ 1 * ((64 * Kc * Cp + 100) * L ^ (-A)) + 500 * Real.exp 6 * L ^ (-A) := by
        apply add_le_add _ hEuler_diff
        rw [abs_mul, abs_of_nonneg hVz_b.1]
        exact mul_le_mul hVz_b.2 hDm_err (abs_nonneg _) zero_le_one
    _ = Ctot * L ^ (-A) := by ring

end KcSec10.TypeI
