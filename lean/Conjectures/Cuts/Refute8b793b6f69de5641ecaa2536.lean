import Mathlib
import Main
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.Common
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIShift2
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIIShift2
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TailsRankinCore
import Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
import Conjectures.Goldbach.KcOmegaSliceSieve

namespace KcOmegaBeyondTail

open Real Filter Finset Topology
open ArithmeticFunction hiding log
open Nat (cast_nonneg)
open KcOmegaShift2SatheLimit KcOmegaSDCoeff
open GoldbachTypeI (qhl)
open scoped BigOperators Classical

noncomputable section


-- Vaughan and Fourier transfer for shift two.
set_option maxHeartbeats 4000000 in
private lemma typical_dyadic_prime_vs_int :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ u0 : ℕ, 16 ≤ u0 ∧
      ∀ (u j' : ℕ), u0 ≤ u → (j' : ℝ) ≤ log (u : ℝ) →
        (∑ p ∈ (Ioc u (2 * u)).filter
            (fun p => Nat.Prime p ∧ qhl u 2 k (p + 2) ∧ cardFactors (p + 2) = j'),
            log (p : ℝ)) ≤
          (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter
            (fun m => Odd m ∧ cardFactors m = j'),
            2 * C2 * rho m) +
          4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
  obtain ⟨k, hk, x_II, _, hII⟩ := typeII_shift2_bound 10 (by norm_num)
  obtain ⟨x_T1, _, hT1⟩ := typeI_T1_shift2_asymp k hk (A_tot := 10) (by norm_num)
  obtain ⟨x_T2, _, hT2⟩ := typeI_T2_shift2_bound k hk (A_tot := 10) (by norm_num)
  have hlim_choose : Tendsto
      (fun t : ℝ => (log (log t)) ^ (3 * k) / (log t) ^ (2 : ℝ)) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((3 * k : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
    have h2 := h1.comp Real.tendsto_log_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (exp 1)] with t _
    dsimp only [Function.comp_apply]
    rw [rpow_natCast]
  obtain ⟨X_ch, hX_ch⟩ := eventually_atTop.mp (hlim_choose.eventually (gt_mem_nhds zero_lt_one))
  have hlim_rough : Tendsto
      (fun t : ℝ => 2 * ((exp ((log t) ^ (3 / 10 : ℝ)) + 4 * log t) * log (2 * t)) *
        (log t) ^ (10 : ℝ) / t) atTop (nhds 0) := by
    have hpow := (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
    have hlog := hpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
    have hneg : Tendsto (fun t : ℝ => t ^ (-(7/10 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hsmall := (hneg.comp Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
    have hh := (isLittleO_log_rpow_rpow_atTop (11 : ℝ)
      (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.const_mul 20
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hh)
    filter_upwards [eventually_gt_atTop (4:ℝ), hsmall, hlog] with t ht hs hl
    have hp : 0 < t := by linarith
    have hℓ := log_pos (show 1 < t by linarith)
    have hℓ2 : log (2*t) ≤ 2*log t := by
      rw [log_mul (by norm_num) hp.ne']
      linarith [log_le_log (by norm_num : (0:ℝ)<2) (show 2≤t by linarith)]
    have hrt := rpow_pos_of_pos hp (1/2:ℝ)
    have hlogs : log t ≤ t^(1/2:ℝ) := by
      rw [rpow_one] at hl
      simpa only [one_mul] using (div_le_iff₀ hrt).mp hl.le
    have he : exp (log t^(3/10:ℝ)) ≤ t^(1/2:ℝ) := by
      rw [rpow_def_of_pos hp]
      apply exp_le_exp.mpr
      change log t ^ (-(7/10 : ℝ)) < 1/2 at hs
      have h := mul_le_mul_of_nonneg_right hs.le (rpow_nonneg hℓ.le 1)
      rw [← rpow_add hℓ, rpow_one] at h
      norm_num at h
      linarith
    have hℓ2nn := log_nonneg (show 1 ≤ 2*t by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2*(5*t^(1/2:ℝ)*(2*log t))*(log t)^(10:ℝ)/t := by
        gcongr
        linarith
      _ = 20*(log t^(11:ℝ)/t^(1/2:ℝ)) := by
        have hL : log t * log t^(10:ℝ) = log t^(11:ℝ) := by
          have h := (rpow_add hℓ (1 : ℝ) 10).symm
          rw [rpow_one] at h
          rwa [show (1+10:ℝ)=11 by norm_num] at h
        have ht' : t^(1/2:ℝ)*t^(1/2:ℝ)=t := by rw [← rpow_add hp]; norm_num
        rw [← hL]
        field_simp
        rw [← pow_two] at ht'
        nlinarith only [ht']
  obtain ⟨X_r, hX_r⟩ := eventually_atTop.mp (hlim_rough.eventually (gt_mem_nhds zero_lt_one))
  let u0 : ℕ := max (max (max x_II x_T1) (max x_T2 100))
    (max (Nat.ceil (max X_ch X_r) + 1) (Nat.ceil (exp (exp 2)) + 1))
  refine ⟨k, hk, u0, by dsimp only [u0]; omega, fun u j' hu hj' => ?_⟩
  have hu_II : x_II ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hu)
  have hu_T1 : x_T1 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hu)
  have hu_T2 : x_T2 ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hu)
  have hu100 : 100 ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hu)
  have hu_thr : Nat.ceil (max X_ch X_r) + 1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu_ee2 : Nat.ceil (exp (exp 2)) + 1 ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu_ge_ch : X_ch ≤ (u : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_thr))
  have hu_ge_r : X_r ≤ (u : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_thr))
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hL2_ge2 : 2 ≤ log (log (u : ℝ)) := by
    have h1 : exp (exp 2) ≤ (u : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hu_ee2)
    have h2 := log_le_log (exp_pos _) h1
    rw [log_exp] at h2
    have h3 := log_le_log (exp_pos _) h2
    rwa [log_exp] at h3
  have hL_gt1 : 1 < log (u : ℝ) := by
    have h := exp_le_exp.mpr hL2_ge2
    have hLp : 0 < log (u : ℝ) := log_pos (by exact_mod_cast (show 1 < u by omega))
    rw [exp_log hLp] at h
    have : (1 : ℝ) < exp 2 :=
      (by linarith [exp_one_gt_d9] : (1 : ℝ) < exp 1).trans_le (exp_le_exp.mpr (by norm_num))
    linarith
  have hLpos : 0 < log (u : ℝ) := by linarith
  have hper_z : ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ‖(∑ n ∈ Ioc u (2 * u),
          if qhl u 2 k (n + 2) then
            (vonMangoldt n : ℂ) * z_c ^ cardFactors (n + 2)
          else 0) -
        (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
          if qhl u 2 k m then
            (S0 (2 * m) : ℂ) * z_c ^ cardFactors m
          else 0)‖ ≤
      4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
    intro z_c hz
    have hper_J : ∀ J ∈ (range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
        ‖(∑ n ∈ Ioc u (2 * u), (vonMangoldt n : ℂ) * F_J u k J z_c (n + 2)) -
          (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m)‖ ≤
        4 * (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) := by
      intro J hJ
      have h1 := hT1 u hu_T1 z_c hz J hJ
      have h2 := hT2 u hu_T2 z_c hz J hJ
      have h3 := hII u hu_II z_c hz J hJ
      have hrough := norm_sum_vonMangoldt_sub_rough_le (x := u) (by omega : 16 ≤ u)
        (fun n => F_J u k J z_c (n + 2)) (fun n => norm_F_J_le_one hz (n + 2))
      have hdecomp := vaughan_rough_decomp_complex (x := u) (by omega : 16 ≤ u) (fun n => F_J u k J z_c (n + 2))
      have hrough_le : 2 * (((GoldbachTypeI.q1n u : ℝ) + 4 * log (u : ℝ)) * log ((2 * u : ℕ) : ℝ)) ≤
          (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) := by
        have hq1n_le : (GoldbachTypeI.q1n u : ℝ) ≤ exp ((log (u : ℝ)) ^ (3 / 10 : ℝ)) :=
          Nat.floor_le (exp_pos _).le
        have h2u : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
        have hlt := (hX_r (u : ℝ) hu_ge_r).le
        have hmul := (div_le_iff₀ hupos).mp hlt
        rw [one_mul] at hmul
        rw [h2u, le_div_iff₀ (rpow_pos_of_pos hLpos _)]
        have hL2u_nn : 0 ≤ log (2 * (u : ℝ)) :=
          log_nonneg (by linarith [show (100 : ℝ) ≤ (u : ℝ) by exact_mod_cast hu100])
        have hstep : 2 * (((GoldbachTypeI.q1n u : ℝ) + 4 * log (u : ℝ)) * log (2 * (u : ℝ))) ≤
            2 * ((exp ((log (u : ℝ)) ^ (3 / 10 : ℝ)) + 4 * log (u : ℝ)) * log (2 * (u : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hL2u_nn) (by norm_num)
        exact (mul_le_mul_of_nonneg_right hstep (rpow_nonneg hLpos.le _)).trans hmul
      set Lsum : ℂ := ∑ n ∈ Ioc u (2 * u), (vonMangoldt n : ℂ) * F_J u k J z_c (n + 2)
      set Rsum : ℂ := ∑ n ∈ Ioc u (2 * u),
        ((vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n u) 2 n : ℝ) : ℂ) * F_J u k J z_c (n + 2)
      set Msum : ℂ := ∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m
      have hid : Lsum - Msum = (Lsum - Rsum) +
          (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum) -
          vaughanT2 u (fun n => F_J u k J z_c (n + 2)) +
          vaughanTypeII u (fun n => F_J u k J z_c (n + 2)) := by
        have hR : Rsum = vaughanT1 u (fun n => F_J u k J z_c (n + 2)) -
            vaughanT2 u (fun n => F_J u k J z_c (n + 2)) +
            vaughanTypeII u (fun n => F_J u k J z_c (n + 2)) := hdecomp
        rw [hR]; ring
      rw [hid]
      have htri1 := norm_add_le ((Lsum - Rsum) + (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum) -
        vaughanT2 u (fun n => F_J u k J z_c (n + 2))) (vaughanTypeII u (fun n => F_J u k J z_c (n + 2)))
      have htri2 := norm_sub_le ((Lsum - Rsum) + (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum))
        (vaughanT2 u (fun n => F_J u k J z_c (n + 2)))
      have htri3 := norm_add_le (Lsum - Rsum) (vaughanT1 u (fun n => F_J u k J z_c (n + 2)) - Msum)
      have h4eq : (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) + (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) +
          (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) + (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) =
          4 * (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ) := by ring
      linarith
    have hlhs_eq :
        (∑ n ∈ Ioc u (2 * u),
          if qhl u 2 k (n + 2) then
            (vonMangoldt n : ℂ) * z_c ^ cardFactors (n + 2)
          else 0) =
        ∑ J ∈ (range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
          ∑ n ∈ Ioc u (2 * u), (vonMangoldt n : ℂ) * F_J u k J z_c (n + 2) := by
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_sum, sum_F_J_eq_typical]
      split_ifs <;> simp
    have hrhs_eq :
        (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
          if qhl u 2 k m then
            (S0 (2 * m) : ℂ) * z_c ^ cardFactors m
          else 0) =
        ∑ J ∈ (range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
          ∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd, (S0 (2 * m) : ℂ) * F_J u k J z_c m := by
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [← mul_sum, sum_F_J_eq_typical]
      split_ifs <;> simp
    rw [hlhs_eq, hrhs_eq, ← sum_sub_distrib]
    have hcard_le : (((range (GoldbachTypeI.q6j u)).powersetCard (3 * k)).card : ℝ) ≤
        (log (u : ℝ)) ^ (2 : ℝ) := by
      rw [card_powersetCard, card_range]
      have h1 : ((GoldbachTypeI.q6j u).choose (3 * k) : ℝ) ≤ (GoldbachTypeI.q6j u : ℝ) ^ (3 * k) := by
        exact_mod_cast Nat.choose_le_pow (GoldbachTypeI.q6j u) (3 * k)
      have h2 : (GoldbachTypeI.q6j u : ℝ) ≤ log (log (u : ℝ)) := by
        unfold GoldbachTypeI.q6j
        have hfl := Nat.floor_le (by
          have hlog2 : 0 < log 2 := log_pos (by norm_num)
          positivity : 0 ≤ (1 / 10 : ℝ) * log (log (u : ℝ)) / log 2)
        have hdiv : (1 / 10 : ℝ) * log (log (u : ℝ)) / log 2 ≤ log (log (u : ℝ)) := by
          have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact hfl.trans hdiv
      have h3 := (hX_ch (u : ℝ) hu_ge_ch).le
      have h4 := (div_le_one (rpow_pos_of_pos hLpos (2 : ℝ))).mp h3
      exact h1.trans ((pow_le_pow_left₀ (cast_nonneg _) h2 (3 * k)).trans h4)
    calc ‖∑ J ∈ (range (GoldbachTypeI.q6j u)).powersetCard (3 * k), _‖
        ≤ ∑ J ∈ (range (GoldbachTypeI.q6j u)).powersetCard (3 * k),
            (4 * (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ)) :=
          (norm_sum_le _ _).trans (sum_le_sum hper_J)
      _ = (((range (GoldbachTypeI.q6j u)).powersetCard (3 * k)).card : ℝ) *
            (4 * (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (log (u : ℝ)) ^ (2 : ℝ) * (4 * (u : ℝ) / (log (u : ℝ)) ^ (10 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
          have hpow : (log (u : ℝ)) ^ (10 : ℝ) =
              (log (u : ℝ)) ^ (2 : ℝ) * (log (u : ℝ)) ^ (8 : ℝ) := by
            rw [← rpow_add hLpos]; norm_num
          rw [hpow]
          field_simp [(rpow_pos_of_pos hLpos (2 : ℝ)).ne', (rpow_pos_of_pos hLpos (8 : ℝ)).ne']
  let M : ℕ := Nat.ceil (2 * log ((2 * u + 2 : ℕ) : ℝ)) + 2
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hj'_lt : j' < M := by
    have hlog_le : log (u : ℝ) ≤ log ((2 * u + 2 : ℕ) : ℝ) :=
      log_le_log hupos (by exact_mod_cast (show u ≤ 2 * u + 2 by omega))
    have hlt : (j' : ℝ) < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_ofNat]
      have hceil := Nat.le_ceil (2 * log ((2 * u + 2 : ℕ) : ℝ))
      linarith
    exact_mod_cast hlt
  have hcf_lt : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * u + 2 → cardFactors m < M := by
    intro m hm1 hm2
    have h1 := cardFactors_le_log_div_log_two hm1
    have hlog2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
    have hlogm : log (m : ℝ) ≤ log ((2 * u + 2 : ℕ) : ℝ) :=
      log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hm2)
    have h2 : log (m : ℝ) / log 2 ≤ 2 * log ((2 * u + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [log_nonneg (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]
    have hlt : (cardFactors m : ℝ) < (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_ofNat]
      have hceil := Nat.le_ceil (2 * log ((2 * u + 2 : ℕ) : ℝ))
      linarith
    exact_mod_cast hlt
  have hfourier_diff :
      |(∑ n ∈ Ioc u (2 * u),
          if qhl u 2 k (n + 2) ∧ cardFactors (n + 2) = j' then
            vonMangoldt n else 0) -
        (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
          if qhl u 2 k m ∧ cardFactors m = j' then
            S0 (2 * m) else 0)| ≤
      4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
    let diff_r : ℕ → ℂ := fun r =>
      (∑ n ∈ Ioc u (2 * u),
          if qhl u 2 k (n + 2) then
            (vonMangoldt n : ℂ) * (fourierRoot M r) ^ cardFactors (n + 2)
          else 0) -
        (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
          if qhl u 2 k m then
            (S0 (2 * m) : ℂ) * (fourierRoot M r) ^ cardFactors m
          else 0)
    let D : ℂ := (M : ℂ)⁻¹ * ∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r
    have hD_eq : D =
        (((∑ n ∈ Ioc u (2 * u),
            if qhl u 2 k (n + 2) ∧ cardFactors (n + 2) = j' then
              vonMangoldt n else 0) -
          (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
            if qhl u 2 k m ∧ cardFactors m = j' then
              S0 (2 * m) else 0) : ℝ) : ℂ) := by
      dsimp only [D, diff_r]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, mul_sub, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
      congr 1
      · simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun n hn => ?_
        have hn2 : n + 2 ≤ 2 * u + 2 := by have := (mem_Ioc.mp hn).2; omega
        rw [← mul_sum]
        by_cases htyp : qhl u 2 k (n + 2)
        · simp_rw [ite_eq_left htyp]
          have hpull : (∑ r ∈ range M,
              (fourierRoot M r)⁻¹ ^ j' * ((vonMangoldt n : ℂ) *
                (fourierRoot M r) ^ cardFactors (n + 2))) =
              (vonMangoldt n : ℂ) *
                ∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' *
                  (fourierRoot M r) ^ cardFactors (n + 2) := by
            rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
          rw [hpull, ← mul_assoc, mul_comm ((M : ℂ)⁻¹), mul_assoc,
            fourier_cardFactors_indicator hM_pos hj'_lt (hcf_lt (n + 2) (by omega) hn2)]
          by_cases hj : cardFactors (n + 2) = j'
          · simp [htyp, hj]
          · simp [htyp, hj]
        · simp [htyp]
      · simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m hm => ?_
        have hmI := mem_Ioc.mp (mem_filter.mp hm).1
        rw [← mul_sum]
        by_cases htyp : qhl u 2 k m
        · simp_rw [ite_eq_left htyp]
          have hpull : (∑ r ∈ range M,
              (fourierRoot M r)⁻¹ ^ j' * ((S0 (2 * m) : ℂ) *
                (fourierRoot M r) ^ cardFactors m)) =
              (S0 (2 * m) : ℂ) *
                ∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' *
                  (fourierRoot M r) ^ cardFactors m := by
            rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
          rw [hpull, ← mul_assoc, mul_comm ((M : ℂ)⁻¹), mul_assoc,
            fourier_cardFactors_indicator hM_pos hj'_lt (hcf_lt m (by omega) hmI.2)]
          by_cases hj : cardFactors m = j'
          · simp [htyp, hj]
          · simp [htyp, hj]
        · simp [htyp]
    have hD_bd : ‖D‖ ≤ 4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
      dsimp only [D]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖ ≤
          (M : ℝ) * (4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ)) := by
        calc ‖∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖
            ≤ ∑ r ∈ range M, ‖(fourierRoot M r)⁻¹ ^ j' * diff_r r‖ := norm_sum_le _ _
          _ ≤ ∑ _r ∈ range M, (4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ)) := by
              refine sum_le_sum fun r _ => ?_
              rw [norm_mul, norm_pow, norm_inv, norm_fourierRoot, inv_one, one_pow, one_mul]
              exact hper_z (fourierRoot M r) (norm_fourierRoot M r).le
          _ = (M : ℝ) * (4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ)) := by
              rw [sum_const, card_range, nsmul_eq_mul]
      calc (M : ℝ)⁻¹ * ‖∑ r ∈ range M, (fourierRoot M r)⁻¹ ^ j' * diff_r r‖
          ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 4 * (u : ℝ) / (log (u : ℝ)) ^ (8 : ℝ) := by
            have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
            field_simp [hMposR.ne']
    rw [hD_eq, Complex.norm_real, Real.norm_eq_abs] at hD_bd
    exact hD_bd
  have hint_eq :
      (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter Odd,
        if qhl u 2 k m ∧ cardFactors m = j' then S0 (2 * m) else 0) =
      ∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter
        (fun m => Odd m ∧ qhl u 2 k m ∧ cardFactors m = j'),
        2 * C2 * rho m := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases ho : Odd m
    · by_cases hc : qhl u 2 k m ∧ cardFactors m = j'
      · simp [ho, hc, S0_two_mul_eq]
      · simp [ho, hc]
    · simp [ho]
  rw [hint_eq] at hfourier_diff
  have hprime_le :
      (∑ p ∈ (Ioc u (2 * u)).filter
        (fun p => Nat.Prime p ∧ qhl u 2 k (p + 2) ∧ cardFactors (p + 2) = j'),
        log (p : ℝ)) ≤
      ∑ n ∈ Ioc u (2 * u),
        if qhl u 2 k (n + 2) ∧ cardFactors (n + 2) = j' then
          vonMangoldt n else 0 := by
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    by_cases hp : Nat.Prime p
    · rw [vonMangoldt_apply_prime hp]
      by_cases h : qhl u 2 k (p + 2) ∧ cardFactors (p + 2) = j'
      · rw [ite_t ⟨hp, h⟩, ite_t h]
      · rw [ite_f (fun hp' => h hp'.2), ite_f h]
    · rw [ite_f (fun hp' => hp hp'.1)]
      split_ifs
      · exact vonMangoldt_nonneg
      · exact le_rfl
  have hint_le :
      (∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter
        (fun m => Odd m ∧ qhl u 2 k m ∧ cardFactors m = j'),
        2 * C2 * rho m) ≤
      ∑ m ∈ (Ioc (u + 2) (2 * u + 2)).filter
        (fun m => Odd m ∧ cardFactors m = j'), 2 * C2 * rho m :=
    sum_le_sum_of_subset_of_nonneg
      (fun m hm => by
        rcases mem_filter.mp hm with ⟨hm, ho, _, hc⟩
        exact mem_filter.mpr ⟨hm, ho, hc⟩)
      (fun m _ _ => mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (rho_nonneg m))
  linarith [(abs_le.mp hfourier_diff).2]

private lemma primeFactors_neg_two_gt_two :
    (Int.natAbs (-2 : ℤ)).primeFactors.filter (fun p => 2 < p) = ∅ := by
  ext p; simp only [mem_filter, notMem_empty, iff_false, not_and]
  intro hp hgt
  have := Nat.le_of_dvd (by decide : 0 < Int.natAbs (-2 : ℤ)) (Nat.dvd_of_mem_primeFactors hp)
  change p ≤ 2 at this
  omega

private lemma prod_factorization_eq_of_sub {d : ℕ} {P : Finset ℕ}
    (hd0 : d ≠ 0) (hsub : d.primeFactors ⊆ P) :
    d = ∏ p ∈ P, p ^ (d.factorization p) := by
  have h1 := (Nat.prod_factorization_pow_eq_self hd0).symm
  rw [Finsupp.prod, Nat.support_factorization] at h1
  conv_lhs => rw [h1]
  exact prod_subset hsub fun p _ hnot => by
    have h0 : d.factorization p = 0 := by
      by_contra hne
      exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
    rw [h0, pow_zero]

private def primeWt (z : ℝ) (p a : ℕ) : ℝ :=
  if a = 0 then 1 else ((p : ℝ) - 1) / ((p : ℝ) - 2) * (z / (p : ℝ)) ^ a

private lemma primeWt_zero (z : ℝ) (p : ℕ) : primeWt z p 0 = 1 := by
  unfold primeWt; exact ite_t rfl

private lemma primeWt_nonneg {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : 3 ≤ p) (a : ℕ) :
    0 ≤ primeWt z p a := by
  unfold primeWt
  split_ifs
  · norm_num
  · have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : 0 ≤ (p : ℝ) - 1 := by linarith
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity

private lemma local_euler_factor_three {p : ℕ} (hp : 5 ≤ p) (r : ℕ) :
    (∑ a ∈ range (r + 1), primeWt 3 p a) ≤
      exp (3 / (p : ℝ) + 50 / (p : ℝ) ^ 2) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hsplit :
      (∑ a ∈ range (r + 1), primeWt 3 p a) =
        1 + ((p : ℝ) - 1) / ((p : ℝ) - 2) * ∑ j ∈ range r, (3 / (p : ℝ)) ^ (j + 1) := by
    rw [sum_range_succ', primeWt_zero, mul_sum]
    have heq : (∑ j ∈ range r, primeWt 3 p (j + 1)) =
        ∑ j ∈ range r, ((p : ℝ) - 1) / ((p : ℝ) - 2) * (3 / (p : ℝ)) ^ (j + 1) :=
      sum_congr rfl fun j _ => by unfold primeWt; exact ite_f (Nat.succ_ne_zero j)
    rw [heq]; ring
  rw [hsplit]
  set q : ℝ := 3 / (p : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (by norm_num) hp_pos.le
  have hq_lt1 : q < 1 := (div_lt_one hp_pos).mpr (by linarith)
  have hgeom : (∑ j ∈ range r, q ^ (j + 1)) ≤ q / (1 - q) := by
    have h1 : ∑ j ∈ range r, q ^ (j + 1) = q * ∑ j ∈ range r, q ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by rw [pow_succ']
    rw [h1, geom_sum_eq hq_lt1.ne]
    have h1mq : 0 < 1 - q := by linarith
    rw [show (q ^ r - 1) / (q - 1) = (1 - q ^ r) / (1 - q) by
      field_simp [show q - 1 ≠ 0 by linarith, h1mq.ne']; ring]
    have hle1 := div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 r] : 1 - q ^ r ≤ 1) h1mq.le
    calc q * ((1 - q ^ r) / (1 - q)) ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hle1 hq0
      _ = q / (1 - q) := by ring
  have hfrac_le :
      ((p : ℝ) - 1) / ((p : ℝ) - 2) * (q / (1 - q)) ≤ 3 / (p : ℝ) + 50 / (p : ℝ) ^ 2 := by
    have hp3_pos : 0 < (p : ℝ) - 3 := by linarith
    rw [show q / (1 - q) = 3 / ((p : ℝ) - 3) by
          dsimp only [q]; field_simp [hp_pos.ne', hp3_pos.ne'],
        show 3 / (p : ℝ) + 50 / (p : ℝ) ^ 2 = (3 * (p : ℝ) + 50) / (p : ℝ) ^ 2 by
          field_simp [hp_pos.ne'],
        div_mul_div_comm, div_le_div_iff₀ (mul_pos hp2_pos hp3_pos) (sq_pos_of_pos hp_pos)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpR)
      (show 0 ≤ 38 * (p : ℝ) - 42 by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hgeom (div_nonneg (by linarith : 0 ≤ (p : ℝ) - 1) hp2_pos.le)
  linarith [Real.add_one_le_exp (3 / (p : ℝ) + 50 / (p : ℝ) ^ 2)]

private lemma tilted_block_sum_eq (Q : Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ)
    (hw0 : ∀ p ∈ Q, w p 0 = 1) :
    (∑ e ∈ Fintype.piFinset (fun _ : Q => range (r + 1)),
      (if ∃ p : Q, e p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q, w p.1 (e p)) =
      (1 + ∏ p ∈ Q, ∑ a ∈ range (r + 1), w p a) / 2 := by
  set B := Fintype.piFinset (fun _ : Q => range (r + 1))
  have hsplit :
      (∑ e ∈ B, (if ∃ p : Q, e p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q, w p.1 (e p)) =
        (1 / 2 : ℝ) * (∑ e ∈ B, ∏ p : Q, w p.1 (e p)) +
          (1 / 2 : ℝ) * (∑ e ∈ B, if ∀ p : Q, e p = 0 then ∏ p : Q, w p.1 (e p) else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hex : ∃ p : Q, e p ≠ 0
    · have hnot : ¬ ∀ p : Q, e p = 0 := fun hall => by rcases hex with ⟨p, hp⟩; exact hp (hall p)
      rw [ite_t hex, ite_f hnot]; ring
    · have hall : ∀ p : Q, e p = 0 := fun p => by by_contra hne; exact hex ⟨p, hne⟩
      rw [ite_f hex, ite_t hall]; ring
  rw [hsplit]
  have hfull : (∑ e ∈ B, ∏ p : Q, w p.1 (e p)) = ∏ p ∈ Q, ∑ a ∈ range (r + 1), w p a := by
    rw [(prod_univ_sum (t := fun _ : Q => range (r + 1))
      (f := fun p a => w p.1 a)).symm]
    exact prod_coe_sort Q (fun p => ∑ a ∈ range (r + 1), w p a)
  have hzero : (∑ e ∈ B, if ∀ p : Q, e p = 0 then ∏ p : Q, w p.1 (e p) else 0) = 1 := by
    let e0 : Q → ℕ := fun _ => 0
    have he0 : e0 ∈ B := Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (Nat.succ_pos r)
    rw [sum_eq_single e0]
    · rw [ite_t (fun _ => rfl)]; exact prod_eq_one fun p _ => hw0 p.1 p.2
    · intro e _ hene; exact ite_f fun hall => hene (funext hall)
    · exact fun hnot => absurd he0 hnot
  rw [hfull, hzero]; ring

private lemma tilted_multi_block_sum_eq (I : Finset ℕ) (Q : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (r : ℕ) :
    ∀ S : Finset ℕ,
      (∀ i ∈ I, Q i ⊆ S) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) →
      (∀ p ∈ S, w p 0 = 1) →
      (∑ e ∈ Fintype.piFinset (fun _ : S => range (r + 1)),
        (∏ i ∈ I, if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
          ∏ p : S, w p.1 (e p)) =
        (∏ p ∈ S \ I.biUnion Q, ∑ a ∈ range (r + 1), w p a) *
          ∏ i ∈ I, (1 + ∏ p ∈ Q i, ∑ a ∈ range (r + 1), w p a) / 2 := by
  induction I using Finset.induction_on with
  | empty =>
    intro S _ _ _
    simp only [prod_empty, one_mul, biUnion_empty, sdiff_empty, mul_one]
    rw [(prod_univ_sum (t := fun _ : S => range (r + 1))
      (f := fun p a => w p.1 a)).symm]
    exact prod_coe_sort S (fun p => ∑ a ∈ range (r + 1), w p a)
  | @insert i0 I' hi0 ih =>
    intro S hsub hdisj hw0
    have hQi0_sub : Q i0 ⊆ S := hsub i0 (mem_insert_self i0 I')
    set S' : Finset ℕ := S \ Q i0
    set B_S := Fintype.piFinset (fun _ : S => range (r + 1))
    set B_Q := Fintype.piFinset (fun _ : Q i0 => range (r + 1))
    set B_S' := Fintype.piFinset (fun _ : S' => range (r + 1))
    let splitFn : (S → ℕ) → (Q i0 → ℕ) × (S' → ℕ) :=
      fun e => (fun p => e ⟨p.1, hQi0_sub p.2⟩, fun p => e ⟨p.1, (mem_sdiff.mp p.2).1⟩)
    let joinFn : (Q i0 → ℕ) × (S' → ℕ) → (S → ℕ) := fun ef p =>
      if h : p.1 ∈ Q i0 then ef.1 ⟨p.1, h⟩ else ef.2 ⟨p.1, mem_sdiff.mpr ⟨p.2, h⟩⟩
    let f1 : (Q i0 → ℕ) → ℝ := fun e1 =>
      (if ∃ p : Q i0, e1 p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : Q i0, w p.1 (e1 p)
    let f2 : (S' → ℕ) → ℝ := fun e2 =>
      (∏ i ∈ I', if ∃ p : S', p.1 ∈ Q i ∧ e2 p ≠ 0 then (1 / 2 : ℝ) else 1) * ∏ p : S', w p.1 (e2 p)
    have hbij :
        (∑ e ∈ B_S,
          (∏ i ∈ insert i0 I', if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
            ∏ p : S, w p.1 (e p)) = ∑ ef ∈ B_Q ×ˢ B_S', f1 ef.1 * f2 ef.2 := by
      refine sum_nbij' splitFn joinFn ?_ ?_ ?_ ?_ ?_
      · intro e he
        rw [Fintype.mem_piFinset] at he
        exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun p => he ⟨p.1, hQi0_sub p.2⟩,
          Fintype.mem_piFinset.mpr fun p => he ⟨p.1, (mem_sdiff.mp p.2).1⟩⟩
      · intro ef hef
        rcases mem_product.mp hef with ⟨he1, he2⟩
        rw [Fintype.mem_piFinset] at he1 he2 ⊢
        intro p; dsimp only [joinFn]; split_ifs with hp
        · exact he1 ⟨p.1, hp⟩
        · exact he2 ⟨p.1, mem_sdiff.mpr ⟨p.2, hp⟩⟩
      · intro e _; funext p; dsimp only [splitFn, joinFn]; split_ifs <;> rfl
      · intro ef _
        ext p
        · dsimp only [splitFn, joinFn]; split_ifs with h; rfl; exact absurd p.2 h
        · dsimp only [splitFn, joinFn]; split_ifs with h
          exact absurd h (mem_sdiff.mp p.2).2; rfl
      · intro e _
        rw [prod_insert hi0]
        have hi0_iff : (∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0) ↔ ∃ p : Q i0, (splitFn e).1 p ≠ 0 :=
          ⟨fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, hpQ⟩, hne⟩, fun ⟨p, hne⟩ => ⟨⟨p.1, hQi0_sub p.2⟩, p.2, hne⟩⟩
        have hI'_prod :
            (∏ i ∈ I', if ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) =
              ∏ i ∈ I', if ∃ p : S', p.1 ∈ Q i ∧ (splitFn e).2 p ≠ 0 then (1 / 2 : ℝ) else 1 := by
          refine prod_congr rfl fun i hi => ?_
          have hdisj_i := hdisj i0 (mem_insert_self i0 I') i (mem_insert_of_mem hi)
            (fun heq => hi0 (heq ▸ hi))
          have hiff : (∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0) ↔ ∃ p : S', p.1 ∈ Q i ∧ (splitFn e).2 p ≠ 0 :=
            ⟨fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, mem_sdiff.mpr ⟨p.2, disjoint_right.mp hdisj_i hpQ⟩⟩,
              hpQ, hne⟩, fun ⟨p, hpQ, hne⟩ => ⟨⟨p.1, (mem_sdiff.mp p.2).1⟩, hpQ, hne⟩⟩
          by_cases hc : ∃ p : S, p.1 ∈ Q i ∧ e p ≠ 0
          · rw [ite_t hc, ite_t (hiff.mp hc)]
          · rw [ite_f hc, ite_f (mt hiff.mpr hc)]
        have hprod_w :
            (∏ p : S, w p.1 (e p)) =
              (∏ p : Q i0, w p.1 ((splitFn e).1 p)) * (∏ p : S', w p.1 ((splitFn e).2 p)) := by
          let f : ℕ → ℝ := fun x => if hx : x ∈ S then w x (e ⟨x, hx⟩) else 1
          have h1 : (∏ p : S, w p.1 (e p)) = ∏ x ∈ S, f x := by
            rw [← prod_coe_sort S f]
            refine prod_congr rfl fun p _ => ?_
            dsimp only [f]; split_ifs with h; rfl; exact absurd p.2 h
          have h2 : (∏ p : Q i0, w p.1 ((splitFn e).1 p)) = ∏ x ∈ Q i0, f x := by
            rw [← prod_coe_sort (Q i0) f]
            refine prod_congr rfl fun p _ => ?_
            dsimp only [f, splitFn]; split_ifs with h; rfl; exact absurd (hQi0_sub p.2) h
          have h3 : (∏ p : S', w p.1 ((splitFn e).2 p)) = ∏ x ∈ S', f x := by
            rw [← prod_coe_sort S' f]
            refine prod_congr rfl fun p _ => ?_
            dsimp only [f, splitFn]; split_ifs with h; rfl
            exact absurd (mem_sdiff.mp p.2).1 h
          rw [h1, h2, h3, ← prod_union disjoint_sdiff,
            union_sdiff_of_subset hQi0_sub]
        have hi0_eq :
            (if ∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) =
              if ∃ p : Q i0, (splitFn e).1 p ≠ 0 then (1 / 2 : ℝ) else 1 := by
          by_cases hc : ∃ p : S, p.1 ∈ Q i0 ∧ e p ≠ 0
          · rw [ite_t hc, ite_t (hi0_iff.mp hc)]
          · rw [ite_f hc, ite_f (mt hi0_iff.mpr hc)]
        dsimp only [f1, f2]; rw [hi0_eq, hI'_prod, hprod_w]; ring
    rw [hbij, sum_product, ← sum_mul_sum]
    have hQ_eval : (∑ e1 ∈ B_Q, f1 e1) = (1 + ∏ p ∈ Q i0, ∑ a ∈ range (r + 1), w p a) / 2 :=
      tilted_block_sum_eq (Q i0) w r (fun p hp => hw0 p (hQi0_sub hp))
    have hS'_sub : ∀ i ∈ I', Q i ⊆ S' := fun i hi p hp => mem_sdiff.mpr
      ⟨hsub i (mem_insert_of_mem hi) hp,
       disjoint_right.mp (hdisj i0 (mem_insert_self i0 I') i
         (mem_insert_of_mem hi) (fun heq => hi0 (heq ▸ hi))) hp⟩
    have hS'_eval : (∑ e2 ∈ B_S', f2 e2) =
        (∏ p ∈ S' \ I'.biUnion Q, ∑ a ∈ range (r + 1), w p a) *
          ∏ i ∈ I', (1 + ∏ p ∈ Q i, ∑ a ∈ range (r + 1), w p a) / 2 :=
      ih S' hS'_sub (fun i hi j hj =>
        hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
        (fun p hp => hw0 p (mem_sdiff.mp hp).1)
    have hsdiff_eq : S' \ I'.biUnion Q = S \ (insert i0 I').biUnion Q := by
      apply Finset.ext
      intro p
      simp only [S', Finset.mem_sdiff, mem_biUnion, mem_insert]
      constructor
      · rintro ⟨⟨hpS, hni0⟩, hnI'⟩
        refine ⟨hpS, ?_⟩
        rintro ⟨a, rfl | ha, hpa⟩
        · exact hni0 hpa
        · exact hnI' ⟨a, ha, hpa⟩
      · rintro ⟨hpS, hnot⟩
        exact ⟨⟨hpS, fun h => hnot ⟨i0, Or.inl rfl, h⟩⟩, fun ⟨a, ha, hpa⟩ => hnot ⟨a, Or.inr ha, hpa⟩⟩
    rw [hQ_eval, hS'_eval, hsdiff_eq, prod_insert hi0]; ring

set_option maxHeartbeats 4000000 in
private theorem atypical_rankin (k : ℕ) :
    ∃ u0 : ℕ, 16 ≤ u0 ∧ ∀ u r : ℕ, u0 ≤ u → ∀ D : Finset ℕ,
      (∀ d ∈ D, 1 ≤ d ∧ ¬ qhl u 2 k d ∧ cardFactors d ≤ r ∧
        ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ u) →
      (∑ d ∈ D, rho d / (d : ℝ) * (3 : ℝ) ^ cardFactors d) ≤
        (2 : ℝ) ^ (3 * k) * exp
          (62 + 3 * log (log (u : ℝ)) - log (log (u : ℝ)) / 80) := by
  obtain ⟨xRec, _, hRec⟩ :=
    GoldbachTypeI.q56 (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      GoldbachSubexp.grh_half
  let L0 : ℝ := exp 60
  let u0 : ℕ := max (max xRec 16) (Nat.ceil (exp L0) + 1)
  refine ⟨u0, le_trans (le_max_right xRec 16) (le_max_left _ _), fun u r hu D_atyp hD => ?_⟩
  have hu_rec : xRec ≤ u := le_trans (le_trans (le_max_left xRec 16) (le_max_left _ _)) hu
  have hu16 : 16 ≤ u := le_trans (le_trans (le_max_right xRec 16) (le_max_left _ _)) hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  set L : ℝ := log (u : ℝ)
  set L2 : ℝ := log L
  have hL_ge : L0 ≤ L := by
    have h1 : exp L0 ≤ (u : ℝ) := le_trans (Nat.le_ceil _) (by
      have := le_trans (le_max_right (max xRec 16) _) hu
      exact_mod_cast (show Nat.ceil (exp L0) ≤ u by omega))
    calc L0 = log (exp L0) := (log_exp L0).symm
      _ ≤ L := log_le_log (exp_pos L0) h1
  have hL2_ge60 : 60 ≤ L2 := by
    calc (60 : ℝ) = log L0 := (log_exp 60).symm
      _ ≤ L2 := log_le_log (exp_pos 60) hL_ge
  have hL_pos : 0 < L := (exp_pos 60).trans_le hL_ge
  have hL1 : 1 ≤ L := (by linarith [Real.add_one_le_exp (60:ℝ)] : 1 ≤ L0).trans hL_ge
  let z : ℝ := 3
  have hz_pos : 0 < z := by norm_num [z]
  set B : ℕ := GoldbachTypeI.q6j u
  set P_all : Finset ℕ := (Nat.primesLE u).filter (fun p : ℕ => 5 ≤ p)
  let Q : ℕ → Finset ℕ := fun i => GoldbachTypeI.q02 u 2 i
  have hP_ge3 : ∀ p ∈ P_all, 3 ≤ p := fun p hp => by
    have h2 : 5 ≤ p := (mem_filter.mp hp).2; omega
  have hQ_disj : ∀ i ∈ range B, ∀ j ∈ range B, i ≠ j → Disjoint (Q i) (Q j) :=
    fun _ _ _ _ hne => GoldbachTypeI.q3c (by omega) hne
  have hQ_ge5 : ∀ i ∈ range B, ∀ p ∈ Q i, 5 ≤ p := by
    intro i _ p hp
    have hlo := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hL2 : (2 : ℝ)^10 ≤ L := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
        (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) 10
      rw [← exp_nat_mul] at h
      exact h.trans ((exp_le_exp.mpr (by norm_num : ((10:ℕ):ℝ) * 1 ≤ 60)).trans hL_ge)
    have hq : (2:ℝ) ≤ GoldbachTypeI.q12 u i := by
      unfold GoldbachTypeI.q12
      rw [← rpow_natCast] at hL2
      have h := rpow_le_rpow (by positivity) hL2 (by norm_num : (0:ℝ)≤1/10)
      rw [← rpow_mul (by norm_num)] at h
      norm_num at h
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := i)]
    have hp0 : (4:ℝ) ≤ exp (GoldbachTypeI.q12 u i) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2)
        (show 2 ≤ exp 1 by linarith [exp_one_gt_d9]) 2
      rw [← exp_nat_mul] at h
      have h' : (4:ℝ) ≤ exp 2 := by norm_num at h ⊢; exact h
      exact h'.trans (exp_le_exp.mpr hq)
    have : 4 ≤ Nat.floor (exp (GoldbachTypeI.q12 u i)) := Nat.le_floor hp0
    omega
  have hQ_sub : ∀ i ∈ range B, Q i ⊆ P_all := by
    intro i hi p hp
    have hp5 := hQ_ge5 i hi p hp
    have hq1n_le_u : GoldbachTypeI.q1n u ≤ u := by
      unfold GoldbachTypeI.q1n
      refine Nat.floor_le_of_le ?_
      have hrpow : L ^ (3 / 10 : ℝ) ≤ L := by
        calc L ^ (3 / 10 : ℝ) ≤ L ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = L := rpow_one L
      exact le_trans (exp_le_exp.mpr hrpow) (exp_log hu_pos).le
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(GoldbachTypeI.q9q hu16 (mem_range.mp hi) hp).trans hq1n_le_u,
        GoldbachTypeI.q1z hp⟩, hp5⟩
  set B_all := Fintype.piFinset (fun _ : P_all => range (r + 1))
  let φ : ℕ → (P_all → ℕ) := fun d p => d.factorization p.1
  have hmaps : ∀ d ∈ D_atyp, φ d ∈ B_all := fun d hd => Fintype.mem_piFinset.mpr fun p => by
    have hcf := (hD d hd).2.2.1
    refine mem_range.mpr (Nat.lt_succ_of_le ?_)
    dsimp only [φ]
    by_cases hp_in : p.1 ∈ d.primeFactors
    · refine le_trans ?_ hcf
      rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      exact single_le_sum (f := fun q => d.factorization q) (fun _ _ => Nat.zero_le _) hp_in
    · have h0 : d.factorization p.1 = 0 := by
        by_contra hne
        exact hp_in (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
      omega
  have hpf_sub : ∀ d ∈ D_atyp, d.primeFactors ⊆ P_all := fun d hd p hp => by
    obtain ⟨hp5, hpu⟩ := (hD d hd).2.2.2 p hp
    exact mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpu, Nat.prime_of_mem_primeFactors hp⟩, hp5⟩
  have hinj : Set.InjOn φ D_atyp := fun d1 hd1 d2 hd2 heq => by
    rw [prod_factorization_eq_of_sub (by have := (hD d1 hd1).1; omega) (hpf_sub d1 hd1),
      prod_factorization_eq_of_sub (by have := (hD d2 hd2).1; omega) (hpf_sub d2 hd2)]
    refine prod_congr rfl fun p hp => ?_
    have hval := congr_fun heq ⟨p, hp⟩; dsimp only [φ] at hval; rw [hval]
  have hterm_le : ∀ d ∈ D_atyp,
      rho d / (d : ℝ) * z ^ cardFactors d ≤ (2 : ℝ) ^ (3 * k) *
        ((∏ i ∈ range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) *
          ∏ p : P_all, primeWt z p.1 (φ d p)) := by
    intro d hd
    rcases hD d hd with ⟨hd1, hnq, _, _⟩
    have hd0 : d ≠ 0 := by omega
    have hsub := hpf_sub d hd
    have hcard_lt : (GoldbachTypeI.q9h u 2 d).card < 3 * k := by unfold qhl at hnq; omega
    have h2pow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hcard_lt.le
    have hprod_half :
        (∏ i ∈ range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) =
          (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card := by
      have hiff : ∀ i ∈ range B,
          (∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0) ↔ i ∈ GoldbachTypeI.q9h u 2 d := fun i hi => by
        constructor
        · rintro ⟨p, hpQ, hne⟩
          have hp_in : p.1 ∈ d.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
          refine mem_filter.mpr ⟨hi, card_pos.mpr ?_⟩
          exact ⟨p.1, mem_filter.mpr ⟨hpQ, Nat.dvd_of_mem_primeFactors hp_in⟩⟩
        · intro hmem
          rcases mem_filter.mp hmem with ⟨_, hpos⟩
          rcases card_pos.mp hpos with ⟨p, hp⟩
          rcases mem_filter.mp hp with ⟨hpQ, hpd⟩
          have hp_in : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨GoldbachTypeI.q1z hpQ, hpd, hd0⟩
          exact ⟨⟨p, hQ_sub i hi hpQ⟩, hpQ,
            Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])⟩
      have h1 :
          (∏ i ∈ range B, if ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0 then (1 / 2 : ℝ) else 1) =
            ∏ i ∈ range B, if i ∈ GoldbachTypeI.q9h u 2 d then (1 / 2 : ℝ) else 1 := by
        refine prod_congr rfl fun i hi => ?_
        by_cases hc : ∃ p : P_all, p.1 ∈ Q i ∧ φ d p ≠ 0
        · rw [ite_t hc, ite_t ((hiff i hi).mp hc)]
        · rw [ite_f hc, ite_f (mt (hiff i hi).mpr hc)]
      rw [h1, ← prod_filter]
      have hfilt_eq : (range B).filter (fun i => i ∈ GoldbachTypeI.q9h u 2 d) =
          GoldbachTypeI.q9h u 2 d := by
        ext i; simp only [mem_filter, GoldbachTypeI.q9h]; tauto
      rw [hfilt_eq, prod_const]
    have hprod_wt : (∏ p : P_all, primeWt z p.1 (φ d p)) = rho d / (d : ℝ) * z ^ cardFactors d := by
      dsimp only [φ]
      rw [prod_coe_sort P_all (fun p => primeWt z p (d.factorization p))]
      have hsub_eq : (∏ p ∈ P_all, primeWt z p (d.factorization p)) =
          ∏ p ∈ d.primeFactors, primeWt z p (d.factorization p) := by
        symm; refine prod_subset hsub fun p _ hnot => ?_
        have h0 : d.factorization p = 0 := by
          by_contra hne
          exact hnot (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
        rw [h0, primeWt_zero]
      rw [hsub_eq]
      have hrho_eq : rho d = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        unfold rho; refine prod_congr ?_ fun _ _ => rfl
        ext p; simp only [mem_filter, and_iff_left_iff_imp]
        exact fun hp => by have := (mem_filter.mp (hsub hp)).2; omega
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p) := by
        have h := (Nat.prod_factorization_pow_eq_self hd0).symm
        rw [Finsupp.prod, Nat.support_factorization] at h
        conv_lhs => rw [h]
        push_cast; rfl
      have hz_pow : z ^ cardFactors d = ∏ p ∈ d.primeFactors, z ^ (d.factorization p) := by
        rw [cardFactors_eq_sum_factorization, Finsupp.sum,
          Nat.support_factorization, prod_pow_eq_pow_sum]
      rw [hrho_eq, hd_prod, hz_pow, div_mul_eq_mul_div, ← prod_mul_distrib,
        ← prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      unfold primeWt; rw [ite_f hne, div_pow]; ring
    rw [hprod_half, hprod_wt]
    calc
      rho d / (d : ℝ) * z ^ cardFactors d = 1 * (rho d / (d : ℝ) * z ^ cardFactors d) :=
        (one_mul _).symm
      _ ≤ ((2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card) *
          (rho d / (d : ℝ) * z ^ cardFactors d) :=
        mul_le_mul_of_nonneg_right h2pow_ge (mul_nonneg
          (div_nonneg (rho_nonneg d) (cast_nonneg d)) (pow_nonneg hz_pos.le _))
      _ = (2 : ℝ) ^ (3 * k) * ((1 / 2 : ℝ) ^ (GoldbachTypeI.q9h u 2 d).card *
          (rho d / (d : ℝ) * z ^ cardFactors d)) := mul_assoc _ _ _
  have hsum_euler :
      (∑ d ∈ D_atyp, rho d / (d : ℝ) * z ^ cardFactors d) ≤ (2 : ℝ) ^ (3 * k) *
        ((∏ p ∈ P_all \ (range B).biUnion Q, ∑ a ∈ range (r + 1), primeWt z p a) *
          ∏ i ∈ range B, (1 + ∏ p ∈ Q i, ∑ a ∈ range (r + 1), primeWt z p a) / 2) := by
    let G : (P_all → ℕ) → ℝ := fun e =>
      (∏ i ∈ range B, if ∃ p : P_all, p.1 ∈ Q i ∧ e p ≠ 0 then (1 / 2 : ℝ) else 1) *
        ∏ p : P_all, primeWt z p.1 (e p)
    have h1 : (∑ d ∈ D_atyp, rho d / (d : ℝ) * z ^ cardFactors d) ≤ (2 : ℝ) ^ (3 * k) * ∑ e ∈ B_all, G e := by
      calc
        ∑ d ∈ D_atyp, rho d / (d : ℝ) * z ^ cardFactors d ≤ ∑ d ∈ D_atyp, (2 : ℝ) ^ (3 * k) * G (φ d) :=
          sum_le_sum hterm_le
        _ = (2 : ℝ) ^ (3 * k) * ∑ e ∈ D_atyp.image φ, G e := by
            rw [← mul_sum, sum_image (f := G) (fun x hx y hy hxy => hinj hx hy hxy)]
        _ ≤ (2 : ℝ) ^ (3 * k) * ∑ e ∈ B_all, G e :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
              (image_subset_iff.mpr hmaps) fun e _ _ => mul_nonneg
                (prod_nonneg fun _ _ => by split_ifs <;> norm_num)
                (prod_nonneg fun p _ => primeWt_nonneg hz_pos.le (hP_ge3 p.1 p.2) _)) (by positivity)
    rwa [tilted_multi_block_sum_eq (range B) Q (primeWt z) r P_all hQ_sub hQ_disj
      (fun p _ => primeWt_zero z p)] at h1
  set P_rem : Finset ℕ := P_all \ (range B).biUnion Q
  let e (p : ℕ) : ℝ := 3 / (p : ℝ) + 50 / (p : ℝ) ^ 2
  have hlocal : ∀ A : Finset ℕ, A ⊆ P_all →
      (∏ p ∈ A, ∑ a ∈ range (r + 1), primeWt z p a) ≤ exp (∑ p ∈ A, e p) := by
    intro A hA
    rw [exp_sum]
    exact prod_le_prod₀
      (fun p hp => sum_nonneg fun a _ => primeWt_nonneg hz_pos.le (hP_ge3 p (hA hp)) a)
      (fun p hp => local_euler_factor_three (mem_filter.mp (hA hp)).2 r)
  have hrem := hlocal P_rem (fun p hp => (mem_sdiff.mp hp).1)
  have hblock : ∀ i ∈ range B,
      (1 + ∏ p ∈ Q i, ∑ a ∈ range (r + 1), primeWt z p a) / 2 ≤
        exp ((∑ p ∈ Q i, e p) - 1 / 10) := by
    intro i hi
    let T := ∑ p ∈ Q i, e p
    have hlo : (3 / 8 : ℝ) ≤ T := by
      have h := (hRec u 2 hu_rec (by norm_num) (by nlinarith : 2 ≤ u ^ 2)
        i (mem_range.mp hi)).1
      have hs : (∑ p ∈ Q i, 3 * (1 / (p : ℝ))) ≤ T := by
        refine sum_le_sum fun p hp => ?_
        dsimp only [e]
        rw [mul_one_div]
        exact le_add_of_nonneg_right (by positivity)
      rw [← mul_sum] at hs
      linarith
    have h₁ : (5 / 4 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp T]
    have h₂ : (9 / 10 : ℝ) ≤ exp (-(1 / 10 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (exp_pos T).le
    have h₄ := hlocal (Q i) (hQ_sub i hi)
    rw [sub_eq_add_neg, exp_add]
    change _ ≤ exp T * exp (-(1 / 10 : ℝ))
    linarith only [h₁, h₃, h₄]
  have hblock_nn : ∀ i ∈ range B,
      0 ≤ (1 + ∏ p ∈ Q i, ∑ a ∈ range (r + 1), primeWt z p a) / 2 := by
    intro i hi
    have := prod_nonneg (s := Q i) fun p hp =>
      sum_nonneg (s := range (r + 1)) fun a _ =>
        primeWt_nonneg hz_pos.le (hP_ge3 p (hQ_sub i hi hp)) a
    linarith
  have hprod := prod_le_prod₀ hblock_nn hblock
  have hexp_comb := mul_le_mul hrem hprod
    (prod_nonneg hblock_nn) (exp_nonneg _)
  rw [← exp_sum, ← exp_add] at hexp_comb
  have hs :
      (∑ p ∈ P_rem, e p) + ∑ i ∈ range B, ((∑ p ∈ Q i, e p) - 1 / 10) =
        (∑ p ∈ P_all, e p) - (B : ℝ) / 10 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_biUnion hQ_disj, ← add_sub_assoc, ← sum_union sdiff_disjoint,
      sdiff_union_of_subset (biUnion_subset.mpr hQ_sub)]
    ring
  rw [hs] at hexp_comb
  have hmertens : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ≤ L2 + 4 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
      (mertens_second_upper u (by omega))
  have hsq_le : ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Icc.mpr
      ⟨by have := hP_ge3 p hp; omega, Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩)
      fun _ _ _ => by positivity).trans (sum_inv_sq_Icc_le u)
  have hB_ge : L2 / 8 ≤ (B : ℝ) := by
    have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
    have hlog2_lt : log 2 < 7 / 10 := by linarith [log_two_lt_d9]
    have hfl : (1 / 10 : ℝ) * L2 / log 2 < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : L2 / 7 ≤ (1 / 10 : ℝ) * L2 / log 2 := by
      rw [div_le_div_iff₀ (by norm_num) hlog2_pos]; nlinarith
    linarith
  have he :
      (∑ p ∈ P_all, e p) - (B : ℝ) / 10 ≤ 62 + 3 * L2 - L2 / 80 := by
    have hs' : (∑ p ∈ P_all, e p) =
        3 * (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) + 50 * (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by dsimp only [e]; ring
    rw [hs']
    linarith
  exact hsum_euler.trans (mul_le_mul_of_nonneg_left
    (hexp_comb.trans (exp_le_exp.mpr he)) (by positivity))

private def poissonTerm (a : ℝ) (n : ℕ) : ℝ := a ^ n / (n.factorial : ℝ)

private lemma poissonTerm_succ (a : ℝ) (n : ℕ) :
    poissonTerm a (n + 1) * ((n + 1 : ℕ) : ℝ) = a * poissonTerm a n := by
  simp only [poissonTerm, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [show (n.factorial : ℝ) ≠ 0 by positivity,
    show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]

private lemma poissonTerm_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ poissonTerm a n :=
  div_nonneg (pow_nonneg ha _) (cast_nonneg _)

private lemma poisson_pair {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : (n : ℝ) ≤ a) :
    ∀ k : ℕ, k < n → poissonTerm a (n - 1 - k) ≤ poissonTerm a (n + k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Nat.sub_zero, Nat.add_zero]
    have hs := poissonTerm_succ a (n - 1)
    rw [show n - 1 + 1 = n by omega] at hs
    refine le_of_mul_le_mul_left ?_ ha
    rw [← hs]
    simpa only [mul_comm a] using mul_le_mul_of_nonneg_left hn (poissonTerm_nonneg ha.le n)
  | succ k ih =>
    intro hk
    have hm := ih (by omega)
    have hl := poissonTerm_succ a (n - 1 - (k + 1))
    rw [show n - 1 - (k + 1) + 1 = n - 1 - k by omega] at hl
    have hr := poissonTerm_succ a (n + k)
    have hprod : ((n - 1 - k : ℕ) : ℝ) * ((n + k + 1 : ℕ) : ℝ) ≤ a ^ 2 := by
      rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      have hs : (n : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) hn _
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    calc
      a ^ 2 * poissonTerm a (n - 1 - (k + 1)) =
          ((n - 1 - k : ℕ) : ℝ) * (a * poissonTerm a (n - 1 - k)) := by
        rw [show a ^ 2 * poissonTerm a (n - 1 - (k + 1)) =
          a * (a * poissonTerm a (n - 1 - (k + 1))) by ring, ← hl]
        ring
      _ ≤ ((n - 1 - k : ℕ) : ℝ) * (a * poissonTerm a (n + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ha.le) (cast_nonneg _)
      _ = (((n - 1 - k : ℕ) : ℝ) * ((n + k + 1 : ℕ) : ℝ)) *
          poissonTerm a (n + k + 1) := by rw [← hr]; ring
      _ ≤ a ^ 2 * poissonTerm a (n + (k + 1)) := by
        rw [← Nat.add_assoc]
        exact mul_le_mul_of_nonneg_right hprod (poissonTerm_nonneg ha.le _)

private lemma poisson_floor_sum {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ range (Nat.floor a), poissonTerm a i) ≤ exp a / 2 := by
  let n := Nat.floor a
  have hpair : (∑ k ∈ range n, poissonTerm a (n - 1 - k)) ≤
      ∑ k ∈ range n, poissonTerm a (n + k) :=
    sum_le_sum fun k hk => poisson_pair ha n (Nat.floor_le ha.le) k (mem_range.mp hk)
  rw [sum_range_reflect (poissonTerm a) n] at hpair
  have hsum := Real.sum_le_exp_of_nonneg ha.le (n + n)
  change (∑ i ∈ range (n + n), poissonTerm a i) ≤ _ at hsum
  rw [sum_range_add] at hsum
  have hsum' : (∑ i ∈ range n, poissonTerm a i) +
      (∑ k ∈ range n, poissonTerm a (n + k)) ≤ exp a := by
    simpa only [Nat.add_comm] using hsum
  change (∑ i ∈ range n, poissonTerm a i) ≤ _
  linarith

private lemma poisson_term_stirling {a : ℝ} (ha : 2 ≤ a) {i : ℕ} (hi : Nat.floor a ≤ i) :
    poissonTerm a i ≤ exp a / sqrt a := by
  have hapos : 0 < a := by linarith
  have hfloor := Nat.lt_floor_add_one a
  have hii : (Nat.floor a : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hipos : (0 : ℝ) < i := by linarith
  have hroot : sqrt a ≤ sqrt (2 * Real.pi * (i : ℝ)) := by
    apply sqrt_le_sqrt
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) hipos.le]
  have hfac : sqrt a * ((i : ℝ) / exp 1) ^ i ≤ (i.factorial : ℝ) :=
    (mul_le_mul_of_nonneg_right hroot (by positivity)).trans (Stirling.le_factorial_stirling i)
  have hratio : (a / (i : ℝ)) ^ i ≤ exp (a - i) := by
    have h := Real.add_one_le_exp (a / (i : ℝ) - 1)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ a / (i : ℝ))
      (show a / (i : ℝ) ≤ exp (a / (i : ℝ) - 1) by linarith) i
    rw [← exp_nat_mul, show (i : ℝ) * (a / (i : ℝ) - 1) = a - i by
      field_simp [hipos.ne']] at hpow
    exact hpow
  apply (le_div_iff₀ (sqrt_pos.2 hapos)).2
  calc
    poissonTerm a i * sqrt a =
        (sqrt a * a ^ i) / (i.factorial : ℝ) := by unfold poissonTerm; ring
    _ ≤ (sqrt a * a ^ i) / (sqrt a * ((i : ℝ) / exp 1) ^ i) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = (a / (i : ℝ)) ^ i * exp (i : ℝ) := by
      have he : a / ((i : ℝ) / exp 1) = (a / (i : ℝ)) * exp 1 := by field_simp
      rw [mul_div_mul_left _ _ (sqrt_pos.2 hapos).ne', ← div_pow, he,
        mul_pow, ← exp_nat_mul, mul_one]
    _ ≤ exp (a - i) * exp (i : ℝ) :=
      mul_le_mul_of_nonneg_right hratio (exp_nonneg _)
    _ = exp a := by rw [← exp_add, sub_add_cancel]

private lemma poisson_half_sum {a : ℝ} (ha : 2 ≤ a) {r : ℕ}
    (hr : (r : ℝ) + 1 ≤ Nat.floor a + (1 / 25 : ℝ) * sqrt a) :
    (∑ i ∈ range (r + 1), poissonTerm a i) ≤ (54 / 100 : ℝ) * exp a := by
  let n := Nat.floor a
  have hapos : 0 < a := by linarith
  have hlow := poisson_floor_sum hapos
  by_cases hnr : r + 1 ≤ n
  · have hh := sum_le_sum_of_subset_of_nonneg (range_mono hnr)
      (fun i _ _ => poissonTerm_nonneg hapos.le i)
    linarith [exp_nonneg a]
  · let m := r + 1 - n
    have heq : n + m = r + 1 := by dsimp only [m]; omega
    have hcount : (m : ℝ) ≤ (1 / 25 : ℝ) * sqrt a := by
      have h : (n : ℝ) + (m : ℝ) = (r : ℝ) + 1 := by exact_mod_cast heq
      change (r : ℝ) + 1 ≤ (n : ℝ) + _ at hr
      linarith
    have htop : (∑ i ∈ range m, poissonTerm a (n + i)) ≤
        (1 / 25 : ℝ) * exp a := by
      calc
        _ ≤ ∑ _i ∈ range m, exp a / sqrt a :=
          sum_le_sum fun i _ => poisson_term_stirling ha (by dsimp only [n]; omega)
        _ = (m : ℝ) * (exp a / sqrt a) := by
          rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ (1 / 25 : ℝ) * exp a := by
          have h := mul_le_mul_of_nonneg_right hcount (show 0 ≤ exp a / sqrt a by positivity)
          rwa [show 1 / 25 * sqrt a * (exp a / sqrt a) =
            (1 / 25 : ℝ) * exp a by field_simp [(sqrt_pos.2 hapos).ne']] at h
    rw [← heq, sum_range_add]
    have htop' : (∑ i ∈ range m, poissonTerm a (i + n)) ≤
        (1 / 25 : ℝ) * exp a := by simpa only [Nat.add_comm] using htop
    linarith

private lemma poisson_tail_sum {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    {s : Finset ℕ} {N : ℕ} (hs : s ⊆ range N)
    (hcut : ∀ i ∈ s, (i : ℝ) ≤ (1 - d) * a) :
    (∑ i ∈ s, poissonTerm a i) ≤ exp (a - d ^ 2 * a / 4) := by
  let t : ℝ := d / 2
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hneg : exp (-t) ≤ 1 - t + t ^ 2 := by
    calc
      exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
      _ ≤ 1 / (1 + t) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp t])
      _ ≤ 1 - t + t ^ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 1 + t)]
        nlinarith [pow_nonneg ht 3]
  have hpos : 0 ≤ a * exp (-t) := by positivity
  calc
    (∑ i ∈ s, poissonTerm a i) =
        ∑ i ∈ s, exp ((i : ℝ) * t) * poissonTerm (a * exp (-t)) i := by
      refine sum_congr rfl fun i _ => ?_
      rw [poissonTerm, poissonTerm, mul_pow, ← exp_nat_mul, ← mul_div_assoc, mul_left_comm,
        ← mul_assoc, mul_assoc (a ^ i), ← exp_add, show (i : ℝ) * t + i * -t = 0 by ring, exp_zero, mul_one]
    _ ≤ ∑ i ∈ s, exp (t * ((1 - d) * a)) * poissonTerm (a * exp (-t)) i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (by rw [mul_comm (i : ℝ) t]; exact mul_le_mul_of_nonneg_left (hcut i hi) ht))
        (poissonTerm_nonneg hpos _)
    _ ≤ exp (t * ((1 - d) * a)) * exp (a * exp (-t)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (fun i _ _ => poissonTerm_nonneg hpos i)).trans (Real.sum_le_exp_of_nonneg hpos _))
        (exp_nonneg _)
    _ ≤ exp (a - d ^ 2 * a / 4) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hneg ha
      dsimp only [t] at h ⊢
      linarith only [h, show d / 2 * ((1 - d) * a) + a * (1 - d / 2 + (d / 2) ^ 2) =
        a - d ^ 2 * a / 4 by ring]

private lemma least_prime_neg_two :
    sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ))} = 3 := by
  let S : Set ℕ := {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ))}
  have h3 : 3 ∈ S := ⟨by decide, by norm_num⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨3, h3⟩)
  change sInf S = 3
  refine le_antisymm (Nat.sInf_le h3) ?_
  change Nat.Prime (sInf S) ∧ ¬ (((sInf S : ℕ) : ℤ) ∣ (-2 : ℤ)) at hs
  by_contra h
  have h2 : sInf S = 2 := by have := hs.1.two_le; omega
  exact hs.2 (by rw [h2]; norm_num)

private lemma prime_at_least_five {p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    5 ≤ p := by
  have := hp.two_le
  by_contra h
  interval_cases p <;> norm_num at *

private lemma next_prime_neg_two :
    sInf {p : ℕ | Nat.Prime p ∧ 3 < p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ))} = 5 := by
  let S : Set ℕ := {p : ℕ | Nat.Prime p ∧ 3 < p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ))}
  have h5 : 5 ∈ S := ⟨by decide, by decide, by norm_num⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨5, h5⟩)
  change Nat.Prime (sInf S) ∧ 3 < sInf S ∧ ¬ (((sInf S : ℕ) : ℤ) ∣ (-2 : ℤ)) at hs
  change sInf S = 5
  exact le_antisymm (Nat.sInf_le h5)
    (prime_at_least_five hs.1 (by have := hs.2.1; omega) (by have := hs.2.1; omega))

private lemma prime_above_three_and_half :
    sInf {p : ℕ | Nat.Prime p ∧ (7 / 2 : ℝ) < (p : ℝ)} = 5 := by
  let S : Set ℕ := {p : ℕ | Nat.Prime p ∧ (7 / 2 : ℝ) < (p : ℝ)}
  have h5 : 5 ∈ S := ⟨by decide, by norm_num⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨5, h5⟩)
  change Nat.Prime (sInf S) ∧ (7 / 2 : ℝ) < ((sInf S : ℕ) : ℝ) at hs
  refine le_antisymm (Nat.sInf_le h5) (prime_at_least_five hs.1 ?_ ?_)
  · intro h; rw [h] at hs; norm_num at hs
  · intro h; rw [h] at hs; norm_num at hs

private lemma small_prime_divides_six {p : ℕ} (hp : Nat.Prime p) (h : (p : ℝ) ≤ 7 / 2) :
    (p : ℤ) ∣ (6 : ℤ) := by
  by_cases h2 : p = 2
  · subst p; norm_num
  by_cases h3 : p = 3
  · subst p; norm_num
  have h5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_at_least_five hp h2 h3
  linarith

private lemma prime_six_euler_condition {p : ℕ} (hp : Nat.Prime p) :
    (2 < p ∧ ¬ ((p : ℤ) ∣ (6 : ℤ))) ↔ 5 ≤ p := by
  constructor
  · rintro ⟨hp2, hp6⟩
    apply prime_at_least_five hp (by omega)
    intro h; subst p; exact hp6 (by norm_num)
  · intro h5
    refine ⟨by omega, ?_⟩
    intro hd
    have hd' : p ∣ 6 := by exact_mod_cast hd
    have h6 := Nat.le_of_dvd (by decide : 0 < 6) hd'
    interval_cases p <;> norm_num at *

private def factorSix (a : ℝ) (p : ℕ) : ℝ :=
  exp (a * log (1 - 1 / (p : ℝ))) *
    if 5 ≤ p then 1 + ((p : ℝ) - 1) * a / (((p : ℝ) - 2) * ((p : ℝ) - a)) else 1

private def productSix (a : ℝ) (y : ℕ) : ℝ :=
  ∏ p ∈ (range y).filter Nat.Prime, factorSix a p

private lemma exp_mul_log_three {p : ℕ} (hp : 2 ≤ p) :
    exp (3 * log (1 - 1 / (p : ℝ))) = (1 - 1 / (p : ℝ)) ^ 3 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpPos : (0 : ℝ) < (p : ℝ) := by linarith
  have h : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hpPos).2 (by linarith))
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log h]

private lemma factorSix_three_ge_one {p : ℕ} (hp : 5 ≤ p) : 1 ≤ factorSix 3 p := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp2 : 0 < (p : ℝ) - 2 := by linarith
  have hp3 : 0 < (p : ℝ) - 3 := by linarith
  rw [factorSix, ite_eq_left hp, exp_mul_log_three (by omega)]
  have heq : (1 - 1 / (p : ℝ)) ^ 3 *
        (1 + ((p : ℝ) - 1) * 3 / (((p : ℝ) - 2) * ((p : ℝ) - 3))) =
      ((p : ℝ) - 1) ^ 3 * ((p : ℝ) ^ 2 - 2 * p + 3) /
        ((p : ℝ) ^ 3 * ((p : ℝ) - 2) * ((p : ℝ) - 3)) := by
    field_simp [hp0.ne', hp2.ne', hp3.ne'] <;> ring
  rw [heq, le_div_iff₀ (by positivity), one_mul]
  nlinarith [pow_nonneg (sub_nonneg.mpr hpR) 3, sq_nonneg ((p : ℝ) - 5)]

private lemma productSix_three_ge {y : ℕ} (hy : 4 ≤ y) :
    (1 / 27 : ℝ) ≤ productSix 3 y := by
  let s : Finset ℕ := {2, 3}
  have hsub : s ⊆ (range y).filter Nat.Prime := by
    intro p hp
    have hp' : p = 2 ∨ p = 3 := by simpa [s] using hp
    rcases hp' with rfl | rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
  have h2 : factorSix 3 2 = 1 / 8 := by unfold factorSix; rw [exp_mul_log_three (by decide)]; norm_num
  have h3 : factorSix 3 3 = 8 / 27 := by unfold factorSix; rw [exp_mul_log_three (by decide)]; norm_num
  have hprod : (∏ p ∈ s, factorSix 3 p) = 1 / 27 := by simp [s, h2, h3]; norm_num
  rw [← hprod]
  change _ ≤ ∏ p ∈ (range y).filter Nat.Prime, factorSix 3 p
  apply prod_le_prod_of_subset_of_one_le₀ hsub
  · intro p hp
    by_cases hp5 : 5 ≤ p
    · exact zero_le_one.trans (factorSix_three_ge_one hp5)
    · rw [factorSix, ite_eq_right hp5, mul_one]
      exact exp_nonneg _
  · intro p hp hout
    apply factorSix_three_ge_one
    refine prime_at_least_five (mem_filter.mp hp).2 ?_ ?_
    · intro h; subst p; exact hout (by simp [s])
    · intro h; subst p; exact hout (by simp [s])

private def productWithoutThree (y : ℕ) : ℝ :=
  ∏ p ∈ (range y).filter (fun p => Nat.Prime p ∧ p ≠ 3),
    exp (3 * log (1 - 1 / (p : ℝ))) *
      if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ)) then
        1 + ((p : ℝ) - 1) * 3 / (((p : ℝ) - 2) * ((p : ℝ) - 3))
      else 1

private lemma productSix_three_split {y : ℕ} (hy : 4 ≤ y) :
    productSix 3 y = exp (3 * log (1 - 1 / (3 : ℝ))) * productWithoutThree y := by
  let s := (range y).filter (fun p => Nat.Prime p ∧ p ≠ 3)
  have hs : 3 ∉ s := by simp [s]
  have heq : (range y).filter Nat.Prime = insert 3 s := by
    ext p
    simp only [s, mem_filter, mem_insert]
    constructor
    · rintro ⟨hp, hprime⟩
      by_cases h : p = 3
      · exact Or.inl h
      · exact Or.inr ⟨hp, hprime, h⟩
    · rintro (rfl | ⟨hp, hprime, hne⟩)
      · exact ⟨mem_range.mpr (by omega), by decide⟩
      · exact ⟨hp, hprime⟩
  rw [productSix, heq, prod_insert hs]
  unfold factorSix productWithoutThree
  rw [ite_eq_right (by decide : ¬ (5 : ℕ) ≤ 3), mul_one]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hp' := (mem_filter.mp hp).2
  have hiff : (Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (-2 : ℤ))) ↔ 5 ≤ p := by
    refine ⟨fun h => prime_at_least_five h.1 (by have := h.2.1; omega) hp'.2, ?_⟩
    intro h5
    refine ⟨hp'.1, by omega, ?_⟩
    intro hd
    have hd' : (p : ℤ) ∣ (2 : ℤ) := by simpa using hd
    have hd'' : p ∣ 2 := by exact_mod_cast hd'
    have := Nat.le_of_dvd (by decide : 0 < 2) hd''
    omega
  simp only [hiff]


private def logLog (x : ℕ) : ℝ := log (log (x : ℝ))

private def sliceRank (x : ℕ) : ℕ :=
  Nat.ceil (3 * logLog (2 * x) + (1 / 100 : ℝ) * sqrt (logLog (2 * x)))

private lemma log_tendsto : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma logLog_tendsto : Tendsto logLog atTop atTop :=
  Real.tendsto_log_atTop.comp log_tendsto

private lemma logLog_div_log_tendsto :
    Tendsto (fun x : ℕ => logLog x / log (x : ℝ)) atTop (nhds 0) := by
  exact (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_tendsto).congr (fun _ => rfl)

private lemma rank_window :
    ∀ᶠ x : ℕ in atTop,
      let L := logLog x
      let L' := logLog (2*x)
      let r := sliceRank x
      2 ≤ x ∧ 1 ≤ r ∧ 2 ≤ 3 * L - 1 ∧
      (1 / 100 : ℝ) * sqrt L ≤ (r : ℝ) - 3 * L ∧
      (1 / 100 : ℝ) * sqrt L' ≤ (r : ℝ) - 3 * L' ∧
      (r : ℝ) ≤ (61 / 20 : ℝ) * L ∧ (r : ℝ) ≤ 4 * L' ∧
      ((r + 1 : ℕ) : ℝ) ≤ log (x : ℝ) ∧
      (r : ℝ) + 1 ≤ Nat.floor (3 * L - 1) + (1 / 25 : ℝ) * sqrt (3 * L - 1) ∧
      (3 : ℝ) ^ r ≤ log (x : ℝ) ^ (8 : ℕ) := by
  have he : ∀ᶠ x : ℕ in atTop, (1000000 : ℝ) ≤ logLog x :=
    logLog_tendsto.eventually (eventually_ge_atTop _)
  have hd : ∀ᶠ x : ℕ in atTop, logLog x / log (x : ℝ) < (1 / 5 : ℝ) :=
    logLog_div_log_tendsto.eventually (gt_mem_nhds (by norm_num))
  have hℓ : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ log (x : ℝ) :=
    log_tendsto.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2 : ℕ), he, hd, hℓ] with x hx hL hdiv hℓ
  let L := logLog x
  let L' := logLog (2*x)
  let r := sliceRank x
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hℓpos : 0 < log (x : ℝ) := by linarith
  have hlog2 : (0 : ℝ) ≤ log 2 := log_nonneg (by norm_num)
  have hlog2le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcast : ((2 * x : ℕ) : ℝ) = 2 * (x : ℝ) := by push_cast; rfl
  have hlogx2 : log ((2*x : ℕ) : ℝ) = log 2 + log (x : ℝ) := by
    rw [hcast, log_mul (by norm_num) hxR.ne']
  have hLL' : L ≤ L' := by
    change log (log (x : ℝ)) ≤ log (log ((2 * x : ℕ) : ℝ))
    rw [hlogx2]
    exact log_le_log hℓpos (by linarith)
  have hL' : L' ≤ L + 1 := by
    change log (log ((2*x : ℕ) : ℝ)) ≤ log (log (x : ℝ)) + 1
    rw [hlogx2]
    have hdiff : log (log 2 + log (x : ℝ)) - log (log (x : ℝ)) =
        log ((log 2 + log (x : ℝ)) / log (x : ℝ)) := by
      rw [log_div (by linarith : (log 2 + log (x : ℝ)) ≠ 0) hℓpos.ne']
    have h := log_le_sub_one_of_pos
      (show 0 < (log 2 + log (x : ℝ)) / log (x : ℝ) by positivity)
    have h' : (log 2 + log (x : ℝ)) / log (x : ℝ) ≤ 2 :=
      (div_le_iff₀ hℓpos).mpr (by linarith)
    linarith
  have hL0 : 0 ≤ L := by change (0 : ℝ) ≤ logLog x; linarith
  have hsL : 1000 ≤ sqrt L := by
    rw [le_sqrt (by norm_num) hL0]
    norm_num
    exact hL
  have hsLsq := sq_sqrt hL0
  have hscomp : sqrt L' ≤ sqrt L + 1 := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith
  have hrlo : 3 * L' + (1 / 100 : ℝ) * sqrt L' ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 3 * L' + (1 / 100 : ℝ) * sqrt L' + 1 :=
    Nat.ceil_lt_add_one (by linarith [sqrt_nonneg L'])
  have hfloor := Nat.lt_floor_add_one (3 * L - 1)
  have hsq' : sqrt L ≤ sqrt (3 * L - 1) :=
    sqrt_le_sqrt (by change 1000000 ≤ L at hL; linarith)
  have hrng : (r : ℝ) ≤ (61 / 20 : ℝ) * L := by
    nlinarith [mul_nonneg (show 0 ≤ sqrt L - 1000 by linarith) (sqrt_nonneg L)]
  have hr1 : 1 ≤ r := by
    have h : (1 : ℝ) ≤ (r : ℝ) := by change 1000000 ≤ L at hL; linarith [sqrt_nonneg L']
    exact_mod_cast h
  have hd' : 5 * L < log (x : ℝ) := by
    change L / log (x : ℝ) < (1 / 5 : ℝ) at hdiv
    have := (div_lt_iff₀ hℓpos).mp hdiv
    linarith
  refine ⟨hx, hr1, by linarith, ?_, by linarith, hrng, by linarith, ?_, ?_, ?_⟩
  · linarith [sqrt_le_sqrt hLL']
  · push_cast; linarith
  · change (r : ℝ) + 1 ≤ (Nat.floor (3 * L - 1) : ℝ) + (1 / 25 : ℝ) * sqrt (3 * L - 1)
    linarith
  · have h3log : log 3 ≤ 2 := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [← exp_log (by norm_num : (0 : ℝ) < 3), ← exp_nat_mul,
      ← exp_log hℓpos, ← exp_nat_mul]
    apply exp_le_exp.mpr
    change (r : ℝ) * log 3 ≤ ((8 : ℕ) : ℝ) * L
    have hmul := mul_le_mul_of_nonneg_left h3log (cast_nonneg (α := ℝ) r)
    norm_num
    linarith

private def stripThree (m : ℕ) : ℕ := m / 3 ^ m.factorization 3

private lemma stripThree_mul (m : ℕ) : 3 ^ m.factorization 3 * stripThree m = m :=
  Nat.ordProj_mul_ordCompl_eq_self m 3

private lemma stripThree_dvd (m : ℕ) : stripThree m ∣ m :=
  Nat.ordCompl_dvd m 3

private lemma stripThree_pos {m : ℕ} (hm : 0 < m) : 0 < stripThree m := by
  by_contra! h
  have he : stripThree m = 0 := by omega
  have ht := stripThree_mul m
  rw [he, mul_zero] at ht
  omega

private lemma stripThree_coprime {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    Nat.Coprime (stripThree m) 6 := by
  have htwo : ¬ 2 ∣ stripThree m := fun h =>
    Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (h.trans (stripThree_dvd m)))
  have hthree : ¬ 3 ∣ stripThree m := Nat.not_dvd_ordCompl Nat.prime_three hm.ne'
  rw [show (6 : ℕ) = 2*3 by decide, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr htwo).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr hthree).symm⟩

private lemma stripThree_cardFactors {m : ℕ} (hm : 0 < m) :
    cardFactors m = m.factorization 3 + cardFactors (stripThree m) := by
  conv_lhs => rw [← stripThree_mul m]
  rw [cardFactors_mul (pow_ne_zero _ (by decide)) (stripThree_pos hm).ne',
    cardFactors_pow, cardFactors_apply_prime Nat.prime_three, mul_one]

private def mSix (X : ℝ) : ℝ := log (log X) - 1 / 3

private def countSix (X : ℝ) (i : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 (Nat.floor X),
    if Nat.Coprime n 6 ∧ cardFactors n = i + 1 then rho n else 0

private def mainSix (X : ℝ) (i : ℕ) : ℝ :=
  X / log X * poissonTerm (mSix X) i

private lemma even_six : Even (6 : ℤ) := ⟨3, by norm_num⟩

private lemma primeFactors_six_filtered :
    (Int.natAbs (6 : ℤ)).primeFactors.filter (fun p => 2 < p) = {3} := by
  ext p; simp only [mem_filter, mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hpp, hd, _⟩, hp2⟩
    change p ∣ 6 at hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p <;> norm_num at *
  · rintro rfl; exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩

private lemma sb_six : kc_sb 6 = 1 / 3 := by
  rw [kc_sb, primeFactors_six_filtered, sum_singleton]
  norm_num

private lemma ofReal_productSix (a : ℝ) (y : ℕ) :
    (productSix a y : ℂ) = kc_GpartC false 6 (a : ℂ) y := by
  rw [← ofReal_Gpart_eq_kc_GpartC]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h := prime_six_euler_condition (mem_filter.mp hp).2
  unfold factorSix
  simp only [h, even_six, ite_eq_left, Bool.false_eq_true, ite_false, ite_self]

private lemma coeff_six_bound :
    ∃ A > (0 : ℝ), ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ i : ℕ, (i : ℝ) ≤ (31 / 8 : ℝ) * mSix X →
      ∃ Q : ℝ, Tendsto (productSix ((i : ℝ) / mSix X)) atTop (nhds Q) ∧
        |countSix X i - mainSix X i *
          (exp ((1 / 3 : ℝ) * ((i : ℝ) / mSix X)) * Q /
              Gamma (1 + (i : ℝ) / mSix X))| ≤
            A * mainSix X i * ((i : ℝ) + 1) / (mSix X) ^ 2 := by
  obtain ⟨A, hA, X0, h⟩ := Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff
    (7 / 2) (by norm_num)
  refine ⟨A, hA, max 3 X0, fun X hX i hi => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have habs : (Int.natAbs (6 : ℤ) : ℝ) ≤ X ^ 2 := by norm_num; nlinarith
  have hdiv : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 7 / 2 → (p : ℤ) ∣ (6 : ℤ) :=
    fun _ hp hpR => small_prime_divides_six hp hpR
  have h6 := (h X ((le_max_right _ _).trans hX) 6 (by norm_num) habs).1
  have hi' :
      (i : ℝ) ≤ (((7 / 2 : ℝ) + ((7 / 2 : ℝ) + ((sInf
        {p : ℕ | Nat.Prime p ∧ (7 / 2 : ℝ) < (p : ℝ)} : ℕ) : ℝ)) / 2) / 2) *
        (log (log X) - kc_sb 6) := by
    rw [prime_above_three_and_half, sb_six]
    norm_num
    exact hi
  obtain ⟨Q, hQ, hbd⟩ := h6 i hi' hdiv
  refine ⟨Q, ?_, ?_⟩
  · refine hQ.congr (fun y => ?_)
    apply prod_congr rfl
    intro p hp
    unfold factorSix
    simp only [prime_six_euler_condition (mem_filter.mp hp).2, even_six, ite_eq_left, ite_self,
      primeFactors_six_filtered, sum_singleton, mSix]
    norm_num
  · have hev : ∀ n : ℕ, Even ((6 : ℤ) * (n : ℤ)) :=
      fun n => ⟨3 * (n : ℤ), by ring⟩
    have hs : (∑ n ∈ Icc 1 (Nat.floor X),
        if cardFactors n = i + 1 then
          if Nat.Coprime n 6 ∧ Even ((6 : ℤ) * (n : ℤ)) then rho n else 0
        else 0) = countSix X i := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : Nat.Coprime n 6 <;> by_cases hc : cardFactors n = i + 1 <;>
        simp [hn, hc, hev n]
    simp only [even_six, ite_eq_left, add_zero, primeFactors_six_filtered, sum_singleton] at hbd
    change |(∑ n ∈ Icc 1 (Nat.floor X), if cardFactors n = i + 1 then
      if Nat.Coprime n 6 ∧ Even ((6 : ℤ) * (n : ℤ)) then rho n else 0 else 0) - _| ≤ _ at hbd
    rw [hs] at hbd
    norm_num at hbd
    simpa only [mainSix, poissonTerm, mSix, mul_div_assoc] using hbd

private lemma normalize_six :
    ∃ (Q F : ℝ → ℝ) (K : ℝ), 1 ≤ K ∧ ContinuousAt F 3 ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 17 / 4 →
        Tendsto (productSix a) atTop (nhds (Q a)) ∧
          F a = exp ((1 / 3 : ℝ) * a) * Q a / Gamma (1 + a) ∧ |F a| ≤ K) := by
  obtain ⟨K, hK, hb⟩ := kc_euler_analytic_and_bounded (7 / 2) (by norm_num) false
  obtain ⟨G, hG, hDiff, hbd⟩ := hb 6 (by norm_num)
    (fun _ _ hp hpR => small_prime_divides_six hp hpR)
  have hrad : kc_rad (7 / 2) false = 17 / 4 := by
    unfold kc_rad kc_pR
    simp only [Bool.false_eq_true, ite_false, prime_above_three_and_half]
    norm_num
  have hopen : kc_openRad (7 / 2) false = 5 := by
    simp only [kc_openRad, kc_pR, Bool.false_eq_true, ite_false,
      prime_above_three_and_half]
    norm_num
  let H : ℂ → ℂ := fun z => Complex.exp (z * (kc_sb 6 : ℂ)) *
    G z / Complex.Gamma (1 + z)
  let Q : ℝ → ℝ := fun a => (G (a : ℂ)).re
  let F : ℝ → ℝ := fun a => (H (a : ℂ)).re
  have hball : ∀ a : ℝ, 0 ≤ a → a ≤ 17 / 4 →
      (a : ℂ) ∈ Metric.ball (0 : ℂ) (kc_openRad (7 / 2) false) := by
    intro a ha hA
    rw [mem_ball_zero_iff, hopen, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    linarith
  have h3 := hball 3 (by norm_num) (by norm_num)
  have hC : ContinuousAt H ((3 : ℝ) : ℂ) :=
    (hDiff.continuousOn _ h3).continuousAt (Metric.isOpen_ball.mem_nhds h3)
  refine ⟨Q, F, K, hK,
    Complex.continuous_re.continuousAt.comp (hC.comp Complex.continuous_ofReal.continuousAt), ?_⟩
  intro a ha hA
  have ht := hG (a : ℂ) (hball a ha hA)
  have hT : Tendsto (productSix a) atTop (nhds (Q a)) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr fun y => ?_
    simp only [Function.comp_apply, ← ofReal_productSix, Complex.ofReal_re]
  have hGreal : ((Q a : ℝ) : ℂ) = G (a : ℂ) := by
    have hTc := Complex.continuous_ofReal.continuousAt.tendsto.comp hT
    exact tendsto_nhds_unique (hTc.congr (ofReal_productSix a)) ht
  have hFcast : (((exp ((1 / 3 : ℝ) * a) * Q a / Gamma (1 + a)) : ℝ) : ℂ) =
      H (a : ℂ) := by
    unfold H
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
      hGreal, sb_six, Complex.ofReal_div, Complex.ofReal_one]
    rw [← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_one]
    congr 3 <;> ring
  have hpow : ‖(a : ℂ)‖ ≤ kc_rad (7 / 2) false := by
    rw [hrad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact hA
  refine ⟨hT, ?_, (Complex.abs_re_le_norm _).trans (hbd _ hpow)⟩
  rw [show F a = (H (a : ℂ)).re by rfl, ← hFcast, Complex.ofReal_re]


private lemma stripThree_slice {m r : ℕ} (hm : 0 < m) (ho : Odd m)
    (hc : cardFactors m = r + 1) (hbig : 3 ^ (r + 1) < m) :
    m.factorization 3 ≤ r ∧ 1 < stripThree m ∧
      Nat.Coprime (stripThree m) 6 ∧ cardFactors (stripThree m) = r - m.factorization 3 + 1 := by
  have h := stripThree_cardFactors hm
  have hpos : 0 < cardFactors (stripThree m) := by
    apply cardFactors_pos_iff_one_lt.2
    by_contra! hle
    have heq : stripThree m = 1 := by have := stripThree_pos hm; omega
    have hadd : m.factorization 3 = r + 1 := by rw [heq, cardFactors_one] at h; omega
    have ht := stripThree_mul m
    rw [heq, mul_one, hadd] at ht
    omega
  exact ⟨by omega, cardFactors_pos_iff_one_lt.mp hpos, stripThree_coprime hm ho, by omega⟩

private lemma rho_stripThree_le (m : ℕ) (hm : 0 < m) : rho m ≤ 2 * rho (stripThree m) := by
  by_cases hh : m.factorization 3 = 0
  · have heq := stripThree_mul m
    rw [hh, pow_zero, one_mul] at heq
    conv_lhs => rw [← heq]
    linarith [rho_nonneg (stripThree m)]
  · have h :=
      rho_mul_prime_pow_eq_of_not_dvd (d := stripThree m) (q := 3) (a := m.factorization 3)
        (stripThree_pos hm) Nat.prime_three (by decide) (by omega)
        (Nat.not_dvd_ordCompl Nat.prime_three hm.ne')
    rw [stripThree_mul] at h
    rw [h]
    norm_num

private def dividedCut (x h : ℕ) (c : ℝ) : ℝ := (c * (x : ℝ) + 2) / (3 : ℝ) ^ h

private lemma countSix_diff (i : ℕ) {Y X : ℝ} (hYX : Y ≤ X) :
    (∑ n ∈ (Ioc (Nat.floor Y) (Nat.floor X)).filter
      (fun n => Nat.Coprime n 6 ∧ cardFactors n = i + 1), rho n) =
      countSix X i - countSix Y i := by
  let f : ℕ → ℝ := fun n => if Nat.Coprime n 6 ∧ cardFactors n = i + 1 then rho n else 0
  have hm := Nat.floor_mono hYX
  have hdis : Disjoint (Icc 1 (Nat.floor Y)) (Ioc (Nat.floor Y) (Nat.floor X)) :=
    disjoint_left.mpr fun n hn hm => (not_lt_of_ge (mem_Icc.mp hn).2) (mem_Ioc.mp hm).1
  have hun : Icc 1 (Nat.floor Y) ∪ Ioc (Nat.floor Y) (Nat.floor X) =
      Icc 1 (Nat.floor X) := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  rw [sum_filter]
  change (∑ n ∈ Ioc (Nat.floor Y) (Nat.floor X), f n) =
    (∑ n ∈ Icc 1 (Nat.floor X), f n) - ∑ n ∈ Icc 1 (Nat.floor Y), f n
  rw [← hun, sum_union hdis, add_sub_cancel_left]

private lemma integer_dyadic_le_slices {x r : ℕ} (hpure : 3 ^ (r + 1) ≤ x + 2) :
    (∑ m ∈ (Ioc (x + 2) (2 * x + 2)).filter
      (fun m => Odd m ∧ cardFactors m = r + 1), 2 * C2 * rho m) ≤
      4 * C2 * ∑ h ∈ range (r + 1),
        (countSix (dividedCut x h 2) (r - h) - countSix (dividedCut x h 1) (r - h)) := by
  let S := (Ioc (x + 2) (2 * x + 2)).filter
    (fun m => Odd m ∧ cardFactors m = r + 1)
  let F : ℕ → Finset ℕ := fun h =>
    (Ioc (Nat.floor (dividedCut x h 1)) (Nat.floor (dividedCut x h 2))).filter
      (fun n => Nat.Coprime n 6 ∧ cardFactors n = r - h + 1)
  let T := (range (r + 1)).sigma F
  let f : ℕ → Sigma (fun _ : ℕ => ℕ) := fun m => ⟨m.factorization 3, stripThree m⟩
  have hmem : ∀ m ∈ S, f m ∈ T := by
    intro m hm
    obtain ⟨hm, ho, hc⟩ := mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    obtain ⟨hh, hn, hcop, hncf⟩ := stripThree_slice hm0 ho hc (hpure.trans_lt hlo)
    change ⟨m.factorization 3, stripThree m⟩ ∈ (range (r + 1)).sigma F
    rw [mem_sigma]
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le hh), mem_filter.mpr ⟨?_, hcop, hncf⟩⟩
    have heq : (3 : ℝ) ^ m.factorization 3 * (stripThree m : ℝ) = (m : ℝ) := by
      exact_mod_cast stripThree_mul m
    have hp : 0 < (3 : ℝ) ^ m.factorization 3 := by positivity
    have hLo : dividedCut x (m.factorization 3) 1 < (stripThree m : ℝ) := by
      unfold dividedCut
      rw [div_lt_iff₀ hp, mul_comm (stripThree m : ℝ), heq, one_mul]
      exact_mod_cast hlo
    have hHi : (stripThree m : ℝ) ≤ dividedCut x (m.factorization 3) 2 := by
      unfold dividedCut
      rw [le_div_iff₀ hp, mul_comm (stripThree m : ℝ), heq]
      exact_mod_cast hhi
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor hHi⟩
    have hnn : 0 ≤ dividedCut x (m.factorization 3) 1 := by unfold dividedCut; positivity
    exact_mod_cast (Nat.floor_le hnn).trans_lt hLo
  have hinj : Set.InjOn f S := by
    intro m _ n _ h
    have hfst := congrArg Sigma.fst h
    have hsnd := congrArg (fun a : Sigma (fun _ : ℕ => ℕ) => a.2) h
    change m.factorization 3 = n.factorization 3 at hfst
    change stripThree m = stripThree n at hsnd
    rw [← stripThree_mul m, hfst, hsnd, stripThree_mul n]
  have hsub : S.image f ⊆ T := image_subset_iff.mpr hmem
  have hw : (∑ m ∈ S, 2 * C2 * rho m) ≤ ∑ a ∈ S.image f, 4 * C2 * rho a.2 := by
    rw [sum_image (fun m hm n hn h => hinj hm hn h)]
    refine sum_le_sum fun m hm => ?_
    have hpos : 0 < m := by
      have := (mem_Ioc.mp (mem_filter.mp hm).1).1
      omega
    change 2 * C2 * rho m ≤ 4 * C2 * rho (stripThree m)
    have hu := mul_le_mul_of_nonneg_left (rho_stripThree_le m hpos)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) C2_pos.le)
    exact hu.trans_eq (by ring)
  refine hw.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ =>
    mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (rho_nonneg a.2))).trans_eq ?_)
  change (∑ a ∈ (range (r + 1)).sigma F, 4 * C2 * rho a.2) = _
  rw [← mul_sum, sum_sigma]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  exact countSix_diff (r - h) (by unfold dividedCut; gcongr; linarith [cast_nonneg (α := ℝ) x])

private lemma poissonTerm_scale_three (m : ℝ) (r h : ℕ) (hh : h ≤ r) :
    ((3 : ℝ) ^ h)⁻¹ * poissonTerm m (r - h) =
      ((3 : ℝ) ^ r)⁻¹ * poissonTerm (3 * m) (r - h) := by
  unfold poissonTerm
  rw [mul_pow]
  have heq : (3 : ℝ) ^ r = (3 : ℝ) ^ h * (3 : ℝ) ^ (r - h) := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  rw [heq]
  field_simp

private def sliceMain (x h i : ℕ) (c : ℝ) : ℝ :=
  c * (x : ℝ) / ((3 : ℝ) ^ h * log (x : ℝ)) * poissonTerm (logLog x - 1 / 3) i

private lemma poissonTerm_compare {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (i : ℕ) :
    poissonTerm a i ≤ exp ((i : ℝ) * ((a - b) / b)) * poissonTerm b i := by
  have he := Real.add_one_le_exp ((a - b) / b)
  have h : a / b ≤ exp ((a - b) / b) := by
    rw [show (a - b) / b + 1 = a / b by field_simp; ring] at he
    exact he
  have h' : a ≤ exp ((a - b) / b) * b := (div_le_iff₀ hb).mp h
  have hp := pow_le_pow_left₀ ha h' i
  unfold poissonTerm
  rw [mul_pow, ← exp_nat_mul] at hp
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hp (cast_nonneg _)

private lemma eventually_divided_cut (X0 : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ h i : ℕ, (h : ℝ) ≤ 4 * logLog x → (i : ℝ) ≤ 4 * logLog x →
      ∀ c : ℝ, 1 ≤ c → c ≤ 2 →
      let Z := dividedCut x h c
      X0 ≤ Z ∧
      |mSix Z - (logLog x - 1 / 3)| ≤ 1 / 1000 ∧
      (995 / 1000 : ℝ) * sliceMain x h i c ≤ mainSix Z i ∧
      mainSix Z i ≤ (1005 / 1000 : ℝ) * sliceMain x h i c := by
  have hlim : Tendsto (fun x : ℕ => exp (160 * (logLog x / log (x : ℝ))))
      atTop (nhds 1) := by
    have h := (logLog_div_log_tendsto.const_mul (160 : ℝ)).rexp
    simpa only [mul_zero, exp_zero] using h
  have hE : ∀ᶠ x : ℕ in atTop,
      exp (160 * (logLog x / log (x : ℝ))) ≤ 1001 / 1000 :=
    hlim.eventually (Iic_mem_nhds (by norm_num))
  have hbound : ∀ᶠ x : ℕ in atTop, logLog x / log (x : ℝ) < 1 / 20000 :=
    logLog_div_log_tendsto.eventually (gt_mem_nhds (by norm_num))
  have hlog : ∀ᶠ x : ℕ in atTop, max 1 (2 * log (max 1 X0)) ≤ log (x : ℝ) :=
    log_tendsto.eventually (eventually_ge_atTop _)
  have hL : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ logLog x :=
    logLog_tendsto.eventually (eventually_ge_atTop _)
  filter_upwards [hE, hbound, hlog, hL, eventually_ge_atTop (2000 : ℕ)] with x hE hb hl hL hx
  intro h i hh hi c hc hc2
  let L := logLog x
  let ℓ := log (x : ℝ)
  let m := L - 1 / 3
  let Z := dividedCut x h c
  let B := c * (x : ℝ) / (3 : ℝ) ^ h
  have hxR : (2000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hl
  have hℓpos : 0 < ℓ := by linarith
  have h3 : 0 < (3 : ℝ) ^ h := by positivity
  have hZpos : 0 < Z := by unfold Z dividedCut; positivity
  have hBpos : 0 < B := by unfold B; positivity
  have hbase0 : B ≤ Z := by
    unfold B Z dividedCut
    exact div_le_div_of_nonneg_right (by linarith) h3.le
  have hbase1 : Z ≤ (1001 / 1000 : ℝ) * B := by
    unfold B Z dividedCut
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h3.le
    have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ (x : ℝ) by linarith)
    linarith
  have hcap : (1 : ℝ) * x ≤ c * x := mul_le_mul_of_nonneg_right hc (cast_nonneg _)
  have hnum : (x : ℝ) ≤ c * (x : ℝ) + 2 := by linarith
  have hnum' : c * (x : ℝ) + 2 ≤ 3 * (x : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hc2 (cast_nonneg (α := ℝ) x)]
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have h3log : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h3log0 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hzlog : log Z = log (c * (x : ℝ) + 2) - (h : ℝ) * log 3 := by
    unfold Z dividedCut
    rw [log_div (by positivity) h3.ne', log_pow]
  have hzlo : ℓ - 10 * L ≤ log Z := by
    rw [hzlog]
    have h1 := log_le_log hxpos hnum
    have h2 := mul_le_mul_of_nonneg_left h3log (cast_nonneg (α := ℝ) h)
    change (h : ℝ) ≤ 4 * L at hh
    linarith
  have hzhi : log Z ≤ ℓ + 10 * L := by
    rw [hzlog]
    have h1 := log_le_log (lt_of_lt_of_le hxpos hnum) hnum'
    rw [log_mul (by norm_num) hxpos.ne'] at h1
    change 2 ≤ L at hL
    linarith [mul_nonneg (cast_nonneg (α := ℝ) h) h3log0]
  have hsmall : 20 * L / ℓ ≤ 1 / 1000 := by
    have h := (div_lt_iff₀ hℓpos).mp hb
    change L < (1 / 20000 : ℝ) * ℓ at h
    exact (div_le_iff₀ hℓpos).mpr (by linarith)
  have hsmall' := (div_le_iff₀ hℓpos).mp hsmall
  have hzlo' : (999 / 1000 : ℝ) * ℓ ≤ log Z := by linarith
  have hzhi' : log Z ≤ (1001 / 1000 : ℝ) * ℓ := by linarith
  have hzlogPos : 0 < log Z := lt_of_lt_of_le (by positivity) hzlo'
  have hZm : X0 ≤ Z := by
    refine (le_max_right 1 X0).trans ((log_le_log_iff (by positivity) hZpos).mp ?_)
    have h := (le_max_right 1 (2 * log (max 1 X0))).trans hl
    linarith
  have hzhalf : ℓ / 2 ≤ log Z := by linarith
  have hdiff : |mSix Z - m| ≤ 20 * L / ℓ := by
    change |log (log Z) - 1/3 - (log ℓ - 1/3)| ≤ _
    rw [show log (log Z) - 1 / 3 - (log (log (x : ℝ)) - 1 / 3) =
        log (log Z) - log ℓ by ring]
    apply abs_le.mpr
    constructor
    · have hRat : 0 < ℓ / log Z := div_pos hℓpos hzlogPos
      have h1 := log_le_sub_one_of_pos hRat
      rw [log_div hℓpos.ne' hzlogPos.ne'] at h1
      have h2 : ℓ / log Z - 1 ≤ 20 * L / ℓ := by
        rw [div_sub_one hzlogPos.ne', div_le_div_iff₀ hzlogPos hℓpos]
        have h3 := mul_le_mul_of_nonneg_right (show ℓ - log Z ≤ 10 * L by linarith) hℓpos.le
        have h4 := mul_le_mul_of_nonneg_left hzhalf
          (show 0 ≤ 20 * L by change 2 ≤ L at hL; linarith)
        linarith only [h3, h4, show 10 * L * ℓ = 20 * L * (ℓ / 2) by ring]
      change -(20 * L / ℓ) ≤ _
      linarith
    · have hRat : 0 < log Z / ℓ := div_pos hzlogPos hℓpos
      have h1 := log_le_sub_one_of_pos hRat
      rw [log_div hzlogPos.ne' hℓpos.ne', div_sub_one hℓpos.ne'] at h1
      have h2 : (log Z - ℓ) / ℓ ≤ 20 * L / ℓ :=
        div_le_div_of_nonneg_right (by change 2 ≤ L at hL; linarith) hℓpos.le
      change _ ≤ 20 * L / ℓ
      linarith
  have hdiff' := abs_le.mp (hdiff.trans hsmall)
  have hm : L / 2 ≤ m := by change 2 ≤ L at hL; dsimp only [m]; linarith
  have hmZ : L / 2 ≤ mSix Z := by change 2 ≤ L at hL; dsimp only [m] at hdiff'; linarith [hdiff'.1]
  have hmPos : 0 < m := by change 2 ≤ L at hL; linarith
  have hmZpos : 0 < mSix Z := by change 2 ≤ L at hL; linarith
  have ht {a b : ℝ} (hA : 0 ≤ a) (hB : 0 < b) (hB' : L / 2 ≤ b)
      (hD : a - b ≤ 20 * L / ℓ) :
      poissonTerm a i ≤ (1001 / 1000 : ℝ) * poissonTerm b i := by
    have hk : (i : ℝ) / b ≤ 8 := (div_le_iff₀ hB).mpr (by change (i : ℝ) ≤ 4 * L at hi; linarith)
    have he : (i : ℝ) * ((a - b) / b) ≤ 160 * (L / ℓ) := by
      calc
        _ = ((i : ℝ) / b) * (a - b) := by ring
        _ ≤ ((i : ℝ) / b) * (20 * L / ℓ) := mul_le_mul_of_nonneg_left hD (by positivity)
        _ ≤ 8 * (20 * L / ℓ) := mul_le_mul_of_nonneg_right hk (by change 2 ≤ L at hL; positivity)
        _ = _ := by ring
    exact (poissonTerm_compare hA hB i).trans
      (mul_le_mul_of_nonneg_right ((exp_le_exp.mpr he).trans hE)
        (poissonTerm_nonneg hB.le i))
  have htop := ht hmZpos.le hmPos hm (abs_le.mp hdiff).2
  have hbottom := ht hmPos.le hmZpos hmZ (by linarith [(abs_le.mp hdiff).1])
  have hVup : Z / log Z ≤ (1003 / 1000 : ℝ) * (B / ℓ) := calc
    _ ≤ ((1001 / 1000 : ℝ) * B) / ((999 / 1000 : ℝ) * ℓ) :=
      (div_le_div_of_nonneg_right hbase1 hzlogPos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hzlo')
    _ = (1001 / 999 : ℝ) * (B / ℓ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hVlo : B / ℓ ≤ (1001 / 1000 : ℝ) * (Z / log Z) := calc
    _ ≤ Z / ℓ := div_le_div_of_nonneg_right hbase0 hℓpos.le
    _ ≤ Z / (log Z / (1001 / 1000 : ℝ)) :=
      div_le_div_of_nonneg_left hZpos.le (by positivity) ((div_le_iff₀ (by norm_num)).mpr
        (by linarith))
    _ = _ := by ring
  have hs : sliceMain x h i c = B / ℓ * poissonTerm m i := by unfold sliceMain B m L ℓ; ring
  change X0 ≤ Z ∧ |mSix Z - m| ≤ 1 / 1000 ∧ _ ∧ _
  rw [hs]
  refine ⟨hZm, hdiff.trans hsmall, ?_, ?_⟩
  · have h := mul_le_mul hVlo hbottom (poissonTerm_nonneg hmPos.le i) (by positivity)
    change (995 / 1000 : ℝ) * (B / ℓ * poissonTerm m i) ≤
      Z / log Z * poissonTerm (mSix Z) i
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 995 / 1000 by norm_num)
    nlinarith only [h', show 0 ≤ Z / log Z * poissonTerm (mSix Z) i by
      exact mul_nonneg (by positivity) (poissonTerm_nonneg hmZpos.le i)]
  · change Z / log Z * poissonTerm (mSix Z) i ≤
      (1005 / 1000 : ℝ) * (B / ℓ * poissonTerm m i)
    have h := mul_le_mul hVup htop (poissonTerm_nonneg hmZpos.le i) (by positivity)
    nlinarith only [h, show 0 ≤ B / ℓ * poissonTerm m i by
      exact mul_nonneg (by positivity) (poissonTerm_nonneg hmPos.le i)]


private def atypicalPrimes (x k r : ℕ) : Finset ℕ :=
  (Ioc x (2 * x)).filter (fun p =>
    Nat.Prime p ∧ ¬ qhl x 2 k (p + 2) ∧ cardFactors (p + 2) = r + 1)

private def slicePairs (x k r h : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2 * x + 3)) ×ˢ (range (2 * x + 3))).filter (fun a =>
    1 ≤ a.1 ∧ ¬ qhl x 2 k a.1 ∧ Nat.Prime a.2 ∧
    cardFactors a.1 = r - h ∧ Nat.Coprime a.1 6 ∧
    (∀ p ∈ a.1.primeFactors, p ≤ a.2) ∧
    (3 : ℝ) ^ h * (a.1 : ℝ) * (a.2 : ℝ) ≤ (2 * x + 2 : ℕ) ∧
    Nat.Prime (Int.toNat ((-2 : ℤ) + (3 : ℤ) ^ h * (a.1 : ℤ) * (a.2 : ℤ))))

private lemma atypical_card_le_slices {x k r : ℕ} (hx : 2 ≤ x)
    (hpure : 3 ^ (r + 1) ≤ x + 2) :
    (atypicalPrimes x k r).card ≤ ∑ h ∈ range (r + 1), (slicePairs x k r h).card := by
  let T := (range (r + 1)).sigma (slicePairs x k r)
  let h (p : ℕ) := (p+2).factorization 3
  let n (p : ℕ) := stripThree (p+2)
  let q (p : ℕ) := (n p).primeFactors.sup id
  let d (p : ℕ) := n p / q p
  let f : ℕ → Sigma (fun _ : ℕ => ℕ × ℕ) := fun p => ⟨h p, d p, q p⟩
  have props : ∀ p ∈ atypicalPrimes x k r,
      h p ≤ r ∧ Nat.Prime (q p) ∧ d p * q p = n p ∧ 1 ≤ d p ∧
        Nat.Coprime (d p) 6 ∧ cardFactors (d p) = r - h p ∧
        (∀ a ∈ (d p).primeFactors, a ≤ q p) ∧
        3 ^ h p * d p * q p = p + 2 := by
    intro p hp
    obtain ⟨hI, hpr, _, hcf⟩ := mem_filter.mp hp
    have hpLo := (mem_Ioc.mp hI).1
    have ho : Odd (p + 2) := by
      obtain ⟨m, heq⟩ := hpr.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    obtain ⟨hh, hn1, hcop, hncf⟩ := stripThree_slice (by omega) ho hcf (by omega : 3 ^ (r+1) < p+2)
    have hqmem : q p ∈ (n p).primeFactors := by
      have hne : (n p).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hn1
      obtain ⟨a, ha, ha'⟩ := sup_mem_of_nonempty (f := id) hne
      change a = q p at ha'
      exact ha' ▸ ha
    have hqpr : Nat.Prime (q p) := Nat.prime_of_mem_primeFactors hqmem
    have hdq : d p * q p = n p := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqmem)
    have hdp : 1 ≤ d p := by
      by_contra! h0
      have heq : d p = 0 := by omega
      rw [heq, zero_mul] at hdq
      change 1 < n p at hn1
      omega
    have hdvd : d p ∣ n p := ⟨q p, hdq.symm⟩
    have hdCF : cardFactors (d p) = r - h p := by
      change cardFactors (n p) = r - h p + 1 at hncf
      rw [← hdq, cardFactors_mul (by omega : d p ≠ 0) hqpr.ne_zero,
        cardFactors_apply_prime hqpr] at hncf
      omega
    refine ⟨hh, hqpr, hdq, hdp, Nat.Coprime.of_dvd_left hdvd hcop, hdCF, ?_, ?_⟩
    · intro a ha
      have had : a ∣ n p := (Nat.dvd_of_mem_primeFactors ha).trans hdvd
      have haN : a ∈ (n p).primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors ha, had, by change 1 < n p at hn1; omega⟩
      exact le_sup (f := id) haN
    · rw [Nat.mul_assoc, hdq]
      exact stripThree_mul (p + 2)
  have hmaps : Set.MapsTo f (atypicalPrimes x k r) T := by
    intro p hp
    obtain ⟨hpI, hpPr, hpA, _⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hh, hq, hdq, hd, hcop, hcf, hle, hmul⟩ := props p hp
    have hpHi := (mem_Ioc.mp hpI).2
    have hdvd : d p ∣ p + 2 := (show d p ∣ n p from ⟨q p, hdq.symm⟩).trans (stripThree_dvd _)
    have hqvd : q p ∣ p + 2 := (show q p ∣ n p from
      ⟨d p, by rw [mul_comm, hdq]⟩).trans (stripThree_dvd _)
    have hdHi := Nat.le_of_dvd (by omega : 0 < p + 2) hdvd
    have hqHi := Nat.le_of_dvd (by omega : 0 < p + 2) hqvd
    have hmulR : (3 : ℝ) ^ h p * (d p : ℝ) * (q p : ℝ) = ((p + 2 : ℕ) : ℝ) := by exact_mod_cast hmul
    have hmulZ : (3 : ℤ) ^ h p * (d p : ℤ) * (q p : ℤ) = ((p + 2 : ℕ) : ℤ) := by exact_mod_cast hmul
    have ht : Int.toNat ((-2 : ℤ) + (3 : ℤ) ^ h p * (d p : ℤ) * (q p : ℤ)) = p := by
      rw [hmulZ]
      push_cast
      rw [show (-2 : ℤ) + ((p : ℤ) + 2) = (p : ℤ) by ring, Int.toNat_natCast]
    change ⟨h p, (d p,q p)⟩ ∈ T
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh), ?_⟩
    change (d p,q p) ∈ slicePairs x k r (h p)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      hd, not_qhl_of_dvd hdvd hpA, hq, hcf, hcop, hle, ?_, ?_⟩
    · rw [hmulR]
      exact_mod_cast (show p + 2 ≤ 2 * x + 2 by omega)
    · rw [ht]; exact hpPr
  have hinj : Set.InjOn f (atypicalPrimes x k r) := by
    intro p hp p' hp' hf
    have hh := congrArg Sigma.fst hf
    have hd := congrArg (fun a : Sigma (fun _ : ℕ => ℕ × ℕ) => a.2.1) hf
    have hq := congrArg (fun a : Sigma (fun _ : ℕ => ℕ × ℕ) => a.2.2) hf
    change h p = h p' at hh
    change d p = d p' at hd
    change q p = q p' at hq
    have h1 := (props p hp).2.2.2.2.2.2.2
    have h2 := (props p' hp').2.2.2.2.2.2.2
    rw [hh, hd, hq, h2] at h1
    omega
  have hcard := card_le_card_of_injOn f hmaps hinj
  exact hcard.trans_eq (card_sigma _ _)


private def modelScale (x r : ℕ) : ℝ :=
  (x : ℝ) * log (x : ℝ) ^ 2 / (3 : ℝ) ^ r

private def sliceDivisors (x k i : ℕ) : Finset ℕ :=
  (range (Nat.floor ((x : ℝ) ^ (i : ℝ)) + 1)).filter
    (fun d => 1 ≤ d ∧ ¬ qhl x 2 k d ∧ cardFactors d = i ∧
      (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)) ∧ Nat.Coprime d 6)

private def sliceMi (x k i : ℕ) : ℝ := ∑ d ∈ sliceDivisors x k i, rho d / (d : ℝ)

private lemma sum_sliceMi {x k r : ℕ} {M : ℝ}
    (h : ∀ D : Finset ℕ, (∀ d ∈ D, 1 ≤ d ∧ ¬ qhl x 2 k d ∧
      cardFactors d ≤ r ∧ ∀ p ∈ d.primeFactors, 5 ≤ p ∧ p ≤ x) →
      (∑ d ∈ D, rho d / (d : ℝ) * (3 : ℝ)^cardFactors d) ≤ M) :
    (∑ h ∈ range (r + 1), (3 : ℝ) ^ (r - h) * sliceMi x k (r - h)) ≤ M := by
  let D := (range (r + 1)).biUnion (fun h => sliceDivisors x k (r - h))
  have hdis : ∀ a ∈ range (r+1), ∀ b ∈ range (r+1), a ≠ b →
      Disjoint (sliceDivisors x k (r-a)) (sliceDivisors x k (r-b)) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro d hda hdb
    have ha' := (mem_filter.mp hda).2.2.2.1
    have hb' := (mem_filter.mp hdb).2.2.2.1
    have := mem_range.mp ha
    have := mem_range.mp hb
    omega
  have hs := h D (by
    intro d hd
    obtain ⟨a, ha, hda⟩ := mem_biUnion.mp hd
    obtain ⟨_, hd1, hbad, hc, hp, hcop⟩ := mem_filter.mp hda
    refine ⟨hd1, hbad, by omega, fun p hpm => ⟨?_, by exact_mod_cast hp p hpm⟩⟩
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hco := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hpm) hcop
    refine prime_at_least_five hpp ?_ ?_
    · intro he; rw [he] at hco; exact (by decide : ¬ Nat.Coprime 2 6) hco
    · intro he; rw [he] at hco; exact (by decide : ¬ Nat.Coprime 3 6) hco)
  refine le_trans (le_of_eq ?_) hs
  unfold D
  rw [sum_biUnion hdis]
  refine sum_congr rfl fun a ha => ?_
  rw [sliceMi, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [(mem_filter.mp hd).2.2.2.1, mul_comm]

set_option maxHeartbeats 1600000 in
private lemma sieve_slice_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ X0 : ℝ, ∀ x r h : ℕ,
      2 ≤ x → X0 ≤ (x : ℝ) → 2 ≤ logLog x →
      (r : ℝ) ≤ (61 / 20 : ℝ) * logLog x → h ≤ r →
      ∀ k : ℕ, ∀ u : ℝ, 2 ≤ u → u ≤ sqrt (log (x : ℝ)) →
      ((slicePairs x k r h).card : ℝ) ≤
        2 * ((2 * x + 2 : ℕ) : ℝ) / ((3 : ℝ) ^ h * log (x : ℝ) ^ 2) *
          (40 * C2 * u ^ 2 * sliceMi x k (r - h) +
            7 * K * u ^ 2 * exp (-u) * poissonTerm (logLog x - 1 / 3) (r - h)) := by
  have heven : Even (-2 : ℤ) := ⟨-1, by norm_num⟩
  have h := Conjectures.Goldbach.KcOmegaSliceSieve (-2) 4 (7 / 2) (by norm_num) heven (by norm_num)
  simp only [least_prime_neg_two, next_prime_neg_two, Nat.cast_ofNat] at h
  obtain ⟨K, hK, X0, hS⟩ := h (by norm_num) (by norm_num)
  refine ⟨K, hK, X0, ?_⟩
  intro x r a hx hX0 hL hr ha k u hu0 hu1
  let X1 : ℝ := ((2*x+2 : ℕ) : ℝ)
  let i := r - a
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have ha' : (a : ℝ) ≤ 4 * logLog x + 1 := by
    linarith [show (a : ℝ) ≤ (r : ℝ) by exact_mod_cast ha]
  have hi' : (i : ℝ) ≤ (17 / 4 : ℝ) * (logLog x - 1 / 3) := by
    linarith [show (i : ℝ) ≤ (r : ℝ) by exact_mod_cast Nat.sub_le r a]
  have hX1lo : (x : ℝ) ^ ((3 : ℝ) / 4) ≤ X1 := by
    calc
      _ ≤ (x : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ X1 := by rw [rpow_one]; dsimp only [X1]; push_cast; linarith
  have hX1hi : X1 ≤ 3 * (x : ℝ) := by unfold X1; push_cast; linarith
  have hraw := hS (x : ℝ) hX0
  simp only [prime_above_three_and_half, primeFactors_neg_two_gt_two, sum_empty,
    prod_empty, sub_zero, mul_one] at hraw
  simp only [show (Int.natAbs (-2 : ℤ)) * 3 = 6 by decide, Nat.cast_ofNat] at hraw
  have hbb := (hraw a i ha' (by norm_num; exact hi')
    X1 hX1lo hX1hi u hu0 (by rwa [← sqrt_eq_rpow] )).1
      (fun d => ¬ qhl x 2 k d)
  have hcount : ((slicePairs x k r a).card : ℝ) =
      ∑ d ∈ range (Nat.floor X1 + 1), ∑ q ∈ range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ ¬ qhl x 2 k d ∧ Nat.Prime q ∧ cardFactors d = i ∧ Nat.Coprime d 6 ∧
          (∀ p ∈ d.primeFactors, p ≤ q) ∧ (3 : ℝ)^a * (d : ℝ) * (q : ℝ) ≤ X1 ∧
          Nat.Prime (Int.toNat ((-2 : ℤ) + (3 : ℤ)^a * (d : ℤ) * (q : ℤ)))
        then (1 : ℝ) else 0 := by
    rw [show Nat.floor X1 + 1 = 2*x+3 by unfold X1; rw [Nat.floor_natCast]]
    rw [show ((slicePairs x k r a).card : ℝ) = ∑ _ ∈ slicePairs x k r a, (1 : ℝ) by
      rw [sum_const, nsmul_eq_mul, mul_one]]
    unfold slicePairs
    rw [sum_filter, sum_product]
  have hMi : (∑ d ∈ range (Nat.floor ((x : ℝ) ^ (i : ℝ)) + 1),
      if 1 ≤ d ∧ ¬ qhl x 2 k d ∧ cardFactors d = i ∧
        (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)) then
        (if Nat.Coprime d 6 then rho d else 0) / (d : ℝ)
      else 0) = sliceMi x k i := by
    unfold sliceMi sliceDivisors
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    let P := 1 ≤ d ∧ ¬ qhl x 2 k d ∧ cardFactors d = i ∧
      ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)
    have hP : (1 ≤ d ∧ ¬ qhl x 2 k d ∧ cardFactors d = i ∧
        (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)) ∧ Nat.Coprime d 6) ↔ P ∧ Nat.Coprime d 6 := by
      unfold P; tauto
    simp only [hP]
    change (if P then (if Nat.Coprime d 6 then rho d else 0) / (d : ℝ) else 0) = _
    by_cases hP' : P
    · rw [ite_eq_left hP']
      by_cases hc : Nat.Coprime d 6
      · rw [ite_eq_left hc, ite_eq_left ⟨hP',hc⟩]
      · rw [ite_eq_right hc, zero_div, ite_eq_right (fun hh => hc hh.2)]
    · rw [ite_eq_right hP', ite_eq_right (fun hh => hP' hh.1)]
  have hbb' : ((slicePairs x k r a).card : ℝ) ≤
      (if a = 0 then (1:ℝ) else (3-1)/(3-2)) * X1 / ((3:ℝ)^a * log (x:ℝ)^2) *
        (20*(2*C2)*u^2*sliceMi x k i + 7*K*u^2*exp (-u)*poissonTerm (logLog x-1/3) i) := by
    rw [hcount, ← hMi]
    unfold poissonTerm
    convert hbb using 1
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> rfl
    · congr 3
      exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have hw : (if a = 0 then (1 : ℝ) else (3-1)/(3-2)) ≤ 2 := by split_ifs <;> norm_num
  have hMi_nn : 0 ≤ sliceMi x k i :=
    sum_nonneg fun d _ => div_nonneg (rho_nonneg d) (cast_nonneg d)
  have hC := C2_pos
  have hK0 := zero_le_one.trans hK
  have hT := poissonTerm_nonneg (show 0 ≤ logLog x - 1/3 by linarith) i
  have hc := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (show 0 ≤ X1 by positivity)) (show 0 ≤ (3:ℝ)^a*log (x:ℝ)^2 by positivity)
  rw [show 20*(2*C2)=40*C2 by ring] at hbb'
  exact hbb'.trans (mul_le_mul_of_nonneg_right hc (by positivity))

private lemma eventually_pure_power_free :
    ∀ᶠ x : ℕ in atTop, 3 ^ (sliceRank x + 1) ≤ x + 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (8 : ℝ)
    (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℕ => log (x : ℝ) ^ (8 : ℕ) / (x : ℝ)) atTop (nhds 0) := by
    refine (h.comp tendsto_natCast_atTop_atTop).congr fun x => ?_
    simp only [Function.comp_apply, rpow_one, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hh := h'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [rank_window, hh] with x hx hh
  obtain ⟨hx, _, _, _, _, _, _, _, _, hr⟩ := hx
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hh' := (div_lt_iff₀ hxR).mp hh
  have hle : (3 : ℝ) ^ (sliceRank x + 1) ≤ (x : ℝ) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 3), hh']
  exact (by exact_mod_cast hle : 3 ^ (sliceRank x + 1) ≤ x).trans (by omega)


private lemma atypical_eventually (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (∑ p ∈ atypicalPrimes x k (sliceRank x), log (p : ℝ)) ≤
        ε * modelScale x (sliceRank x) := by
  obtain ⟨Xr, _, hRankin⟩ := atypical_rankin k
  obtain ⟨K, hK, X0, hSieve⟩ := sieve_slice_bound
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (7*K)
  obtain ⟨u₀, h₀⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show 7*K*0 < ε/24 by rw [mul_zero]; positivity)))
  let u := max 2 u₀
  have hu : 2 ≤ u := le_max_left _ _
  have hDecay : 7*K*u^2*exp (-u) ≤ ε/24 := by
    simpa only [mul_assoc] using (h₀ u (le_max_right _ _)).le
  let A : ℝ := 40 * C2 * u ^ 2 * (2 : ℝ) ^ (3*k) * exp 62
  have h0 : Tendsto (fun x : ℕ => exp (-(logLog x/80))) atTop (nhds 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (logLog_tendsto.atTop_mul_const (show (0:ℝ)<80⁻¹ by norm_num))).congr ?_
    intro x; simp only [Function.comp_apply, div_eq_mul_inv]
  have hE : ∀ᶠ x : ℕ in atTop, A * exp (-(logLog x/80)) ≤ ε / 24 := by
    have h := (h0.const_mul A).eventually (Iic_mem_nhds
      (show A*0<ε/24 by rw [mul_zero]; positivity))
    exact h
  have hX0 : ∀ᶠ x : ℕ in atTop, X0 ≤ (x : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hLog := log_tendsto.eventually (eventually_ge_atTop (max 1 (u^2)))
  filter_upwards [rank_window, eventually_pure_power_free, eventually_ge_atTop Xr, hE, hX0, hLog,
    logLog_tendsto.eventually (eventually_ge_atTop (2 : ℝ))] with
    x hwin hpure hxR hE hx0 hlog hLp'
  let L := logLog x
  let ℓ := log (x : ℝ)
  let r := sliceRank x
  let X1 : ℝ := ((2*x+2 : ℕ) : ℝ)
  let m := L - 1/3
  obtain ⟨hx, _, hL, _, _, hr, _, _, _, _⟩ := hwin
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans hlog
  have hℓpos : 0 < ℓ := by linarith
  have hm : 0 ≤ m := by dsimp only [m, L]; linarith
  have hu1 : u ≤ sqrt ℓ := (le_sqrt (by linarith) hℓpos.le).mpr
    ((le_max_right _ _).trans hlog)
  have hX1 : X1 ≤ 3*(x : ℝ) := by
    have h : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    unfold X1; push_cast; linarith
  have hX1nn : 0 ≤ X1 := by positivity
  have hC := C2_pos
  let f (h : ℕ) : ℝ := 40*C2*u^2*sliceMi x k (r-h) +
    7*K*u^2*exp (-u)*poissonTerm m (r-h)
  have hCard : ((atypicalPrimes x k r).card : ℝ) ≤
      (2 * X1 / ((3 : ℝ)^r * ℓ^2)) *
        (∑ h ∈ range (r+1), (3 : ℝ)^(r-h) * f h) := by
    have hcard := atypical_card_le_slices (k := k) hx hpure
    calc
      _ ≤ ∑ h ∈ range (r+1), ((slicePairs x k r h).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ h ∈ range (r+1), (2 * X1 / ((3 : ℝ)^r * ℓ^2)) *
          ((3 : ℝ)^(r-h) * f h) := by
        refine sum_le_sum fun a ha => ?_
        have har : a ≤ r := Nat.le_of_lt_succ (mem_range.mp ha)
        have h := hSieve x r a hx hx0 hLp' hr har k u hu hu1
        refine h.trans_eq ?_
        rw [show (3 : ℝ)^r = (3 : ℝ)^a * (3 : ℝ)^(r-a) by rw [← pow_add, Nat.add_sub_of_le har]]
        change 2*X1 / ((3:ℝ)^a*ℓ^2)*f a = _
        field_simp
      _ = _ := (mul_sum ..).symm
  have hPois : (∑ a ∈ range (r+1), (3 : ℝ)^(r-a)*poissonTerm m (r-a)) ≤
      exp (3*L) := by
    have hp : ∑ a ∈ range (r+1), (3 : ℝ)^(r-a)*poissonTerm m (r-a) =
        ∑ a ∈ range (r+1), poissonTerm (3*m) (r-a) :=
      sum_congr rfl fun a _ => by unfold poissonTerm; rw [mul_pow, mul_div_assoc]
    have hre := sum_range_reflect (poissonTerm (3*m)) (r+1)
    simp only [Nat.add_sub_cancel] at hre
    rw [hp, hre]
    exact (Real.sum_le_exp_of_nonneg (show 0 ≤ 3*m by positivity) _).trans
      (exp_le_exp.mpr (by dsimp only [m]; linarith))
  have hMi := sum_sliceMi (hRankin x r hxR)
  change _ ≤ (2:ℝ)^(3*k)*exp (62+3*L-L/80) at hMi
  have hF : (∑ h ∈ range (r+1), (3 : ℝ)^(r-h)*f h) ≤ ε / 12 * exp (3*L) := by
    have h1 := mul_le_mul_of_nonneg_left hMi (show 0 ≤ 40*C2*u^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hPois
      (show 0 ≤ 7*K*u^2*exp (-u) by positivity)
    have heq : (∑ h ∈ range (r+1), (3 : ℝ)^(r-h)*f h) =
        40*C2*u^2*(∑ h ∈ range (r+1), (3 : ℝ)^(r-h)*sliceMi x k (r-h)) +
          7*K*u^2*exp (-u)*
            (∑ h ∈ range (r+1), (3 : ℝ)^(r-h)*poissonTerm m (r-h)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by unfold f; ring
    rw [heq]
    have h1' : 40*C2*u^2*((2 : ℝ)^(3*k)*exp (62+3*L-L/80)) ≤ ε/24*exp (3*L) := by
      rw [show 62 + 3*L - L/80 = 62 + -(L/80) + 3*L by ring, exp_add, exp_add]
      have h' := mul_le_mul_of_nonneg_right hE (exp_nonneg (3*L))
      unfold A at h'
      nlinarith only [h']
    linarith only [h1, h2, h1', mul_le_mul_of_nonneg_right hDecay (exp_nonneg (3*L))]
  have hE3 : exp (3*L) = ℓ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, exp_nat_mul]
    change exp (log ℓ) ^ (3 : ℕ) = _
    rw [exp_log hℓpos]
  have hLogW : ∀ p ∈ atypicalPrimes x k r, log (p : ℝ) ≤ 2*ℓ := by
    intro p hp
    have hpI := (mem_Ioc.mp (mem_filter.mp hp).1)
    have h := log_le_log (show (0 : ℝ) < p by exact_mod_cast (show 0 < p by omega))
      (show (p : ℝ) ≤ 2*(x : ℝ) by exact_mod_cast hpI.2)
    rw [log_mul (by norm_num) (by positivity)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ ((atypicalPrimes x k r).card : ℝ) * (2*ℓ) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hLogW
    _ ≤ (2*X1 / ((3 : ℝ)^r*ℓ^2) * (ε/12 * exp (3*L))) * (2*ℓ) :=
      mul_le_mul_of_nonneg_right
        (hCard.trans (mul_le_mul_of_nonneg_left hF (by positivity))) (by positivity)
    _ = ε / 3 * (X1 * ℓ ^ 2 / (3 : ℝ)^r) := by rw [hE3]; field_simp; ring
    _ ≤ ε * modelScale x r := by
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX1 (sq_nonneg ℓ))
        (show 0 ≤ (3:ℝ)^r by positivity)
      exact (mul_le_mul_of_nonneg_left h (show 0≤ε/3 by positivity)).trans_eq (by unfold modelScale; ring)

set_option maxHeartbeats 4000000 in
private lemma integer_eventually
    {Q F : ℝ → ℝ} {K : ℝ} (hK : 1 ≤ K) (hcont : ContinuousAt F 3) (hF : 0 < F 3)
    (hNorm : ∀ a : ℝ, 0 ≤ a → a ≤ 17 / 4 →
      Tendsto (productSix a) atTop (nhds (Q a)) ∧
      F a = exp ((1 / 3 : ℝ) * a) * Q a / Gamma (1 + a) ∧ |F a| ≤ K) :
    ∀ᶠ x : ℕ in atTop,
      (∑ m ∈ (Ioc (x + 2) (2*x + 2)).filter
        (fun m => Odd m ∧ cardFactors m = sliceRank x + 1), 2 * C2 * rho m) ≤
        (61 / 100 : ℝ) * (4*C2*F 3*exp (-1)) * modelScale x (sliceRank x) := by
  obtain ⟨A, hA, X0, hSD⟩ := coeff_six_bound
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (F 3/100) (by positivity)
  let d := min (δ/8) (1/20)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  have hd1 : d ≤ 1/20 := min_le_right _ _
  have hdδ : d ≤ δ/8 := min_le_left _ _
  have hlim : Tendsto (fun x : ℕ => exp (-(d^2*(3*logLog x-1)/4))) atTop (nhds 0) := by
    have ht : Tendsto (fun x => 3*logLog x-1) atTop atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [logLog_tendsto.eventually (eventually_ge_atTop ((b+1)/3))] with x hx
      linarith
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.const_mul_atTop (show 0 < d^2/4 by positivity))).congr ?_
    intro x
    dsimp only [Function.comp_apply]
    congr 1; ring
  have hTail := hlim.eventually (Iic_mem_nhds
    (show 0 < F 3 / (150*(K+F 3)) by positivity))
  have hL := logLog_tendsto.eventually (eventually_ge_atTop (max (max 8 (8/d^2))
    (max (8/d) (2000*A/F 3))))
  have hlog := log_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [rank_window, eventually_pure_power_free, eventually_divided_cut X0, hTail, hL, hlog]
    with x hwin hpure hZ htail hL hlog
  let L := logLog x
  let ℓ := log (x : ℝ)
  let r := sliceRank x
  let μ := L - 1/3
  let mean := 3*μ
  obtain ⟨hx, _, hmean, _, _, hr, _, _, hhalf, _⟩ := hwin
  have hL8 : 8 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL2 : 8/d^2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLd : 8 ≤ d*L := by
    have h := (le_max_left (8/d) _).trans ((le_max_right _ _).trans hL)
    have h' := (div_le_iff₀ hd).mp h
    linarith
  have hLA : 2000*A ≤ F 3*L := by
    have h := (le_max_right (8/d) _).trans ((le_max_right _ _).trans hL)
    have h' := (div_le_iff₀ hF).mp h
    linarith
  have hℓpos : 0 < ℓ := by linarith
  have hμ : 0 < μ := by unfold μ; linarith
  have hmean' : mean = 3*L-1 := by unfold mean μ; ring
  have hmeanpos : 2 ≤ mean := by rw [hmean']; exact hmean
  have hrd : (r : ℝ) ≤ (3+d)*L := by
    have hsq : sqrt (3*L-1) ≤ d*L := by
      apply (sqrt_le_left (by linarith)).mpr
      have hh := (div_le_iff₀ (sq_pos_of_pos hd)).mp hL2
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ L by linarith)]
    change (r : ℝ) + 1 ≤ (Nat.floor (3*L-1) : ℝ) + _ at hhalf
    linarith [Nat.floor_le (show 0 ≤ 3*L-1 by linarith)]
  have hnear := poisson_half_sum hmeanpos (r := r) (by rwa [hmean'])
  have hsum := integer_dyadic_le_slices hpure
  let coeff (c : ℝ) (h : ℕ) := dividedCut x h c
  let amp (h : ℕ) := (x : ℝ) / ((3 : ℝ)^h*ℓ) * poissonTerm μ (r-h)
  let leftTail (i : ℕ) : Prop := (i : ℝ) < (1-d)*mean
  have hα : ∀ h ≤ r, ∀ c ∈ Set.Icc (1 : ℝ) 2,
      |countSix (coeff c h) (r-h) - mainSix (coeff c h) (r-h) *
        F ((r-h : ℕ) / mSix (coeff c h))| ≤ F 3/100 * mainSix (coeff c h) (r-h) ∧
      (if leftTail (r-h) then |F ((r-h : ℕ) / mSix (coeff c h))| ≤ K
        else |F ((r-h : ℕ) / mSix (coeff c h)) - F 3| ≤ F 3/100) := by
    intro h hh c hc
    let i := r-h
    let Z := coeff c h
    let a : ℝ := (i : ℝ) / mSix Z
    have hhL : (h : ℝ) ≤ 4*L := by linarith [show (h:ℝ)≤(r:ℝ) by exact_mod_cast hh]
    have hiL : (i : ℝ) ≤ 4*L := by linarith [show (i:ℝ)≤(r:ℝ) by exact_mod_cast Nat.sub_le r h]
    obtain ⟨hZX, hzm, hlo, hhi⟩ := hZ h i hhL hiL c hc.1 hc.2
    have hzm := abs_le.mp hzm
    have hmLo : L-1 ≤ mSix Z := by linarith [hzm.1]
    have hmHi : mSix Z ≤ L := by linarith [hzm.2]
    have hmPos : 0 < mSix Z := by linarith
    have hir : (i:ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r h
    have hrad : (i : ℝ) ≤ (31/8 : ℝ)*mSix Z := by linarith
    have hmain : 0 ≤ mainSix Z i := hlo.trans' (show 0 ≤ (995/1000:ℝ)*sliceMain x h i c by
      unfold sliceMain
      exact mul_nonneg (by norm_num) (mul_nonneg
        (div_nonneg (mul_nonneg (zero_le_one.trans hc.1) (cast_nonneg _)) (by positivity))
        (poissonTerm_nonneg hμ.le i)))
    have ha : 0 ≤ a := div_nonneg (cast_nonneg _) hmPos.le
    obtain ⟨hQ, hFid, hFbound⟩ := hNorm a ha
      ((div_le_iff₀ hmPos).mpr (by linarith))
    obtain ⟨q, hq, hsd⟩ := hSD Z hZX i hrad
    rw [tendsto_nhds_unique hq hQ, ← hFid] at hsd
    have hErr : A * ((i : ℝ)+1) / (mSix Z)^2 ≤ F 3/100 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (show (i : ℝ)+1 ≤ 5*L by linarith) hA.le
      have h2 : L ^ 2 / 4 ≤ (mSix Z)^2 := by
        nlinarith [sq_nonneg (mSix Z - L/2)]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ F 3/100 by positivity)
      have h4 := mul_le_mul_of_nonneg_right hLA (show 0 ≤ L/400 by positivity)
      linarith only [h1,h3,h4]
    refine ⟨hsd.trans ?_, ?_⟩
    · have h' := mul_le_mul_of_nonneg_right hErr hmain
      convert h' using 1 <;> ring
    · split_ifs with hcut
      · exact hFbound
      · have hcut' : (1-d)*mean ≤ (i:ℝ) := le_of_not_gt hcut
        have hal : 3-4*d ≤ a := by
          apply (le_div_iff₀ hmPos).mpr
          have hh := mul_le_mul_of_nonneg_left hmHi (show 0 ≤ 3-4*d by linarith)
          rw [hmean'] at hcut'
          nlinarith [hd.le]
        have hau : a ≤ 3+2*d := by
          apply (div_le_iff₀ hmPos).mpr
          have hh := mul_le_mul_of_nonneg_left hmLo (show 0 ≤ 3+2*d by positivity)
          nlinarith
        have hab : |a-3| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact (hclose (show dist a 3 < δ by simpa only [Real.dist_eq] using hab)).le
  have hper : ∀ h ∈ range (r+1),
      countSix (coeff 2 h) (r-h) - countSix (coeff 1 h) (r-h) ≤
        (108/100 : ℝ)*F 3*amp h +
          if leftTail (r-h) then 3*(K+F 3)*amp h else 0 := by
    intro h hh
    have hhr : h≤r := Nat.le_of_lt_succ (mem_range.mp hh)
    have hLh : (h:ℝ) ≤ 4*L := by linarith [show (h:ℝ) ≤ (r:ℝ) by exact_mod_cast hhr]
    have hLi : ((r-h : ℕ):ℝ) ≤ 4*L := by linarith [show ((r-h:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast Nat.sub_le r h]
    have hnn : 0 ≤ amp h := mul_nonneg (by positivity) (poissonTerm_nonneg hμ.le _)
    have ⟨h2, hF2⟩ := hα h hhr 2 (by constructor <;> norm_num)
    have ⟨h1, hF1⟩ := hα h hhr 1 (by constructor <;> norm_num)
    have ⟨_,_,hl2,hu2⟩ := hZ h (r-h) hLh hLi 2 (by norm_num) (by norm_num)
    have ⟨_,_,hl1,hu1⟩ := hZ h (r-h) hLh hLi 1 (by norm_num) (by norm_num)
    have hp : mainSix (coeff 2 h) (r-h) ≤ (201/100:ℝ)*amp h := by
      convert hu2 using 1
      unfold sliceMain amp
      ring
    have hm : (995/1000 : ℝ)*amp h ≤ mainSix (coeff 1 h) (r-h) := by
      simpa only [sliceMain, amp, one_mul] using hl1
    have h2p : 0 ≤ mainSix (coeff 2 h) (r-h) := by
      refine le_trans ?_ hl2
      unfold sliceMain
      exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (poissonTerm_nonneg hμ.le _))
    have h1p : 0 ≤ mainSix (coeff 1 h) (r-h) := (mul_nonneg (by norm_num) hnn).trans hm
    by_cases ht : leftTail (r-h)
    · simp only [ite_eq_left ht] at hF2 ⊢
      have hp' : 0 ≤ countSix (coeff 1 h) (r-h) :=
        sum_nonneg fun n _ => by split_ifs <;> first | exact rho_nonneg n | exact le_rfl
      have hA := mul_le_mul_of_nonneg_left (abs_le.mp hF2).2 h2p
      have hB := mul_le_mul_of_nonneg_left hp (show 0 ≤ K+F 3/100 by positivity)
      nlinarith [(abs_le.mp h2).2, mul_nonneg (by linarith : 0 ≤ K) hnn, mul_nonneg hF.le hnn]
    · simp only [ite_eq_right ht, add_zero] at hF2 hF1 ⊢
      have hA := mul_le_mul_of_nonneg_left (abs_le.mp hF2).2 h2p
      have hB := mul_le_mul_of_nonneg_left (abs_le.mp hF1).1 h1p
      have hC := mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 102/100*F 3 by positivity)
      have hD := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 98/100*F 3 by positivity)
      nlinarith [(abs_le.mp h2).2, (abs_le.mp h1).1, mul_nonneg hF.le hnn]
  have hAmp (h : ℕ) (hh : h ≤ r) :
      amp h = (x : ℝ) / ((3 : ℝ)^r*ℓ) * poissonTerm mean (r-h) := by
    calc
      amp h = (x:ℝ)/ℓ*(((3:ℝ)^h)⁻¹*poissonTerm μ (r-h)) := by unfold amp; ring
      _ = _ := by rw [poissonTerm_scale_three μ r h hh]; ring
  let s := (range (r+1)).filter leftTail
  have hsmall := poisson_tail_sum (show 0 ≤ mean by linarith) hd.le
    (filter_subset leftTail (range (r+1)))
    (fun i hi => (mem_filter.mp hi).2.le)
  have hsmall' : (∑ i ∈ s, poissonTerm mean i) ≤ F 3 / (150*(K+F 3)) * exp mean := by
    refine hsmall.trans ?_
    rw [show mean-d^2*mean/4 = -(d^2*mean/4)+mean by ring, exp_add]
    rw [← hmean'] at htail
    exact mul_le_mul_of_nonneg_right htail (exp_nonneg mean)
  have hall : (∑ h ∈ range (r+1), (countSix (coeff 2 h) (r-h) - countSix (coeff 1 h) (r-h))) ≤
      (61/100:ℝ)*F 3*((x : ℝ)/((3:ℝ)^r*ℓ))*exp mean := by
    have hsum' := sum_le_sum hper
    have heq (h : ℕ) (hh : h∈range (r+1)) :
        (108/100 : ℝ)*F 3*amp h + (if leftTail (r-h) then 3*(K+F 3)*amp h else 0) =
          (x : ℝ)/((3:ℝ)^r*ℓ) * ((108/100:ℝ)*F 3*poissonTerm mean (r-h) +
            if leftTail (r-h) then 3*(K+F 3)*poissonTerm mean (r-h) else 0) := by
      rw [hAmp h (Nat.le_of_lt_succ (mem_range.mp hh))]
      split_ifs <;> ring
    refine hsum'.trans ?_
    rw [sum_congr rfl heq, ← mul_sum]
    have hre := sum_range_reflect (fun i => (108/100:ℝ)*F 3*poissonTerm mean i +
      if leftTail i then 3*(K+F 3)*poissonTerm mean i else 0) (r+1)
    simp only [Nat.add_sub_cancel] at hre
    rw [hre, sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hnear (show 0 ≤ (108/100:ℝ)*F 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsmall' (show 0 ≤ 3*(K+F 3) by positivity)
    have hc : 3*(K+F 3)*(F 3/(150*(K+F 3))*exp mean) =
        (2/100 : ℝ)*F 3*exp mean := by field_simp; ring
    rw [hc] at h2
    have h := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (show 0 ≤ (x : ℝ)/((3:ℝ)^r*ℓ) by positivity)
    nlinarith only [h, show 0 ≤ F 3*((x : ℝ)/((3:ℝ)^r*ℓ))*exp mean by positivity]
  have hexp : exp mean = ℓ ^ 3 * exp (-1) := by
    rw [hmean', sub_eq_add_neg, exp_add, show (3 : ℝ) = ((3:ℕ):ℝ) by norm_num, exp_nat_mul]
    change exp (log ℓ) ^ (3 : ℕ) * _ = _
    rw [exp_log hℓpos]
  refine hsum.trans (le_trans (mul_le_mul_of_nonneg_left hall (show 0 ≤ 4*C2 by
    exact mul_nonneg (by norm_num) C2_pos.le)) ?_)
  rw [hexp, modelScale]
  apply le_of_eq
  field_simp
  ring


end
end KcOmegaBeyondTail

open KcOmegaBeyondTail KcOmegaShift2SatheLimit Finset Filter Topology Real
open ArithmeticFunction hiding log
open Nat (cast_nonneg)

set_option maxHeartbeats 4000000 in
theorem Conjectures.Cuts.Refute8b793b6f69de5641ecaa2536 : ¬ (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (P b : ℝ) < C → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 2 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      K * Real.sqrt L2 ≤ (r : ℝ) - (P b : ℝ) * L2 → (r : ℝ) ≤ C * L2 →
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ P b), Real.exp ((P b : ℝ) * Real.log (1 - 1/(p:ℝ))) * Phi b (P b : ℝ) p) Filter.atTop (nhds G) ∧
      let M : ℝ := gP b * (Sb b / Real.Gamma (1 + (P b:ℝ)) * Real.exp ((P b:ℝ) * Real.log (1 - 1/(P b:ℝ))) * G) * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(r))
      |(pib b j x : ℝ) - M| ≤ ε * M ∧
      (1/(P b:ℝ) - ε) * (pib b j x : ℝ) ≤ (pib b (j+1) x : ℝ) ∧ (pib b (j+1) x : ℝ) ≤ (1/(P b:ℝ) + ε) * (pib b j x : ℝ)) := by
  classical
  intro H
  dsimp only at H
  have H₂ := H (-2) (by norm_num) (show Even (-2 : ℤ) from ⟨-1, by norm_num⟩)
  simp only [least_prime_neg_two, primeFactors_neg_two_gt_two, prod_empty, mul_one] at H₂
  obtain ⟨x₀, H₀⟩ := H₂ 4 (by norm_num) (1/100) (by norm_num) (1/50) (by norm_num)
  obtain ⟨Q, F, K, hK, hcont, hNorm⟩ := normalize_six
  obtain ⟨hQ, hFid, _⟩ := hNorm 3 (by norm_num) (by norm_num)
  have hQpos : 0 < Q 3 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/27)
    (ge_of_tendsto hQ ((eventually_ge_atTop 4).mono fun _ hy => productSix_three_ge hy))
  have hGamma : 0 < Gamma 4 := Real.Gamma_pos_of_pos (by norm_num)
  have hFpos : 0 < F 3 := by
    rw [hFid, show (1:ℝ)+3=4 by norm_num]
    exact div_pos (mul_pos (exp_pos _) hQpos) hGamma
  let κ := 4*C2*F 3*exp (-1)
  have hκ : 0 < κ := mul_pos (mul_pos (mul_pos (by norm_num) C2_pos) hFpos) (exp_pos _)
  have hκ' : κ = 4*C2*Q 3/Gamma 4 := by
    dsimp only [κ]
    rw [hFid, show (1/3:ℝ)*3=1 by norm_num, show (1:ℝ)+3=4 by norm_num]
    rw [show 4*C2*(exp 1*Q 3/Gamma 4)*exp (-1) =
      (4*C2*Q 3/Gamma 4)*(exp 1*exp (-1)) by ring, ← exp_add]
    norm_num
  have hcount : ∀ z : ℕ, x₀ ≤ z → ∀ r : ℕ, 1 ≤ r →
      (1/100 : ℝ)*sqrt (logLog z) ≤ (r:ℝ)-3*logLog z → (r:ℝ)≤4*logLog z →
      |(pi2 (r+1) z : ℝ) - κ*(z:ℝ)*log (z:ℝ)/(3:ℝ)^r| ≤
        (1/50:ℝ)*(κ*(z:ℝ)*log (z:ℝ)/(3:ℝ)^r) := by
    intro z hz r hr hlo hhi
    have h := H₀ z hz (r+1) (by omega)
    try simp only [Nat.add_sub_cancel] at h
    obtain ⟨G, hG, hbd, _, _⟩ := h (by exact hlo) (by exact hhi)
    have hprod : Tendsto (productWithoutThree) atTop (nhds G) := hG
    have hS := hprod.const_mul (exp (3*log (1-1/(3:ℝ))))
    have hS' : Tendsto (productSix 3) atTop (nhds (exp (3*log (1-1/(3:ℝ)))*G)) :=
      hS.congr' ((eventually_ge_atTop 4).mono fun _ hy => (productSix_three_split hy).symm)
    have hEq := tendsto_nhds_unique hS' hQ
    have hshift (p : ℕ) : Int.natAbs ((p:ℤ)-(-2:ℤ)) = p+2 := by omega
    simp only [hshift, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hbd
    change |(pi2 (r+1) z:ℝ) - _| ≤ _ at hbd
    rw [hκ', ← hEq]
    unfold C2 KcOmegaTargetModmV2.PrincipalMuPhi.C2
    convert hbd using 1 <;> ring
  obtain ⟨k, _, X, _, hTransfer⟩ := typical_dyadic_prime_vs_int
  let good (x : ℕ) : Prop :=
    X ≤ x ∧ x₀ ≤ x ∧ 100/κ ≤ log (x:ℝ) ∧ 1 ≤ log (x:ℝ)
  have he : ∀ᶠ x : ℕ in atTop, good x := by
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop x₀,
      log_tendsto.eventually (eventually_ge_atTop (100/κ)),
      log_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with x h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨x, hwin, hInt, hAtyp, hgood⟩ := (rank_window.and
    ((integer_eventually hK hcont hFpos hNorm).and
      ((atypical_eventually k (show 0 < κ/20 by positivity)).and he))).exists
  obtain ⟨hX, hx₀, hlarge, hlog⟩ := hgood
  let r := sliceRank x
  let ℓ := log (x:ℝ)
  let M (y : ℕ) := κ*(y:ℝ)*log (y:ℝ)/(3:ℝ)^r
  obtain ⟨hx, hr, hL, hlo, hlo', hhi, hhi', hj, _, hpow⟩ := hwin
  have hu := (abs_le.mp (hcount x hx₀ r hr hlo (by linarith))).2
  have hs := (abs_le.mp (hcount (2*x) (by omega) r hr hlo' hhi')).1
  change (pi2 (r+1) x:ℝ)-M x ≤ (1/50:ℝ)*M x at hu
  change -((1/50:ℝ)*M (2*x)) ≤ (pi2 (r+1) (2*x):ℝ)-M (2*x) at hs
  have hxp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have hLog2 : ℓ ≤ log ((2*x:ℕ):ℝ) :=
    log_le_log hxp (by push_cast; linarith)
  have h2M : 2*M x ≤ M (2*x) := by
    have hh := mul_le_mul_of_nonneg_left hLog2 (show 0 ≤ κ*(2*(x:ℝ)) by positivity)
    unfold M
    push_cast at hh ⊢
    rw [show 2*(κ*(x:ℝ)*ℓ/(3:ℝ)^r)=κ*(2*(x:ℝ))*ℓ/(3:ℝ)^r by ring]
    exact div_le_div_of_nonneg_right hh (by positivity)
  let U (y : ℕ) := (range (y+1)).filter (fun p => Nat.Prime p ∧ cardFactors (p+2)=r+1)
  let B := (Ioc x (2*x)).filter (fun p => Nat.Prime p ∧ cardFactors (p+2)=r+1)
  have huB : U x ∪ B = U (2*x) := by
    ext p
    simp only [U, B, mem_union, mem_filter, mem_Ioc, mem_range]
    constructor <;> intro h
    · rcases h with h | h <;> exact ⟨by omega, h.2⟩
    · by_cases hp : p ≤ x
      · exact Or.inl ⟨by omega,h.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩,h.2⟩
  have hd : Disjoint (U x) B :=
    disjoint_left.mpr fun p hp hb => by
      have := mem_range.mp (mem_filter.mp hp).1
      have := (mem_Ioc.mp (mem_filter.mp hb).1).1
      omega
  have hcard := card_union_of_disjoint hd
  rw [huB] at hcard
  have hc : ((U (2*x)).card:ℝ) = ((U x).card:ℝ)+ (B.card:ℝ) := by exact_mod_cast hcard
  have hB : (94/100:ℝ)*M x ≤ (B.card:ℝ) := by
    change ((U x).card:ℝ)-M x ≤ _ at hu
    change _ ≤ ((U (2*x)).card:ℝ)-M (2*x) at hs
    linarith only [hu, hs, hc, h2M]
  have hlower : (94/100:ℝ)*κ*modelScale x r ≤ ∑ p ∈ B, log (p:ℝ) := by
    have hSum : (B.card:ℝ)*ℓ ≤ ∑ p ∈ B, log (p:ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => log_le_log hxp ?_
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le
    have hh := mul_le_mul_of_nonneg_right hB (show 0 ≤ ℓ by linarith)
    refine (le_trans ?_ hh).trans hSum
    unfold M modelScale
    change _ ≤ _
    apply le_of_eq
    ring
  have ht := hTransfer x (r+1) hX hj
  have hRate : 4*(x:ℝ)/ℓ^(8:ℝ) ≤ (4/100:ℝ)*κ*modelScale x r := by
    have hℓp : 0 < ℓ := by linarith
    rw [show ℓ^(8:ℝ) = ℓ^(8:ℕ) by rw [← Real.rpow_natCast]; norm_num]
    have hℓsq : 100 ≤ κ*ℓ^2 := by
      have h := (div_le_iff₀ hκ).mp hlarge
      nlinarith [mul_nonneg hκ.le (show 0 ≤ ℓ^2-ℓ by nlinarith)]
    unfold modelScale
    calc
      _ ≤ ((4/100:ℝ)*κ*((x:ℝ)*ℓ^2))/ℓ^8 :=
        div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hℓsq hxp.le]) (by positivity)
      _ ≤ ((4/100:ℝ)*κ*((x:ℝ)*ℓ^2))/(3:ℝ)^r :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = _ := by ring
  let b (p : ℕ) : Prop := GoldbachTypeI.qhl x 2 k (p+2)
  have hsplit : (∑ p ∈ B, log (p:ℝ)) =
      (∑ p ∈ (Ioc x (2*x)).filter (fun p => Nat.Prime p ∧ b p ∧ cardFactors (p+2)=r+1),
        log (p:ℝ)) + ∑ p ∈ atypicalPrimes x k r, log (p:ℝ) := by
    classical
    rw [← sum_filter_add_sum_filter_not B b]
    congr 1 <;> apply sum_congr _ (fun _ _ => rfl) <;>
      ext p <;> simp only [B, b, atypicalPrimes, mem_filter] <;> tauto
  have hpos : 0 < modelScale x r := by
    unfold modelScale
    exact div_pos (mul_pos hxp (sq_pos_of_pos (show 0 < ℓ by linarith))) (by positivity)
  change _ ≤ (61/100:ℝ)*κ*modelScale x r at hInt
  change _ ≤ κ/20*modelScale x r at hAtyp
  rw [hsplit] at hlower
  linarith only [hlower, ht, hInt, hRate, hAtyp, mul_pos hκ hpos]
