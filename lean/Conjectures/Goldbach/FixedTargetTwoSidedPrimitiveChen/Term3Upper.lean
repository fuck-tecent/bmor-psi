import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.SmallPrimeSieve
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.ProductBVBounds
import Conjectures.Goldbach.FixedTargetTwoSidedPrimitiveChen.Term2Upper

/-!
# Two-Sided Primitive Chen: Term 3 (Triple-Prime Switching Upper Bound)

This module proves `term3_upper`: for any `K0 ≥ 100` and all sufficiently large `N` with `12 ∣ N`,
```
(tripleSet K0 N).card ≤
  (1 + sl)^3 * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl)) *
    ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ)
```
by reusing the dyadic geometric box partition (`TSw_*`) and bilinear Bombieri-Vinogradov theorem
(`Taske724d7d203de1af512de02c5_conv_bv`) from `Taske724d7d203de1af512de02c5` at `x = Mof N = 2N/3`,
coupled with the Brun pure sieve on `P₁(K₀, N)` and the upper Rosser sieve at `s = 3/2` on
`P₂(K₀, N, w₃)` where `D₃ = ⌊(Mof N)^(499/1000)⌋₊` and `w₃ = ⌈D₃^(2/3)⌉₊`.
-/

namespace TwoSidedPrimitiveChen

open scoped BigOperators
open Finset Filter Topology
open Classical
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open GoldbachRoughFifth
open OAI.LargePrimeGaps
open Taske724d7d203de1af512de02c5_chen_triple_switch_aux

/-- Term-3 upper Rosser sieve level `D₃(N) = ⌊(Mof N)^(499/1000)⌋₊`. -/
noncomputable def D3of (N : ℕ) : ℕ := ⌊(Mof N : ℝ) ^ (499 / 1000 : ℝ)⌋₊

/-- Term-3 medium-prime sifting cutoff `w₃(N) = ⌈(D₃(N))^(2/3)⌉₊`. -/
noncomputable def w3of (N : ℕ) : ℕ := ⌈(D3of N : ℝ) ^ (2 / 3 : ℝ)⌉₊

/-- Character-sum quantity matching `Taske724d7d203de1af512de02c5_conv_bv`. -/
noncomputable def t3CharSum (x j q : ℕ) : ℝ :=
  (1 / (q.totient : ℝ)) *
    ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
      ‖∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        (TSw_seq x j n : ℂ) * χ (n : ZMod q)‖

lemma t3CharSum_nonneg (x j q : ℕ) : 0 ≤ t3CharSum x j q := by
  unfold t3CharSum; positivity

/-! ### Section 1: Asymptotic Ratio `V2 K0 N (w3of N) / V2 K0 N (zM N)` -/

lemma tendsto_D3of_atTop : Tendsto D3of atTop atTop := by
  unfold D3of
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 1000)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop))

lemma tendsto_w3of_atTop : Tendsto w3of atTop atTop := by
  unfold w3of
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_D3of_atTop))

lemma tendsto_zM_atTop : Tendsto zM atTop atTop := by
  unfold zM Taske724d7d203de1af512de02c5_z
  exact tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop))

lemma tendsto_log_w3of_div_log_Mof :
    Tendsto (fun N : ℕ => Real.log (w3of N : ℝ) / Real.log (Mof N : ℝ))
      atTop (nhds (499 / 1500 : ℝ)) := by
  have hlogM_top : Tendsto (fun N : ℕ => Real.log (Mof N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
  have hD_top : Tendsto (fun N : ℕ => (D3of N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_D3of_atTop
  have hM_top : Tendsto (fun N : ℕ => (Mof N : ℝ) ^ (499 / 1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 1000)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
  have hD_ratio : Tendsto (fun N : ℕ => (D3of N : ℝ) / (Mof N : ℝ) ^ (499 / 1000 : ℝ))
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 - 1 / (Mof N : ℝ) ^ (499 / 1000 : ℝ))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM_top)
    · filter_upwards [hM_top.eventually_ge_atTop 2] with N hM
      have hpos : (0 : ℝ) < (Mof N : ℝ) ^ (499 / 1000 : ℝ) := by linarith
      have hfl : (Mof N : ℝ) ^ (499 / 1000 : ℝ) - 1 ≤ (D3of N : ℝ) := by
        have := Nat.lt_floor_add_one ((Mof N : ℝ) ^ (499 / 1000 : ℝ))
        unfold D3of; linarith
      rw [show (1 : ℝ) - 1 / (Mof N : ℝ) ^ (499 / 1000 : ℝ) =
        ((Mof N : ℝ) ^ (499 / 1000 : ℝ) - 1) / (Mof N : ℝ) ^ (499 / 1000 : ℝ) by
        field_simp [hpos.ne']]
      exact div_le_div_of_nonneg_right hfl hpos.le
    · filter_upwards [hM_top.eventually_ge_atTop 2] with N hM
      have hpos : (0 : ℝ) < (Mof N : ℝ) ^ (499 / 1000 : ℝ) := by linarith
      exact (div_le_one hpos).mpr (Nat.floor_le hpos.le)
  have hD_log : Tendsto (fun N : ℕ => Real.log (D3of N : ℝ) / Real.log (Mof N : ℝ))
      atTop (nhds (499 / 1000 : ℝ)) := by
    have hlog_rat := (Real.continuousAt_log one_ne_zero).tendsto.comp hD_ratio
    rw [Real.log_one] at hlog_rat
    have hdiv := hlog_rat.div_atTop hlogM_top
    have hsum := (tendsto_const_nhds (x := (499 / 1000 : ℝ))).add hdiv
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 10,
      tendsto_D3of_atTop.eventually_ge_atTop 2] with N hM hD
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hDpos : (0 : ℝ) < (D3of N : ℝ) := by exact_mod_cast (by omega : 0 < D3of N)
    have hlogM_ne : Real.log (Mof N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Mof N))).ne'
    simp only [Function.comp_apply]
    rw [Real.log_div hDpos.ne' (Real.rpow_pos_of_pos hMpos _).ne', Real.log_rpow hMpos]
    field_simp [hlogM_ne]
    ring
  have hw_top : Tendsto (fun N : ℕ => (D3of N : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hD_top
  have hw_ratio : Tendsto (fun N : ℕ => (w3of N : ℝ) / (D3of N : ℝ) ^ (2 / 3 : ℝ))
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ => (1 : ℝ))
      (h := fun N : ℕ => 1 + 1 / (D3of N : ℝ) ^ (2 / 3 : ℝ))
      tendsto_const_nhds ?_ ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hw_top)
    · filter_upwards [hw_top.eventually_ge_atTop 2] with N hw
      have hpos : (0 : ℝ) < (D3of N : ℝ) ^ (2 / 3 : ℝ) := by linarith
      exact (one_le_div hpos).mpr (Nat.le_ceil _)
    · filter_upwards [hw_top.eventually_ge_atTop 2] with N hw
      have hpos : (0 : ℝ) < (D3of N : ℝ) ^ (2 / 3 : ℝ) := by linarith
      have hce : (w3of N : ℝ) ≤ (D3of N : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one hpos.le).le
      rw [show (1 : ℝ) + 1 / (D3of N : ℝ) ^ (2 / 3 : ℝ) =
        ((D3of N : ℝ) ^ (2 / 3 : ℝ) + 1) / (D3of N : ℝ) ^ (2 / 3 : ℝ) by
        field_simp [hpos.ne']]
      exact div_le_div_of_nonneg_right hce hpos.le
  have hw_log_rat := (Real.continuousAt_log one_ne_zero).tendsto.comp hw_ratio
  rw [Real.log_one] at hw_log_rat
  have hdiv2 := hw_log_rat.div_atTop hlogM_top
  have hfull := ((tendsto_const_nhds (x := (2 / 3 : ℝ))).mul hD_log).add hdiv2
  rw [show (2 / 3 : ℝ) * (499 / 1000 : ℝ) + 0 = 499 / 1500 by norm_num] at hfull
  refine hfull.congr' ?_
  filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 10,
    tendsto_D3of_atTop.eventually_ge_atTop 2,
    tendsto_w3of_atTop.eventually_ge_atTop 2] with N hM hD hw
  have hDpos : (0 : ℝ) < (D3of N : ℝ) := by exact_mod_cast (by omega : 0 < D3of N)
  have hwpos : (0 : ℝ) < (w3of N : ℝ) := by exact_mod_cast (by omega : 0 < w3of N)
  have hlogM_ne : Real.log (Mof N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Mof N))).ne'
  simp only [Function.comp_apply]
  rw [Real.log_div hwpos.ne' (Real.rpow_pos_of_pos hDpos _).ne', Real.log_rpow hDpos]
  field_simp [hlogM_ne]
  ring

/-- Product of distinct primes dividing `N` divides `N`. -/
lemma prod_primes_dvd_of_dvd {N : ℕ} {S : Finset ℕ}
    (hP : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ∣ N) :
    (∏ r ∈ S, r) ∣ N := by
  induction S using Finset.induction with
  | empty => simp
  | @insert q S hqS ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q S)
    have hSP : ∀ r ∈ S, r.Prime := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hSdvd : ∀ r ∈ S, r ∣ N := fun r hr => hdvd r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ S, r) := by
      rw [Nat.coprime_prod_right_iff]
      intro r hr
      exact (Nat.coprime_primes hqP (hSP r hr)).mpr (fun e => hqS (e ▸ hr))
    rw [Finset.prod_insert hqS]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd q (Finset.mem_insert_self q S)) (ih hSP hSdvd)

/-- Asymptotic upper bound on `V2 K0 N (w3of N)` in terms of `V2 K0 N (zM N)`. -/
lemma V2_w3of_le_eventually (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      V2 K0 N (w3of N) ≤
        (1 + Taske724d7d203de1af512de02c5_slack / 20) *
          (3 / (8 * (1 - 2 * Taske724d7d203de1af512de02c5_slack))) * V2 K0 N (zM N) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hκpos : 0 < Taske724d7d203de1af512de02c5_chen_V_bounds_aux_kappa := Real.exp_pos _
  have hV_w3 := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_mul_log.comp tendsto_w3of_atTop
  have hV_zM := Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_mul_log.comp tendsto_zM_atTop
  have hlogz := tendsto_log_zM_yM_div_log_Mof.1
  have hlogw := tendsto_log_w3of_div_log_Mof
  have hVrat : Tendsto (fun N : ℕ =>
      Taske724d7d203de1af512de02c5_V (w3of N) / Taske724d7d203de1af512de02c5_V (zM N))
      atTop (nhds (3 / (8 * (1 - 2 * sl)))) := by
    have h1 := (hV_w3.div hV_zM hκpos.ne').mul (hlogz.div hlogw (by norm_num))
    have hlim : (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_kappa /
          Taske724d7d203de1af512de02c5_chen_V_bounds_aux_kappa) *
          ((1 / 8 : ℝ) / (499 / 1500 : ℝ)) =
        3 / (8 * (1 - 2 * sl)) := by
      rw [div_self hκpos.ne']
      dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_Mof_atTop.eventually_ge_atTop 10,
      tendsto_w3of_atTop.eventually_ge_atTop 3,
      tendsto_zM_atTop.eventually_ge_atTop 3] with N hM hw hz
    have hlogM_ne : Real.log (Mof N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Mof N))).ne'
    have hlogw_ne : Real.log (w3of N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < w3of N))).ne'
    have hlogz_ne : Real.log (zM N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < zM N))).ne'
    have hVz_ne : Taske724d7d203de1af512de02c5_V (zM N) ≠ 0 :=
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos hz).ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp [hlogM_ne, hlogw_ne, hlogz_ne, hVz_ne]
  have hfac_lim : Tendsto (fun N : ℕ =>
      (1 + 1 / ((zM N : ℝ) - 2)) ^ (8 : ℕ)) atTop (nhds 1) := by
    have hz_sub : Tendsto (fun N : ℕ => (zM N : ℝ) - 2) atTop atTop := by
      have h1 := (tendsto_natCast_atTop_atTop.comp tendsto_zM_atTop).atTop_add
        (tendsto_const_nhds (x := (-2 : ℝ)))
      refine h1.congr fun N => by dsimp [Function.comp_apply]; ring
    have hbase : Tendsto (fun N : ℕ => 1 + 1 / ((zM N : ℝ) - 2)) atTop (nhds 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hz_sub)
      rw [add_zero] at h1
      exact h1
    simpa using hbase.pow 8
  have hprod_lim := hVrat.mul hfac_lim
  rw [mul_one] at hprod_lim
  have htarget_lt : 3 / (8 * (1 - 2 * sl)) <
      (1 + sl / 20) * (3 / (8 * (1 - 2 * sl))) := by
    have hpos : 0 < 3 / (8 * (1 - 2 * sl)) := by
      dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
    nlinarith
  have hprod_ev := (hprod_lim.eventually (Iio_mem_nhds htarget_lt)).mono fun _ h => h.le
  -- Also eventually `zM N ≤ w3of N` and `N < (zM N)^9`
  have hz_le_w : ∀ᶠ N : ℕ in atTop, zM N ≤ w3of N := by
    have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 1500 - 1 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
    filter_upwards [hr.eventually_ge_atTop 4, tendsto_Mof_atTop.eventually_ge_atTop 1000] with N h1 hM
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hM499 : (2 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 : ℝ) := by
      have : (2 : ℝ) ^ (3 : ℕ) ≤ (Mof N : ℝ) := by exact_mod_cast (by omega : 8 ≤ Mof N)
      have h' := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h'
      exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num))
    have hD_ge : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) ≤ (D3of N : ℝ) := by
      have := Nat.lt_floor_add_one ((Mof N : ℝ) ^ (499 / 1000 : ℝ))
      unfold D3of; linarith
    have hhalf23 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
      have : ((1 / 2 : ℝ) : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    have hw_ge : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) ≤ (w3of N : ℝ) := by
      have h1' : ((1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ)) ^ (2 / 3 : ℝ) ≤
          (D3of N : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hD_ge (by norm_num)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMpos.le,
        show (499 / 1000 : ℝ) * (2 / 3) = 499 / 1500 by norm_num] at h1'
      have h2' : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) ≤
          (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf23 (by positivity)
      exact (h2'.trans h1').trans (Nat.le_ceil _)
    have hz_le : (zM N : ℝ) ≤ 2 * (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
      have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ))).le
      have h18 : (1 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
      unfold zM Taske724d7d203de1af512de02c5_z; linarith
    have hcmp : 2 * (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) := by
      have hmul : 4 * (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤
          (Mof N : ℝ) ^ (499 / 1500 - 1 / 8 : ℝ) * (Mof N : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [← Real.rpow_add hMpos, show (499 / 1500 - 1 / 8 : ℝ) + 1 / 8 = 499 / 1500 by ring] at hmul
      linarith
    exact_mod_cast (hz_le.trans hcmp).trans hw_ge
  filter_upwards [eventually_ge_atTop 10000, scale_order_eventually K0 hK0,
    tendsto_zM_atTop.eventually_ge_atTop 10, hz_le_w, hprod_ev]
    with N hN ⟨hy2, hyz, hz3⟩ hz10 hzw hpe h12
  have hMpos : (0 : ℝ) < (Mof N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 0 < 2 * N / 3)
  -- Express `V2 K0 N (w3of N) = V2 K0 N (zM N) * ∏_{r ∈ P2(w3) \ P2(zM)} (1 - 1/(r-1))`
  have hsubP2 : P2 K0 N (zM N) ⊆ P2 K0 N (w3of N) := by
    intro r hr
    obtain ⟨hI, hP, hnotN⟩ := Finset.mem_filter.mp hr
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, lt_of_lt_of_le hhi hzw⟩, hP, hnotN⟩
  have hV2_split : V2 K0 N (w3of N) = V2 K0 N (zM N) *
      ∏ r ∈ P2 K0 N (w3of N) \ P2 K0 N (zM N), (1 - 1 / ((r : ℝ) - 1)) := by
    unfold V2
    rw [← Finset.prod_sdiff hsubP2, mul_comm]
  -- Identify `P2(w3) \ P2(zM)` with `(Ico (zM N) (w3of N)).filter (fun r => r.Prime ∧ ¬ r ∣ N)`
  let Sall := (Finset.Ico (zM N) (w3of N)).filter Nat.Prime
  let SnotN := Sall.filter (fun r => ¬ r ∣ N)
  let Sdiv := Sall.filter (fun r => r ∣ N)
  have hdiff_eq : P2 K0 N (w3of N) \ P2 K0 N (zM N) = SnotN := by
    ext r
    simp only [Finset.mem_sdiff, P2, SnotN, Sall, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨_, hrw⟩, hrP, hrN⟩, hnot⟩
      refine ⟨⟨⟨?_, hrw⟩, hrP⟩, hrN⟩
      by_contra hlt; push Not at hlt
      exact hnot ⟨⟨by omega, hlt⟩, hrP, hrN⟩
    · rintro ⟨⟨⟨hrz, hrw⟩, hrP⟩, hrN⟩
      exact ⟨⟨⟨by omega, hrw⟩, hrP, hrN⟩, fun h => by omega⟩
  -- Identify `Taske724_V (w3of N) = Taske724_V (zM N) * ∏ r ∈ Sall, (1 - 1/(r-1))`
  have hV_split : Taske724d7d203de1af512de02c5_V (w3of N) =
      Taske724d7d203de1af512de02c5_V (zM N) * ∏ r ∈ Sall, (1 - 1 / ((r : ℝ) - 1)) := by
    unfold Taske724d7d203de1af512de02c5_V
    have hsubV : (Finset.Icc 3 (zM N - 1)).filter Nat.Prime ⊆
        (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime := by
      intro r hr
      obtain ⟨hI, hP⟩ := Finset.mem_filter.mp hr
      have hI1 := (Finset.mem_Icc.mp hI).1
      have hI2 := (Finset.mem_Icc.mp hI).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI1, by omega⟩, hP⟩
    have hsdiffV : (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime \
        (Finset.Icc 3 (zM N - 1)).filter Nat.Prime = Sall := by
      ext r
      simp only [Finset.mem_sdiff, Sall, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨⟨h3, hw⟩, hP⟩, hnot⟩
        refine ⟨⟨?_, by omega⟩, hP⟩
        by_contra hlt; push Not at hlt
        exact hnot ⟨⟨h3, by omega⟩, hP⟩
      · rintro ⟨⟨hz, hw⟩, hP⟩
        exact ⟨⟨⟨by omega, by omega⟩, hP⟩, fun h => by omega⟩
    rw [← Finset.prod_sdiff hsubV, hsdiffV, mul_comm]
  -- Split `Sall = SnotN ∪ Sdiv`
  have hSall_part : ∏ r ∈ Sall, (1 - 1 / ((r : ℝ) - 1)) =
      (∏ r ∈ SnotN, (1 - 1 / ((r : ℝ) - 1))) * (∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))) := by
    have h := Finset.prod_filter_mul_prod_filter_not Sall (fun r => r ∣ N)
      (fun r => 1 - 1 / ((r : ℝ) - 1))
    dsimp [SnotN, Sdiv]; rw [mul_comm]; exact h.symm
  have hSdiv_pos : 0 < ∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1)) := by
    refine Finset.prod_pos fun r hr => ?_
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      exact_mod_cast (by omega : 3 ≤ r)
    have : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hVz_pos : 0 < Taske724d7d203de1af512de02c5_V (zM N) :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos (by omega)
  have hSnotN_eq : ∏ r ∈ SnotN, (1 - 1 / ((r : ℝ) - 1)) =
      (Taske724d7d203de1af512de02c5_V (w3of N) / Taske724d7d203de1af512de02c5_V (zM N)) *
        (∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))⁻¹) := by
    rw [Finset.prod_inv_distrib, hV_split, mul_div_cancel_left₀ _ hVz_pos.ne', hSall_part,
      mul_assoc, mul_inv_cancel₀ hSdiv_pos.ne', mul_one]
  -- Bound `Sdiv.card ≤ 8`
  have hSdiv_card : Sdiv.card ≤ 8 := by
    have hdvd : (∏ r ∈ Sdiv, r) ∣ N :=
      prod_primes_dvd_of_dvd
        (fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2)
        (fun r hr => (Finset.mem_filter.mp hr).2)
    have hprod_le : ∏ r ∈ Sdiv, r ≤ N := Nat.le_of_dvd (by omega) hdvd
    have hpow_le : (zM N) ^ Sdiv.card ≤ ∏ r ∈ Sdiv, r := by
      calc (zM N) ^ Sdiv.card = ∏ _r ∈ Sdiv, zM N := by rw [Finset.prod_const]
        _ ≤ ∏ r ∈ Sdiv, r := Finset.prod_le_prod fun r hr =>
            (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    have hN_lt : N < (zM N) ^ 9 := by
      have hM18 : (2 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
        have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (Mof N : ℝ) := by
          unfold Mof; exact_mod_cast (by omega : 256 ≤ 2 * N / 3)
        have h' := Real.rpow_le_rpow (by positivity) h256 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
        exact h'
      have h9 : (N : ℝ) < ((zM N : ℝ)) ^ (9 : ℕ) := by
        have hNle : (N : ℝ) ≤ 2 * (Mof N : ℝ) := by
          unfold Mof; obtain ⟨k, rfl⟩ := h12
          have : 2 * (12 * k) / 3 = 8 * k := by omega
          rw [this]; push_cast; linarith
        have hM98 : (Mof N : ℝ) * (Mof N : ℝ) ^ (1 / 8 : ℝ) = ((Mof N : ℝ) ^ (1 / 8 : ℝ)) ^ (9 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le,
            show (1 / 8 : ℝ) * (9 : ℕ) = 1 + 1 / 8 by norm_num,
            Real.rpow_add hMpos, Real.rpow_one]
        have hle_z9 : ((Mof N : ℝ) ^ (1 / 8 : ℝ)) ^ (9 : ℕ) ≤ (zM N : ℝ) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 9
        have hstrict : (N : ℝ) < (Mof N : ℝ) * (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
          have : (N : ℝ) = (3 / 2 : ℝ) * (Mof N : ℝ) := by
            unfold Mof; obtain ⟨k, rfl⟩ := h12
            have : 2 * (12 * k) / 3 = 8 * k := by omega
            rw [this]; push_cast; ring
          nlinarith
        linarith
      exact_mod_cast h9
    by_contra hgt; push Not at hgt
    have h9le : (zM N) ^ 9 ≤ (zM N) ^ Sdiv.card :=
      Nat.pow_le_pow_right (by omega) hgt
    omega
  -- Bound `∏ r ∈ Sdiv, (1 - 1 / (r - 1))⁻¹ ≤ (1 + 1 / (zM N - 2)) ^ 8`
  have hSdiv_inv_le : ∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))⁻¹ ≤
      (1 + 1 / ((zM N : ℝ) - 2)) ^ (8 : ℕ) := by
    have hbase1 : (1 : ℝ) ≤ 1 + 1 / ((zM N : ℝ) - 2) := by
      have : (0 : ℝ) < (zM N : ℝ) - 2 := by
        have : (10 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast hz10
        linarith
      have := div_nonneg zero_le_one this.le
      linarith
    calc ∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))⁻¹
        ≤ ∏ _r ∈ Sdiv, (1 + 1 / ((zM N : ℝ) - 2)) := by
          refine TSw_prod_le_prod (fun r hr => ?_) (fun r hr => ?_) (fun _ _ => by linarith)
          · have hrz : zM N ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
            have hrzR : (zM N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrz
            have hzR : (10 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast hz10
            have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
            have hr2 : (r : ℝ) - 2 ≠ 0 := by linarith
            have heq : (1 - 1 / ((r : ℝ) - 1))⁻¹ = 1 + 1 / ((r : ℝ) - 2) := by
              have h1 : 1 - 1 / ((r : ℝ) - 1) = ((r : ℝ) - 2) / ((r : ℝ) - 1) := by
                field_simp [hr1]; ring
              rw [h1, inv_div]
              field_simp [hr2]; ring
            rw [heq]
            have hinv : 1 / ((r : ℝ) - 2) ≤ 1 / ((zM N : ℝ) - 2) :=
              one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (zM N : ℝ) - 2) (by linarith)
            linarith
          · have hrz : zM N ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
            have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3 ≤ r)
            have : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            exact inv_nonneg.mpr (by linarith)
      _ = (1 + 1 / ((zM N : ℝ) - 2)) ^ Sdiv.card := by rw [Finset.prod_const]
      _ ≤ (1 + 1 / ((zM N : ℝ) - 2)) ^ (8 : ℕ) := pow_le_pow_right₀ hbase1 hSdiv_card
  have hVrat_nn : 0 ≤ Taske724d7d203de1af512de02c5_V (w3of N) / Taske724d7d203de1af512de02c5_V (zM N) :=
    div_nonneg (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le hVz_pos.le
  rw [hV2_split, hdiff_eq, hSnotN_eq]
  have hstep : (Taske724d7d203de1af512de02c5_V (w3of N) / Taske724d7d203de1af512de02c5_V (zM N)) *
        (∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))⁻¹) ≤
      (1 + sl / 20) * (3 / (8 * (1 - 2 * sl))) :=
    (mul_le_mul_of_nonneg_left hSdiv_inv_le hVrat_nn).trans hpe
  calc V2 K0 N (zM N) *
        ((Taske724d7d203de1af512de02c5_V (w3of N) / Taske724d7d203de1af512de02c5_V (zM N)) *
          ∏ r ∈ Sdiv, (1 - 1 / ((r : ℝ) - 1))⁻¹)
      ≤ V2 K0 N (zM N) * ((1 + sl / 20) * (3 / (8 * (1 - 2 * sl)))) :=
        mul_le_mul_of_nonneg_left hstep (V2_pos K0 N (zM N) hy2).le
    _ = _ := by ring

/-! ### Section 2: Geometric Box Reduction for `tripleSet K0 N` -/

lemma tripleSet_pairs_eq_sum (K0 : ℝ) (N j : ℕ) :
    (((TSw_pairs (Mof N) j).filter (fun p =>
        (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2))).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 (TSw_M (Mof N) j * TSw_U (Mof N) j),
        TSw_seq (Mof N) j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0) := by
  let x := Mof N
  have hsplit : ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0) =
      ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
        TSw_alpha x j p.1 * TSw_beta x j p.2 *
          (if (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2) then (1 : ℝ) else 0) := by
    calc ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
          TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)
        = ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
            ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
              (if p.1 * p.2 = n then TSw_alpha x j p.1 * TSw_beta x j p.2 else 0) *
                (if (N - n).Prime ∧ U1 K0 N n then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold TSw_seq Taske724d7d203de1af512de02c5_convSeq
          rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul]
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
              (if p.1 * p.2 = n then TSw_alpha x j p.1 * TSw_beta x j p.2 else 0) *
                (if (N - n).Prime ∧ U1 K0 N n then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            TSw_alpha x j p.1 * TSw_beta x j p.2 *
              (if (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
          have hk := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j) :=
            Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hm.1 hk.1, Nat.mul_le_mul hm.2 hk.2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · rw [ite_eq_left rfl]
          · intro n _ hn
            rw [ite_eq_right (fun h => hn h.symm), zero_mul]
          · intro h; exact absurd hmem h
  rw [hsplit]
  unfold TSw_pairs
  rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases TSw_alpha_zero_or_one x j p.1 with h1 | h1 <;>
    rcases TSw_beta_zero_or_one x j p.2 with h2 | h2 <;>
    by_cases h3 : (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2) <;>
    simp [x, h1, h2, h3]

lemma tripleSet_card_le_box_sum (K0 : ℝ) (N : ℕ)
    (h1δ : 1 < 1 + TSw_delta (Mof N)) (hzpos : 0 < (zM N : ℝ)) :
    ((tripleSet K0 N).card : ℝ) ≤
      (∑ j ∈ Finset.range (TSw_J (Mof N)),
        ∑ n ∈ Finset.Icc 1 (TSw_M (Mof N) j * TSw_U (Mof N) j),
          TSw_seq (Mof N) j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) +
        2 * (Mof N : ℝ) * TSw_delta (Mof N) + 3 := by
  let x := Mof N
  have hδ : 0 ≤ TSw_delta x := by unfold TSw_delta; positivity
  have htri : tripleSet K0 N =
      ((TSw_Tri x).filter (fun t => (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t))).image TSw_mult := by
    rw [tripleSet, TSw_triRaw_eq_image, Finset.filter_image]
  have hinjT : Set.InjOn TSw_mult
      (↑((TSw_Tri x).filter (fun t => (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t)))) :=
    (TSw_mult_injOn x).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hcardT : ((tripleSet K0 N).card : ℝ) =
      (((TSw_Tri x).filter (fun t => (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t))).card : ℝ) := by
    rw [htri, Finset.card_image_of_injOn hinjT]
  set Cc := (TSw_Tri x).filter (fun t =>
    TSw_core x (TSw_mult t) ∧ (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t))
  set Cs := (TSw_Tri x).filter (fun t =>
    ¬ TSw_core x (TSw_mult t) ∧ (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t))
  have hsubCS : (TSw_Tri x).filter (fun t => (N - TSw_mult t).Prime ∧ U1 K0 N (TSw_mult t)) ⊆
      Cc ∪ Cs := by
    intro t ht
    have h := Finset.mem_filter.mp ht
    by_cases hc : TSw_core x (TSw_mult t)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, hc, h.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, hc, h.2⟩)
  have hdisj' : (↑(Finset.range (TSw_J x)) : Set ℕ).PairwiseDisjoint
      (fun j => (TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2))) := by
    intro j _ j' _ hne
    exact ((TSw_pairs_disjoint x h1δ hzpos hne).mono_left (Finset.filter_subset _ _)).mono_right
      (Finset.filter_subset _ _)
  have hG : ((Finset.range (TSw_J x)).biUnion
        (fun j => (TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2)))).card =
      ∑ j ∈ Finset.range (TSw_J x),
        ((TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2))).card :=
    Finset.card_biUnion hdisj'
  have hinjC : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.2.1 * t.2.2, t.1)) (↑Cc) := by
    intro t ht s hs heq
    have ht' := Finset.mem_filter.mp ht
    have hs' := Finset.mem_filter.mp hs
    obtain ⟨_, ht2, ht3, _, _, _, htle, _, _⟩ := TSw_mem_Tri ht'.1
    obtain ⟨_, hs2, hs3, _, _, _, hsle, _, _⟩ := TSw_mem_Tri hs'.1
    have h1 : t.1 = s.1 := congrArg Prod.snd heq
    have h2 : t.2.1 * t.2.2 = s.2.1 * s.2.2 := congrArg Prod.fst heq
    obtain ⟨ha, hb⟩ := TSw_pair23_inj ht2 ht3 hs2 hs3 htle hsle h2
    exact Prod.ext h1 (Prod.ext ha hb)
  have hsubC : Set.MapsTo (fun t : ℕ × ℕ × ℕ => (t.2.1 * t.2.2, t.1)) (↑Cc)
      (↑((Finset.range (TSw_J x)).biUnion
        (fun j => (TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2))))) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨hjJ, hpairs, _⟩ := TSw_core_pair x h1δ hzpos ht'.1 ht'.2.1
    refine Finset.mem_biUnion.mpr ⟨TSw_idx x t.1, Finset.mem_range.mpr hjJ, ?_⟩
    have hmul : t.2.1 * t.2.2 * t.1 = TSw_mult t := by unfold TSw_mult; ring
    exact Finset.mem_filter.mpr ⟨hpairs, by rw [hmul]; exact ht'.2.2⟩
  have hCc : Cc.card ≤ ((Finset.range (TSw_J x)).biUnion
      (fun j => (TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2)))).card :=
    Finset.card_le_card_of_injOn _ hsubC hinjC
  have hsubS : Set.MapsTo TSw_mult (↑Cs)
      (↑((Finset.Ioc (x / 2) x).filter (fun n => ¬ TSw_core x n))) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨_, _, _, _, _, _, _, hlo, hhi⟩ := TSw_mem_Tri ht'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, ht'.2.1⟩
  have hinjS : Set.InjOn TSw_mult (↑Cs) :=
    (TSw_mult_injOn x).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hCs : Cs.card ≤ ((Finset.Ioc (x / 2) x).filter (fun n => ¬ TSw_core x n)).card :=
    Finset.card_le_card_of_injOn _ hsubS hinjS
  have hcard1 : ((tripleSet K0 N).card : ℝ) ≤ (Cc.card : ℝ) + (Cs.card : ℝ) := by
    rw [hcardT]
    exact_mod_cast (Finset.card_le_card hsubCS).trans (Finset.card_union_le Cc Cs)
  have hcard2 : (Cc.card : ℝ) ≤ ∑ j ∈ Finset.range (TSw_J x),
      ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0) := by
    have h1 : (Cc.card : ℝ) ≤ ∑ j ∈ Finset.range (TSw_J x),
        (((TSw_pairs x j).filter (fun p => (N - p.1 * p.2).Prime ∧ U1 K0 N (p.1 * p.2))).card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hCc
      rwa [hG, Nat.cast_sum] at this
    exact h1.trans_eq (Finset.sum_congr rfl fun j _ => tripleSet_pairs_eq_sum K0 N j)
  have hcard3 : (Cs.card : ℝ) ≤ 2 * (x : ℝ) * TSw_delta x + 3 :=
    (Nat.cast_le.mpr hCs).trans (TSw_shell_card x hδ)
  linarith

/-! ### Section 3: CRT Expansion, Bilinear BV Error, and Coprimality Defect -/

/-- Two-way CRT congruence identity for `n ≤ N`: `d2 ∣ (N - n) ∧ n ≡ a [MOD d1] ↔ n ≡ c [MOD d1*d2]`. -/
lemma crt_two_way {N d1 d2 a : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hcop12 : Nat.Coprime d1 d2) (ha_lt : a < d1) (ha_cop : Nat.Coprime a d1)
    (hN_cop2 : Nat.Coprime N d2) :
    ∃ c : ℕ, c < d1 * d2 ∧ Nat.Coprime c (d1 * d2) ∧
      ∀ n : ℕ, n ≤ N → ((d2 ∣ (N - n) ∧ HMod.hMod n d1 = a) ↔ HMod.hMod n (d1 * d2) = c) := by
  have hd12 : 0 < d1 * d2 := Nat.mul_pos hd1 hd2
  let crt := Nat.chineseRemainder hcop12 a (HMod.hMod N d2)
  let c := HMod.hMod crt.val (d1 * d2)
  have hc_lt : c < d1 * d2 := Nat.mod_lt _ hd12
  have hc_mod1 : HMod.hMod c d1 = a := by
    have h1 : HMod.hMod c d1 = HMod.hMod crt.val d1 := Nat.mod_mod_of_dvd crt.val (dvd_mul_right d1 d2)
    rw [h1, crt.property.1, Nat.mod_eq_of_lt ha_lt]
  have hc_mod2 : HMod.hMod c d2 = HMod.hMod N d2 := by
    have h1 : HMod.hMod c d2 = HMod.hMod crt.val d2 := Nat.mod_mod_of_dvd crt.val (dvd_mul_left d2 d1)
    rw [h1, crt.property.2, Nat.mod_mod]
  have hc_cop : Nat.Coprime c (d1 * d2) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_mod1]; exact ha_cop
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc_mod2, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hN_cop2
  refine ⟨c, hc_lt, hc_cop, fun n hnN => ?_⟩
  have hd2_iff : d2 ∣ (N - n) ↔ HMod.hMod n d2 = HMod.hMod N d2 := by
    constructor
    · intro ⟨k, hk⟩
      have hNeq : N = n + d2 * k := by omega
      rw [hNeq, Nat.add_mul_mod_self_left]
    · intro hmod
      have hNdiv := Nat.div_add_mod N d2
      have hndiv := Nat.div_add_mod n d2
      have hqle : n / d2 ≤ N / d2 := by
        by_contra hlt; push Not at hlt
        have : N / d2 + 1 ≤ n / d2 := by omega
        have : d2 * (N / d2) + d2 ≤ d2 * (n / d2) := by
          calc d2 * (N / d2) + d2 = d2 * (N / d2 + 1) := by ring
            _ ≤ d2 * (n / d2) := Nat.mul_le_mul_left d2 this
        omega
      refine ⟨N / d2 - n / d2, ?_⟩
      have hmul : d2 * (N / d2 - n / d2) + d2 * (n / d2) = d2 * (N / d2) := by
        rw [← mul_add, Nat.sub_add_cancel hqle]
      omega
  constructor
  · rintro ⟨hd2_dvd, hn1⟩
    have hn2 : HMod.hMod n d2 = HMod.hMod N d2 := hd2_iff.mp hd2_dvd
    have hmod1 : n ≡ c [MOD d1] := by change HMod.hMod n d1 = HMod.hMod c d1; rw [hn1, hc_mod1]
    have hmod2 : n ≡ c [MOD d2] := by change HMod.hMod n d2 = HMod.hMod c d2; rw [hn2, hc_mod2]
    have hmod12 : n ≡ c [MOD d1 * d2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop12).mp ⟨hmod1, hmod2⟩
    change HMod.hMod n (d1 * d2) = HMod.hMod c (d1 * d2) at hmod12
    rwa [Nat.mod_eq_of_lt hc_lt] at hmod12
  · intro hn12
    have hn1 : HMod.hMod n d1 = a := by
      have := congrArg (fun z => HMod.hMod z d1) hn12
      simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right d1 d2), hc_mod1] using this
    have hn2 : HMod.hMod n d2 = HMod.hMod N d2 := by
      have := congrArg (fun z => HMod.hMod z d2) hn12
      simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left d2 d1), hc_mod2] using this
    exact ⟨hd2_iff.mpr hn2, hn1⟩

set_option maxHeartbeats 1600000 in
/-- Product-sieve expansion and error bound for a single box `j`. -/
lemma triple_box_weighted_le {K0 : ℝ} {N j : ℕ}
    (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hy2 : 2 ≤ y0 K0 N) (hw_le : w3of N ≤ N / 3) (hMU_le : TSw_M (Mof N) j * TSw_U (Mof N) j ≤ N)
    (hcert : IsUpperRosserCertificate (P2Prod K0 N (w3of N)) (D3of N)) :
    let x := Mof N
    let wB1 := brunW K0 N (2 * truncT N)
    let wB2 := upperRosserWeight (P2Prod K0 N (w3of N)) (D3of N)
    let D1set := (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N)
    let D2set := (P2Prod K0 N (w3of N)).divisors.filter (fun d2 => d2 < D3of N)
    (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) ≤
      (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
        (p2Sieve K0 N (w3of N) hy2).mainSum wB2 *
        (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) +
      (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) +
      (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
        omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) := by
  intro x wB1 wB2 D1set D2set
  -- Step 1: Pointwise sieve upper bound on `Icc 1 (M_j * U_j)`
  have hpt : (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) ≤
      ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) *
          (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hseq_nn : 0 ≤ TSw_seq x j n := TSw_seq_nonneg x j n
    have hb1_nn : (0 : ℝ) ≤ ∑ d1 ∈ (P1Prod K0 N).divisors,
        wB1 d1 * (if badDiv K0 N d1 n then 1 else 0) := by
      have h := (brunInd_bounds K0 N (truncT N) n).2
      exact le_trans (by split_ifs <;> norm_num) h
    have hb2_nn : (0 : ℝ) ≤ ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
        wB2 d2 * (if d2 ∣ (N - n) then 1 else 0) := by
      rw [sum_divisors_P2Prod_ite]
      have h := upperRosserWeight_divisor_sum hcert
        (Nat.gcd_dvd_left (P2Prod K0 N (w3of N)) (N - n))
      exact le_trans (by split_ifs <;> norm_num) h
    by_cases hcond : (N - n).Prime ∧ U1 K0 N n
    · rw [ite_eq_left hcond, mul_one]
      have hb1_ge1 : (1 : ℝ) ≤ ∑ d1 ∈ (P1Prod K0 N).divisors,
          wB1 d1 * (if badDiv K0 N d1 n then 1 else 0) := by
        have h := (brunInd_bounds K0 N (truncT N) n).2
        rwa [ite_eq_left hcond.2] at h
      -- Show `U2 K0 N (w3of N) n` (if `TSw_seq x j n = 0`, trivial; if `> 0`, `n ≤ x = 2N/3`, so `N - n ≥ N/3 ≥ w3`)
      by_cases h0 : TSw_seq x j n = 0
      · rw [h0, zero_mul, zero_mul]
      · have hpos : 0 < TSw_seq x j n := lt_of_le_of_ne hseq_nn (Ne.symm h0)
        obtain ⟨m, k, hm, hk, hmk, hα, hβ⟩ := TSw_seq_pos_iff hpos
        have hpair : (m, k) ∈ TSw_pairs x j :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hk⟩, hα, hβ⟩
        have hn_le_x : n ≤ x := by
          have h1 := TSw_pair_prod_le hpair
          have h2 : k * m = n := by rw [mul_comm, hmk]
          rw [h2] at h1; exact_mod_cast h1
        have hNm_ge : N / 3 ≤ N - n := by
          have hxN : x = 2 * N / 3 := rfl
          obtain ⟨kN, rfl⟩ := h12; omega
        have hU2 : U2 K0 N (w3of N) n := by
          intro r hr hdvd
          obtain ⟨hI, hrP, _⟩ := Finset.mem_filter.mp hr
          have hr_lt : r < w3of N := (Finset.mem_Ioo.mp hI).2
          have heq := (Nat.prime_dvd_prime_iff_eq hrP hcond.1).mp hdvd
          omega
        have hb2_ge1 : (1 : ℝ) ≤ ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            wB2 d2 * (if d2 ∣ (N - n) then 1 else 0) := by
          rw [sum_divisors_P2Prod_ite]
          have h := upperRosserWeight_divisor_sum hcert
            (Nat.gcd_dvd_left (P2Prod K0 N (w3of N)) (N - n))
          have hgcd1 : Nat.gcd (P2Prod K0 N (w3of N)) (N - n) = 1 :=
            (U2_iff_coprime_P2Prod.mp hU2).gcd_eq_one
          rwa [ite_eq_left hgcd1] at h
        have hprod1 : (1 : ℝ) ≤
            (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) *
            (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0)) := by
          nlinarith
        calc TSw_seq x j n = TSw_seq x j n * 1 := by ring
          _ ≤ TSw_seq x j n *
                ((∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) *
                 (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0))) :=
              mul_le_mul_of_nonneg_left hprod1 hseq_nn
          _ = _ := by ring
    · rw [ite_eq_right hcond, mul_zero]
      exact mul_nonneg (mul_nonneg hseq_nn hb1_nn) hb2_nn
  -- Step 2: Expand the double divisor sum on `D1set × D2set`
  have hw1_supp : ∀ d1 : ℕ, ¬ d1.primeFactors.card ≤ 2 * truncT N → wB1 d1 = 0 := by
    intro d1 hgt; dsimp [wB1, brunW]; rw [ite_eq_right (fun h => hgt h.2)]
  have hw2_supp : ∀ d2 : ℕ, d2 ∣ P2Prod K0 N (w3of N) → ¬ d2 < D3of N → wB2 d2 = 0 :=
    upperRosserWeight_hasUpperLevelSupport (P2Prod K0 N (w3of N)) (D3of N)
  have hw1_bd : ∀ d1 : ℕ, |wB1 d1| ≤ 1 := by
    intro d1; dsimp [wB1, brunW]
    split_ifs
    · rw [abs_pow, abs_neg, abs_one, one_pow]
    · simp
  have hw2_bd : ∀ d2 : ℕ, |wB2 d2| ≤ 1 := fun d2 => abs_upperRosserWeight_le_one _ _ d2
  have hexp : (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) *
          (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0))) =
      ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          ∑ a ∈ resSet K0 N d1,
            ∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a),
              TSw_seq x j n := by
    have hinner : ∀ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n *
          (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) *
          (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0)) =
        ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          wB1 d1 * wB2 d2 *
            (if badDiv K0 N d1 n ∧ d2 ∣ (N - n) then TSw_seq x j n else 0) := by
      intro n _
      have h1 : (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0)) =
          ∑ d1 ∈ D1set, wB1 d1 * (if badDiv K0 N d1 n then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d1 hd1 hnot => ?_
        have hgt : ¬ d1.primeFactors.card ≤ 2 * truncT N := fun h =>
          hnot (Finset.mem_filter.mpr ⟨hd1, h⟩)
        rw [hw1_supp d1 hgt, zero_mul]
      have h2 : (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0)) =
          ∑ d2 ∈ D2set, wB2 d2 * (if d2 ∣ (N - n) then 1 else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d2 hd2 hnot => ?_
        have hge : ¬ d2 < D3of N := fun h => hnot (Finset.mem_filter.mpr ⟨hd2, h⟩)
        rw [hw2_supp d2 (Nat.dvd_of_mem_divisors hd2) hge, zero_mul]
      rw [h1, h2, Finset.mul_sum (s := D1set), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      by_cases hb1 : badDiv K0 N d1 n <;> by_cases hb2 : d2 ∣ (N - n) <;> simp [hb1, hb2]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd1).1
    have hsplit_a : ∀ n : ℕ,
        (if badDiv K0 N d1 n ∧ d2 ∣ (N - n) then TSw_seq x j n else 0) =
        ∑ a ∈ resSet K0 N d1,
          if d2 ∣ (N - n) ∧ HMod.hMod n d1 = a then TSw_seq x j n else 0 := by
      intro n
      by_cases h2 : d2 ∣ (N - n)
      · by_cases h1 : badDiv K0 N d1 n
        · rw [ite_eq_left ⟨h1, h2⟩]
          have hmem : HMod.hMod n d1 ∈ resSet K0 N d1 := by
            unfold resSet
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hd1_pos),
              badDiv_mod_iff.mpr h1⟩
          rw [Finset.sum_eq_single (HMod.hMod n d1)]
          · rw [ite_eq_left ⟨h2, rfl⟩]
          · intro a _ hne; rw [ite_eq_right (fun h => hne h.2.symm)]
          · intro hnot; exact absurd hmem hnot
        · rw [ite_eq_right (fun h => h1 h.1)]
          symm
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [ite_eq_right]
          intro ⟨_, hmod⟩
          have ha_bad : badDiv K0 N d1 a := (Finset.mem_filter.mp ha).2
          exact h1 (badDiv_mod_iff.mp (hmod.symm ▸ ha_bad))
      · rw [ite_eq_right (fun h => h2 h.2)]
        symm
        exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun h => h2 h.1)
    simp_rw [hsplit_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  -- Step 3: Rewrite the main term using `D1set`, `D2set`, and `p2Sieve_mainSum_eq`
  have hmain_eq : (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) *
        (p2Sieve K0 N (w3of N) hy2).mainSum wB2 *
        (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) =
      ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          ∑ _a ∈ resSet K0 N d1,
            (1 / ((d1 * d2).totient : ℝ)) *
              (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) := by
    rw [p2Sieve_mainSum_eq]
    have h1 : (∑ d1 ∈ (P1Prod K0 N).divisors, wB1 d1 * omega1 K0 N d1) =
        ∑ d1 ∈ D1set, wB1 d1 * omega1 K0 N d1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d1 hd1 hnot => ?_
      have hgt : ¬ d1.primeFactors.card ≤ 2 * truncT N := fun h =>
        hnot (Finset.mem_filter.mpr ⟨hd1, h⟩)
      rw [hw1_supp d1 hgt, zero_mul]
    have h2 : (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors, wB2 d2 / (d2.totient : ℝ)) =
        ∑ d2 ∈ D2set, wB2 d2 / (d2.totient : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d2 hd2 hnot => ?_
      have hge : ¬ d2 < D3of N := fun h => hnot (Finset.mem_filter.mpr ⟨hd2, h⟩)
      rw [hw2_supp d2 (Nat.dvd_of_mem_divisors hd2) hge, zero_div]
    rw [h1, h2, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.mul_sum (s := D2set), Finset.sum_mul (s := D2set)]
    refine Finset.sum_congr rfl fun d2 hd2 => ?_
    have hcop12 : Nat.Coprime d1 d2 := by
      have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
      have hd2_dvd : d2 ∣ P2Prod K0 N (w3of N) := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
      refine Nat.Coprime.coprime_dvd_left hd1_dvd (Nat.Coprime.coprime_dvd_right hd2_dvd ?_)
      unfold P1Prod P2Prod
      rw [Nat.coprime_prod_left_iff]
      intro r hr
      rw [Nat.coprime_prod_right_iff]
      intro s hs
      have hrP := (Finset.mem_filter.mp hr).2.1
      have hsP := (Finset.mem_filter.mp hs).2.1
      have hr_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
      have hs_gt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hs).1).1
      exact (Nat.coprime_primes hrP hsP).mpr (by omega)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.totient_mul hcop12, Nat.cast_mul]
    unfold omega1
    ring
  -- Step 4: Bound difference `hexp - hmain_eq` term-by-term using `crt_two_way` + `conv_class_le`
  have hdiff : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          ∑ a ∈ resSet K0 N d1,
            ∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a),
              TSw_seq x j n) -
      (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          ∑ _a ∈ resSet K0 N d1,
            (1 / ((d1 * d2).totient : ℝ)) *
              (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)) ≤
      (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) +
      (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
        omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) := by
    have hsub_sum : ∀ d1 ∈ D1set, ∀ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          (∑ a ∈ resSet K0 N d1,
            ((∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
              (1 / ((d1 * d2).totient : ℝ)) *
                (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n))) ≤
        ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2) +
          omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
      intro d1 hd1 d2 hd2
      have hd1_dvd : d1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
      have hd2_dvd : d2 ∣ P2Prod K0 N (w3of N) := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
      have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd1).1
      have hd2_pos : 0 < d2 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd2).1
      have hcop12 : Nat.Coprime d1 d2 := by
        refine Nat.Coprime.coprime_dvd_left hd1_dvd (Nat.Coprime.coprime_dvd_right hd2_dvd ?_)
        unfold P1Prod P2Prod
        rw [Nat.coprime_prod_left_iff]
        intro r hr
        rw [Nat.coprime_prod_right_iff]
        intro s hs
        have hrP := (Finset.mem_filter.mp hr).2.1
        have hsP := (Finset.mem_filter.mp hs).2.1
        have hr_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        have hs_gt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hs).1).1
        exact (Nat.coprime_primes hrP hsP).mpr (by omega)
      have hN_cop2 : Nat.Coprime N d2 := by
        refine Nat.Coprime.coprime_dvd_right hd2_dvd ?_
        unfold P2Prod
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        have hrP := (Finset.mem_filter.mp hr).2.1
        have hrnotN := (Finset.mem_filter.mp hr).2.2
        exact (hrP.coprime_iff_not_dvd.mpr hrnotN).symm
      have hper_a : ∀ a ∈ resSet K0 N d1,
          |(∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
              (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
            (1 / ((d1 * d2).totient : ℝ)) *
              (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)| ≤
          t3CharSum x j (d1 * d2) +
            (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
        intro a ha
        have ha_lt : a < d1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha_cop : Nat.Coprime a d1 := (resSet_coprime h12 hN hd1_dvd ha).2
        obtain ⟨c, hc_lt, hc_cop, hiff⟩ := crt_two_way hd1_pos hd2_pos hcop12 ha_lt ha_cop hN_cop2
        have hflt_eq : (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
            (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a) =
            (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
              (fun n => HMod.hMod n (d1 * d2) = HMod.hMod c (d1 * d2)) := by
          ext n
          simp only [Finset.mem_filter, Nat.mod_eq_of_lt hc_lt]
          constructor
          · rintro ⟨hnI, h21⟩
            exact ⟨hnI, (hiff n (le_trans (Finset.mem_Icc.mp hnI).2 hMU_le)).mp h21⟩
          · rintro ⟨hnI, hmod⟩
            exact ⟨hnI, (hiff n (le_trans (Finset.mem_Icc.mp hnI).2 hMU_le)).mpr hmod⟩
        have hrew : (∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
              (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
            (1 / ((d1 * d2).totient : ℝ)) *
              (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) =
            Taske724d7d203de1af512de02c5_convDelta (TSw_alpha x j) (TSw_beta x j)
              (TSw_M x j) (TSw_U x j) (d1 * d2) c -
            (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
          rw [hflt_eq, TSw_sum_split_coprime x j (d1 * d2)]
          unfold Taske724d7d203de1af512de02c5_convDelta TSw_seq
          rw [Finset.sum_filter (p := fun n => Nat.Coprime n (d1 * d2))]
          ring
        rw [hrew]
        have hconv := Taske724d7d203de1af512de02c5_conv_class_le
          (TSw_alpha x j) (TSw_beta x j) (TSw_M x j) (TSw_U x j)
          (d1 * d2) c (Nat.mul_pos hd1_pos hd2_pos) hc_lt hc_cop
        have hdef_nn : 0 ≤ (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2) :=
          mul_nonneg (by positivity) (TSw_defect_nonneg x j (d1 * d2))
        calc |Taske724d7d203de1af512de02c5_convDelta (TSw_alpha x j) (TSw_beta x j)
                (TSw_M x j) (TSw_U x j) (d1 * d2) c -
              (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2)|
            ≤ |Taske724d7d203de1af512de02c5_convDelta (TSw_alpha x j) (TSw_beta x j)
                (TSw_M x j) (TSw_U x j) (d1 * d2) c| +
              |(1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2)| := abs_sub _ _
          _ ≤ t3CharSum x j (d1 * d2) +
              (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
              rw [abs_of_nonneg hdef_nn]; exact add_le_add_left hconv _
      have hw12 : |wB1 d1 * wB2 d2| ≤ 1 := by
        rw [abs_mul]
        calc |wB1 d1| * |wB2 d2| ≤ 1 * 1 := mul_le_mul (hw1_bd d1) (hw2_bd d2) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have htot_eq : ((resSet K0 N d1).card : ℝ) *
            ((1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2)) =
          omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
        rw [Nat.totient_mul hcop12, Nat.cast_mul]; unfold omega1; ring
      calc wB1 d1 * wB2 d2 *
            (∑ a ∈ resSet K0 N d1,
              ((∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                  (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
                (1 / ((d1 * d2).totient : ℝ)) *
                  (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)))
          ≤ |wB1 d1 * wB2 d2 *
              (∑ a ∈ resSet K0 N d1,
                ((∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                    (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
                  (1 / ((d1 * d2).totient : ℝ)) *
                    (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)))| := le_abs_self _
        _ = |wB1 d1 * wB2 d2| *
              |∑ a ∈ resSet K0 N d1,
                ((∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                    (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
                  (1 / ((d1 * d2).totient : ℝ)) *
                    (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n))| := abs_mul _ _
        _ ≤ 1 * ∑ a ∈ resSet K0 N d1,
              |(∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                  (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
                (1 / ((d1 * d2).totient : ℝ)) *
                  (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)| :=
            mul_le_mul hw12 (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ _a ∈ resSet K0 N d1,
              (t3CharSum x j (d1 * d2) +
                (1 / ((d1 * d2).totient : ℝ)) * TSw_defectSum x j (d1 * d2)) := by
            rw [one_mul]; exact Finset.sum_le_sum hper_a
        _ = ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2) +
              omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_add, htot_eq]
    have hdef_sub : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) ≤
        ∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
          omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) := by
      have hterm_nn : ∀ d1 d2, 0 ≤ omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) :=
        fun d1 d2 => mul_nonneg (mul_nonneg (by unfold omega1; positivity) (by positivity))
          (TSw_defect_nonneg x j (d1 * d2))
      have hsub1 : D1set ⊆ (P1Prod K0 N).divisors := Finset.filter_subset _ _
      have hsub2 : D2set ⊆ (P2Prod K0 N (w3of N)).divisors := Finset.filter_subset _ _
      have h1 : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) ≤
          ∑ d1 ∈ D1set, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) :=
        Finset.sum_le_sum fun d1 _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun d2 _ _ => hterm_nn d1 d2
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun d1 _ _ =>
        Finset.sum_nonneg fun d2 _ => hterm_nn d1 d2)
    have hrew_sub : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          wB1 d1 * wB2 d2 *
            ∑ a ∈ resSet K0 N d1,
              ∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                  (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a),
                TSw_seq x j n) -
        (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          wB1 d1 * wB2 d2 *
            ∑ _a ∈ resSet K0 N d1,
              (1 / ((d1 * d2).totient : ℝ)) *
                (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n)) =
        ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          wB1 d1 * wB2 d2 *
            (∑ a ∈ resSet K0 N d1,
              ((∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                  (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a), TSw_seq x j n) -
                (1 / ((d1 * d2).totient : ℝ)) *
                  (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrew_sub]
    calc _ ≤ ∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
            (((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2) +
              omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hsub_sum d1 hd1 d2 hd2
      _ = (∑ d1 ∈ D1set, ∑ d2 ∈ D2set, ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) +
          (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ (∑ d1 ∈ D1set, ∑ d2 ∈ D2set, ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) +
          (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) := by
          exact add_le_add le_rfl hdef_sub
  have h1 : (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
        TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) ≤
      (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
        wB1 d1 * wB2 d2 *
          ∑ a ∈ resSet K0 N d1,
            ∑ n ∈ (Finset.Icc 1 (TSw_M x j * TSw_U x j)).filter
                (fun n => d2 ∣ (N - n) ∧ HMod.hMod n d1 = a),
              TSw_seq x j n) := hpt.trans_eq hexp
  have h2 := sub_le_iff_le_add'.mp hdiff
  rw [← hmain_eq, ← add_assoc] at h2
  exact h1.trans h2

/-- Bound on `∑ d1 | P1Prod K0 N, omega1 K0 N d1 ≤ (Taske724_V (w3of N))⁻¹ ^ 2`. -/
lemma sum_omega1_le_inv_V_sq {K0 : ℝ} {N : ℕ}
    (h12 : 12 ∣ N) (hN : 12 ≤ N) (hyw : y0 K0 N < w3of N) :
    ∑ d1 ∈ (P1Prod K0 N).divisors, omega1 K0 N d1 ≤
      (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (2 : ℕ) := by
  have hsq : Squarefree (P1Prod K0 N) := P1Prod_squarefree K0 N
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hsq]
  have htot_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (s.prod id).totient = ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert q t hqt ih =>
      intro hpr
      have hqP := hpr q (Finset.mem_insert_self q t)
      have htP : ∀ r ∈ t, r.Prime := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime q (t.prod id) := by
        change Nat.Coprime q (∏ r ∈ t, r)
        rw [Nat.coprime_prod_right_iff]
        intro r hr
        exact (Nat.coprime_primes hqP (htP r hr)).mpr (fun e => hqt (e ▸ hr))
      rw [Finset.prod_insert hqt, Finset.prod_insert hqt]
      change (q * t.prod id).totient = _
      rw [Nat.totient_mul hcop, Nat.totient_prime hqP, ih htP]
  have hstep : ∀ s ∈ (P1Prod K0 N).primeFactors.powerset,
      omega1 K0 N (s.prod id) =
        ∏ p ∈ s, ((localCount K0 N p : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    have hsub : s ⊆ P1 K0 N := by
      rw [← P1Prod_primeFactors K0 N]; exact Finset.mem_powerset.mp hs
    have hpr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    have hdvd : s.prod id ∣ P1Prod K0 N := by
      unfold P1Prod
      rw [← Finset.prod_sdiff hsub]
      change (∏ p ∈ s, p) ∣ _
      exact dvd_mul_left _ _
    have hpf_s : (s.prod id).primeFactors = s := primeFactors_prod_of_primes s hpr
    have htot : ((s.prod id).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
      rw [htot_gen s hpr, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hpr p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    unfold omega1
    rw [resSet_card h12 hN hdvd, hpf_s, htot, Nat.cast_prod, ← Finset.prod_div_distrib]
  rw [Finset.sum_congr rfl hstep, TSw_sum_powerset_prod, P1Prod_primeFactors]
  have hsub_all : P1 K0 N ⊆ (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime := by
    intro r hr
    obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hr
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hP⟩
  have hfac_le : ∀ r ∈ P1 K0 N,
      1 + (localCount K0 N r : ℝ) / ((r : ℝ) - 1) ≤ (1 - 1 / ((r : ℝ) - 1))⁻¹ ^ (2 : ℕ) := by
    intro r hr
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hlc : (localCount K0 N r : ℝ) ≤ 2 := by
      unfold localCount; split_ifs <;> norm_num
    set u : ℝ := 1 / ((r : ℝ) - 1)
    have hu_nn : 0 ≤ u := div_nonneg zero_le_one (by linarith)
    have hu_le : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h1 : 1 + (localCount K0 N r : ℝ) / ((r : ℝ) - 1) ≤ 1 + 2 * u := by
      have : (localCount K0 N r : ℝ) / ((r : ℝ) - 1) = (localCount K0 N r : ℝ) * u := by
        dsimp [u]; ring
      rw [this]; nlinarith
    have h2 : 1 + 2 * u ≤ (1 + u) ^ (2 : ℕ) := by nlinarith
    have h3 : 1 + u ≤ (1 - u)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - u)]
      nlinarith
    have h4 : (1 + u) ^ (2 : ℕ) ≤ (1 - u)⁻¹ ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h3 2
    linarith
  calc ∏ r ∈ P1 K0 N, (1 + (localCount K0 N r : ℝ) / ((r : ℝ) - 1))
      ≤ ∏ r ∈ P1 K0 N, (1 - 1 / ((r : ℝ) - 1))⁻¹ ^ (2 : ℕ) :=
        TSw_prod_le_prod hfac_le
          (fun r hr => by
            have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
            have : 0 ≤ (localCount K0 N r : ℝ) / ((r : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
            linarith)
          (fun r _ => sq_nonneg _)
    _ ≤ ∏ r ∈ (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime, (1 - 1 / ((r : ℝ) - 1))⁻¹ ^ (2 : ℕ) := by
        refine TSw_prod_mono_subset hsub_all fun r hr => ?_
        have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hu_le : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h1 : (1 : ℝ) ≤ (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
          rw [← one_div, one_le_div (by linarith)]; linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)]
        have := pow_le_pow_left₀ zero_le_one h1 2
        simpa using this
    _ = (∏ r ∈ (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime, (1 - 1 / ((r : ℝ) - 1)))⁻¹ ^ (2 : ℕ) := by
        rw [Finset.prod_pow, Finset.prod_inv_distrib]
    _ = (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (2 : ℕ) := rfl

/-- Total coprimality defect bound for box `j`. -/
lemma triple_box_defect_le {K0 : ℝ} {N j : ℕ}
    (h12 : 12 ∣ N) (hN : 12 ≤ N)
    (hyz : y0 K0 N < zM N) (hw_le_y : w3of N ≤ yM N) (hyw : y0 K0 N < w3of N) (hz2 : 2 ≤ zM N) :
    let x := Mof N
    ∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
      omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2) ≤
      ((TSw_pairs x j).card : ℝ) * (((zM N : ℝ) - 1)⁻¹ *
        (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) := by
  intro x
  have hswap : (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
        omega1 K0 N d1 * (1 / (d2.totient : ℝ)) * TSw_defectSum x j (d1 * d2)) =
      ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
        TSw_alpha x j p.1 * TSw_beta x j p.2 *
          (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) *
              (if ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) then 1 else 0)) := by
    calc _ = ∑ d1 ∈ (P1Prod K0 N).divisors,
            ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
              ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
                omega1 K0 N d1 * (1 / (d2.totient : ℝ)) *
                  (if ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) then
                    TSw_alpha x j p.1 * TSw_beta x j p.2 else 0) := by
            refine Finset.sum_congr rfl fun d1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            rw [TSw_defect_eq, Finset.mul_sum]
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            ∑ d1 ∈ (P1Prod K0 N).divisors,
              ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
                omega1 K0 N d1 * (1 / (d2.totient : ℝ)) *
                  (if ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) then
                    TSw_alpha x j p.1 * TSw_beta x j p.2 else 0) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d2 _ => ?_
            by_cases hc : Nat.Coprime (p.1 * p.2) (d1 * d2) <;> simp [hc]; ring
  rw [hswap]
  -- Bound the inner double sum for every `p ∈ TSw_pairs x j`
  have hP2_sf : Squarefree (P2Prod K0 N (w3of N)) := P2Prod_squarefree K0 N (w3of N)
  have hP2_prod_le : ∏ r ∈ (P2Prod K0 N (w3of N)).primeFactors, (1 + 1 / ((r : ℝ) - 1)) ≤
      (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ := by
    rw [P2Prod_primeFactors]
    have hsub : P2 K0 N (w3of N) ⊆ (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime := by
      intro r hr
      obtain ⟨hI, hP, _⟩ := Finset.mem_filter.mp hr
      have hlo := (Finset.mem_Ioo.mp hI).1
      have hhi := (Finset.mem_Ioo.mp hI).2
      have hr3 : 3 ≤ r := by
        have := hP.two_le
        have h2 : ¬ (2 ∣ N) → False := fun h => h (dvd_trans (by decide : 2 ∣ 12) h12)
        have hr_ne2 : r ≠ 2 := fun e => (Finset.mem_filter.mp hr).2.2 (e ▸ dvd_trans (by decide : 2 ∣ 12) h12)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr3, by omega⟩, hP⟩
    calc ∏ r ∈ P2 K0 N (w3of N), (1 + 1 / ((r : ℝ) - 1))
        ≤ ∏ r ∈ P2 K0 N (w3of N), (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
          refine TSw_prod_le_prod (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
          · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
              have hmem := hsub hr
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
            have hu : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - 1 / ((r : ℝ) - 1))]
            have : 0 ≤ 1 / ((r : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            nlinarith
          · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2.1.two_le
            have : 0 ≤ 1 / ((r : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
          · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
              have hmem := hsub hr
              exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
            have hu : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
            exact inv_nonneg.mpr (by linarith)
      _ ≤ ∏ r ∈ (Finset.Icc 3 (w3of N - 1)).filter Nat.Prime, (1 - 1 / ((r : ℝ) - 1))⁻¹ := by
          refine TSw_prod_mono_subset hsub fun r hr => ?_
          have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          have hu : 1 / ((r : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          rw [← one_div, one_le_div (by linarith)]
          linarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)]
      _ = (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ := by
          rw [Finset.prod_inv_distrib]; rfl
  have hterm : ∀ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
      TSw_alpha x j p.1 * TSw_beta x j p.2 *
        (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
          omega1 K0 N d1 * (1 / (d2.totient : ℝ)) *
            (if ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) then 1 else 0)) ≤
      TSw_alpha x j p.1 * TSw_beta x j p.2 *
        (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) := by
    intro p hp
    rcases TSw_alpha_zero_or_one x j p.1 with ha | ha <;>
      rcases TSw_beta_zero_or_one x j p.2 with hb | hb
    · rw [ha, hb]; simp
    · rw [ha, hb]; simp
    · rw [ha, hb]; simp
    · rw [ha, hb, one_mul, one_mul, one_mul]
      obtain ⟨⟨p2, p3, hp2, hp3, hroot, hle, hmeq⟩, _, _⟩ := TSw_alpha_spec ha
      obtain ⟨hL, _, hkP⟩ := TSw_beta_spec hb
      have hk_ge_z : zM N ≤ p.2 := le_trans (TSw_L_ge (x := x) (j := j)) hL
      have hkdvd : ∀ d1 ∈ (P1Prod K0 N).divisors, ∀ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
          ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) → p.2 ∣ d2 := by
        intro d1 hd1 d2 hd2 hnc
        obtain ⟨r, hrP, hrg⟩ := Nat.exists_prime_and_dvd hnc
        have hr_mk : r ∣ p.1 * p.2 := dvd_trans hrg (Nat.gcd_dvd_left _ _)
        have hr_d12 : r ∣ d1 * d2 := dvd_trans hrg (Nat.gcd_dvd_right _ _)
        have hr_lt_w : r < w3of N := by
          rcases hrP.dvd_mul.mp hr_d12 with hr1 | hr2
          · have hmem : r ∈ (P1Prod K0 N).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hrP, dvd_trans hr1 (Nat.dvd_of_mem_divisors hd1),
                (P1Prod_squarefree K0 N).ne_zero⟩
            rw [P1Prod_primeFactors] at hmem
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
            omega
          · have hmem : r ∈ (P2Prod K0 N (w3of N)).primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hrP, dvd_trans hr2 (Nat.dvd_of_mem_divisors hd2),
                hP2_sf.ne_zero⟩
            rw [P2Prod_primeFactors] at hmem
            exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hmem).1).2
        have hr_eq_k : r = p.2 := by
          rcases hrP.dvd_mul.mp hr_mk with hrm | hrk
          · exfalso
            rw [hmeq] at hrm
            rcases hrP.dvd_mul.mp hrm with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hrP hp2).mp h2
              have : yM N < p2 := hroot
              omega
            · have := (Nat.prime_dvd_prime_iff_eq hrP hp3).mp h3
              have : yM N < p2 := hroot
              omega
          · exact (Nat.prime_dvd_prime_iff_eq hrP hkP).mp hrk
        subst hr_eq_k
        rcases hrP.dvd_mul.mp hr_d12 with hr1 | hr2
        · exfalso
          have hmem : p.2 ∈ (P1Prod K0 N).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrP, dvd_trans hr1 (Nat.dvd_of_mem_divisors hd1),
              (P1Prod_squarefree K0 N).ne_zero⟩
          rw [P1Prod_primeFactors] at hmem
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
          omega
        · exact hr2
      have hfactor : (∑ d1 ∈ (P1Prod K0 N).divisors, ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            omega1 K0 N d1 * (1 / (d2.totient : ℝ)) *
              (if ¬ Nat.Coprime (p.1 * p.2) (d1 * d2) then 1 else 0)) ≤
          (∑ d1 ∈ (P1Prod K0 N).divisors, omega1 K0 N d1) *
            (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
              if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun d1 hd1 => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d2 hd2 => ?_
        have hom_nn : 0 ≤ omega1 K0 N d1 := by unfold omega1; positivity
        by_cases hnc : Nat.Coprime (p.1 * p.2) (d1 * d2)
        · rw [ite_eq_right (fun h => h hnc), mul_zero]
          split_ifs
          · exact mul_nonneg hom_nn (by positivity)
          · rw [mul_zero]
        · rw [ite_eq_left hnc, mul_one, ite_eq_left (hkdvd d1 hd1 d2 hd2 hnc)]
      have hd2_bd : (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
            if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0) ≤
          ((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ := by
        have hk2 : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hkP.two_le
        have hstep1 : (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
              if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0) ≤
            (1 / ((p.2 : ℝ) - 1)) * ∏ r ∈ (P2Prod K0 N (w3of N)).primeFactors,
              (1 + 1 / ((r : ℝ) - 1)) := by
          by_cases hmem : p.2 ∈ (P2Prod K0 N (w3of N)).primeFactors
          · rw [TSw_sum_inv_totient_dvd hP2_sf hkP hmem]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith))
            refine TSw_prod_mono_subset (Finset.erase_subset _ _) fun r hr => ?_
            have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
            have : 0 ≤ 1 / ((r : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
          · have hzero : ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
                (if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun d2 hd2 => ?_
              rw [ite_eq_right]
              intro hdvd
              exact hmem (Nat.mem_primeFactors.mpr ⟨hkP, dvd_trans hdvd (Nat.dvd_of_mem_divisors hd2),
                hP2_sf.ne_zero⟩)
            rw [hzero]
            exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (TSw_prod_nonneg (P := P2Prod K0 N (w3of N)))
        have hinv_k : 1 / ((p.2 : ℝ) - 1) ≤ ((zM N : ℝ) - 1)⁻¹ := by
          rw [← one_div]
          have hz2R : (2 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast hz2
          have hkzR : (zM N : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hk_ge_z
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        calc _ ≤ (1 / ((p.2 : ℝ) - 1)) * ∏ r ∈ (P2Prod K0 N (w3of N)).primeFactors,
                (1 + 1 / ((r : ℝ) - 1)) := hstep1
          _ ≤ ((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ :=
              mul_le_mul hinv_k hP2_prod_le (TSw_prod_nonneg (P := P2Prod K0 N (w3of N)))
                (by have hz2R : (2 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast hz2
                    exact inv_nonneg.mpr (by linarith))
      have hd1_bd := sum_omega1_le_inv_V_sq h12 hN hyw
      have hd1_nn : 0 ≤ ∑ d1 ∈ (P1Prod K0 N).divisors, omega1 K0 N d1 :=
        Finset.sum_nonneg fun d1 _ => by unfold omega1; positivity
      have hd2_nn : 0 ≤ ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
          if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0 :=
        Finset.sum_nonneg fun d2 _ => by split_ifs <;> positivity
      calc _ ≤ (∑ d1 ∈ (P1Prod K0 N).divisors, omega1 K0 N d1) *
              (∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors,
                if p.2 ∣ d2 then (1 / (d2.totient : ℝ)) else 0) := hfactor
        _ ≤ (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (2 : ℕ) *
              (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹) :=
            mul_le_mul hd1_bd hd2_bd hd2_nn (by positivity)
        _ = ((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ) := by ring
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
          TSw_alpha x j p.1 * TSw_beta x j p.2 *
            (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) :=
        Finset.sum_le_sum hterm
    _ = (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) *
          ∑ p ∈ (Finset.Icc 1 (TSw_M x j) ×ˢ Finset.Icc 1 (TSw_U x j)),
            TSw_alpha x j p.1 * TSw_beta x j p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ = ((TSw_pairs x j).card : ℝ) * (((zM N : ℝ) - 1)⁻¹ *
          (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) := by
        rw [TSw_pairs_eq_sum, TSw_sum_seq_eq]; ring

/-! ### Section 4: Asymptotic Scale and Dominance Helpers for `term3_upper` -/

private lemma term3_level_eventually :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 / 5000 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) ≤
        (Taske724d7d203de1af512de02c5_level (Mof N) : ℝ) := by
  have ha := (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop).eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 100 (by norm_num : (0 : ℝ) < 1 / 2000))
  have hb := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2 - 499 / 1000 - 1 / 5000 - 1 / 2000)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)).eventually_ge_atTop 4
  filter_upwards [ha, hb, tendsto_Mof_atTop.eventually_ge_atTop 100, eventually_ge_atTop 100] with N ha hb hM hN
  have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
  have hlogM_pos : 0 < Real.log (Mof N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Mof N))
  set L : ℝ := (Real.log (Mof N : ℝ)) ^ (100 : ℝ)
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hlogM_pos _
  have hL_le : L ≤ (Mof N : ℝ) ^ (1 / 2000 : ℝ) := ha
  have hNle : (N : ℝ) ≤ 2 * (Mof N : ℝ) := by
    unfold Mof; exact_mod_cast (by omega : N ≤ 2 * (2 * N / 3))
  have hNpow : (N : ℝ) ^ (1 / 5000 : ℝ) ≤ 2 * (Mof N : ℝ) ^ (1 / 5000 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hNle (by norm_num : (0 : ℝ) ≤ 1 / 5000)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    have h2p : (2 : ℝ) ^ (1 / 5000 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 5000 : ℝ) ≤ 1)
      simpa using this
    exact h1.trans (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hMpos.le _))
  have hdiv_ge : (Mof N : ℝ) ^ (1 / 2 - 1 / 2000 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 2 : ℝ) / L := by
    rw [le_div_iff₀ hL_pos]
    calc (Mof N : ℝ) ^ (1 / 2 - 1 / 2000 : ℝ) * L
        ≤ (Mof N : ℝ) ^ (1 / 2 - 1 / 2000 : ℝ) * (Mof N : ℝ) ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hMpos.le _)
      _ = (Mof N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hMpos]; ring_nf
  have hmul : 4 * (Mof N : ℝ) ^ (499 / 1000 + 1 / 5000 : ℝ) ≤
      (Mof N : ℝ) ^ (1 / 2 - 1 / 2000 : ℝ) := by
    dsimp only [Function.comp_apply] at hb
    have h1 := mul_le_mul_of_nonneg_right hb
      (Real.rpow_nonneg hMpos.le (499 / 1000 + 1 / 5000 : ℝ))
    rw [← Real.rpow_add hMpos] at h1
    convert h1 using 2; norm_num
  have hL_eq : (Real.log (Mof N : ℝ)) ^ (100 : ℕ) = L := by
    dsimp [L]; rw [← Real.rpow_natCast]; norm_cast
  have hfl : (Mof N : ℝ) ^ (1 / 2 : ℝ) / L - 1 ≤
      (Taske724d7d203de1af512de02c5_level (Mof N) : ℝ) := by
    unfold Taske724d7d203de1af512de02c5_level
    rw [hL_eq]
    have := Nat.lt_floor_add_one ((Mof N : ℝ) ^ (1 / 2 : ℝ) / L)
    linarith
  have hge1 : (1 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 + 1 / 5000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
  have hlhs : (N : ℝ) ^ (1 / 5000 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) ≤
      2 * (Mof N : ℝ) ^ (499 / 1000 + 1 / 5000 : ℝ) := by
    calc (N : ℝ) ^ (1 / 5000 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ)
        ≤ (2 * (Mof N : ℝ) ^ (1 / 5000 : ℝ)) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hNpow (by positivity)
      _ = 2 * ((Mof N : ℝ) ^ (499 / 1000 : ℝ) * (Mof N : ℝ) ^ (1 / 5000 : ℝ)) := by ring
      _ = 2 * (Mof N : ℝ) ^ (499 / 1000 + 1 / 5000 : ℝ) := by rw [← Real.rpow_add hMpos]
  linarith

private lemma term3_scales_eventually (K0 : ℝ) (hK0 : 100 ≤ K0) (D0_32 : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      D0_32 ≤ D3of N ∧ 2 ≤ w3of N ∧ y0 K0 N < w3of N ∧
      w3of N ≤ yM N ∧ w3of N ≤ N / 3 ∧
      (Mof N : ℝ) ^ (1 / 8 : ℝ) ≥ 2 ∧
      (Real.log (Mof N : ℝ)) ^ (40 : ℕ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) / 2 ∧
      (Real.log (Mof N : ℝ)) ^ (40 : ℕ) ≤ (Mof N : ℝ) ^ (2 / 3 : ℝ) / 2 ∧
      (N : ℝ) ^ (1 / 5000 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) ≤
        (Taske724d7d203de1af512de02c5_level (Mof N) : ℝ) := by
  have h1 : ∀ᶠ N : ℕ in atTop, D0_32 ≤ D3of N := tendsto_D3of_atTop.eventually_ge_atTop D0_32
  have h2 : ∀ᶠ N : ℕ in atTop, 2 ≤ w3of N := tendsto_w3of_atTop.eventually_ge_atTop 2
  have h3 : ∀ᶠ N : ℕ in atTop, y0 K0 N < w3of N := by
    have hlog := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 1 (by norm_num : (0 : ℝ) < 1 / 10)
    have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5 - 1 / 10)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog,
      hr.eventually_ge_atTop (4 * K0 + 8), tendsto_Mof_atTop.eventually_ge_atTop 1000,
      eventually_ge_atTop 1000] with N hlogN hrN hM hN
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hNle : (N : ℝ) ≤ 2 * (Mof N : ℝ) := by
      unfold Mof; have : N ≤ 2 * (2 * N / 3) := by omega
      exact_mod_cast this
    have hN10 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ 2 * (Mof N : ℝ) ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hNle (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.mul_rpow (by positivity) (by positivity)] at this
      have h210 : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        simpa using this
      nlinarith [Real.rpow_nonneg hMpos.le (1 / 10 : ℝ)]
    have hy0_le : (y0 K0 N : ℝ) ≤ (2 * K0 + 1) * (Mof N : ℝ) ^ (1 / 10 : ℝ) := by
      have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K0 * Real.log (N : ℝ))).le
      have hlog1 : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by simpa using hlogN
      have hM10 : (1 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 10 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
      have hKmul : K0 * Real.log (N : ℝ) ≤ K0 * (2 * (Mof N : ℝ) ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog1.trans hN10) (by linarith)
      unfold y0; linarith
    have hw_ge : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (1 / 5 : ℝ) ≤ (w3of N : ℝ) := by
      have hM499 : (2 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 : ℝ) := by
        have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ (Mof N : ℝ) := by exact_mod_cast (by omega : 8 ≤ Mof N)
        have h' := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h'
        exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num))
      have hD_ge : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (499 / 1000 : ℝ) ≤ (D3of N : ℝ) := by
        have := Nat.lt_floor_add_one ((Mof N : ℝ) ^ (499 / 1000 : ℝ))
        unfold D3of; linarith
      have hhalf23 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using this
      have h1' := Real.rpow_le_rpow (by positivity) hD_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMpos.le,
        show (499 / 1000 : ℝ) * (2 / 3) = 499 / 1500 by norm_num] at h1'
      have hmono : (Mof N : ℝ) ^ (1 / 5 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1500 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
      have h2' : (1 / 2 : ℝ) * (Mof N : ℝ) ^ (1 / 5 : ℝ) ≤
          (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) :=
        mul_le_mul hhalf23 hmono (by positivity) (by positivity)
      exact (h2'.trans h1').trans (Nat.le_ceil _)
    have hlt : (y0 K0 N : ℝ) < (w3of N : ℝ) := by
      have hmul : (4 * K0 + 8) * (Mof N : ℝ) ^ (1 / 10 : ℝ) ≤
          (Mof N : ℝ) ^ (1 / 5 - 1 / 10 : ℝ) * (Mof N : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hrN (by positivity)
      rw [← Real.rpow_add hMpos, show (1 / 5 - 1 / 10 : ℝ) + 1 / 10 = 1 / 5 by ring] at hmul
      have hM10pos : (0 : ℝ) < (Mof N : ℝ) ^ (1 / 10 : ℝ) := by positivity
      nlinarith
    exact_mod_cast hlt
  have h4 : ∀ᶠ N : ℕ in atTop, w3of N ≤ yM N ∧ w3of N ≤ N / 3 := by
    have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3 - 499 / 1500)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
    filter_upwards [hr.eventually_ge_atTop 4, tendsto_Mof_atTop.eventually_ge_atTop 1000,
      eventually_ge_atTop 1000] with N hrN hM hN
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hD_le : (D3of N : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have hw_le : (w3of N : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1500 : ℝ) + 1 := by
      have h1' := Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul hMpos.le, show (499 / 1000 : ℝ) * (2 / 3) = 499 / 1500 by norm_num] at h1'
      have hce := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (D3of N : ℝ) ^ (2 / 3 : ℝ))).le
      unfold w3of; linarith
    have hy_ge : (Mof N : ℝ) ^ (1 / 3 : ℝ) - 1 ≤ (yM N : ℝ) := by
      have := Nat.lt_floor_add_one ((Mof N : ℝ) ^ (1 / 3 : ℝ))
      unfold yM Taske724d7d203de1af512de02c5_root; linarith
    have hmul : 4 * (Mof N : ℝ) ^ (499 / 1500 : ℝ) ≤
        (Mof N : ℝ) ^ (1 / 3 - 499 / 1500 : ℝ) * (Mof N : ℝ) ^ (499 / 1500 : ℝ) :=
      mul_le_mul_of_nonneg_right hrN (by positivity)
    rw [← Real.rpow_add hMpos, show (1 / 3 - 499 / 1500 : ℝ) + 499 / 1500 = 1 / 3 by ring] at hmul
    have h1ge : (1 : ℝ) ≤ (Mof N : ℝ) ^ (499 / 1500 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
    have hw_y : w3of N ≤ yM N := by
      have : (w3of N : ℝ) ≤ (yM N : ℝ) := by linarith
      exact_mod_cast this
    have hy_N3 : yM N ≤ N / 3 := by
      have h1 : (yM N : ℝ) ≤ (Mof N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : (Mof N : ℝ) ^ (1 / 3 : ℝ) ≤ (Mof N : ℝ) / 3 := by
        have hM27 : (27 : ℝ) ≤ (Mof N : ℝ) := by exact_mod_cast (by omega : 27 ≤ Mof N)
        have hcb : (3 : ℝ) ^ (3 : ℕ) ≤ (Mof N : ℝ) := by linarith
        have h23 : (3 : ℝ) ≤ (Mof N : ℝ) ^ (2 / 3 : ℝ) := by
          have h' := Real.rpow_le_rpow (by positivity) hcb (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h'
          exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num))
        have hprod := mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg hMpos.le (1 / 3 : ℝ))
        rw [← Real.rpow_add hMpos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one] at hprod
        linarith
      have h3 : (Mof N : ℝ) / 3 ≤ ((N / 3 : ℕ) : ℝ) := by
        unfold Mof
        have : 2 * N / 3 ≤ 3 * (N / 3) := by omega
        have hR : ((2 * N / 3 : ℕ) : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact_mod_cast (h1.trans (h2.trans h3))
    exact ⟨hw_y, hw_y.trans hy_N3⟩
  have h5 : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)).eventually_ge_atTop 2
  have h6 : ∀ᶠ N : ℕ in atTop,
      (Real.log (Mof N : ℝ)) ^ (40 : ℕ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have ha := (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 40 (by norm_num : (0 : ℝ) < 1 / 9))
    have hb := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8 - 1 / 9)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)).eventually_ge_atTop 2
    filter_upwards [ha, hb, tendsto_Mof_atTop.eventually_ge_atTop 10] with N ha hb hM
    have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
    have hlog40 : (Real.log (Mof N : ℝ)) ^ (40 : ℕ) ≤ (Mof N : ℝ) ^ (1 / 9 : ℝ) := by
      simpa [Real.rpow_natCast] using ha
    have hmul : 2 * (Mof N : ℝ) ^ (1 / 9 : ℝ) ≤
        (Mof N : ℝ) ^ (1 / 8 - 1 / 9 : ℝ) * (Mof N : ℝ) ^ (1 / 9 : ℝ) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    rw [← Real.rpow_add hMpos, show (1 / 8 - 1 / 9 : ℝ) + 1 / 9 = 1 / 8 by ring] at hmul
    linarith
  filter_upwards [h1, h2, h3, h4, h5, h6, term3_level_eventually, tendsto_Mof_atTop.eventually_ge_atTop 10]
    with N h1 h2 h3 ⟨h4a, h4b⟩ h5 h6 h7 hM
  refine ⟨h1, h2, h3, h4a, h4b, h5, h6, ?_, h7⟩
  have hle : (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤ (Mof N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num)
  linarith

private lemma term3_dom_eventually (Cbv cV cV12 : ℝ) (hCbv : 0 < Cbv) (hcV : 0 < cV) (hcV12 : 0 < cV12) :
    let sl := Taske724d7d203de1af512de02c5_slack
    let b3 := Taske724d7d203de1af512de02c5_b3
    let C := Taske724d7d203de1af512de02c5_C
    ∀ᶠ N : ℕ in atTop,
      (2 * (Mof N : ℝ) * TSw_delta (Mof N) + 3) +
      (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) *
        (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (-(60 : ℝ))) +
      (Mof N : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ)) ≤
      (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((Mof N : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) /
          Real.log (Mof N : ℝ) := by
  intro sl b3 C
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hb3 : 0 < b3 := by dsimp [b3, Taske724d7d203de1af512de02c5_b3]; positivity
  have hC : 0 < C := Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos
  set κ0 : ℝ := (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) * cV12 / 4
  have hκ0 : 0 < κ0 := by
    have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
    positivity
  have hlogM_top : Tendsto (fun N : ℕ => Real.log (Mof N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop)
  have hlog10 : ∀ᶠ N : ℕ in atTop,
      (Real.log (Mof N : ℝ)) ^ (10 : ℕ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
    have h := (tendsto_natCast_atTop_atTop.comp tendsto_Mof_atTop).eventually
      (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 10 (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [h] with N hN; simpa [Real.rpow_natCast] using hN
  filter_upwards [hlogM_top.eventually_ge_atTop (max 100 (1000 * (Cbv + 1 + cV⁻¹ ^ 3) / κ0)),
    hlog10, tendsto_Mof_atTop.eventually_ge_atTop 1000, eventually_ge_atTop 1000]
    with N hlog_big hlog10 hM hN
  have hMpos : (0 : ℝ) < (Mof N : ℝ) := by exact_mod_cast (by omega : 0 < Mof N)
  have hlogM_ge100 : (100 : ℝ) ≤ Real.log (Mof N : ℝ) := le_trans (le_max_left _ _) hlog_big
  have hlogM_pos : 0 < Real.log (Mof N : ℝ) := by linarith
  have hlogN_le_2M : Real.log (N : ℝ) ≤ 2 * Real.log (Mof N : ℝ) := by
    have hNle : (N : ℝ) ≤ (Mof N : ℝ) ^ (2 : ℕ) := by
      unfold Mof
      have hM600 : 600 ≤ 2 * N / 3 := by omega
      have hM2 : N ≤ 2 * (2 * N / 3) := by omega
      have h1 : N ≤ (2 * N / 3) * (2 * N / 3) := by nlinarith
      exact_mod_cast (by simpa [sq] using h1 : N ≤ (2 * N / 3) ^ 2)
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNle
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hlogN_pos).trans (by linarith)
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
    Real.log_pos (by
      have : (Mof N : ℝ) ≤ (N : ℝ) := by unfold Mof; exact_mod_cast (by omega : 2 * N / 3 ≤ N)
      linarith [Real.log_le_log hMpos this])
  have hrhs_ge' : (κ0 / 2) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) ≤
      (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((Mof N : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) /
          Real.log (Mof N : ℝ) := by
    have hden : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤ 4 * (Real.log (Mof N : ℝ)) ^ (2 : ℕ) := by
      nlinarith
    have h1 : cV12 / (4 * (Real.log (Mof N : ℝ)) ^ (2 : ℕ)) ≤
        cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
      div_le_div_of_nonneg_left hcV12.le (mul_pos hlogN_pos hll_pos) hden
    have hfac_nn : 0 ≤ (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) := by
      have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
      positivity
    have h2 : (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) * ((Mof N : ℝ) / 2) *
          (cV12 / (4 * (Real.log (Mof N : ℝ)) ^ (2 : ℕ))) / Real.log (Mof N : ℝ) ≤
        (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) * ((Mof N : ℝ) / 2) *
          (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) / Real.log (Mof N : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (mul_nonneg hfac_nn (by positivity))) hlogM_pos.le
    have h3 : (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) * ((Mof N : ℝ) / 2) *
          (cV12 / (4 * (Real.log (Mof N : ℝ)) ^ (2 : ℕ))) / Real.log (Mof N : ℝ) =
        (κ0 / 2) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
      dsimp [κ0]; ring
    linarith
  have hL_ge : 1000 * (Cbv + 1 + cV⁻¹ ^ 3) / κ0 ≤ Real.log (Mof N : ℝ) :=
    le_trans (le_max_right _ _) hlog_big
  have hκL : 1000 * (Cbv + 1 + cV⁻¹ ^ 3) ≤ κ0 * Real.log (Mof N : ℝ) := by
    rw [div_le_iff₀ hκ0] at hL_ge; linarith
  have h100_le_L : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ (Real.log (Mof N : ℝ)) ^ k := by
    intro k hk
    have h1 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (Mof N : ℝ)) hk
    rw [pow_one] at h1; linarith
  -- Term A: shell `2 * M * (log M)^(-20) + 3 ≤ (κ0 / 6) * M / (log M)^3`
  have hT_A : 2 * (Mof N : ℝ) * TSw_delta (Mof N) + 3 ≤
      (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
    have h3 : (3 : ℝ) ≤ (Mof N : ℝ) * TSw_delta (Mof N) := by
      unfold TSw_delta
      rw [Real.rpow_neg hlogM_pos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hL20 : (Real.log (Mof N : ℝ)) ^ (20 : ℕ) ≤ (Mof N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Real.log (Mof N : ℝ)) ^ (20 : ℕ)
            = ((Real.log (Mof N : ℝ)) ^ (10 : ℕ)) ^ (2 : ℕ) := by ring
          _ ≤ ((Mof N : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hlog10 2
          _ = (Mof N : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
      have h3M : 3 * (Mof N : ℝ) ^ (1 / 4 : ℝ) ≤ (Mof N : ℝ) := by
        have hM34 : (3 : ℝ) ≤ (Mof N : ℝ) ^ (3 / 4 : ℝ) := by
          have : (3 : ℝ) ^ (4 : ℕ) ≤ (Mof N : ℝ) := by exact_mod_cast (by omega : 81 ≤ Mof N)
          have h' := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h'
          exact h'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Mof N)) (by norm_num))
        calc 3 * (Mof N : ℝ) ^ (1 / 4 : ℝ) ≤ (Mof N : ℝ) ^ (3 / 4 : ℝ) * (Mof N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hM34 (by positivity)
          _ = (Mof N : ℝ) := by rw [← Real.rpow_add hMpos]; norm_num
      have h3L : 3 * (Real.log (Mof N : ℝ)) ^ (20 : ℕ) ≤ (Mof N : ℝ) := by linarith
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h3L
    have h3M_le : 3 * (Mof N : ℝ) * TSw_delta (Mof N) ≤
        (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
      unfold TSw_delta
      rw [Real.rpow_neg hlogM_pos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h18 : 18 ≤ κ0 * (Real.log (Mof N : ℝ)) ^ (17 : ℕ) := by
        have h1 : (Real.log (Mof N : ℝ)) ^ (1 : ℕ) ≤ (Real.log (Mof N : ℝ)) ^ (17 : ℕ) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        rw [pow_one] at h1
        have h2 : κ0 * Real.log (Mof N : ℝ) ≤ κ0 * (Real.log (Mof N : ℝ)) ^ (17 : ℕ) :=
          mul_le_mul_of_nonneg_left h1 hκ0.le
        have : (0 : ℝ) ≤ Cbv + cV⁻¹ ^ 3 := by positivity
        linarith
      have hdiv : 3 / (Real.log (Mof N : ℝ)) ^ (20 : ℕ) ≤
          (κ0 / 6) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (Real.log (Mof N : ℝ)) ^ (20 : ℕ) =
            (Real.log (Mof N : ℝ)) ^ (3 : ℕ) * (Real.log (Mof N : ℝ)) ^ (17 : ℕ) := by ring
        rw [this]
        nlinarith [show (0 : ℝ) < (Real.log (Mof N : ℝ)) ^ (3 : ℕ) by positivity]
      calc 3 * (Mof N : ℝ) * ((Real.log (Mof N : ℝ)) ^ (20 : ℕ))⁻¹
          = (Mof N : ℝ) * (3 / (Real.log (Mof N : ℝ)) ^ (20 : ℕ)) := by ring
        _ ≤ (Mof N : ℝ) * ((κ0 / 6) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_left hdiv hMpos.le
        _ = (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by ring
    linarith
  -- Term B: bilinear BV error `≤ (κ0 / 6) * M / (log M)^3`
  have hT_B : (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) *
        (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (-(60 : ℝ))) ≤
      (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
    have hN14 : (Real.log (N : ℝ)) ^ (14 : ℕ) ≤ (2 * Real.log (Mof N : ℝ)) ^ (14 : ℕ) :=
      pow_le_pow_left₀ hlogN_pos.le hlogN_le_2M 14
    have hcoeff : 8 * (2 : ℝ) ^ (14 : ℕ) * Cbv ≤ (κ0 / 6) * (Real.log (Mof N : ℝ)) ^ (22 : ℕ) := by
      have h100_21 : (100 : ℝ) ^ (21 : ℕ) ≤ (Real.log (Mof N : ℝ)) ^ (21 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlogM_ge100 21
      have hbase : 1000 * Cbv ≤ κ0 * Real.log (Mof N : ℝ) := by
        have : (0 : ℝ) ≤ 1 + cV⁻¹ ^ 3 := by positivity
        linarith
      have hmul := mul_le_mul hbase h100_21 (by positivity) (by positivity)
      have heq : κ0 * Real.log (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (21 : ℕ) =
          κ0 * (Real.log (Mof N : ℝ)) ^ (22 : ℕ) := by ring
      rw [heq] at hmul
      have hnum : 6 * (8 * (2 : ℝ) ^ (14 : ℕ)) ≤ 1000 * (100 : ℝ) ^ (21 : ℕ) := by norm_num
      nlinarith
    have hstep : (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) *
          (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (-(60 : ℝ))) ≤
        (8 * (2 : ℝ) ^ (14 : ℕ) * Cbv) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (25 : ℕ) := by
      have h1 : (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) * (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) ≤
          (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) * (2 * (2 * Real.log (Mof N : ℝ)) ^ (14 : ℕ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN14 (by norm_num)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1
        (show 0 ≤ Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (-(60 : ℝ)) by positivity)
      refine h2.trans_eq ?_
      rw [Real.rpow_neg hlogM_pos.le, show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow]
      have hne : Real.log (Mof N : ℝ) ≠ 0 := hlogM_pos.ne'
      field_simp [hne]; ring
    have hstep2 : (8 * (2 : ℝ) ^ (14 : ℕ) * Cbv) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (25 : ℕ) ≤
        (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (Real.log (Mof N : ℝ)) ^ (25 : ℕ) =
          (Real.log (Mof N : ℝ)) ^ (3 : ℕ) * (Real.log (Mof N : ℝ)) ^ (22 : ℕ) := by ring
      rw [this]
      have hnn : 0 ≤ (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by positivity
      calc 8 * 2 ^ 14 * Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ 3
          = (8 * 2 ^ 14 * Cbv) * ((Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ 3) := by ring
        _ ≤ ((κ0 / 6) * (Real.log (Mof N : ℝ)) ^ 22) * ((Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_right hcoeff hnn
        _ = (κ0 / 6) * (Mof N : ℝ) * ((Real.log (Mof N : ℝ)) ^ 3 * (Real.log (Mof N : ℝ)) ^ 22) := by ring
    exact hstep.trans hstep2
  -- Term C: coprimality defect `≤ (κ0 / 6) * M / (log M)^3`
  have hT_C : (Mof N : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ)) ≤
      (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
    have hz_ge : (Mof N : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (zM N : ℝ) - 1 := by
      have h1 : (Mof N : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := Nat.le_ceil _
      have h2 : (2 : ℝ) ≤ (Mof N : ℝ) ^ (1 / 8 : ℝ) := by
        have : (2 : ℝ) ^ (8 : ℕ) ≤ (Mof N : ℝ) := by exact_mod_cast (by omega : 256 ≤ Mof N)
        have h' := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h'
        exact h'
      linarith
    have hinv_z : ((zM N : ℝ) - 1)⁻¹ ≤ 2 / (Real.log (Mof N : ℝ)) ^ (10 : ℕ) := by
      have hpos1 : (0 : ℝ) < (Real.log (Mof N : ℝ)) ^ (10 : ℕ) / 2 := by positivity
      have hle : (Real.log (Mof N : ℝ)) ^ (10 : ℕ) / 2 ≤ (zM N : ℝ) - 1 := by linarith
      have := one_div_le_one_div_of_le hpos1 hle
      rwa [one_div, one_div_div] at this
    have hcoeff : 2 * cV⁻¹ ^ (3 : ℕ) ≤ (κ0 / 6) * (Real.log (Mof N : ℝ)) ^ (4 : ℕ) := by
      have hbase : 1000 * cV⁻¹ ^ (3 : ℕ) ≤ κ0 * Real.log (Mof N : ℝ) := by
        have : (0 : ℝ) ≤ Cbv + 1 := by positivity
        linarith
      have h1 : (Real.log (Mof N : ℝ)) ^ (1 : ℕ) ≤ (Real.log (Mof N : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      rw [pow_one] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
      have hcVpos : 0 ≤ cV⁻¹ ^ (3 : ℕ) := by positivity
      linarith
    have hstep1 : ((zM N : ℝ) - 1)⁻¹ * (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ) ≤
        (2 * cV⁻¹ ^ (3 : ℕ)) / (Real.log (Mof N : ℝ)) ^ (7 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_right hinv_z
        (show 0 ≤ (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ) by positivity)
      refine hmul.trans_eq ?_
      rw [div_pow, div_eq_mul_inv (a := (Real.log (Mof N : ℝ)) ^ 3)]
      have hne : Real.log (Mof N : ℝ) ≠ 0 := hlogM_pos.ne'
      rw [inv_pow]
      field_simp [hne, hcV.ne']
    have hstep2 : (2 * cV⁻¹ ^ (3 : ℕ)) / (Real.log (Mof N : ℝ)) ^ (7 : ℕ) ≤
        (κ0 / 6) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (Real.log (Mof N : ℝ)) ^ (7 : ℕ) =
          (Real.log (Mof N : ℝ)) ^ (3 : ℕ) * (Real.log (Mof N : ℝ)) ^ (4 : ℕ) := by ring
      rw [this]
      have hnn : 0 ≤ (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by positivity
      calc 2 * cV⁻¹ ^ 3 * (Real.log (Mof N : ℝ)) ^ 3
          ≤ ((κ0 / 6) * (Real.log (Mof N : ℝ)) ^ 4) * (Real.log (Mof N : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hcoeff hnn
        _ = (κ0 / 6) * ((Real.log (Mof N : ℝ)) ^ 3 * (Real.log (Mof N : ℝ)) ^ 4) := by ring
    calc (Mof N : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ))
        ≤ (Mof N : ℝ) * ((κ0 / 6) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hMpos.le
      _ = (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by ring
  calc (2 * (Mof N : ℝ) * TSw_delta (Mof N) + 3) +
      (4 * (Real.log (Mof N : ℝ)) ^ (21 : ℕ)) *
        (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (Mof N : ℝ) * (Real.log (Mof N : ℝ)) ^ (-(60 : ℝ))) +
      (Mof N : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (Mof N : ℝ) / cV) ^ (3 : ℕ))
      ≤ (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) +
        (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) +
        (κ0 / 6) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by linarith [hT_A, hT_B, hT_C]
    _ = (κ0 / 2) * (Mof N : ℝ) / (Real.log (Mof N : ℝ)) ^ (3 : ℕ) := by ring
    _ ≤ _ := hrhs_ge'

set_option maxHeartbeats 1600000 in
/-- Term 3 triple-prime switching upper bound matching `Taske724d7d203de1af512de02c5_chen_numeric`. -/
theorem term3_upper (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∀ᶠ N : ℕ in atTop, 12 ∣ N →
      ((tripleSet K0 N).card : ℝ) ≤
        (1 + Taske724d7d203de1af512de02c5_slack) ^ (3 : ℕ) *
          Taske724d7d203de1af512de02c5_b3 *
          Taske724d7d203de1af512de02c5_C * 3 /
          (8 * (1 - Taske724d7d203de1af512de02c5_slack) *
            (1 - 2 * Taske724d7d203de1af512de02c5_slack)) *
          ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ) := by
  set sl := Taske724d7d203de1af512de02c5_slack
  set b3 := Taske724d7d203de1af512de02c5_b3
  set C := Taske724d7d203de1af512de02c5_C
  have hsl : 0 < sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hb3 : 0 < b3 := by dsimp [b3, Taske724d7d203de1af512de02c5_b3]; positivity
  have hC : 0 < C := Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos
  obtain ⟨Kloc, hKloc, hlocal⟩ := p2Sieve_local
  let ε0 : ℝ := b3 * sl / 20
  have hε0 : 0 < ε0 := by dsimp [ε0]; positivity
  obtain ⟨D0_32, h32⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.CtsThreeHalves.upper_at_three_halves hKloc hε0
  obtain ⟨Cbv, hCbv, hbv⟩ := Taske724d7d203de1af512de02c5_conv_bv 60 (by norm_num) (by norm_num)
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  obtain ⟨c1, hc1, hV1rel⟩ := V1_lower_relative
  obtain ⟨cV12, hcV12, hV12low⟩ := V1_mul_V2_lower K0 hK0
  have hbvM := tendsto_Mof_atTop.eventually hbv
  have hgeomM := tendsto_Mof_atTop.eventually TSw_geometry
  have htsizeM := tendsto_Mof_atTop.eventually Taske724d7d203de1af512de02c5_chen_triple_size
  have hscales := term3_scales_eventually K0 hK0 (max D0_32 100)
  have hdom := term3_dom_eventually Cbv cV cV12 hCbv hcV hcV12
  have hbrun_eps : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤
        (sl / 20) * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)) := by
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hlog.eventually_ge_atTop (max 10 ((20 / (sl * c1 * c1)) + 1))] with N hL
    dsimp only [Function.comp_apply] at hL
    have hL10 : (10 : ℝ) ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hL
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) :=
      Real.log_pos (by linarith)
    have hLbig : 20 / (sl * c1 * c1) ≤ Real.log (N : ℝ) := by
      have := le_trans (le_max_right _ _) hL; linarith
    have hmul : 20 ≤ (sl * c1 * c1) * Real.log (N : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hLbig
    rw [Real.rpow_neg hLpos.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← one_div, show (sl / 20) * (c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)) =
        (sl * c1 * c1) / (20 * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hL3 : (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) * Real.log (N : ℝ) ≤
        (Real.log (N : ℝ)) ^ (8 : ℕ) := by
      have h1 : (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hll_pos.le hll_le 2
      have h2 : (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (Real.log (N : ℝ)) ^ (8 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) * Real.log (N : ℝ) ≤
          (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hLpos.le
      linarith [show (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (3 : ℕ) by ring]
    have hstep : 20 * (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤
        (sl * c1 * c1) * ((Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hmul (pow_nonneg hll_pos.le 2)
      linarith
    have hstep2 := mul_le_mul_of_nonneg_left hL3 (show 0 ≤ sl * c1 * c1 by positivity)
    linarith
  filter_upwards [eventually_ge_atTop 10000, scale_order_eventually K0 hK0,
    brun_main_term_error K0 hK0, brun_support_and_class_bounds K0 hK0,
    V2_w3of_le_eventually K0 hK0, hV1rel K0 hK0, hV12low, hbvM, hgeomM, htsizeM, hscales, hdom, hbrun_eps,
    tendsto_Mof_atTop.eventually_ge_atTop 100, tendsto_w3of_atTop.eventually_ge_atTop 3]
    with N hN ⟨hy2, hyz, hz3⟩ hbrun hsupp hV2w3 hV1r hV12 hbvN hgeomN htsizeN
      ⟨hD3_ge, hw3_ge2, hy0_lt_w3, hw3_le_y, hw3_le_N3, hM18_ge2, hlog40_1, hlog40_2, hlev_ok⟩
      hdomN hbr_eps hM100 hw3_ge3 h12
  let x := Mof N
  have hx_ge100 : 100 ≤ x := hM100
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hδpos : 0 < TSw_delta x := by unfold TSw_delta; positivity
  have h1δ : 1 < 1 + TSw_delta x := by linarith
  have hzpos : 0 < (zM N : ℝ) := by exact_mod_cast (by omega : 0 < zM N)
  -- Step 1: Upper Rosser bound for `p2Sieve K0 N (w3of N)`
  have h132 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have hcut : ∀ p ∈ (p2Sieve K0 N (w3of N) hy2).prodPrimes.primeFactors,
      p < ⌈(D3of N : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ := by
    intro p hp
    change p ∈ (P2Prod K0 N (w3of N)).primeFactors at hp
    rw [P2Prod_primeFactors] at hp
    rw [h132]
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
  have hwB2_main : (p2Sieve K0 N (w3of N) hy2).mainSum
      (upperRosserWeight (P2Prod K0 N (w3of N)) (D3of N)) ≤
      (1 + sl / 20) * b3 * V2 K0 N (w3of N) := by
    have h1 := h32 (D3of N) (le_trans (le_max_left _ _) hD3_ge)
      (p2Sieve K0 N (w3of N) hy2) (hlocal K0 N (w3of N) hy2)
      (by rw [h132]; exact hw3_ge2) hcut
    rw [h132] at h1
    change (p2Sieve K0 N (w3of N) hy2).mainSum
        (upperRosserWeight (P2Prod K0 N (w3of N)) (D3of N)) ≤
        (4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0) *
          suzukiVProduct (p2Sieve K0 N (w3of N) hy2) (w3of N : ℝ) at h1
    rw [p2Sieve_suzukiVProduct_eq le_rfl] at h1
    have hcoef : 4 * Real.exp Real.eulerMascheroniConstant / 3 + ε0 = (1 + sl / 20) * b3 := by
      dsimp [ε0, b3, Taske724d7d203de1af512de02c5_b3]; ring
    rwa [hcoef] at h1
  have hD3_100 : 100 ≤ D3of N := le_trans (le_max_right _ _) hD3_ge
  have hw3_lt_D3 : w3of N < D3of N := by
    have hD_pos : (0 : ℝ) < (D3of N : ℝ) := by exact_mod_cast (by omega : 0 < D3of N)
    have hD100 : (100 : ℝ) ≤ (D3of N : ℝ) := by exact_mod_cast hD3_100
    have hcub : ((D3of N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (D3of N : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
        show (2 / 3 : ℝ) * (3 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hlt3 : ((D3of N : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < ((D3of N : ℝ) - 1) ^ (3 : ℕ) := by
      rw [hcub]; nlinarith
    have hD23_lt : (D3of N : ℝ) ^ (2 / 3 : ℝ) < (D3of N : ℝ) - 1 := by
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by linarith) hge 3
      linarith
    have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ (D3of N : ℝ) ^ (2 / 3 : ℝ))
    have hltR : (w3of N : ℝ) < (D3of N : ℝ) := by unfold w3of; linarith
    exact_mod_cast hltR
  have hD3_gt1 : 1 < D3of N := by omega
  have hcert : IsUpperRosserCertificate (P2Prod K0 N (w3of N)) (D3of N) :=
    upperRosserWeight_certificate (P2Prod_squarefree K0 N (w3of N))
      (P2Prod_squarefree K0 N (w3of N)).ne_zero hD3_gt1
      (fun p hp => by
        rw [P2Prod_primeFactors] at hp
        have hlt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
        omega)
  -- Step 2: Brun main-term upper bound
  have hV1_low_sq : c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ) ≤ V1 K0 N := by
    have hr := hV1r h12
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
      have hlog1 : 1 < Real.log (N : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
          (by have := Real.exp_one_lt_d9; linarith [show (3 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 3 < N)])
      exact Real.log_pos hlog1
    calc c1 * c1 / (Real.log (Real.log (N : ℝ))) ^ (2 : ℕ)
        = (c1 / Real.log (Real.log (N : ℝ))) * (c1 / Real.log (Real.log (N : ℝ))) := by ring
      _ ≤ (c1 / Real.log (Real.log (N : ℝ))) * V1Std K0 N := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ ≤ V1 K0 N := hr.1
  have hbrun_hi : (∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N (2 * truncT N) d1 * omega1 K0 N d1) ≤
      (1 + sl / 20) * V1 K0 N := by
    have h1 := (abs_le.mp (hbrun h12 (2 * truncT N) le_rfl)).2
    have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 20) * V1 K0 N :=
      hbr_eps.trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    linarith
  have hbrun_nn : 0 ≤ ∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N (2 * truncT N) d1 * omega1 K0 N d1 := by
    have h1 := (abs_le.mp (hbrun h12 (2 * truncT N) le_rfl)).1
    have h2 : (Real.log (N : ℝ)) ^ (-(8 : ℝ)) ≤ (sl / 20) * V1 K0 N :=
      hbr_eps.trans (mul_le_mul_of_nonneg_left hV1_low_sq (by positivity))
    have hV1nn : 0 ≤ V1 K0 N := (V1_pos (K0 := K0) h12 (by omega)).le
    dsimp [sl, Taske724d7d203de1af512de02c5_slack] at h2 ⊢
    linarith
  -- Step 3: Per-box BV error bound using `hbvN`
  have hbox_bv : ∀ j : ℕ,
      (∑ d1 ∈ (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N),
        ∑ d2 ∈ (P2Prod K0 N (w3of N)).divisors.filter (fun d2 => d2 < D3of N),
          ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) ≤
      (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ))) := by
    intro j
    let D1set := (P1Prod K0 N).divisors.filter (fun d1 => d1.primeFactors.card ≤ 2 * truncT N)
    let D2set := (P2Prod K0 N (w3of N)).divisors.filter (fun d2 => d2 < D3of N)
    have hres_bd : ∀ d1 ∈ D1set, ((resSet K0 N d1).card : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (14 : ℕ) := by
      intro d1 hd1
      have hmem := Finset.mem_filter.mp hd1
      exact (hsupp h12 d1 (Nat.dvd_of_mem_divisors hmem.1) (by omega)).2
    have hstep1 : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set,
          ((resSet K0 N d1).card : ℝ) * t3CharSum x j (d1 * d2)) ≤
        (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) *
          ∑ d1 ∈ D1set, ∑ d2 ∈ D2set, t3CharSum x j (d1 * d2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d1 hd1 => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d2 _ =>
        mul_le_mul_of_nonneg_right (hres_bd d1 hd1) (t3CharSum_nonneg x j (d1 * d2))
    -- 2-way injectivity `(d1, d2) ↦ d1 * d2` into `Icc 1 (level x)`
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(D1set ×ˢ D2set)) := by
      intro p hp q hq heq
      have hp1 : p.1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      have hp2 : p.2 ∣ P2Prod K0 N (w3of N) := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hq1 : q.1 ∣ P1Prod K0 N := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).1
      have hq2 : q.2 ∣ P2Prod K0 N (w3of N) := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).1
      have hcop : ∀ a b, a ∣ P1Prod K0 N → b ∣ P2Prod K0 N (w3of N) → Nat.Coprime a b := by
        intro a b ha hb
        refine Nat.Coprime.coprime_dvd_left ha (Nat.Coprime.coprime_dvd_right hb ?_)
        unfold P1Prod P2Prod
        rw [Nat.coprime_prod_left_iff]
        intro r hr
        rw [Nat.coprime_prod_right_iff]
        intro s hs
        have hrP := (Finset.mem_filter.mp hr).2.1
        have hsP := (Finset.mem_filter.mp hs).2.1
        have hr_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        have hs_gt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hs).1).1
        exact (Nat.coprime_primes hrP hsP).mpr (by omega)
      have hp1_dvd : p.1 ∣ q.1 :=
        (hcop p.1 q.2 hp1 hq2).dvd_of_dvd_mul_right ⟨p.2, heq.symm⟩
      have hq1_dvd : q.1 ∣ p.1 :=
        (hcop q.1 p.2 hq1 hp2).dvd_of_dvd_mul_right ⟨q.2, heq⟩
      have h1 : p.1 = q.1 := Nat.dvd_antisymm hp1_dvd hq1_dvd
      have hp1_pos : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      have h2 : p.2 = q.2 := mul_left_cancel₀ hp1_pos.ne' (by dsimp only at heq; rwa [← h1] at heq)
      exact Prod.ext h1 h2
    have hmaps : (D1set ×ˢ D2set).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆
        Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x) := by
      intro m hm
      obtain ⟨⟨d1, d2⟩, hmem, rfl⟩ := Finset.mem_image.mp hm
      have hd1 := Finset.mem_filter.mp (Finset.mem_product.mp hmem).1
      have hd2 := Finset.mem_filter.mp (Finset.mem_product.mp hmem).2
      have hd1_pos : 0 < d1 := Nat.pos_of_mem_divisors hd1.1
      have hd2_pos : 0 < d2 := Nat.pos_of_mem_divisors hd2.1
      have hcard1 : d1.primeFactors.card ≤ 2 * truncT N := hd1.2
      have hd1_le : (d1 : ℝ) ≤ (N : ℝ) ^ (1 / 5000 : ℝ) :=
        (hsupp h12 d1 (Nat.dvd_of_mem_divisors hd1.1) (by omega)).1
      have hd2_le : (d2 : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) :=
        (show (d2 : ℝ) ≤ (D3of N : ℝ) by exact_mod_cast hd2.2.le).trans (Nat.floor_le (by positivity))
      have hprod_le : d1 * d2 ≤ Taske724d7d203de1af512de02c5_level x := by
        have hR : ((d1 * d2 : ℕ) : ℝ) ≤ (Taske724d7d203de1af512de02c5_level x : ℝ) := by
          push_cast
          exact (mul_le_mul hd1_le hd2_le (Nat.cast_nonneg _) (by positivity)).trans hlev_ok
        exact_mod_cast hR
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1_pos hd2_pos, hprod_le⟩
    have hstep2 : (∑ d1 ∈ D1set, ∑ d2 ∈ D2set, t3CharSum x j (d1 * d2)) ≤
        ∑ q ∈ Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x), t3CharSum x j q := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_image (f := fun m => t3CharSum x j m) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun q _ _ => t3CharSum_nonneg x j q)
    -- Verify all 8 hypotheses of `hbvN` for box `j`
    have hz_ge_real : (x : ℝ) ^ (1 / 8 : ℝ) ≤ (zM N : ℝ) := Nat.le_ceil _
    have hz1 : 1 ≤ zM N := by omega
    have hL_ge : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_L x j : ℝ) := by
      have : (zM N : ℝ) ≤ (TSw_L x j : ℝ) := by exact_mod_cast TSw_L_ge (x := x) (j := j)
      linarith
    have hU_ge : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_U x j : ℝ) := by
      unfold TSw_U; rw [Nat.cast_min]
      apply le_min
      · have h1 : (zM N : ℝ) ≤ (TSw_L x (j + 1) : ℝ) := by exact_mod_cast TSw_L_ge (x := x) (j := j + 1)
        have h2 : ((TSw_L x (j + 1) - 1 : ℕ) : ℝ) = (TSw_L x (j + 1) : ℝ) - 1 := by
          rw [Nat.cast_sub (le_trans hz1 (TSw_L_ge (x := x) (j := j + 1)))]; push_cast; ring
        linarith
      · have h1 : (x : ℝ) ^ (1 / 3 : ℝ) - 1 < (Taske724d7d203de1af512de02c5_root x : ℝ) := by
          have := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 3 : ℝ))
          unfold Taske724d7d203de1af512de02c5_root; linarith
        have h13 : (x : ℝ) ^ (1 / 8 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hx18 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := hM18_ge2
        linarith
    have hU_pos : 0 < (TSw_U x j : ℝ) := lt_of_lt_of_le (by positivity) hU_ge
    have hU_le_root : (TSw_U x j : ℝ) ≤ (yM N : ℝ) := by exact_mod_cast TSw_U_le_root x j
    have hroot_le : (yM N : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hMU : (TSw_M x j : ℝ) * (TSw_U x j : ℝ) ≤ (x : ℝ) := by
      have hMle : (TSw_M x j : ℝ) ≤ (x : ℝ) / (TSw_U x j : ℝ) := Nat.floor_le (by positivity)
      calc (TSw_M x j : ℝ) * (TSw_U x j : ℝ)
          ≤ (x : ℝ) / (TSw_U x j : ℝ) * (TSw_U x j : ℝ) := mul_le_mul_of_nonneg_right hMle hU_pos.le
        _ = (x : ℝ) := by field_simp [hU_pos.ne']
    have hM_ge : (x : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (TSw_M x j : ℝ) := by
      have h1 : (x : ℝ) / (TSw_U x j : ℝ) - 1 < (TSw_M x j : ℝ) := by
        have := Nat.lt_floor_add_one ((x : ℝ) / (TSw_U x j : ℝ))
        unfold TSw_M; linarith
      have h2 : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) / (TSw_U x j : ℝ) :=
        div_le_div_of_nonneg_left hxpos.le hU_pos (hU_le_root.trans hroot_le)
      have h3 : (x : ℝ) / (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hxpos, Real.rpow_one]
      have h23 : (x : ℝ) ^ (1 / 8 : ℝ) ≤ (x : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith
    have hstep3 : (∑ q ∈ Finset.Icc 1 (Taske724d7d203de1af512de02c5_level x), t3CharSum x j q) ≤
        Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)) := by
      have h := hbvN (TSw_M x j) (TSw_L x j) (TSw_U x j) (TSw_alpha x j)
        (fun m hm => by
          rcases TSw_alpha_zero_or_one x j m with h0 | h1
          · exact h0
          · exfalso; have := Nat.le_floor (TSw_alpha_spec h1).2.2; change m ≤ TSw_M x j at this; omega)
        (fun m => abs_le.mpr ⟨by linarith [TSw_alpha_nonneg x j m], TSw_alpha_le_one x j m⟩)
        hMU (hlog40_2.trans hM_ge) (hlog40_1.trans hU_ge) hL_ge
        (TSw_U_le_L_mul hδpos.le hz1)
        ((hU_le_root.trans hroot_le).trans (by
          have h1 : 0 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by positivity
          have h2 : 0 ≤ (Real.log (x : ℝ)) ^ (-(20 : ℝ)) := by positivity
          nlinarith))
      exact h
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity))
  -- Step 4: Bound product of Brun and Rosser main sums, then sum `triple_box_weighted_le` over `j`
  have h12_prod : (∑ d1 ∈ (P1Prod K0 N).divisors, brunW K0 N (2 * truncT N) d1 * omega1 K0 N d1) *
        (p2Sieve K0 N (w3of N) hy2).mainSum (upperRosserWeight (P2Prod K0 N (w3of N)) (D3of N)) ≤
      (1 + sl / 20) ^ (3 : ℕ) * b3 * (3 / (8 * (1 - 2 * sl))) * (V1 K0 N * V2 K0 N (zM N)) := by
    have hV1nn : 0 ≤ V1 K0 N := (V1_pos (K0 := K0) h12 (by omega)).le
    have hV2nn : 0 ≤ V2 K0 N (zM N) := (V2_pos K0 N (zM N) hy2).le
    have h1 : (p2Sieve K0 N (w3of N) hy2).mainSum
          (upperRosserWeight (P2Prod K0 N (w3of N)) (D3of N)) ≤
        (1 + sl / 20) ^ (2 : ℕ) * b3 * (3 / (8 * (1 - 2 * sl))) * V2 K0 N (zM N) := by
      have h := hwB2_main.trans (mul_le_mul_of_nonneg_left (hV2w3 h12) (by positivity))
      linarith [show (1 + sl / 20) * b3 * ((1 + sl / 20) * (3 / (8 * (1 - 2 * sl))) * V2 K0 N (zM N)) =
        (1 + sl / 20) ^ (2 : ℕ) * b3 * (3 / (8 * (1 - 2 * sl))) * V2 K0 N (zM N) by ring]
    have hA := mul_le_mul_of_nonneg_left h1 hbrun_nn
    have hB := mul_le_mul_of_nonneg_right hbrun_hi (show 0 ≤ (1 + sl / 20) ^ (2 : ℕ) * b3 *
        (3 / (8 * (1 - 2 * sl))) * V2 K0 N (zM N) by
      have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
      positivity)
    exact (hA.trans hB).trans_eq (by ring)
  set Mcoef : ℝ := (1 + sl / 20) ^ (3 : ℕ) * b3 * (3 / (8 * (1 - 2 * sl))) * (V1 K0 N * V2 K0 N (zM N))
  have hMcoef_nn : 0 ≤ Mcoef := by
    have hV1nn : 0 ≤ V1 K0 N := (V1_pos (K0 := K0) h12 (by omega)).le
    have hV2nn : 0 ≤ V2 K0 N (zM N) := (V2_pos K0 N (zM N) hy2).le
    have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
    positivity
  have hsum_boxes : (∑ j ∈ Finset.range (TSw_J x),
        ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
          TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) ≤
      Mcoef * ((Taske724d7d203de1af512de02c5_tripleRaw x).card : ℝ) +
      (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
        ((2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) +
      (x : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (x : ℝ) / cV) ^ (3 : ℕ)) := by
    have hper_j : ∀ j ∈ Finset.range (TSw_J x),
        (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j),
          TSw_seq x j n * (if (N - n).Prime ∧ U1 K0 N n then 1 else 0)) ≤
        Mcoef * (∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) +
        (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ))) +
        ((TSw_pairs x j).card : ℝ) *
          (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ)) := by
      intro j _
      have hMU_N : TSw_M x j * TSw_U x j ≤ N := by
        have hMU_x : TSw_M x j * TSw_U x j ≤ x := by
          by_cases hU0 : TSw_U x j = 0
          · simp [hU0]
          · have hUpos : (0 : ℝ) < (TSw_U x j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hU0)
            have hMle : (TSw_M x j : ℝ) ≤ (x : ℝ) / (TSw_U x j : ℝ) := Nat.floor_le (by positivity)
            have hR : ((TSw_M x j * TSw_U x j : ℕ) : ℝ) ≤ (x : ℝ) := by
              push_cast
              calc (TSw_M x j : ℝ) * (TSw_U x j : ℝ)
                  ≤ (x : ℝ) / (TSw_U x j : ℝ) * (TSw_U x j : ℝ) := mul_le_mul_of_nonneg_right hMle hUpos.le
                _ = (x : ℝ) := by field_simp [hUpos.ne']
            exact_mod_cast hR
        exact hMU_x.trans (by unfold x Mof; omega)
      have h1 := triple_box_weighted_le h12 (by omega) hy2 hw3_le_N3 hMU_N hcert (j := j)
      have h2 := hbox_bv j
      have h3 := triple_box_defect_le (K0 := K0) (N := N) (j := j) h12 (by omega) hyz hw3_le_y
        hy0_lt_w3 (by omega)
      have hseq_sum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n :=
        Finset.sum_nonneg fun n _ => TSw_seq_nonneg x j n
      have hmain_j := mul_le_mul_of_nonneg_right h12_prod hseq_sum_nn
      linarith
    have hsum1 := Finset.sum_le_sum hper_j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hcount_lo := TSw_count_lower x h1δ hzpos
    have hP1 : Mcoef * (∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n) ≤
        Mcoef * ((Taske724d7d203de1af512de02c5_tripleRaw x).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcount_lo hMcoef_nn
    have hP2 : (∑ _j ∈ Finset.range (TSw_J x),
          (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) ≤
        (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
          ((2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hgeomN.1 (by positivity)
    have hP3 : (∑ j ∈ Finset.range (TSw_J x), ((TSw_pairs x j).card : ℝ) *
          (((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ))) ≤
        (x : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (x : ℝ) / cV) ^ (3 : ℕ)) := by
      rw [← Finset.sum_mul]
      have hpairs_le : (∑ j ∈ Finset.range (TSw_J x), ((TSw_pairs x j).card : ℝ)) ≤ (x : ℝ) := by
        have h1 : (∑ j ∈ Finset.range (TSw_J x), ((TSw_pairs x j).card : ℝ)) =
            ∑ j ∈ Finset.range (TSw_J x), ∑ n ∈ Finset.Icc 1 (TSw_M x j * TSw_U x j), TSw_seq x j n :=
          Finset.sum_congr rfl fun j _ => TSw_pairs_eq_sum x j
        have h2 : ((Taske724d7d203de1af512de02c5_tripleRaw x).card : ℝ) ≤ (x : ℝ) := by
          have hsub : Taske724d7d203de1af512de02c5_tripleRaw x ⊆ Finset.Ioc (x / 2) x :=
            Finset.filter_subset _ _
          have hc : (Taske724d7d203de1af512de02c5_tripleRaw x).card ≤ x :=
            (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
          exact_mod_cast hc
        rw [h1]; exact hcount_lo.trans h2
      have hinvV : (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ≤ Real.log (x : ℝ) / cV := by
        have hVpos : 0 < Taske724d7d203de1af512de02c5_V (w3of N) :=
          Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos hw3_ge3
        have hVge := hVlow (w3of N) hw3_ge3
        have hlogw_le : Real.log (w3of N : ℝ) ≤ Real.log (x : ℝ) := by
          have hw_le_x : w3of N ≤ x := hw3_le_y.trans (by
            have : (yM N : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
            have : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
            exact_mod_cast (by linarith : (yM N : ℝ) ≤ (x : ℝ)))
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < w3of N)) (by exact_mod_cast hw_le_x)
        have hlogw_pos : 0 < Real.log (w3of N : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < w3of N))
        have hVge_x : cV / Real.log (x : ℝ) ≤ Taske724d7d203de1af512de02c5_V (w3of N) :=
          (div_le_div_of_nonneg_left hcV.le hlogw_pos hlogw_le).trans hVge
        have := one_div_le_one_div_of_le (div_pos hcV hlogx_pos) hVge_x
        rwa [one_div, one_div_div] at this
      have hz_inv_nn : (0 : ℝ) ≤ ((zM N : ℝ) - 1)⁻¹ := by
        have : (2 : ℝ) ≤ (zM N : ℝ) := by exact_mod_cast (by omega : 2 ≤ zM N)
        exact inv_nonneg.mpr (by linarith)
      have hV_nn : (0 : ℝ) ≤ (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ :=
        inv_nonneg.mpr (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
      have hfac_le : ((zM N : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (w3of N))⁻¹ ^ (3 : ℕ) ≤
          ((zM N : ℝ) - 1)⁻¹ * (Real.log (x : ℝ) / cV) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV_nn hinvV 3) hz_inv_nn
      exact mul_le_mul hpairs_le hfac_le (mul_nonneg hz_inv_nn (pow_nonneg hV_nn 3)) hxpos.le
    linarith
  -- Step 5: Combine with `tripleSet_card_le_box_sum`, `htsizeN`, `hdomN`, `hV12`!
  have hmain_bd :
      Mcoef * ((Taske724d7d203de1af512de02c5_tripleRaw x).card : ℝ) ≤
      (1 + sl / 20) ^ (3 : ℕ) * (1 + sl) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ) := by
    have h123 := mul_le_mul_of_nonneg_left htsizeN hMcoef_nn
    refine h123.trans_eq ?_; dsimp [Mcoef]; ring
  have herr_bd :
      (2 * (x : ℝ) * TSw_delta x + 3) +
      (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
        ((2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) +
      (x : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (x : ℝ) / cV) ^ (3 : ℕ)) ≤
      (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ) := by
    have hV12N := hV12 h12
    have hdom' : (2 * (x : ℝ) * TSw_delta x + 3) +
        (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
          ((2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) +
        (x : ℝ) * (((zM N : ℝ) - 1)⁻¹ * (Real.log (x : ℝ) / cV) ^ (3 : ℕ)) ≤
        (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
          ((x : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) / Real.log (x : ℝ) := by
      have heq : (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
          ((2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ)))) =
        (4 * (Real.log (x : ℝ)) ^ (21 : ℕ)) *
          (2 * (Real.log (N : ℝ)) ^ (14 : ℕ)) * (Cbv * (x : ℝ) * (Real.log (x : ℝ)) ^ (-(60 : ℝ))) := by ring
      rw [heq]; exact hdomN
    have hfac_nn : 0 ≤ (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) * ((x : ℝ) / 2) := by
      have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
      positivity
    have hstep := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV12N hfac_nn) hlogx_pos.le
    calc _ ≤ (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
            ((x : ℝ) / 2) * (cV12 / (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) / Real.log (x : ℝ) := hdom'
      _ ≤ (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
            ((x : ℝ) / 2) * (V1 K0 N * V2 K0 N (zM N)) / Real.log (x : ℝ) := hstep
      _ = _ := by ring
  have hcoef_cmp :
      (1 + sl / 20) ^ (3 : ℕ) * (1 + sl) + sl / 2 ≤ (1 + sl) ^ (3 : ℕ) / (1 - sl) := by
    dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
  have hbase_nn : 0 ≤ b3 * C * 3 / (8 * (1 - 2 * sl)) *
      ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ) := by
    have hV1nn : 0 ≤ V1 K0 N := (V1_pos (K0 := K0) h12 (by omega)).le
    have hV2nn : 0 ≤ V2 K0 N (zM N) := (V2_pos K0 N (zM N) hy2).le
    have : (0 : ℝ) < 1 - 2 * sl := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
    positivity
  have hbox_all := tripleSet_card_le_box_sum K0 N h1δ hzpos
  have hcomb_eq : (1 + sl / 20) ^ (3 : ℕ) * (1 + sl) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ) +
      (sl / 2) * b3 * C * 3 / (8 * (1 - 2 * sl)) *
        ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ) =
      ((1 + sl / 20) ^ (3 : ℕ) * (1 + sl) + sl / 2) *
        (b3 * C * 3 / (8 * (1 - 2 * sl)) * ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ)) := by
    ring
  calc ((tripleSet K0 N).card : ℝ)
      ≤ ((1 + sl / 20) ^ (3 : ℕ) * (1 + sl) + sl / 2) *
          (b3 * C * 3 / (8 * (1 - 2 * sl)) * ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ)) := by
        dsimp only [x] at hsum_boxes hmain_bd herr_bd hcomb_eq ⊢
        linarith [hbox_all, hsum_boxes, hmain_bd, herr_bd, hcomb_eq]
    _ ≤ ((1 + sl) ^ (3 : ℕ) / (1 - sl)) *
          (b3 * C * 3 / (8 * (1 - 2 * sl)) * ((x : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef_cmp hbase_nn
    _ = (1 + sl) ^ (3 : ℕ) * b3 * C * 3 / (8 * (1 - sl) * (1 - 2 * sl)) *
          ((Mof N : ℝ) / 2) * V1 K0 N * V2 K0 N (zM N) / Real.log (Mof N : ℝ) := by
        have hs1 : (1 - sl) ≠ 0 := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
        have hs2 : (1 - 2 * sl) ≠ 0 := by dsimp [sl, Taske724d7d203de1af512de02c5_slack]; norm_num
        dsimp [x]
        field_simp [hs1, hs2, hlogx_pos.ne']

end TwoSidedPrimitiveChen
