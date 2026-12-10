import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Conjectures.Goldbach.KcOmegaSelbergDelange

/-!
# Selberg–Delange Main Term Decay for `z^{Ω(u)}` (`‖z‖ = 1`, `Re z < 1`)

Uses `Conjectures.Goldbach.KcOmegaSelbergDelange`, `KcOmegaSD.divisor_reciprocal_sum_le`,
`KcOmegaSD.H_total_bounds`, and `KcOmegaSD.tendsto_Gpart_H_core_one` to establish:
1. `rho_le_log_log_pow`: `KcOmegaSD.rho m ≤ C * (log (log N))^9` uniformly for `1 ≤ m ≤ N^2`.
2. `main_term_o_N`: for any `z : ℂ` with `‖z‖ = 1` and `z.re < 1`,
   `KcOmegaSD.rho N * ‖∑ u ∈ Icc 1 N, rfun N u * z^{Ω(u)}‖ = o_z(N)`.
-/

namespace KcOmegaTargetModmV2.MainTermZ

open Finset Filter Topology Complex Real
open KcOmegaSD
open scoped BigOperators Classical

noncomputable section

/-- Uniform poly-log-log upper bound on `KcOmegaSD.rho m` for `1 ≤ m ≤ N^2`. -/
theorem rho_le_log_log_pow :
    ∃ C : ℝ, 0 < C ∧ ∀ (N m : ℕ), Real.exp (Real.exp 4) ≤ (N : ℝ) → 1 ≤ m →
      (m : ℝ) ≤ (N : ℝ) ^ 2 →
      KcOmegaSD.rho m ≤ C * (Real.log (Real.log (N : ℝ))) ^ (9 : ℝ) := by
  obtain ⟨C_d, hC_d, hdiv⟩ := KcOmegaSD.divisor_reciprocal_sum_le
  let C : ℝ := Real.exp (3 * C_d) * (2 : ℝ) ^ (9 : ℝ)
  refine ⟨C, by positivity, fun N m hN hm1 hmN => ?_⟩
  have hX_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN
  have hlogN_ge : Real.exp 4 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 4) hlogN_ge
  have hllN_ge4 : 4 ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos 4) hlogN_ge
    rwa [Real.log_exp] at this
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have h2log_le : Real.log (2 * Real.log (N : ℝ)) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) hlogN_pos.ne']
    linarith [Real.log_two_lt_d9]
  have h2log_pos : 0 < Real.log (2 * Real.log (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) hlogN_pos.ne']
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have h2log_ge1 : 1 ≤ Real.log (2 * Real.log (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) hlogN_pos.ne']
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hrho_exp : KcOmegaSD.rho m ≤ Real.exp (3 * ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ)) := by
    unfold KcOmegaSD.rho
    have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ∏ p ∈ s, Real.exp (3 / (p : ℝ)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha3 : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs a (Finset.mem_insert_self a u)
        have ha_nn : 0 ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := div_nonneg (by linarith) (by linarith)
        have hfr : ((a : ℝ) - 1) / ((a : ℝ) - 2) ≤ Real.exp (3 / (a : ℝ)) := by
          have hfrac : ((a : ℝ) - 1) / ((a : ℝ) - 2) ≤ 1 + 3 / (a : ℝ) := by
            rw [div_le_iff₀ (by linarith)]
            have h1 : (1 + 3 / (a : ℝ)) * ((a : ℝ) - 2) = (a : ℝ) + 1 - 6 / (a : ℝ) := by
              field_simp [show (a : ℝ) ≠ 0 by linarith]; ring
            rw [h1]
            have h6a : 6 / (a : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith
          exact hfrac.trans (by linarith [Real.add_one_le_exp (3 / (a : ℝ))])
        have hu_nn : 0 ≤ ∏ p ∈ u, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
          Finset.prod_nonneg fun p hp => by
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p (Finset.mem_insert_of_mem hp)
            exact div_nonneg (by linarith) (by linarith)
        exact mul_le_mul hfr (ih fun p hp => hs p (Finset.mem_insert_of_mem hp)) hu_nn (Real.exp_pos _).le
    calc ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.exp (3 / (p : ℝ)) :=
          hprod_le _ fun p hp => (Finset.mem_filter.mp hp).2
      _ = Real.exp (∑ p ∈ m.primeFactors.filter (fun p => 2 < p), (3 : ℝ) / (p : ℝ)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ m.primeFactors, (3 : ℝ) / (p : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = Real.exp (3 * ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hsum_rec := hdiv (N : ℝ) hN (m : ℤ) (by exact_mod_cast (by omega : m ≠ 0))
    (by simpa only [Int.natAbs_natCast] using hmN)
  simp only [Int.natAbs_natCast] at hsum_rec
  have h3e_le9 : 3 * Real.exp 1 ≤ 9 := by linarith [Real.exp_one_lt_d9]
  calc KcOmegaSD.rho m
      ≤ Real.exp (3 * (Real.exp 1 * Real.log (Real.log (2 * Real.log (N : ℝ))) + C_d)) :=
        hrho_exp.trans (Real.exp_le_exp.mpr (by linarith))
    _ = Real.exp (3 * C_d) * Real.exp ((3 * Real.exp 1) * Real.log (Real.log (2 * Real.log (N : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (3 * C_d) * (Real.log (2 * Real.log (N : ℝ))) ^ (3 * Real.exp 1) := by
        congr 1; rw [mul_comm, ← Real.rpow_def_of_pos h2log_pos]
    _ ≤ Real.exp (3 * C_d) * (Real.log (2 * Real.log (N : ℝ))) ^ (9 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2log_ge1 h3e_le9) (Real.exp_pos _).le
    _ ≤ Real.exp (3 * C_d) * (2 * Real.log (Real.log (N : ℝ))) ^ (9 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h2log_pos.le h2log_le (by norm_num)) (Real.exp_pos _).le
    _ = C * (Real.log (Real.log (N : ℝ))) ^ (9 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hllN_pos.le]; dsimp only [C]; ring

/-- Elementary exponential decay beating any real power: for `c > 0`, `K ≥ 0`, `δ > 0`,
there exists `U₀ ≥ 4` such that for all `u ≥ U₀`, `u^K * exp(-c * u) ≤ δ`. -/
private lemma rpow_mul_exp_neg_le {c K δ : ℝ} (hc : 0 < c) (_hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ U₀ : ℝ, 4 ≤ U₀ ∧ ∀ u : ℝ, U₀ ≤ u → u ^ K * Real.exp (-c * u) ≤ δ := by
  let n : ℕ := ⌈K⌉₊ + 1
  have hKn : K + 1 ≤ (n : ℝ) := by
    have h1 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    dsimp only [n]; push_cast; linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let U₀ : ℝ := max 4 ((Nat.factorial n : ℝ) / (c ^ n * δ) + 1)
  refine ⟨U₀, le_max_left _ _, fun u hu => ?_⟩
  have hu4 : 4 ≤ u := (le_max_left _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hcu_nn : 0 ≤ c * u := by positivity
  have hexp_ge : (c * u) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (c * u) :=
    Real.pow_div_factorial_le_exp (c * u) hcu_nn n
  have hexp_neg : Real.exp (-c * u) ≤ (Nat.factorial n : ℝ) / (c * u) ^ n := by
    rw [show -c * u = -(c * u) by ring, Real.exp_neg, ← one_div]
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (c * u) ^ n / (Nat.factorial n : ℝ)) hexp_ge
    simpa only [one_div_div] using h1
  have hu_pow : u ^ K / u ^ n ≤ 1 / u := by
    rw [← Real.rpow_natCast u n, ← Real.rpow_sub hu_pos, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have hu_big : (Nat.factorial n : ℝ) / (c ^ n * δ) ≤ u :=
    le_trans (by linarith : (Nat.factorial n : ℝ) / (c ^ n * δ) ≤ (Nat.factorial n : ℝ) / (c ^ n * δ) + 1)
      ((le_max_right _ _).trans hu)
  calc u ^ K * Real.exp (-c * u)
      ≤ u ^ K * ((Nat.factorial n : ℝ) / (c * u) ^ n) :=
        mul_le_mul_of_nonneg_left hexp_neg (Real.rpow_nonneg hu_pos.le K)
    _ = ((Nat.factorial n : ℝ) / c ^ n) * (u ^ K / u ^ n) := by rw [mul_pow]; ring
    _ ≤ ((Nat.factorial n : ℝ) / c ^ n) * (1 / u) :=
        mul_le_mul_of_nonneg_left hu_pow (by positivity)
    _ = (Nat.factorial n : ℝ) / (c ^ n * u) := by ring
    _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ n * δ)).mp hu_big
        nlinarith

/-- Selberg–Delange main-term decay: for every unit-circle `z` with `z.re < 1` and every `δ > 0`,
eventually `KcOmegaSD.rho N * ‖∑ u ∈ Icc 1 N, (KcOmegaSD.rfun N u : ℂ) * z^{Ω(u)}‖ ≤ δ * N`. -/
theorem main_term_o_N {z : ℂ} (hz_norm : ‖z‖ = 1) (hz_re : z.re < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      KcOmegaSD.rho N *
        ‖∑ u ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u : ℂ) * z ^ ArithmeticFunction.cardFactors u‖ ≤
        δ * (N : ℝ) := by
  have hR_pos : (0 : ℝ) < 3 / 2 := by norm_num
  -- Apply Selberg-Delange and H_total_bounds at `R = 3 / 2`
  obtain ⟨K2, C_sd, hK2_pos, hCsd_pos, X0_sd, hSD⟩ :=
    Conjectures.Goldbach.KcOmegaSelbergDelange (3 / 2) hR_pos
  obtain ⟨K_H, C_H, X0_H, hKH, hCH, hX0H4, hHbd⟩ := KcOmegaSD.H_total_bounds (3 / 2) hR_pos false
  obtain ⟨C_rho, hCrho_pos, hrho_bd⟩ := rho_le_log_log_pow
  -- Check `pR (3/2) = 2` and `rad (3/2) false = 7/4 ≥ 1`
  have hpR2 : KcOmegaSD.pR (3 / 2) = 2 := by
    have hspec := KcOmegaSD.pR_spec (3 / 2)
    have hge2 : 2 ≤ KcOmegaSD.pR (3 / 2) := hspec.1.two_le
    have hle2 : KcOmegaSD.pR (3 / 2) ≤ 2 :=
      Nat.sInf_le ⟨Nat.prime_two, by norm_num⟩
    omega
  have hrad_ge1 : (1 : ℝ) ≤ KcOmegaSD.rad (3 / 2) false := by
    unfold KcOmegaSD.rad
    simp only [Bool.false_eq_true, ↓reduceIte, hpR2]
    norm_num
  have hz_le_rad : ‖z‖ ≤ KcOmegaSD.rad (3 / 2) false := by linarith
  -- Decay rate `c = 1 - z.re > 0`
  let c : ℝ := 1 - z.re
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  let K_tot : ℝ := 9 + max K_H K2
  have hKtot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot]; linarith [le_max_left K_H K2]
  let C_tot : ℝ := C_rho * (C_H * ‖Complex.Gamma z‖⁻¹ + C_sd)
  have hCtot_pos : 0 < C_tot := by
    dsimp only [C_tot]
    have h1 : 0 ≤ C_H * ‖Complex.Gamma z‖⁻¹ := by positivity
    have h2 : 0 < C_H * ‖Complex.Gamma z‖⁻¹ + C_sd := by linarith
    exact mul_pos hCrho_pos h2
  obtain ⟨U₀, hU₀4, hdecay⟩ := rpow_mul_exp_neg_le hc_pos hKtot_nn (div_pos hδ hCtot_pos)
  let X_min : ℝ := max (max X0_sd X0_H) (Real.exp (Real.exp U₀))
  refine ⟨⌈X_min⌉₊ + 1, fun N hN => ?_⟩
  have hN_ge_Xmin : X_min ≤ (N : ℝ) :=
    (Nat.le_ceil X_min).trans (by exact_mod_cast (by omega : ⌈X_min⌉₊ ≤ N))
  have hN_sd : X0_sd ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge_Xmin
  have hN_H : X0_H ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge_Xmin
  have hN_exp : Real.exp (Real.exp U₀) ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge_Xmin
  have hN4 : Real.exp (Real.exp 4) ≤ (N : ℝ) := hX0H4.trans hN_H
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := by
      have : (1 : ℝ) < Real.exp (Real.exp 4) := Real.one_lt_exp_iff.mpr (Real.exp_pos 4)
      exact this.trans_le hN4
    exact_mod_cast h1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hN_int_ne : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN_abs_le : (Int.natAbs (N : ℤ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    simpa only [Int.natAbs_natCast] using hN_le_sq
  -- Evaluate `u = log (log N) ≥ U₀ ≥ 4`
  let u : ℝ := Real.log (Real.log (N : ℝ))
  have hu_ge_U0 : U₀ ≤ u := by
    have h1 : Real.exp U₀ ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hN_exp
      rwa [Real.log_exp] at this
    have h2 := Real.log_le_log (Real.exp_pos U₀) h1
    rwa [Real.log_exp] at h2
  have hu4 : 4 ≤ u := hU₀4.trans hu_ge_U0
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  -- Vacuous `allowed (3/2) false (N : ℤ)` since every prime is ≥ 2 > 3/2
  have hall_vac : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ 3 / 2 → (p : ℤ) ∣ (N : ℤ) := by
    intro p hp hple
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hall : KcOmegaSD.allowed (3 / 2) false (N : ℤ) := fun _ => hall_vac
  -- Invoke `KcOmegaSelbergDelange` on `(N : ℝ)` and `b = (N : ℤ)`
  have hSD_N := (hSD (N : ℝ) hN_sd (N : ℤ) hN_int_ne hN_abs_le).1 z
    (by
      have hRp : ((3 / 2 : ℝ) + ((sInf {p : ℕ | Nat.Prime p ∧ (3 / 2 : ℝ) < (p : ℝ)} : ℕ) : ℝ)) / 2 =
          KcOmegaSD.rad (3 / 2) false := rfl
      rw [hRp]; exact hz_le_rad)
    hall_vac
  obtain ⟨G, hG_lim, hG_bd⟩ := hSD_N
  -- Identify `G = H_core false N z 1` and bound `‖G‖` via `H_total_bounds`
  have hG_lim2 := KcOmegaSD.tendsto_Gpart_H_core_one hR_pos false hN_int_ne hall hz_le_rad
  have hG_eq : G = KcOmegaSD.H_core false (N : ℤ) z 1 := tendsto_nhds_unique hG_lim hG_lim2
  have hH_N := (hHbd (N : ℝ) hN_H).2 (N : ℤ) hN_int_ne hN_abs_le hall z hz_le_rad
  have hη_pos : 0 < 1 / Real.log (2 * Real.log (N : ℝ)) := by
    have hlogN : Real.exp 4 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hN4; rwa [Real.log_exp] at this
    have h2l : 1 < 2 * Real.log (N : ℝ) := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact one_div_pos.mpr (Real.log_pos h2l)
  have hH1_bd : ‖KcOmegaSD.H_total false (N : ℤ) z 1‖ ≤ C_H * u ^ K_H :=
    hH_N.2.1 1 (by rw [Complex.one_re]; linarith [hη_pos])
  have hG_norm : ‖G‖ ≤ C_H * u ^ K_H := by
    rw [hG_eq]
    have htot_eq : ‖KcOmegaSD.H_total false (N : ℤ) z 1‖ = ‖KcOmegaSD.H_core false (N : ℤ) z 1‖ := by
      unfold KcOmegaSD.H_total
      rw [norm_mul, norm_pow, hz_norm, one_pow, one_mul]
    linarith
  -- Bound `‖M‖` where `M = N * exp((z - 1) * u) * z^varpi / Gamma z`
  set M_val : ℂ := ((N : ℝ) : ℂ) * Complex.exp ((z - 1) * (u : ℂ)) *
      z ^ (if Even (N : ℤ) then 0 else 1) / Complex.Gamma z
  have hM_norm : ‖M_val‖ = (N : ℝ) * Real.exp (-c * u) * ‖Complex.Gamma z‖⁻¹ := by
    dsimp only [M_val]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
      Complex.norm_exp, norm_pow, hz_norm, one_pow, mul_one, div_eq_mul_inv]
    have hre : ((z - 1) * (u : ℂ)).re = -c * u := by
      rw [mul_re, sub_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      dsimp only [c]; ring
    rw [hre]
  -- Bound `‖S‖ ≤ ‖M_val * G‖ + E`
  have hS_eq : ∑ u_n ∈ Finset.Icc 1 (Nat.floor (N : ℝ)),
        ((if u_n.Coprime (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (u_n : ℤ))
          then ∏ p ∈ u_n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) else 0 : ℝ) : ℂ) *
        z ^ ArithmeticFunction.cardFactors u_n =
      ∑ u_n ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u_n : ℂ) * z ^ ArithmeticFunction.cardFactors u_n := by
    rw [Nat.floor_natCast]; rfl
  rw [hS_eq] at hG_bd
  have hS_norm : ‖∑ u_n ∈ Finset.Icc 1 N,
        (KcOmegaSD.rfun (N : ℤ) u_n : ℂ) * z ^ ArithmeticFunction.cardFactors u_n‖ ≤
      (C_H * ‖Complex.Gamma z‖⁻¹ + C_sd) * (N : ℝ) * Real.exp (-c * u) * u ^ (max K_H K2) := by
    have htri := norm_le_norm_add_norm_sub'
      (∑ u_n ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u_n : ℂ) * z ^ ArithmeticFunction.cardFactors u_n)
      (M_val * G)
    have hMG : ‖M_val * G‖ ≤ (C_H * ‖Complex.Gamma z‖⁻¹) * (N : ℝ) * Real.exp (-c * u) * u ^ (max K_H K2) := by
      rw [norm_mul, hM_norm]
      have huK : u ^ K_H ≤ u ^ (max K_H K2) := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
      calc ((N : ℝ) * Real.exp (-c * u) * ‖Complex.Gamma z‖⁻¹) * ‖G‖
          ≤ ((N : ℝ) * Real.exp (-c * u) * ‖Complex.Gamma z‖⁻¹) * (C_H * u ^ K_H) :=
            mul_le_mul_of_nonneg_left hG_norm (by positivity)
        _ ≤ ((N : ℝ) * Real.exp (-c * u) * ‖Complex.Gamma z‖⁻¹) * (C_H * u ^ (max K_H K2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huK (by positivity)) (by positivity)
        _ = _ := by ring
    have hE : C_sd * (N : ℝ) * Real.exp ((z.re - 2) * u) * u ^ K2 ≤
        C_sd * (N : ℝ) * Real.exp (-c * u) * u ^ (max K_H K2) := by
      have hexp : Real.exp ((z.re - 2) * u) ≤ Real.exp (-c * u) :=
        Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)
      have huK : u ^ K2 ≤ u ^ (max K_H K2) := Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) huK (by positivity) (by positivity)
    have hsub_le : ‖(∑ u_n ∈ Finset.Icc 1 N,
        (KcOmegaSD.rfun (N : ℤ) u_n : ℂ) * z ^ ArithmeticFunction.cardFactors u_n) - M_val * G‖ ≤
        C_sd * (N : ℝ) * Real.exp (-c * u) * u ^ (max K_H K2) := hG_bd.trans hE
    linarith [htri, hMG, hsub_le]
  -- Multiply by `rho N ≤ C_rho * u^9` and apply `hdecay`
  have hrho_N : KcOmegaSD.rho N ≤ C_rho * u ^ (9 : ℝ) := hrho_bd N N hN4 hN1 hN_le_sq
  have hrho_nn : 0 ≤ KcOmegaSD.rho N := by
    unfold KcOmegaSD.rho
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hu_comb : u ^ (9 : ℝ) * u ^ (max K_H K2) = u ^ K_tot := by
    rw [← Real.rpow_add hu_pos]
  calc KcOmegaSD.rho N *
        ‖∑ u_n ∈ Finset.Icc 1 N, (KcOmegaSD.rfun (N : ℤ) u_n : ℂ) * z ^ ArithmeticFunction.cardFactors u_n‖
      ≤ (C_rho * u ^ (9 : ℝ)) *
          ((C_H * ‖Complex.Gamma z‖⁻¹ + C_sd) * (N : ℝ) * Real.exp (-c * u) * u ^ (max K_H K2)) :=
        mul_le_mul hrho_N hS_norm (norm_nonneg _) (by positivity)
    _ = C_tot * (N : ℝ) * ((u ^ (9 : ℝ) * u ^ (max K_H K2)) * Real.exp (-c * u)) := by
        dsimp only [C_tot]; ring
    _ = C_tot * (N : ℝ) * (u ^ K_tot * Real.exp (-c * u)) := by rw [hu_comb]
    _ ≤ C_tot * (N : ℝ) * (δ / C_tot) :=
        mul_le_mul_of_nonneg_left (hdecay u hu_ge_U0) (by positivity)
    _ = δ * (N : ℝ) := by field_simp [hCtot_pos.ne']

end

end KcOmegaTargetModmV2.MainTermZ
