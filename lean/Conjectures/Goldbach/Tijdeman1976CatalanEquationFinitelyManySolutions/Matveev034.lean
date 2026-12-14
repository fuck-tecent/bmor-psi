import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev032
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev033
import Mathlib.Analysis.SpecialFunctions.Stirling

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.CircleNumerics -/
section
open Real Finset

namespace Matveev

lemma one_add_inv_pow_le_exp (n : ℕ) : (1 + 1 / (n : ℝ)) ^ n ≤ exp 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := add_one_le_exp (1 / (n : ℝ))
  calc (1 + 1 / (n : ℝ)) ^ n ≤ exp (1 / n) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp

lemma xiP_stirling (n κ : ℕ) :
    xiP n κ * √(2 * π * n) ≤
      8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * etaP n κ) ^ κ *
        (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by
  have hS := Stirling.le_factorial_stirling n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  
  have h1 : ((n : ℝ) + 1) ^ n ≤ exp 1 * (n : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : ((n : ℝ) + 1) ^ n = (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (one_add_inv_pow_le_exp n) (by positivity)
  
  have h2 : √(2 * π * n) * ((n : ℝ) + 1) ^ n ≤ n.factorial * exp ((n : ℝ) + 1) := by
    have e1 : exp ((n : ℝ) + 1) = exp 1 * exp 1 ^ n := by
      rw [← exp_nat_mul, ← exp_add]; ring_nf
    have e2 : ((n : ℝ) / exp 1) ^ n * exp 1 ^ n = (n : ℝ) ^ n := by
      rw [← mul_pow, div_mul_cancel₀ _ (exp_pos 1).ne']
    calc √(2 * π * n) * ((n : ℝ) + 1) ^ n ≤ √(2 * π * n) * (exp 1 * (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)
      _ = (√(2 * π * n) * ((n : ℝ) / exp 1) ^ n) * (exp 1 * exp 1 ^ n) := by rw [← e2]; ring
      _ ≤ n.factorial * (exp 1 * exp 1 ^ n) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = n.factorial * exp ((n : ℝ) + 1) := by rw [e1]
  set Y := ((n : ℝ) / 2 * etaP n κ) ^ κ with hY
  have hY0 : 0 ≤ Y := by rw [hY]; unfold etaP; positivity
  have e : xiP n κ * √(2 * π * n) =
      (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (√(2 * π * n) * ((n : ℝ) + 1) ^ n)) / n.factorial := by
    unfold xiP; rw [← hY, mul_pow, pow_succ ((n : ℝ) + 1)]; ring
  rw [e, div_le_iff₀ hf]
  have h8 : 0 ≤ 8 * ((n : ℝ) + 2.1) * Y := by positivity
  calc (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (√(2 * π * n) * ((n : ℝ) + 1) ^ n))
      ≤ (8 * ((n : ℝ) + 2.1) * Y) * (2 ^ (n + 1) * ((n : ℝ) + 1) *
        (n.factorial * exp ((n : ℝ) + 1))) := by gcongr
    _ = 8 * ((n : ℝ) + 2.1) * Y * (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) *
        n.factorial := by ring

lemma eta_comb (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    ((n : ℝ) / 2 * etaP n κ) ^ κ * etaP n κ ≤ (n : ℝ) / 2 * exp (2 * n + 3.06) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hκ with rfl | rfl
  · unfold etaP
    rw [pow_one, mul_assoc, ← exp_add]
    apply le_of_eq; congr 2; push_cast; ring
  · unfold etaP
    have h := add_one_le_exp ((n : ℝ) / 2 - 1)
    have e : ((n : ℝ) / 2 * exp (1 + ((n : ℝ) + 0.53) / ((2 : ℕ) : ℝ))) ^ 2 *
        exp (1 + ((n : ℝ) + 0.53) / ((2 : ℕ) : ℝ)) =
        (n : ℝ) / 2 * ((n : ℝ) / 2 * exp (1.5 * n + 3.795)) := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; push_cast; ring_nf
    rw [e]
    have hn2 : 0 ≤ (n : ℝ) / 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hn2
    calc (n : ℝ) / 2 * exp (1.5 * n + 3.795) ≤ exp ((n : ℝ) / 2 - 1) * exp (1.5 * n + 3.795) :=
          mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = exp (2 * n + 2.795) := by rw [← exp_add]; ring_nf
      _ ≤ exp (2 * n + 3.06) := exp_le_exp.mpr (by linarith)

lemma four_le_exp : (4 : ℝ) ≤ exp 1.4 := by
  have h1 := exp_one_gt_d9
  have h2 := Real.sum_le_exp_of_nonneg (x := (0.4 : ℝ)) (by norm_num) 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  rw [show (1.4 : ℝ) = 1 + 0.4 by norm_num, exp_add]
  nlinarith [exp_pos (0.4 : ℝ)]

lemma exp_106_le : exp 1.06 ≤ 2.892 := by
  have h1 := exp_one_lt_d9
  have h2 := exp_bound_div_one_sub_of_interval (x := (0.06 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1.06 : ℝ) = 1 + 0.06 by norm_num, exp_add]
  have h3 : exp 0.06 ≤ 1.0639 := by
    refine h2.trans ?_; norm_num
  nlinarith [exp_pos (1 : ℝ), exp_pos (0.06 : ℝ)]

theorem circle_core (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    exp 1 * (1 + exp (-3) * (n : ℝ) ^ 2 * xiP n κ * etaP n κ * 2 ^ (n - 1) *
      (8.4 * ((n : ℝ) + 1)) / 0.85) ≤ exp (4.4 * n + 7) * (n : ℝ) ^ (5.5 : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hxi := xiP_stirling n κ
  have heta := eta_comb n κ hn hκ
  have hη0 : 0 < etaP n κ := by unfold etaP; positivity
  have hξ0 : 0 < xiP n κ := xiP_pos n κ (by omega)
  set K := exp (-3) * (n : ℝ) ^ 2 * xiP n κ * etaP n κ * 2 ^ (n - 1) *
      (8.4 * ((n : ℝ) + 1)) / 0.85 with hK
  set A := exp (4.4 * n) * (n : ℝ) ^ (5.5 : ℝ) with hA
  
  have hsq : √(2 * π * n) = √(2 * π) * √n := sqrt_mul (by positivity) _
  have h55 : (n : ℝ) ^ (5.5 : ℝ) = (n : ℝ) ^ 5 * √n := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hn0]; norm_num
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn0
  
  have h4 : (2 : ℝ) ^ (n + 1) * 2 ^ (n - 1) = 4 ^ n := by
    rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]; norm_num
  have h4e : (4 : ℝ) ^ n * exp (3 * n) ≤ exp (4.4 * n) := by
    have : (4 : ℝ) ^ n ≤ exp 1.4 ^ n := pow_le_pow_left₀ (by norm_num) four_le_exp n
    calc (4 : ℝ) ^ n * exp (3 * n) ≤ exp 1.4 ^ n * exp (3 * n) :=
          mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = exp (4.4 * n) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
  
  have hpoly : ((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2 ≤ 4.62 * (n : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn'),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')) (sub_nonneg.mpr hn')]
  
  have hK1 : K * √(2 * π * n) ≤ 67.2 / 1.7 * exp 1.06 * ((4 : ℝ) ^ n * exp (3 * n)) *
      ((n : ℝ) ^ 3 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2)) := by
    have hX : xiP n κ * √(2 * π * n) * etaP n κ ≤
        8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * exp (2 * n + 3.06)) *
          (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by
      calc xiP n κ * √(2 * π * n) * etaP n κ
          ≤ 8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * etaP n κ) ^ κ *
              (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) * etaP n κ :=
            mul_le_mul_of_nonneg_right hxi hη0.le
        _ = 8 * ((n : ℝ) + 2.1) * (((n : ℝ) / 2 * etaP n κ) ^ κ * etaP n κ) *
              (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1)) := by ring
        _ ≤ _ := by gcongr
    have hc : 0 ≤ exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85 := by
      positivity
    have e1 : K * √(2 * π * n) = (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) *
        (8.4 * ((n : ℝ) + 1)) / 0.85) * (xiP n κ * √(2 * π * n) * etaP n κ) := by
      rw [hK]; ring
    have e2 : exp (-3) * exp (2 * n + 3.06) * exp ((n : ℝ) + 1) = exp 1.06 * exp (3 * n) := by
      rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
    rw [e1]
    calc (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85) *
          (xiP n κ * √(2 * π * n) * etaP n κ)
        ≤ (exp (-3) * (n : ℝ) ^ 2 * 2 ^ (n - 1) * (8.4 * ((n : ℝ) + 1)) / 0.85) *
          (8 * ((n : ℝ) + 2.1) * ((n : ℝ) / 2 * exp (2 * n + 3.06)) *
            (2 ^ (n + 1) * ((n : ℝ) + 1) * exp ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hX hc
      _ = 67.2 / 1.7 * (exp (-3) * exp (2 * n + 3.06) * exp ((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (n + 1) * 2 ^ (n - 1)) *
          ((n : ℝ) ^ 3 * (((n : ℝ) + 2.1) * ((n : ℝ) + 1) ^ 2)) := by ring
      _ = _ := by rw [e2, h4]; ring
  
  have hpi : 2.5065 ≤ √(2 * π) := by
    have := pi_gt_d4
    rw [show (2.5065 : ℝ) = √(2.5065 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_le_sqrt (by nlinarith)
  have he := exp_106_le
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hK2 : K ≤ 215 * A := by
    have hpos : 0 < √(2 * π) * √n := by positivity
    have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
    have h4e0 : 0 ≤ (4 : ℝ) ^ n * exp (3 * n) := by positivity
    have hstep : K * (√(2 * π) * √n) ≤ 67.2 / 1.7 * 2.892 * exp (4.4 * n) *
        ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3)) := by
      rw [← hsq]
      refine hK1.trans ?_
      gcongr
    have hR : 67.2 / 1.7 * 2.892 * exp (4.4 * n) * ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3)) ≤
        215 * A * (√(2 * π) * √n) := by
      have hsn2 : √(n : ℝ) * √n = n := mul_self_sqrt hn0.le
      have e : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 5 * √n * √n := by
        rw [mul_assoc, hsn2]; ring
      rw [hA, h55]
      have hE : 0 ≤ exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n) := by positivity
      calc 67.2 / 1.7 * 2.892 * exp (4.4 * n) * ((n : ℝ) ^ 3 * (4.62 * (n : ℝ) ^ 3))
          = 67.2 / 1.7 * 2.892 * 4.62 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) := by
            rw [← e]; ring
        _ ≤ 215 * 2.5065 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hE
        _ ≤ 215 * √(2 * π) * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n * √n)) := by gcongr
        _ = 215 * (exp (4.4 * n) * ((n : ℝ) ^ 5 * √n)) * (√(2 * π) * √n) := by ring
    exact le_of_mul_le_mul_right (hstep.trans hR) hpos
  
  have hA1 : 1 ≤ A := by
    rw [hA]
    have h1 : 1 ≤ exp (4.4 * (n : ℝ)) := one_le_exp (by positivity)
    have h2 : 1 ≤ (n : ℝ) ^ (5.5 : ℝ) := one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have he7 : exp 1 * 216 ≤ exp 7 := by
    have h6 : (216 : ℝ) ≤ exp 6 := by
      have := add_one_le_exp (6 : ℝ)
      have h3 := Real.sum_le_exp_of_nonneg (x := (6 : ℝ)) (by norm_num) 7
      simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
      norm_num at h3
      linarith
    calc exp 1 * 216 ≤ exp 1 * exp 6 := by gcongr
      _ = exp 7 := by rw [← exp_add]; norm_num
  have e7 : exp (4.4 * n + 7) * (n : ℝ) ^ (5.5 : ℝ) = exp 7 * A := by
    rw [hA, exp_add]; ring
  rw [e7]
  calc exp 1 * (1 + K) ≤ exp 1 * (216 * A) := by gcongr; linarith
    _ = (exp 1 * 216) * A := by ring
    _ ≤ exp 7 * A := by gcongr

namespace MData

variable {P : MData}

set_option maxHeartbeats 1000000 in 

theorem Valid.poly_circle_le (hP : P.Valid) {s ν : ℕ} (hs : s ≤ P.S) (hν : ν + 1 ≤ P.n) :
    exp 1 * (1 + 2 ^ (P.S - s) * (P.R s ν + 1) / P.H) ≤ exp P.C0N := by
  have hn := hP.n_ge
  have hD := hP.hD
  have hN := hP.N_ge
  have hlD := hP.logeD
  have hc1 := hP.c1_pos
  have hW := hP.W0N_ge
  have hH := hP.H_ge
  have he0 := eps0_le P.n P.κ hP.hn hP.hκ
  have hL1 : 1 ≤ P.L := by
    unfold L; rw [le_div_iff₀ hc1]; linarith [hP.c1_le_mu]
  have hL0 : 0 < P.L := by linarith
  have hTL : (P.T s : ℝ) ≤ P.L := by
    refine (hP.T_le s).trans ?_
    unfold L
    have h2 : ((2 : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hm : 0 ≤ P.mu / P.c1 := div_nonneg hP.mu_pos.le hc1.le
    calc ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 = ((2 : ℝ) ^ s)⁻¹ * (P.mu / P.c1) := by ring
      _ ≤ 1 * (P.mu / P.c1) := mul_le_mul_of_nonneg_right h2 hm
      _ = P.mu / P.c1 := one_mul _
  have hcard := (hP.eq115 s ν).2
  have hG : P.G = P.W0N * P.c1 * P.L := by
    unfold G L mu; field_simp
  have h2ν : (2 : ℝ) ^ ν ≤ 2 ^ (P.n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n : (1 : ℝ) ≤ 2 ^ (P.n - 1) := one_le_pow₀ (by norm_num)
  have hη1 : 1 ≤ P.eta := by unfold eta etaP; exact one_le_exp (by positivity)
  have hT0 : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  set c : ℝ := (2 : ℝ) ^ (P.S - s) with hcdef
  have hc : c * 2 ^ s = 2 ^ P.S := by rw [hcdef, ← pow_add, Nat.sub_add_cancel hs]
  have hcS : c ≤ 2 ^ P.S := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hS0 : (0 : ℝ) < 2 ^ P.S := by positivity
  
  set E : ℝ := 2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 6) with hE
  have hXL : (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ E * P.L := by
    have hG0 : 0 ≤ 4 * P.D * P.G + 3 * P.T s + 3 := by
      have := hP.G_pos; positivity
    calc (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ 2 ^ ν * (4 * P.D * P.G + 3 * P.T s + 3) := hcard
      _ ≤ 2 ^ (P.n - 1) * (4 * P.D * P.G + 3 * P.T s + 3) :=
          mul_le_mul_of_nonneg_right h2ν hG0
      _ ≤ 2 ^ (P.n - 1) * ((4 * P.D * P.c1 * P.W0N + 6) * P.L) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hG]; nlinarith
      _ = E * P.L := by rw [hE]; ring
  
  have hcR : c * (P.R s ν + 1) ≤ 2 ^ P.S * P.eta * (2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7)) := by
    have e : c * P.R s ν = 2 ^ P.S * P.eta *
        ((P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L) := by
      unfold R; rw [← hc]; field_simp
    have h1 : (P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L ≤ E := by
      rw [div_le_iff₀ hL0]; exact hXL
    have hSη : 0 ≤ 2 ^ P.S * P.eta := by positivity
    have hE1 : E + 1 ≤ 2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7) := by
      rw [hE]; nlinarith
    calc c * (P.R s ν + 1) = c * P.R s ν + c := by ring
      _ ≤ 2 ^ P.S * P.eta * E + 2 ^ P.S * P.eta := by
          rw [e]
          have : c ≤ 2 ^ P.S * P.eta := hcS.trans (le_mul_of_one_le_right hS0.le hη1)
          have := mul_le_mul_of_nonneg_left h1 hSη
          linarith
      _ = 2 ^ P.S * P.eta * (E + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE1 hSη
  
  have hW0 : 0 < P.W0N := by linarith
  have hH0 : (0 : ℝ) < P.H := by linarith
  have hc1n : 4 * P.c1 + 0.38 ≤ 8.4 * ((P.n : ℝ) + 1) := by
    unfold c1 e0; nlinarith
  have hfrac : (4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N) ≤
      P.D * (8.4 * ((P.n : ℝ) + 1)) / 0.85 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h7 : 7 ≤ 0.38 * P.W0N := by linarith
    have : 4 * P.D * P.c1 * P.W0N + 7 ≤ P.D * (4 * P.c1 + 0.38) * P.W0N := by nlinarith
    have h2 : P.D * (4 * P.c1 + 0.38) ≤ P.D * (8.4 * ((P.n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hc1n (by linarith)
    nlinarith
  set K : ℝ := exp (-3) * (P.n : ℝ) ^ 2 * xiP P.n P.κ * etaP P.n P.κ * 2 ^ (P.n - 1) *
      (8.4 * ((P.n : ℝ) + 1)) / 0.85 with hK
  set Mf : ℝ := P.N * P.D ^ 2 * log (exp 1 * P.D) with hMf
  have hMf1 : 1 ≤ Mf := by
    rw [hMf]
    have : 1 ≤ (P.N : ℝ) * P.D ^ 2 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hD)
    exact one_le_mul_of_one_le_of_one_le this hlD
  have hkey : c * (P.R s ν + 1) / P.H ≤ K * Mf := by
    have hS2 := two_pow_S_lt hP
    have hA : 0 ≤ P.eta * 2 ^ (P.n - 1) := by positivity
    calc c * (P.R s ν + 1) / P.H
        ≤ 2 ^ P.S * P.eta * (2 ^ (P.n - 1) * (4 * P.D * P.c1 * P.W0N + 7)) / (0.85 * P.W0N) :=
          div_le_div₀ (by positivity) hcR (by positivity) hH
      _ = 2 ^ P.S * (P.eta * 2 ^ (P.n - 1)) *
          ((4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N)) := by ring
      _ ≤ 2 * P.Sarg * (P.eta * 2 ^ (P.n - 1)) * (P.D * (8.4 * ((P.n : ℝ) + 1)) / 0.85) := by
          have hSa : 0 < P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
          have hfr : 0 ≤ (4 * P.D * P.c1 * P.W0N + 7) / (0.85 * P.W0N) := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hS2.le hA) hfrac hfr (by positivity)
      _ = K * Mf := by
          rw [hK, hMf]; unfold Sarg xi eta; ring
  have hK0 : 0 ≤ K := by
    rw [hK]; have := xiP_pos P.n P.κ (by have := hP.hn; omega); unfold etaP; positivity
  have hcore := circle_core P.n P.κ hP.hn hP.hκ
  rw [← hK] at hcore
  have hC : exp P.C0N = exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * Mf := by
    unfold C0N
    rw [exp_log (by have := hP.n_ge; positivity), hMf]; ring
  rw [hC]
  calc exp 1 * (1 + c * (P.R s ν + 1) / P.H) ≤ exp 1 * (1 + K * Mf) := by gcongr
    _ ≤ exp 1 * ((1 + K) * Mf) := by gcongr; nlinarith
    _ = exp 1 * (1 + K) * Mf := by ring
    _ ≤ exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * Mf := by gcongr

end MData

end Matveev
end

/- Matveev.Cited.MatveevProp192 -/
section
open Finset

namespace Matveev

theorem matveev_prop192 {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    (b : ι → ℤ) (j₀ : ι) (hb : b j₀ ≠ 0) (ϑ θ : ι → ℂ) (hθ : ∀ j, Complex.exp (θ j) = ϑ j)
    (halg : ∀ j, IsAlgebraic ℚ (ϑ j)) (hθind : LinearIndependent ℤ θ)
    (L : Option ι → ℕ) (Xp Mp : ℕ) (Xs Ms : ℕ → ℕ)
    (hXs : ∀ i < Fintype.card ι, Xs (i + 1) ≤ Xs i)
    (hXsum : ∑ i ∈ range (Fintype.card ι + 1), Xs i ≤ Xp)
    (hMs : ∀ i < Fintype.card ι, Ms (i + 1) ≤ Ms i)
    (hMsum : ∑ i ∈ range (Fintype.card ι + 1), Ms i ≤ Mp)
    
    (h191 : ∀ ν ≤ Fintype.card ι, ∀ S : Finset (Option ι), S.card = ν + 1 →
      (ν + 1).factorial * ∏ i ∈ S, L i <
        (Xs ν + 1) * (Ms ν + ν + 1 - (if ν = Fintype.card ι then 1 else 0)).choose
          (ν + 1 - (if ν = Fintype.card ι then 1 else 0)))
    
    (c : (Option ι → ℕ) → ℂ) (hc : ∃ k ∈ expBox L, c k ≠ 0)
    (h192 : ∀ x ≤ Xp, ∀ (μ₀ : ℕ) (μ : ι → ℕ), μ j₀ = 0 → μ₀ + ∑ j, μ j ≤ Mp →
      zeroVal b j₀ ϑ L c μ₀ μ x = 0)
    
    (h194 : ‖∑ j, (b j : ℂ) * θ j‖ < 2 * Real.pi / (Xp + 1))
    (h195 : ∀ j, L (some j) < Ms 0 + 1)
    (h196 : Ms (Fintype.card ι) + Fintype.card ι < Fintype.card ι * (Fintype.card ι + 1) * L none)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) :
    ∃ ν, 1 ≤ ν ∧ ν < Fintype.card ι ∧ ∃ Z : Fin ν → ι → ℤ, LinearIndependent ℤ Z ∧
      (∃ q : Fin ν → ℚ, ∀ j, (b j : ℚ) = ∑ i, q i * Z i j) ∧
      ∃ S : Finset ι, S.card = ν ∧
        (((Xs (ν - 1) + 1 : ℕ) : ℝ) * ((Ms (ν - 1) + ν - 1).choose (ν - 1) : ℕ) *
            ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * ∏ j ∈ S, (A j * L (some j)) ∨
        ((Xs ν + 1 : ℕ) : ℝ) * ((Ms ν + ν).choose ν : ℕ) * ∏ i, ∑ j, A j * |(Z i j : ℝ)| ≤
          C192 (Fintype.card ι) ν * (ν + 1) * L none * ∏ j ∈ S, (A j * L (some j))) :=
  Zero.prop192 hn b j₀ hb ϑ θ hθ hθind L Xp Mp Xs Ms hXs hXsum hMs hMsum h191 c hc h192 h194 h195 h196 A hA

end Matveev
end

/- Matveev.InitialAux -/
section
open Real Finset Height

namespace Matveev

def MsetI (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (M + 1)).filter fun m ↦ ∑ j, m j ≤ M

lemma mem_MsetI {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} {m : ι → ℕ} :
    m ∈ MsetI ι M ↔ ∑ j, m j ≤ M := by
  simp only [MsetI, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (mem_univ j)).trans h)

lemma card_MsetI_le (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) :
    ((MsetI ι M).card : ℝ) ≤ ((M : ℝ) + Fintype.card ι) ^ Fintype.card ι /
      (Fintype.card ι).factorial := by
  set e := Fintype.equivFin ι
  have h : (MsetI ι M).card ≤ (Mset (Fintype.card ι) M).card := by
    refine card_le_card_of_injOn (fun m ↦ m ∘ e.symm) (fun m hm ↦ ?_) (fun m _ m' _ h ↦ ?_)
    · rw [mem_coe, mem_Mset]
      have := mem_MsetI.mp (mem_coe.mp hm)
      rwa [show ∑ j, (m ∘ e.symm) j = ∑ j, m j from Equiv.sum_comp e.symm m]
    · funext j
      have := congrFun h (e j)
      simpa using this
  exact (by exact_mod_cast h : ((MsetI ι M).card : ℝ) ≤ (Mset (Fintype.card ι) M).card).trans
    (card_Mset_le _ _)

namespace MData

variable {P : MData}

theorem Valid.initial_aux (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {σ : K →+* ℂ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → K} {ℓ : ι → ℂ}
    (hdisc : DiscBound K α)
    (hD : P.D = Module.finrank ℚ K) (hn : P.n = Fintype.card ι)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0)
    (hNdef : P.N = (intLattice ι).relIndex (fracMult σ α ℓ)) (hα : ∀ j, α j ≠ 0)
    {A : ι → ℝ} (hA : ∀ j, 0 < A j) (hAh : ∀ j, logHeight₁ (α j) ≤ A j)
    (hA53 : ∀ j, 1 / A j ≤ 1.5 * P.D * log (exp 1 * P.D)) (hA600 : ∀ j, 600 * A j ≤ P.N * P.L)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hAa : ∀ j, A j ≤ a₀)
    (ha₀B : a₀ ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D))
    {b : ι → ℤ} {j₀ : ι} (hb : ∀ j, |(b j : ℝ)| * A j ≤ P.B * A j₀)
    {v₀ : ι → ℝ} {𝓛 : Finset (ι → ℝ)} (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (hne : 𝓛.Nonempty) (hbox : ∀ l ∈ 𝓛, ∀ j, |l j| ≤ P.L / (2 * A j))
    (hcard : P.Xc ≤ 𝓛.card) (hcard' : (𝓛.card : ℝ) ≤ P.Xc + 1) :
    ∃ p : Fin (P.L0 + 1) × {l // l ∈ 𝓛} → K, p ≠ 0 ∧
      (∀ x ∈ P.Xset 0 0, ∀ m : ι → ℕ, ∑ j, m j ≤ P.M0 →
        ∑ u, coeff P.H hP.one_le_H P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u = 0) ∧
      wLen (fun u ↦ (P.qw u)⁻¹) p ^ (1 / P.D) ≤ exp (P.n * P.e1 * P.G) := by
  classical
  set Mi := {m // m ∈ MsetI ι P.M0}
  have hMi : (Fintype.card Mi : ℝ) ≤ ((1 + P.n * P.e1) * P.mu) ^ P.n / P.n.factorial := by
    rw [Fintype.card_coe]
    refine (card_MsetI_le ι P.M0).trans ?_
    rw [← hn]
    gcongr
    exact hP.M0_add_n_le
  have hT : P.Xc ≤ Fintype.card {l // l ∈ 𝓛} := by rw [Fintype.card_coe]; exact hcard
  have hT' : (Fintype.card {l // l ∈ 𝓛} : ℝ) ≤ P.Xc + 1 := by rw [Fintype.card_coe]; exact hcard'
  set a : {x // x ∈ P.Xset 0 0} × Mi → Fin (P.L0 + 1) × {l // l ∈ 𝓛} → K :=
    fun e ↦ coeff P.H hP.one_le_H P.L0 P.S b j₀ v₀ 𝓛 h𝓛 hN e.1 e.2.1 with ha
  have hbound : ∀ e, wLen (P.qw) (a e) ^ (1 / P.D) ≤
      0.02 * exp (P.L * P.n * |((e.1 : ℤ) : ℝ)| / P.D + 2 * P.G + P.n * P.e1 * P.G) :=
    fun e ↦ hP.lemma151 hD hn hN hNdef hα hA hAh hA53 hA600 hb h𝓛 hne hbox hcard' e.1 e.1.2
      e.2.1 (mem_MsetI.mp e.2.2)
  obtain ⟨p, hp0, hpeq, hpb⟩ := hP.lemma152 α hdisc hD ha₀ (fun j ↦ (hAh j).trans (hAa j)) ha₀B
    hT hT' hMi a hbound
  refine ⟨p, hp0, fun x hx m hm ↦ ?_, hpb⟩
  exact hpeq (⟨x, hx⟩, ⟨m, mem_MsetI.mpr hm⟩)

end MData

end Matveev
end

/- Matveev.JetBound -/
section
open Real Finset

namespace Matveev

namespace MData

variable {P : MData}

theorem Valid.gam0_bound2 (hP : P.Valid) :
    (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B)) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)) ≤ P.gam0 := by
  have hW := hP.Wq_ge
  have hWB := hP.Wq_ge_B
  have hB31 := hP.B_ge
  have hmu := hP.mu_pos
  have hn := hP.n_ge
  have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
  have hc1 : 2 * ((P.n : ℝ) + 1) ≤ P.c1 := by
    have := hP.e0_pos; unfold c1; nlinarith
  have hL : ((P.n : ℝ) - 1) * P.L ≤ P.mu / 2 := by
    unfold L
    rw [← mul_div_assoc, div_le_iff₀ hP.c1_pos]
    nlinarith
  have hL0 : 0 ≤ ((P.n : ℝ) - 1) * P.L := by
    have : 0 ≤ P.L := by unfold L; exact div_nonneg hmu.le hP.c1_pos.le
    have : (0 : ℝ) ≤ P.n - 1 := by linarith
    positivity
  have hB : 1 + P.B ≤ P.Wq * 0.69 := by linarith
  have hB0 : 0 ≤ (1 + P.B) + P.Wq * (1 + 1 / 600) := by
    have := hP.hB; have := hP.Wq_pos; positivity
  have hS : (1 + P.B) + P.Wq * (1 + 1 / 600) ≤ P.Wq * 0.69 + P.Wq * (1 + 1 / 600) := by
    linarith
  calc (P.M0 : ℝ) + ((P.n : ℝ) - 1) * (P.L * (1 + P.B)) +
        ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600))
      = P.M0 + (((P.n : ℝ) - 1) * P.L) * ((1 + P.B) + P.Wq * (1 + 1 / 600)) := by ring
    _ ≤ P.mu + (P.mu / 2) * (P.Wq * 0.69 + P.Wq * (1 + 1 / 600)) := by
        refine add_le_add hM0 (mul_le_mul hL hS hB0 (by positivity))
    _ ≤ P.mu * P.Wq := by nlinarith
    _ = P.gam0 := rfl

theorem Valid.binom_jet_bound (hP : P.Valid) {J : Type*} [Fintype J] (hH : 1 ≤ P.H)
    (m₀ : ℕ) (m : J → ℕ) (t : ℕ) (hm : m₀ + ∑ j, m j + t ≤ P.M0) (y : J → ℤ)
    (hy : ∑ j, |(y j : ℝ)| ≤ ((P.n : ℝ) - 1) * (P.Wq * P.L * (1 + 1 / 600)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ((P.n : ℝ) - 1) * (P.L * (1 + P.B))) :
    (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial) *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤ 0.01 * exp P.G := by
  classical
  set M₁ := ∑ j, m j with hM₁
  set M' := t + M₁ with hM'
  have hmu := hP.mu_pos
  have hW1 : 1 ≤ P.Wq := by have := hP.Wq_ge; linarith
  have hW0 : 0 < P.Wq := by linarith
  
  have hsum : x + ∑ j, (|(y j : ℝ)| + m j) ≤ P.gam0 := by
    have hg := hP.gam0_bound2
    have hm' : (M₁ : ℝ) ≤ P.M0 := by
      have : M₁ ≤ P.M0 := by omega
      exact_mod_cast this
    have hcast : (∑ j, (m j : ℝ)) = (M₁ : ℝ) := by rw [hM₁]; push_cast; rfl
    rw [sum_add_distrib, hcast]
    linarith
  have hB1 : |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      (∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial := by
    rw [abs_prod]
    calc ∏ j, |(((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ ∏ j, (|(y j : ℝ)| + m j) ^ m j / (m j).factorial := by
          refine prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
          have := abs_mBinom_le (m j) (y j : ℚ)
          push_cast at this
          exact this
      _ ≤ (∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial :=
          prod_pow_div_le _ (fun j ↦ by positivity) m
  have hYs : 0 ≤ ∑ j, (|(y j : ℝ)| + m j) := sum_nonneg fun j _ ↦ by positivity
  have hB2 : x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| ≤
      P.gam0 ^ M' / M'.factorial := by
    calc x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
        ≤ x ^ t / t.factorial * ((∑ j, (|(y j : ℝ)| + m j)) ^ M₁ / M₁.factorial) :=
          mul_le_mul_of_nonneg_left hB1 (by positivity)
      _ ≤ (x + ∑ j, (|(y j : ℝ)| + m j)) ^ (t + M₁) / (t + M₁).factorial :=
          pow_div_mul_pow_div_le hx0 hYs _ _
      _ ≤ P.gam0 ^ M' / M'.factorial := by
          rw [hM']
          gcongr
  
  have hd : (d0 P.H hH m₀ P.L0 : ℝ) ≤ P.Wq ^ (P.mu - M') := by
    have h1 := d0_le P.H hH m₀ P.L0
    have h2 : exp (1.03883 * P.H * m₀) ≤ exp (1.04 * P.H) ^ m₀ := by
      rw [← exp_nat_mul]; apply exp_le_exp.mpr
      have : (0 : ℝ) ≤ P.H * m₀ := by positivity
      nlinarith
    have h3 : exp (1.04 * P.H) ^ m₀ ≤ P.Wq ^ m₀ :=
      pow_le_pow_left₀ (exp_pos _).le hP.exp_H_le m₀
    have h4 : P.Wq ^ m₀ ≤ P.Wq ^ (P.mu - M') := by
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le hW1
      have hM0 : (P.M0 : ℝ) ≤ P.mu := Nat.floor_le hmu.le
      have : ((m₀ + M' : ℕ) : ℝ) ≤ P.M0 := by
        have : m₀ + M' ≤ P.M0 := by omega
        exact_mod_cast this
      push_cast at this
      linarith
    linarith
  
  have hfac := pow_div_factorial_le M' hmu
  have hE := hP.eq154
  have e1 : (exp 1 * P.gam0 / P.mu) ^ P.mu = exp P.mu * P.Wq ^ P.mu := by
    rw [show exp 1 * P.gam0 / P.mu = exp 1 * P.Wq by unfold gam0; field_simp,
      mul_rpow (exp_pos 1).le hW0.le, exp_one_rpow]
  have e2 : P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) =
      P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := by
    unfold gam0
    rw [rpow_sub hW0, rpow_natCast, mul_pow]
    field_simp
  have hB0 : 0 ≤ x ^ t / t.factorial * |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)| := by
    positivity
  calc (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial) *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|
      = (d0 P.H hH m₀ P.L0 : ℝ) * (x ^ t / t.factorial *
        |∏ j, (((mBinom ℚ (m j)).eval (y j : ℚ) : ℚ) : ℝ)|) := by ring
    _ ≤ P.Wq ^ (P.mu - M') * (P.gam0 ^ M' / M'.factorial) :=
        mul_le_mul hd hB2 hB0 (rpow_nonneg hW0.le _)
    _ = P.Wq ^ P.mu * (P.mu ^ M' / M'.factorial) := e2
    _ ≤ P.Wq ^ P.mu * (1.1 / √(2 * π * P.mu) * exp P.mu) :=
        mul_le_mul_of_nonneg_left hfac (rpow_nonneg hW0.le _)
    _ = 1.1 / √(2 * π * P.mu) * (exp 1 * P.gam0 / P.mu) ^ P.mu := by rw [e1]; ring
    _ ≤ 0.01 * exp P.G := hE

end MData

end Matveev
end
