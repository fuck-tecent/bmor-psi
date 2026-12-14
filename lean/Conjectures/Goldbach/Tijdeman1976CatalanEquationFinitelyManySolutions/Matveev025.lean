import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev018
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev022
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev023
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Chebyshev

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Eq6263 -/
section
open Real

namespace Matveev

lemma sub_log_lt {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) : a - log a < b - log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : log (b / a) < b / a - 1 :=
    log_lt_sub_one_of_pos (by positivity) (by
      intro h; rw [div_eq_one_iff_eq ha0.ne'] at h; linarith)
  have h2 : b / a - 1 ≤ b - a := by
    rw [div_sub_one ha0.ne', div_le_iff₀ ha0]; nlinarith
  rw [log_div hb0.ne' ha0.ne'] at h1
  linarith

set_option maxHeartbeats 400000 in
 
theorem eq62_63 {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) {D B Ω A₀ : ℝ} (hD : 1 ≤ D)
    (hB : 1 ≤ B) (hA₀ : 0 < A₀)
    (hL : 0.99 * (Cn n κ * C0 n D * W0 B D * D ^ 2 * Ω) ≤ n * (B * A₀))
    (h52 : 1 < Ω / A₀ * xi0 (n - 1) κ * D * log (exp ((n : ℝ) + 3) * D)) :
    1.98 * Cn n κ * C0 n D * D / (n * xi0 (n - 1) κ) ≤ B ∧
      2.25 * (n : ℝ) + 1.5 * log n + 13 + 2 * log D ≤ W0 B D := by
  have hD0 : 0 < D := by linarith
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set x := log D with hx
  have hx0 : 0 ≤ x := log_nonneg hD
  have hlogn : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
  have hξ := xi0_pos (n - 1) κ hκ
  have hC := Cn_nonneg n κ
  have hCpos : 0 < Cn n κ := by
    have := Cn_ge_pow n κ (by omega) hκ; have : (0 : ℝ) < 29.55 ^ (n - 1) := by positivity
    linarith
  set ℓ := (n : ℝ) + 3 + x with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hlogE : log (exp ((n : ℝ) + 3) * D) = ℓ := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]
  rw [hlogE] at h52
  
  have hlog1 : log (exp 1 * D) = 1 + x := by rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]
  have hC0 : 4.4 * (n : ℝ) + 7 + 2 * x ≤ C0 n D := by
    unfold C0
    rw [hlog1]
    have h1x : (0 : ℝ) < 1 + x := by linarith
    rw [log_mul (by positivity) h1x.ne', log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_pow,
      log_rpow (by linarith : (0 : ℝ) < n)]
    have := log_nonneg (show (1 : ℝ) ≤ 1 + x by linarith)
    push_cast
    nlinarith
  have hW1 := W0_ge_one hB hD
  have hW0e : exp (W0 B D) = 1.5 * exp 1 * B * D * (1 + x) := by
    unfold W0
    rw [hlog1, exp_log (by positivity)]
  
  have hstep1 : 0.99 * Cn n κ * C0 n D * W0 B D * D ≤ n * B * xi0 (n - 1) κ * ℓ := by
    have hΩ : A₀ < Ω * xi0 (n - 1) κ * D * ℓ := by
      have := (lt_div_iff₀ hA₀).mp (by
        have e : Ω / A₀ * xi0 (n - 1) κ * D * ℓ = (Ω * xi0 (n - 1) κ * D * ℓ) / A₀ := by ring
        rw [← e]; exact h52)
      linarith
    have hC0pos : 0 < C0 n D := by linarith
    have hP : 0 ≤ 0.99 * Cn n κ * C0 n D * W0 B D * D := by positivity
    have := mul_le_mul_of_nonneg_left hΩ.le hP
    have h2 := mul_le_mul_of_nonneg_right hL (show 0 ≤ xi0 (n - 1) κ * ℓ by positivity)
    have e1 : 0.99 * Cn n κ * C0 n D * W0 B D * D * (Ω * xi0 (n - 1) κ * D * ℓ) =
        0.99 * (Cn n κ * C0 n D * W0 B D * D ^ 2 * Ω) * (xi0 (n - 1) κ * ℓ) := by ring
    have e2 : (n : ℝ) * (B * A₀) * (xi0 (n - 1) κ * ℓ) = A₀ * (n * B * xi0 (n - 1) κ * ℓ) := by ring
    rw [e1] at this
    rw [e2] at h2
    have h3 : 0.99 * Cn n κ * C0 n D * W0 B D * D * A₀ ≤ A₀ * (n * B * xi0 (n - 1) κ * ℓ) := by
      linarith
    rw [mul_comm _ A₀] at h3
    exact le_of_mul_le_mul_left h3 hA₀
  
  set K := 1.5 * exp 1 * 0.99 * Cn n κ * (4.4 * n + 7) / (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
    with hK
  have hK0 : 0 < K := by positivity
  have hstep2 : K * W0 B D * D ^ 2 ≤ exp (W0 B D) := by
    rw [hW0e]
    have hpoly : (4.4 * (n : ℝ) + 7) * ℓ ≤ C0 n D * (1 + x) * ((n : ℝ) + 3) := by
      have : (4.4 * (n : ℝ) + 7) * ℓ ≤ (4.4 * n + 7 + 2 * x) * (1 + x) * ((n : ℝ) + 3) := by
        rw [hℓ]
        nlinarith [mul_nonneg hx0 (show (0 : ℝ) ≤ (4.4 * n + 7) * (n + 2) by positivity),
          mul_nonneg (mul_nonneg hx0 (show (0 : ℝ) ≤ 1 + x by linarith))
            (show (0 : ℝ) ≤ (n : ℝ) + 3 by positivity)]
      refine this.trans ?_
      gcongr
    have hden : 0 < ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by positivity
    rw [hK, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
    
    have h1 : 0.99 * Cn n κ * W0 B D * D * ((4.4 * n + 7) * ℓ) ≤
        0.99 * Cn n κ * W0 B D * D * (C0 n D * (1 + x) * ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    have h2 : 0.99 * Cn n κ * C0 n D * W0 B D * D * ((1 + x) * ((n : ℝ) + 3)) ≤
        n * B * xi0 (n - 1) κ * ℓ * ((1 + x) * ((n : ℝ) + 3)) :=
      mul_le_mul_of_nonneg_right hstep1 (by positivity)
    have key : 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) ≤
        B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by
      have h4 : 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) * ℓ ≤
          B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ * ℓ := by
        calc 0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7) * ℓ
            = 0.99 * Cn n κ * W0 B D * D * ((4.4 * n + 7) * ℓ) := by ring
          _ ≤ 0.99 * Cn n κ * W0 B D * D * (C0 n D * (1 + x) * ((n : ℝ) + 3)) := h1
          _ = 0.99 * Cn n κ * C0 n D * W0 B D * D * ((1 + x) * ((n : ℝ) + 3)) := by ring
          _ ≤ n * B * xi0 (n - 1) κ * ℓ * ((1 + x) * ((n : ℝ) + 3)) := h2
          _ = B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ * ℓ := by ring
      exact le_of_mul_le_mul_right h4 hℓ0
    calc 1.5 * exp 1 * 0.99 * Cn n κ * (4.4 * n + 7) * W0 B D * D ^ 2
        = (1.5 * exp 1 * D) * (0.99 * Cn n κ * W0 B D * D * (4.4 * n + 7)) := by ring
      _ ≤ (1.5 * exp 1 * D) * (B * (1 + x) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 1.5 * exp 1 * B * D * (1 + x) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ) := by ring
  
  set w := W0 B D - 2 * x with hw
  have hew : K * W0 B D ≤ exp w := by
    rw [hw, exp_sub, le_div_iff₀ (exp_pos _)]
    have : exp (2 * x) = D ^ 2 := by rw [hx, ← log_rpow hD0, exp_log (by positivity)]; norm_num
    rw [this]; exact hstep2
  have hww : w ≤ W0 B D := by rw [hw]; linarith
  
  set T := 2.25 * (n : ℝ) + 1.5 * log n + 13 with hT
  have hcore := w0_core n κ hκ hn
  unfold w0L w0R at hcore
  have hT13 : 0 < 2.25 * (n : ℝ) + 13 := by positivity
  have hlogK : T - log (2.25 * (n : ℝ) + 13) ≤ log K := by
    have hK' : exp (2.25 * n + 13) * (n * √(n : ℝ)) ≤ K * (2.25 * n + 13) := by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc exp (2.25 * n + 13) * (n * √(n : ℝ)) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
          = exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by ring
        _ ≤ _ := hcore
        _ = _ := by ring
    have hsq : n * √(n : ℝ) = exp (1.5 * log n) := by
      rw [show (1.5 : ℝ) * log n = log n + (1 / 2) * log n by ring, exp_add, exp_log (by linarith),
        ← log_rpow (by linarith), exp_log (by positivity), Real.sqrt_eq_rpow]
    rw [hsq, ← exp_add] at hK'
    have := log_le_log (exp_pos _) hK'
    rw [log_exp, log_mul hK0.ne' hT13.ne'] at this
    rw [hT]; linarith
  have hTge : 2.25 * (n : ℝ) + 13 ≤ T := by rw [hT]; linarith
  have hT1 : 1 ≤ 2.25 * (n : ℝ) + 13 := by linarith
  have hlogT : log (2.25 * (n : ℝ) + 13) ≤ log T := log_le_log (by linarith) hTge
  
  have hKe : exp 1 ≤ K := by
    have h1 : exp 1 * (2.25 * (n : ℝ) + 13) ≤ exp (2.25 * n + 13) := by
      have := add_one_le_exp (2.25 * (n : ℝ) + 12)
      rw [show (2.25 : ℝ) * n + 13 = 1 + (2.25 * n + 12) by ring, exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos 1).le
    have h2 : exp (2.25 * n + 13) ≤ K * (2.25 * n + 13) := by
      have hn1 : (1 : ℝ) ≤ n * √(n : ℝ) := by
        have : (1 : ℝ) ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      have hK' : exp (2.25 * n + 13) * (n * √(n : ℝ)) ≤ K * (2.25 * n + 13) := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc exp (2.25 * n + 13) * (n * √(n : ℝ)) * (((n : ℝ) + 3) * n * xi0 (n - 1) κ)
            = exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by ring
          _ ≤ _ := hcore
          _ = _ := by ring
      calc exp (2.25 * n + 13) = exp (2.25 * n + 13) * 1 := (mul_one _).symm
        _ ≤ exp (2.25 * n + 13) * (n * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1 (exp_pos _).le
        _ ≤ _ := hK'
    exact le_of_mul_le_mul_right (h1.trans h2) hT13
  have hw1 : 1 ≤ w := by
    have h1 : K ≤ K * W0 B D := le_mul_of_one_le_right hK0.le hW1
    have : exp 1 ≤ exp w := hKe.trans (h1.trans hew)
    exact exp_le_exp.mp this
  have hwlog : log K ≤ w - log w := by
    have hw0 : 0 < w := by linarith
    have h1 := log_le_log (by positivity) (hew.trans' (mul_le_mul_of_nonneg_left hww hK0.le))
    rw [log_mul hK0.ne' hw0.ne', log_exp] at h1
    linarith
  have hwT : T ≤ w := by
    by_contra h
    push Not at h
    have := sub_log_lt hw1 h
    linarith
  constructor
  · 
    have hW2 : 2 * ℓ ≤ W0 B D := by rw [hℓ]; rw [hw] at hwT; linarith
    have hC0pos : 0 < C0 n D := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0.99 * Cn n κ * C0 n D * D * (2 * ℓ) ≤ 0.99 * Cn n κ * C0 n D * D * W0 B D :=
      mul_le_mul_of_nonneg_left hW2 (by positivity)
    have h2 : 1.98 * Cn n κ * C0 n D * D * ℓ ≤ B * (n * xi0 (n - 1) κ) * ℓ := by
      have e1 : 1.98 * Cn n κ * C0 n D * D * ℓ = 0.99 * Cn n κ * C0 n D * D * (2 * ℓ) := by ring
      have e2 : 0.99 * Cn n κ * C0 n D * D * W0 B D = 0.99 * Cn n κ * C0 n D * W0 B D * D := by
        ring
      have e3 : B * (n * xi0 (n - 1) κ) * ℓ = n * B * xi0 (n - 1) κ * ℓ := by ring
      rw [e1, e3]; rw [e2] at h1; linarith
    exact le_of_mul_le_mul_right h2 hℓ0
  · rw [hw] at hwT; rw [hT] at hwT; linarith

end Matveev
end

/- Matveev.IndexBound -/
section
open Finset Height MeasureTheory

namespace Matveev.IndexBound

section Numerics

lemma exp_half_le : Real.exp (1 / 2) ≤ 1.65 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

lemma growth (n : ℕ) : (1.878 : ℝ) ^ n * Real.exp ((n : ℝ) / 2) ≤ 3.1 ^ n := by
  have e : Real.exp ((n : ℝ) / 2) = Real.exp (1 / 2) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  linarith [exp_half_le]

noncomputable def Y (n s : ℕ) : ℝ := 2 * Real.exp (-(1 + (n : ℝ) / (2 * s) + 1 / s))

lemma Y_pos (n s : ℕ) : 0 < Y n s := by unfold Y; positivity

lemma Y_le_one (n s : ℕ) : Y n s ≤ 1 := by
  have h1 : Real.exp (-(1 + (n : ℝ) / (2 * s) + 1 / s)) ≤ Real.exp (-1) := by
    refine Real.exp_le_exp.mpr ?_
    have : (0 : ℝ) ≤ (n : ℝ) / (2 * s) + 1 / s := by positivity
    linarith
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  unfold Y
  linarith

lemma pow_two_le {n : ℕ} (hn : 2 ≤ n) : (3.526884 : ℝ) ≤ 1.878 ^ n := by
  calc (3.526884 : ℝ) = 1.878 ^ 2 := by norm_num
    _ ≤ 1.878 ^ n := pow_le_pow_right₀ (by norm_num) hn

lemma pow_lin_le {n : ℕ} (hn : 2 ≤ n) : 1.7 * (n : ℝ) ≤ 1.878 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    linarith

lemma numeric_one {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 2 * M ≤ n) :
    1.4 * M ≤ xi0 n 1 * (2 * Y n 1 / n) ^ 1 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hY : Y n 1 = 2 * (Real.exp 1 ^ 2)⁻¹ * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    unfold Y
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have hxi : xi0 n 1 = 3.1 ^ n * n := by
    unfold xi0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have e : xi0 n 1 * (2 * Y n 1 / n) ^ 1 =
      4 * (3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹) / Real.exp 1 ^ 2 := by
    rw [hxi, hY, pow_one]
    field_simp
    ring
  have hg : (1.878 : ℝ) ^ n ≤ 3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact growth n
  have he : Real.exp 1 ^ 2 ≤ 7.4 := by
    have h1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [e, le_div_iff₀ (by positivity)]
  have h1 := pow_lin_le hn
  have h2 : 1.4 * M * Real.exp 1 ^ 2 ≤ 0.7 * n * 7.4 := by
    have : 1.4 * M * Real.exp 1 ^ 2 ≤ 0.7 * n * Real.exp 1 ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith

lemma numeric_two {n : ℕ} (hn : 2 ≤ n) : 1.4 ≤ xi0 n 2 * (2 * Y n 2 / n) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hY : Y n 2 ^ 2 = 4 * (Real.exp 1 ^ 3)⁻¹ * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    unfold Y
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, mul_assoc,
      ← Real.exp_add]
    norm_num
    ring
  have hxi : xi0 n 2 = 3.1 ^ n * n ^ 2 / 2 := by
    unfold xi0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  have e : xi0 n 2 * (2 * Y n 2 / n) ^ 2 =
      8 * (3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹) / Real.exp 1 ^ 3 := by
    rw [hxi, div_pow, mul_pow, hY]
    field_simp
    ring
  have hg : (1.878 : ℝ) ^ n ≤ 3.1 ^ n * (Real.exp ((n : ℝ) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact growth n
  have he : Real.exp 1 ^ 3 ≤ 20.1 := by
    have h1 := Real.exp_one_lt_d9.le
    calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h1 3
      _ ≤ 20.1 := by norm_num
  rw [e, le_div_iff₀ (by positivity)]
  have h1 := pow_two_le hn
  linarith

lemma numeric_final {D n s J : ℝ} (hD : 1 ≤ D) (hn : 0 ≤ n) (hs : s ≤ 2)
    (h : J - 1 ≤ D * Real.log J + n / 2 + s) : J < 1.4 * D * (4 + n + Real.log D) := by
  by_contra hcon
  push Not at hcon
  set T := 4 + n + Real.log D with hT
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD
  have hT4 : 4 ≤ T := by linarith
  have hB : 0 < 1.4 * D * T := by positivity
  have hJ : 0 < J := hB.trans_le hcon
  have h1 : Real.log J ≤ Real.log (1.4 * D * T) + (J / (1.4 * D * T) - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hJ hB)
    rw [Real.log_div hJ.ne' hB.ne'] at this
    linarith
  have h2 : Real.log (1.4 * D * T) = Real.log 1.4 + Real.log D + Real.log T := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
  have h3 : Real.log 1.4 ≤ 0.4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    linarith
  have h4 : Real.log T ≤ 0.4 * T := by
    have h5 := Real.log_le_sub_one_of_pos (show 0 < T / 2.5 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show T / 2.5 = 0.4 * T by ring] at h5
    have h6 : Real.log 2.5 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have h7 : D * (J / (1.4 * D * T) - 1) ≤ J - 1.4 * D * T := by
    have e : D * (J / (1.4 * D * T) - 1) = (J - 1.4 * D * T) / (1.4 * T) := by
      field_simp
    rw [e]
    exact div_le_self (by linarith) (by linarith)
  have h8 : D * Real.log J ≤ D * (0.4 + (T - 4 - n) + 0.4 * T) + (J - 1.4 * D * T) := by
    have : D * Real.log J ≤ D * (Real.log (1.4 * D * T) + (J / (1.4 * D * T) - 1)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [mul_add] at this
    have h9 : D * Real.log (1.4 * D * T) ≤ D * (0.4 + (T - 4 - n) + 0.4 * T) :=
      mul_le_mul_of_nonneg_left (by rw [h2]; linarith) (by linarith)
    linarith
  nlinarith

end Numerics

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)

omit [NumberField K] in
lemma mult_eq_chi : (NumberField.InfinitePlace.mk σ).mult = chi σ := by
  have h : NumberField.InfinitePlace.IsReal (NumberField.InfinitePlace.mk σ) ↔
      ∀ x, (σ x).im = 0 := by
    rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
    constructor
    · intro h x
      exact Complex.conj_eq_iff_im.mp (RingHom.congr_fun h x)
    · intro h
      ext x
      exact Complex.conj_eq_iff_im.mpr (h x)
  unfold NumberField.InfinitePlace.mult chi
  by_cases hr : ∀ x, (σ x).im = 0
  · rw [ite_eq_left (h.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (fun hc ↦ hr (h.mp hc)), ite_eq_right hr]

variable {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)

theorem card_lt (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) (hA : ∀ j, logHeight₁ (α j) ≤ A j)
    (Q : Finset (ι → ℝ)) (v₀ : ι → ℝ) (hQ : ∀ p ∈ Q, p - v₀ ∈ fracMult σ α ℓ)
    (hbox : ∀ p ∈ Q, ∀ j, |p j| ≤ 1 / (2 * A j)) (z : (ι → ℝ) → ℂ) (w : ℂ)
    (hz : ∀ p ∈ Q, z p - w = ∑ j, ((p - v₀) j : ℂ) * ℓ j)
    (hY : ∀ p ∈ Q, ‖z p‖ ≤ Y (Fintype.card ι) (chi σ)) :
    (Q.card : ℝ) < 1.4 * Module.finrank ℚ K *
      (4 + Fintype.card ι + Real.log (Module.finrank ℚ K)) := by
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set n := Fintype.card ι with hn
  set s := chi σ with hs
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hs12 : s = 1 ∨ s = 2 := chi_eq_one_or_two σ
  have hs0 : (0 : ℝ) < s := by rcases hs12 with h | h <;> rw [h] <;> norm_num
  have hs2 : (s : ℝ) ≤ 2 := by rcases hs12 with h | h <;> rw [h] <;> norm_num
  refine numeric_final hD1 (Nat.cast_nonneg n) hs2 ?_
  rcases Nat.eq_zero_or_pos Q.card with h0 | hJ
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero, mul_zero]
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  set J := Q.card with hJdef
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  set e : Fin J ≃ Q := Q.equivFin.symm with he
  set l : Fin J → ι → ℝ := fun i ↦ (e i).1 with hl
  have hlQ : ∀ i, l i ∈ Q := fun i ↦ (e i).2
  choose! g hg0 hgexp hglog using hQ
  have hγinj : Function.Injective fun i ↦ g (l i) := by
    intro i i' hii
    have hii' : g (l i) = g (l i') := hii
    have h1 : Complex.exp (z (l i) - w) = Complex.exp (z (l i') - w) := by
      rw [hz _ (hlQ i), hz _ (hlQ i'), hgexp _ (hlQ i), hgexp _ (hlQ i'), hii']
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
    have h2 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 2 := by
      have e1 : (m : ℂ) * (2 * Real.pi * Complex.I) = z (l i) - z (l i') := by
        linear_combination -hm
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have := hY _ (hlQ i)
      have := hY _ (hlQ i')
      have := Y_le_one n s
      linarith
    have h3 : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ = |(m : ℝ)| * (2 * Real.pi) := by
      simp [abs_of_pos Real.pi_pos]
    have hm0 : m = 0 := by
      by_contra hne
      have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      rw [h3] at h2
      nlinarith [Real.pi_gt_three]
    rw [hm0, Int.cast_zero, zero_mul, add_zero, hz _ (hlQ i), hz _ (hlQ i')] at hm
    have h5 : ∑ j, (l i j : ℂ) * ℓ j = ∑ j, (l i' j : ℂ) * ℓ j := by
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib] at hm
      linear_combination hm
    have h6 : l i - l i' ∈ fracMult σ α ℓ := by
      have h7 : l i - v₀ ∈ fracMult σ α ℓ := ⟨_, hg0 _ (hlQ i), hgexp _ (hlQ i), hglog _ (hlQ i)⟩
      have h8 : l i' - v₀ ∈ fracMult σ α ℓ :=
        ⟨_, hg0 _ (hlQ i'), hgexp _ (hlQ i'), hglog _ (hlQ i')⟩
      have := (fracMult σ α ℓ).sub_mem h7 h8
      simpa using this
    have h9 := FracLattice.eq_of_sum_eq σ α ℓ hℓ hind h6 h5
    exact e.injective (Subtype.ext h9)
  set E : ℝ := 1 + (n : ℝ) / (2 * s) + 1 / s with hE
  have hE0 : 0 ≤ E := by positivity
  have hYE : Y n s * Real.exp E = 2 := by
    unfold Y
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h := InterpDet.interp_det σ α (FracLattice.ne_zero_of_exp σ α ℓ hℓ) (fun i ↦ g (l i))
    (fun i ↦ hg0 _ (hlQ i)) hγinj l v₀ (fun i v ↦ hglog _ (hlQ i) v) (fun k ↦ 1 / (2 * A k))
    (fun i k ↦ hbox _ (hlQ i) k) (fun i ↦ z (l i)) w
    (fun i ↦ by rw [hz _ (hlQ i)]; exact hgexp _ (hlQ i)) (fun i ↦ hY _ (hlQ i))
    (Real.one_le_exp hE0)
  rw [mult_eq_chi, Real.log_exp, hYE, ← hs, ← hD] at h
  have hsum : ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ (n : ℝ) / 2 := by
    calc ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ ∑ _k : ι, (1 / 2 : ℝ) := by
          refine sum_le_sum fun k _ ↦ ?_
          have hk := hA0 k
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          linarith [hA k]
      _ = (n : ℝ) / 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  have h1 : (J : ℝ) ^ 2 * ∑ k, 1 / (2 * A k) * logHeight₁ (α k) ≤ (J : ℝ) ^ 2 * (n / 2) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsE : s * E = s + n / 2 + 1 := by
    rw [hE]
    field_simp
  have h2 : 0 ≤ J * (D * Real.log J + n / 2 + s - (J - 1)) := by
    have e1 : J * (D * Real.log J + n / 2 + s - (J - 1)) =
        D * (J * Real.log J) + (J : ℝ) ^ 2 * (n / 2) + (s * J ^ 2 - J * (J - 1) * (s * E)) := by
      rw [hsE]; ring
    rw [e1]
    have e2 : (s : ℝ) * (2 * (J : ℝ) ^ 2 / 2 - J * (J - 1) * E) =
        s * J ^ 2 - J * (J - 1) * (s * E) := by ring
    rw [e2] at h
    linarith
  have h3 := nonneg_of_mul_nonneg_right h2 hJR
  linarith

theorem exists_points (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) (ℓ' : ι → ℂ) (hℓ' : ∀ j, ‖ℓ' j‖ ≤ A j)
    (hreal : chi σ = 1 → ∀ j, (ℓ' j).im = 0) (hn : 2 ≤ Fintype.card ι) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)),
      (∀ p ∈ P, ∀ j, |p j| ≤ 1 / (2 * A j)) ∧
      (∀ p ∈ P, ‖∑ j, (p j : ℂ) * ℓ' j‖ ≤ Y (Fintype.card ι) (chi σ)) ∧
      (∀ p ∈ P, p - v₀ ∈ fracMult σ α ℓ) ∧
      ((intLattice ι).relIndex (fracMult σ α ℓ) : ℝ) *
        ((2 * Y (Fintype.card ι) (chi σ) / Fintype.card ι) ^ chi σ / ∏ j, A j) ≤ P.card := by
  set n := Fintype.card ι with hndef
  set s := chi σ with hs
  set y := Y n s with hy
  have hy0 : 0 < y := Y_pos n s
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count (fracMult σ α ℓ)
    (intLattice_le_fracMult σ α ℓ hℓ) (FracLattice.relIndex_ne_zero σ α ℓ hℓ hind)
    (solidW0 ℓ' A 1 (1 / y)) (solidW0_measurable _ _ _ _) (solidW0_bounded _ _ _ _)
  refine ⟨v₀, P, fun p hp ↦ (hPS hp).1, fun p hp ↦ ?_, hPΛ, ?_⟩
  · have := (hPS hp).2
    rwa [one_div_one_div] at this
  · have hη : 2 / (Fintype.card ι : ℝ) ≤ 1 / y := by
      rw [← hndef, div_le_div_iff₀ (by linarith) hy0]
      have := Y_le_one n s
      linarith
    have hvol := matveev1_lemma51 ℓ' A hA0 hℓ' s (chi_eq_one_or_two σ) hreal zero_lt_one hη
    have h1 : ((intLattice ι).relIndex (fracMult σ α ℓ) : ENNReal) *
        ENNReal.ofReal (((Fintype.card ι : ℝ) / 2 * (1 / y))⁻¹ ^ s *
          (1 ^ Fintype.card ι / ∏ j, A j)) ≤ P.card := by
      refine le_trans ?_ hcard
      gcongr
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at h1
    refine le_of_eq_of_le ?_ h1
    have e : ((Fintype.card ι : ℝ) / 2 * (1 / y))⁻¹ = 2 * y / n := by
      rw [← hndef]
      field_simp
    rw [e, one_pow]
    ring

lemma classes_le {n : ℕ} (hn : 2 ≤ n) : 2 * (⌊(n : ℝ) / Real.pi⌋₊ + 1) ≤ n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have h1 : (⌊(n : ℝ) / Real.pi⌋₊ : ℝ) ≤ n / Real.pi := Nat.floor_le (by positivity)
  have h2 : (n : ℝ) / Real.pi < n / 3 := div_lt_div_of_pos_left hn0 (by norm_num) Real.pi_gt_three
  have h3 : 3 * ⌊(n : ℝ) / Real.pi⌋₊ < n := by
    have : (3 * ⌊(n : ℝ) / Real.pi⌋₊ : ℝ) < n := by linarith
    exact_mod_cast this
  omega

lemma conclude (A : ι → ℝ) (hA0 : ∀ j, 0 < A j) {N n s M : ℕ} {D T X : ℝ} (hN : N ≠ 0) (hn : 2 ≤ n)
    (hD : 0 < D) (hT : 0 < T)
    (hnum : 1.4 * (M : ℝ) ≤ xi0 n s * (2 * Y n s / n) ^ s)
    (hP : (N : ℝ) * ((2 * Y n s / n) ^ s / ∏ j, A j) ≤ X)
    (hX : X < M * (1.4 * D * T)) :
    1 < (∏ j, A j) * xi0 n s * (D / N) * T := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hn0 : (0 : ℝ) < n := by positivity
  have hΩ : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA0 j
  have hV : 0 < (2 * Y n s / n) ^ s := by
    have := Y_pos n s
    positivity
  have h1 : (N : ℝ) * ((2 * Y n s / n) ^ s / ∏ j, A j) < xi0 n s * (2 * Y n s / n) ^ s * (D * T) := by
    refine (hP.trans_lt hX).trans_le ?_
    have := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ D * T)
    linarith
  rw [← mul_div_assoc, div_lt_iff₀ hΩ] at h1
  have h2 : (N : ℝ) < (∏ j, A j) * xi0 n s * D * T := by
    refine lt_of_mul_lt_mul_right (a := (2 * Y n s / n) ^ s) ?_ hV.le
    linarith
  have e : (∏ j, A j) * xi0 n s * (D / N) * T = (∏ j, A j) * xi0 n s * D * T / N := by ring
  rw [e, lt_div_iff₀ hN0, one_mul]
  exact h2

theorem index_ge_two (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) (hn : 2 ≤ Fintype.card ι) :
    1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        (4 + Fintype.card ι + Real.log (Module.finrank ℚ K)) := by
  classical
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set n := Fintype.card ι with hndef
  set Λ := fracMult σ α ℓ with hΛ
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hT : 0 < 4 + n + Real.log D := by positivity
  have hA0 : ∀ j, 0 < A j := fun j ↦ (norm_pos_iff.mpr (hind.ne_zero j)).trans_le (hA j).2
  have hN := FracLattice.relIndex_ne_zero σ α ℓ hℓ hind
  rcases chi_eq_one_or_two σ with hs | hs
  · 
    have hreal : ∀ x, (σ x).im = 0 := by
      by_contra hcon
      unfold chi at hs
      rw [ite_eq_right hcon] at hs
      omega
    obtain ⟨v₀, P, hbox, hY, hPΛ, hcard⟩ := exists_points σ α ℓ hℓ hind A hA0
      (fun j ↦ ((ℓ j).re : ℂ)) (fun j ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (hA j).2) (fun _ j ↦ Complex.ofReal_im _) hn
    rw [← hndef, ← hΛ, hs] at hcard
    
    set y : (ι → ℝ) → ℝ := fun p ↦ ∑ j, p j * (ℓ j).im with hy
    have hyn : ∀ p ∈ P, |y p| ≤ (n : ℝ) / 2 := by
      intro p hp
      calc |y p| ≤ ∑ j, |p j * (ℓ j).im| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (1 / 2 : ℝ) := by
            refine sum_le_sum fun j _ ↦ ?_
            have hj := hA0 j
            rw [abs_mul]
            calc |p j| * |(ℓ j).im| ≤ 1 / (2 * A j) * A j :=
                  mul_le_mul (hbox p hp j) ((Complex.abs_im_le_norm _).trans (hA j).2)
                    (abs_nonneg _) (by positivity)
              _ = 1 / 2 := by field_simp
        _ = (n : ℝ) / 2 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            ring
    have hydiff : ∀ p ∈ P, ∀ q ∈ P, ∃ m : ℤ, y p - y q = m * Real.pi := by
      intro p hp q hq
      obtain ⟨γ, -, he, -⟩ := Λ.sub_mem (hPΛ p hp) (hPΛ q hq)
      have him : (Complex.exp (∑ j, ((p - v₀ - (q - v₀)) j : ℂ) * ℓ j)).im = 0 := by
        rw [he]; exact hreal γ
      rw [Complex.exp_im] at him
      have h1 : Real.sin (∑ j, ((p - v₀ - (q - v₀)) j : ℂ) * ℓ j).im = 0 :=
        (mul_eq_zero.mp him).resolve_left (Real.exp_pos _).ne'
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h1
      refine ⟨m, ?_⟩
      rw [hm, hy]
      simp only [Complex.im_sum, Complex.im_ofReal_mul, ← sum_sub_distrib, Pi.sub_apply]
      exact sum_congr rfl fun j _ ↦ by ring
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exfalso
      have h0 : 0 < ((intLattice ι).relIndex Λ : ℝ) * ((2 * Y n 1 / n) ^ 1 / ∏ j, A j) := by
        have h1 : (0 : ℝ) < (intLattice ι).relIndex Λ := by exact_mod_cast Nat.pos_of_ne_zero hN
        have h2 := Y_pos n 1
        have h3 : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA0 j
        have h4 : (0 : ℝ) < n := by positivity
        positivity
      simp only [card_empty, Nat.cast_zero] at hcard
      linarith
    obtain ⟨p₀, hp₀, hmin⟩ := P.exists_min_image y hne
    set M := ⌊(n : ℝ) / Real.pi⌋₊ + 1 with hM
    set f : (ι → ℝ) → ℕ := fun p ↦ ⌊(y p - y p₀) / Real.pi⌋₊ with hf
    have hmaps : ∀ p ∈ P, f p ∈ range M := by
      intro p hp
      rw [mem_range, hM, Nat.lt_succ_iff]
      refine Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
      have h1 := (abs_le.mp (hyn p hp)).2
      have h2 := (abs_le.mp (hyn p₀ hp₀)).1
      linarith
    have hfib : ∀ i ∈ range M, (((P.filter fun p ↦ f p = i).card : ℕ) : ℝ) <
        1.4 * D * (4 + n + Real.log D) := by
      intro i _
      rcases (P.filter fun p ↦ f p = i).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
      · rw [h0]
        simp only [card_empty, Nat.cast_zero]
        positivity
      rw [mem_filter] at hq
      refine card_lt σ α ℓ hℓ hind A hA0 (fun j ↦ (hA j).1) _ v₀
        (fun p hp ↦ hPΛ p (mem_filter.mp hp).1) (fun p hp ↦ hbox p (mem_filter.mp hp).1)
        (fun p ↦ ∑ j, (p j : ℂ) * ((ℓ j).re : ℂ))
        (∑ j, (v₀ j : ℂ) * ℓ j - (y q : ℂ) * Complex.I) ?_
        (fun p hp ↦ hY p (mem_filter.mp hp).1)
      intro p hp
      rw [mem_filter] at hp
      have hyq : y p = y q := by
        obtain ⟨a, ha⟩ := hydiff p hp.1 p₀ hp₀
        obtain ⟨b, hb⟩ := hydiff q hq.1 p₀ hp₀
        have hfa : ∀ r ∈ P, ∀ c : ℤ, y r - y p₀ = c * Real.pi → ((f r : ℕ) : ℝ) = c := by
          intro r hr c hc
          have e1 : (y r - y p₀) / Real.pi = c := by
            rw [hc]
            exact mul_div_cancel_right₀ _ Real.pi_pos.ne'
          have hc0 : 0 ≤ c := by
            have : (0 : ℝ) ≤ c := by
              rw [← e1]
              exact div_nonneg (by linarith [hmin r hr]) Real.pi_pos.le
            exact_mod_cast this
          lift c to ℕ using hc0
          rw [hf]
          simp only [e1, Int.cast_natCast, Nat.floor_natCast]
        have h1 := hfa p hp.1 a ha
        have h2 := hfa q hq.1 b hb
        rw [hp.2] at h1
        rw [hq.2] at h2
        rw [← h1] at ha
        rw [← h2] at hb
        linarith
      have e1 : ∑ j, (p j : ℂ) * ℓ j =
          ∑ j, (p j : ℂ) * ((ℓ j).re : ℂ) + (y p : ℂ) * Complex.I := by
        rw [hy]
        push_cast
        rw [sum_mul, ← sum_add_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← Complex.re_add_im (ℓ j)]
        ring
      simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      rw [e1, hyq]
      ring
    have hsum : (P.card : ℝ) < M * (1.4 * D * (4 + n + Real.log D)) := by
      rw [card_eq_sum_card_fiberwise hmaps]
      push_cast
      calc ∑ i ∈ range M, (((P.filter fun p ↦ f p = i).card : ℕ) : ℝ)
          < ∑ _i ∈ range M, 1.4 * D * (4 + n + Real.log D) :=
            sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hfib
        _ = M * (1.4 * D * (4 + n + Real.log D)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
    rw [hs]
    refine conclude A hA0 hN hn (by linarith) hT (numeric_one hn ?_) hcard hsum
    exact_mod_cast classes_le hn
  · 
    obtain ⟨v₀, P, hbox, hY, hPΛ, hcard⟩ := exists_points σ α ℓ hℓ hind A hA0 ℓ (fun j ↦ (hA j).2)
      (fun h ↦ by omega) hn
    have hlt := card_lt σ α ℓ hℓ hind A hA0 (fun j ↦ (hA j).1) P v₀ hPΛ hbox
      (fun p ↦ ∑ j, (p j : ℂ) * ℓ j) (∑ j, (v₀ j : ℂ) * ℓ j)
      (fun p _ ↦ by simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]) hY
    rw [← hndef, ← hΛ, hs] at hcard
    rw [hs]
    refine conclude A hA0 (M := 1) hN hn (by linarith) hT ?_ hcard ?_
    · have := numeric_two hn
      simpa using this
    · simpa using hlt

theorem index_one (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) (hn : Fintype.card ι = 1) :
    1 < (∏ j, A j) * 1.5 *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        (5 + Real.log (Module.finrank ℚ K)) := by
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  set Λ := fracMult σ α ℓ with hΛ
  set N := (intLattice ι).relIndex Λ with hNdef
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set L := Real.log D with hLdef
  have hL : 0 ≤ L := Real.log_nonneg hD1
  have hN : N ≠ 0 := FracLattice.relIndex_ne_zero σ α ℓ hℓ hind
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp hn
  have huniv : (univ : Finset ι) = {k} := by
    ext j
    simp [hk j]
  have hAk : 0 < A k := (norm_pos_iff.mpr (hind.ne_zero k)).trans_le (hA k).2
  
  set t : ℝ := (3 + L) / ((1 + L) * N) with ht
  have ht0 : 0 < t := by positivity
  have hNt : 1 < N * t := by
    have e : N * t = (3 + L) / (1 + L) := by rw [ht]; field_simp
    rw [e, lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨v₀, P, hPS, hPΛ, hcard⟩ := blichfeldt_count Λ (intLattice_le_fracMult σ α ℓ hℓ) hN
    (Set.Icc (0 : ι → ℝ) fun _ ↦ t) measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hcard2 : 1 < P.card := by
    rw [Real.volume_Icc_pi, huniv, prod_singleton, Pi.zero_apply, sub_zero, ← hNdef,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at hcard
    exact_mod_cast hNt.trans_le hcard
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard2
  have hl : p - q ∈ Λ := by
    have := Λ.sub_mem (hPΛ p hp) (hPΛ q hq)
    simpa using this
  set x : ℝ := (p - q) k with hx
  have hx0 : x ≠ 0 := by
    intro h
    refine hpq (funext fun j ↦ ?_)
    rw [hk j]
    exact sub_eq_zero.mp h
  have hxt : |x| ≤ t := by
    have h1 := hPS hp
    have h2 := hPS hq
    have h3 : 0 ≤ p k := h1.1 k
    have h4 : p k ≤ t := h1.2 k
    have h5 : 0 ≤ q k := h2.1 k
    have h6 : q k ≤ t := h2.2 k
    rw [hx, Pi.sub_apply, abs_le]
    constructor <;> linarith
  obtain ⟨γ, hγ0, he, hlog⟩ := hl
  rw [huniv, sum_singleton] at he
  have hh : logHeight₁ γ ≤ t * A k := by
    have h1 := FracLattice.logHeight_le α (FracLattice.ne_zero_of_exp σ α ℓ hℓ) hγ0 _ hlog
    rw [huniv, sum_singleton] at h1
    exact h1.trans (mul_le_mul hxt (hA k).1 (zero_le_logHeight₁ _) ht0.le)
  have hnorm : ‖(x : ℂ) * ℓ k‖ ≤ t * A k := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hxt (hA k).2 (norm_nonneg _) ht0.le
  have hne : (x : ℂ) * ℓ k ≠ 0 := mul_ne_zero (by exact_mod_cast hx0) (hind.ne_zero k)
  have h53 := MahlerBound.one_div_max_le σ γ ((x : ℂ) * ℓ k) he hne
  rw [← hD, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp, ← hLdef] at h53
  have hmax : 0 < max (logHeight₁ γ) ‖(x : ℂ) * ℓ k‖ := lt_max_of_lt_right (norm_pos_iff.mpr hne)
  have h1 : 1 / (t * A k) ≤ 1.5 * D * (1 + L) :=
    (one_div_le_one_div_of_le hmax (max_le hh hnorm)).trans h53
  rw [div_le_iff₀ (by positivity)] at h1
  have e1 : 1.5 * D * (1 + L) * (t * A k) = 1.5 * D * (3 + L) * A k / N := by
    rw [ht]
    field_simp
  rw [e1, le_div_iff₀ hN0, one_mul] at h1
  rw [huniv, prod_singleton]
  have e2 : A k * 1.5 * (D / N) * (5 + L) = 1.5 * D * (5 + L) * A k / N := by ring
  rw [e2, lt_div_iff₀ hN0, one_mul]
  refine h1.trans_lt ?_
  have : 0 < D * A k := by positivity
  nlinarith

theorem index (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 ∧
      1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        Real.log (Real.exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
  refine ⟨FracLattice.relIndex_ne_zero σ α ℓ hℓ hind, ?_⟩
  have hD1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  have hcases : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι := by omega
  rcases hcases with h | h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    have hN : (intLattice ι).relIndex (fracMult σ α ℓ) = 1 := by
      rw [AddSubgroup.relIndex_eq_one]
      intro l _ j
      exact isEmptyElim j
    have hxi : xi0 0 (chi σ) = 1 := by simp [xi0]
    rw [hN, h, hxi]
    simp only [univ_eq_empty, prod_empty, Nat.cast_one, Nat.cast_zero, div_one, one_mul, add_zero]
    nlinarith [Real.log_nonneg hD1]
  · have hxi : xi0 1 (chi σ) = 1.5 := by simp [xi0]
    have h1 := index_one σ α ℓ hℓ hind A hA h
    rw [h, hxi]
    convert h1 using 2
    norm_num
  · exact index_ge_two σ α ℓ hℓ hind A hA h

end Matveev.IndexBound
end

/- Matveev.LcmHasse -/
section
open Polynomial Finset

namespace Matveev

namespace LcmHasse

noncomputable def S (L : ℚ) : Subring ℚ[X] :=
  (mapRingHom (Int.castRingHom ℚ)).range.comap (compRingHom (C L * X))

lemma mem_S {L : ℚ} {p : ℚ[X]} :
    p ∈ S L ↔ ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = p.comp (C L * X) := by
  simp [S, Subring.mem_comap, RingHom.mem_range]

lemma C_inv_mul_X_mem {L : ℕ} {i : ℕ} (hi : i ≠ 0) (h : i ∣ L) :
    C ((i : ℚ)⁻¹) * X ∈ S (L : ℚ) := by
  obtain ⟨t, rfl⟩ := h
  refine mem_S.mpr ⟨C (t : ℤ) * X, ?_⟩
  have hi' : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Polynomial.map_mul, map_C, map_X]
  congr 2
  rw [Nat.cast_mul, inv_mul_cancel_left₀ hi', eq_intCast, Int.cast_natCast]

lemma mBinom_succ (k : ℕ) : mBinom ℚ (k + 1) =
    C (((k + 1 : ℕ) : ℚ)⁻¹) * X * ∏ i ∈ range k, (1 + C (((i + 1 : ℕ) : ℚ)⁻¹) * X) := by
  have hfac : ∀ i : ℕ, (1 + C (((i + 1 : ℕ) : ℚ)⁻¹) * X : ℚ[X]) =
      C (((i + 1 : ℕ) : ℚ)⁻¹) * (X + C (((i + 1 : ℕ) : ℚ))) := fun i ↦ by
    have : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [mul_add, ← C_mul, inv_mul_cancel₀ this, C_1, add_comm]
  rw [mBinom, prod_range_succ', prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, ← map_prod,
    prod_inv_distrib]
  have h1 : (∏ i ∈ range k, ((i + 1 : ℕ) : ℚ)) = (k.factorial : ℚ) := by
    rw [← Finset.prod_range_add_one_eq_factorial k]
    push_cast
    rfl
  rw [h1, Nat.factorial_succ, Nat.cast_mul, mul_inv, C_mul]
  simp only [Nat.cast_zero, C_0, add_zero]
  ring

lemma mBinom_mem {H k : ℕ} (hk : k ≤ H) : mBinom ℚ k ∈ S (Nat.lcmUpto H : ℚ) := by
  have hdvd : ∀ i, i + 1 ≤ H → i + 1 ∣ Nat.lcmUpto H := fun i hi ↦
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
  rcases k with _ | k
  · simp [mBinom]
  · rw [mBinom_succ]
    refine mul_mem (C_inv_mul_X_mem (Nat.succ_ne_zero k) (hdvd k hk))
      (prod_mem fun i hi ↦ add_mem (one_mem _) (C_inv_mul_X_mem (Nat.succ_ne_zero i) (hdvd i ?_)))
    have := mem_range.mp hi
    omega

lemma taylor_add_one (k : ℕ) (w : ℚ) : taylor (w + 1) (mBinom ℚ (k + 1)) =
    taylor w (mBinom ℚ (k + 1)) + taylor (w + 1) (mBinom ℚ k) := by
  rw [taylor_mBinom, taylor_mBinom, taylor_mBinom, prod_range_succ, prod_range_succ']
  have hP : ∏ i ∈ range k, (X + C (w + ((i + 1 : ℕ) : ℚ)) : ℚ[X]) =
      ∏ i ∈ range k, (X + C (w + 1 + (i : ℚ))) :=
    prod_congr rfl fun i _ ↦ by push_cast; rw [add_right_comm, add_assoc w]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hf : (C ((k.factorial : ℚ)⁻¹) : ℚ[X]) =
      C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) := by
    rw [← C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hk,
      one_mul]
  rw [hP, hf]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, map_add, map_one]
  ring

lemma taylor_mBinom_mem {H k : ℕ} (hk : k ≤ H) (x : ℤ) :
    taylor (x : ℚ) (mBinom ℚ k) ∈ S (Nat.lcmUpto H : ℚ) := by
  induction k generalizing x with
  | zero => simp [mBinom]
  | succ k ih =>
    induction x using Int.induction_on with
    | zero => simpa using mBinom_mem hk
    | succ i hi =>
      have h := ih (by omega) ((i : ℤ) + 1)
      push_cast at hi h ⊢
      rw [taylor_add_one]
      exact add_mem hi h
    | pred i hi =>
      have h := ih (by omega) (-(i : ℤ))
      have e := taylor_add_one k (-(i : ℚ) - 1)
      rw [sub_add_cancel] at e
      push_cast at hi h ⊢
      rw [eq_sub_of_add_eq e.symm]
      exact sub_mem hi h

theorem lcm_pow_mul_hasseDeriv {H : ℕ} (hH : 1 ≤ H) (l m : ℕ) (x : ℤ) :
    ∃ k : ℤ, (Nat.lcmUpto H : ℚ) ^ m * (hasseDeriv m (genBinom ℚ H l)).eval (x : ℚ) = k := by
  have h : taylor (x : ℚ) (genBinom ℚ H l) ∈ S (Nat.lcmUpto H : ℚ) := by
    rw [genBinom, taylor_mul, ← taylorAlgHom_apply, map_pow, taylorAlgHom_apply]
    exact mul_mem (pow_mem (taylor_mBinom_mem le_rfl x) _)
      (taylor_mBinom_mem (Nat.mod_lt l hH).le x)
  obtain ⟨q, hq⟩ := mem_S.mp h
  refine ⟨q.coeff m, ?_⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff m) hq
  simp only [coeff_map, comp_C_mul_X_coeff, taylor_coeff, eq_intCast] at hc
  rw [hc, mul_comm]

end LcmHasse

end Matveev
end

/- Matveev.Lemma31 -/
section
open Polynomial Finset

namespace Matveev

noncomputable def binomB (c w : ℂ) (m : ℕ) : ℂ[X] := (mBinom ℂ m).comp (C c * (X - C w))

lemma mBinom_monic_part (m : ℕ) : (∏ i ∈ range m, (X + C (i : ℂ))).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

lemma natDegree_mBinom (m : ℕ) : (mBinom ℂ m).natDegree = m := by
  unfold mBinom
  have hf : ((m.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos m).ne')
  rw [natDegree_C_mul hf, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  have : ∀ i ∈ range m, (X + C (i : ℂ)).natDegree = 1 := fun i _ ↦ natDegree_X_add_C _
  rw [sum_congr rfl this]
  simp

lemma leadingCoeff_mBinom (m : ℕ) : (mBinom ℂ m).leadingCoeff = (m.factorial : ℂ)⁻¹ := by
  unfold mBinom
  rw [leadingCoeff_mul, leadingCoeff_C, (mBinom_monic_part m).leadingCoeff, mul_one]

lemma natDegree_lin {c w : ℂ} (hc : c ≠ 0) : (C c * (X - C w)).natDegree = 1 := by
  rw [natDegree_C_mul hc, natDegree_X_sub_C]

lemma natDegree_binomB {c w : ℂ} (hc : c ≠ 0) (m : ℕ) : (binomB c w m).natDegree = m := by
  rw [binomB, natDegree_comp, natDegree_mBinom, natDegree_lin hc, mul_one]

lemma leadingCoeff_binomB {c w : ℂ} (hc : c ≠ 0) (m : ℕ) :
    (binomB c w m).leadingCoeff = (m.factorial : ℂ)⁻¹ * c ^ m := by
  rw [binomB, leadingCoeff_comp (by rw [natDegree_lin hc]; norm_num), leadingCoeff_mBinom,
    natDegree_mBinom]
  congr 1
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]

lemma exists_eq_sum_binom {c w : ℂ} (hc : c ≠ 0) (t : ℕ) :
    ∀ p : ℂ[X], p.natDegree ≤ t → ∃ a : ℕ → ℂ, p = ∑ m ∈ range (t + 1), C (a m) * binomB c w m := by
  induction t with
  | zero =>
    intro p hp
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    have h0 : binomB c w 0 = 1 := by simp [binomB, mBinom]
    rw [eq_C_of_natDegree_le_zero hp]
    simp [h0]
  | succ t ih =>
    intro p hp
    set B := binomB c w (t + 1)
    have hB : B.natDegree = t + 1 := natDegree_binomB hc (t + 1)
    have hBl : B.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_binomB hc]
      exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne'))
        (pow_ne_zero _ hc)
    set k := p.coeff (t + 1) / B.leadingCoeff
    set q := p - C k * B
    have hq : q.natDegree ≤ t := by
      have h1 : (C k * B).natDegree ≤ t + 1 := (natDegree_C_mul_le _ _).trans hB.le
      have h2 : q.natDegree ≤ t + 1 := (natDegree_sub_le _ _).trans (max_le hp h1)
      refine Nat.le_of_lt_succ (lt_of_le_of_ne h2 fun h ↦ ?_)
      
      have hc1 : q.coeff (t + 1) = 0 := by
        simp only [q, coeff_sub, coeff_C_mul]
        rw [show B.coeff (t + 1) = B.leadingCoeff by rw [leadingCoeff, hB]]
        simp only [k]
        rw [div_mul_cancel₀ _ hBl, sub_self]
      have hq0 : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at h; omega
      have := leadingCoeff_ne_zero.mpr hq0
      rw [leadingCoeff, h] at this
      exact this hc1
    obtain ⟨a, ha⟩ := ih q hq
    refine ⟨Function.update a (t + 1) k, ?_⟩
    rw [sum_range_succ, Function.update_self]
    have : ∑ m ∈ range (t + 1), C (Function.update a (t + 1) k m) * binomB c w m =
        ∑ m ∈ range (t + 1), C (a m) * binomB c w m := by
      refine sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (by have := mem_range.mp hm; omega)]
    rw [this, ← ha]
    simp only [q, B]
    ring

lemma pow_eq_sum_binom {c : ℂ} (hc : c ≠ 0) (w : ℂ) (t : ℕ) :
    ∃ a : ℕ → ℂ, ∀ y : ℂ,
      y ^ t = ∑ m ∈ range (t + 1), a m * (mBinom ℂ m).eval (c * (y - w)) := by
  obtain ⟨a, ha⟩ := exists_eq_sum_binom (w := w) hc t (X ^ t) (by simp)
  refine ⟨a, fun y ↦ ?_⟩
  have := congrArg (eval y) ha
  simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
  rw [this]
  refine sum_congr rfl fun m _ ↦ ?_
  simp [binomB, eval_comp]

theorem lemma31_vanish {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (τ : ι → ℕ) (hτ : ∑ j, τ j ≤ M) : ∑ l, coef l * ∏ j, y l j ^ τ j = 0 := by
  classical
  choose a ha using fun j ↦ pow_eq_sum_binom hc (w j) (τ j)
  
  have hexp : ∀ l, ∏ j, y l j ^ τ j = ∑ m ∈ Fintype.piFinset fun j ↦ range (τ j + 1),
      ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j))) := by
    intro l
    calc ∏ j, y l j ^ τ j = ∏ j, ∑ m ∈ range (τ j + 1),
          a j m * (mBinom ℂ m).eval (c * (y l j - w j)) := prod_congr rfl fun j _ ↦ ha j (y l j)
      _ = _ := prod_univ_sum _ _
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmτ : ∑ j, m j ≤ M := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) hτ
    have := Fintype.mem_piFinset.mp hm j
    exact Nat.lt_succ_iff.mp (mem_range.mp this)
  have := h m hmτ
  calc ∑ l, coef l * ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j)))
      = (∏ j, a j (m j)) * ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [prod_mul_distrib]; ring
    _ = 0 := by rw [this, mul_zero]

theorem lemma31_vanish_poly {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (q : MvPolynomial ι ℂ) (hq : q.totalDegree ≤ M) :
    ∑ l, coef l * MvPolynomial.eval (y l) q = 0 := by
  simp_rw [MvPolynomial.eval_eq', mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun d hd ↦ ?_
  have hdM : ∑ j, d j ≤ M := by
    have := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
    exact this.trans hq
  have h0 := lemma31_vanish hc w coef y M h (fun j ↦ d j) hdM
  calc ∑ l, coef l * (q.coeff d * ∏ j, y l j ^ d j)
      = q.coeff d * ∑ l, coef l * ∏ j, y l j ^ d j := by
        rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
    _ = 0 := by rw [h0, mul_zero]

theorem lemma31_vanish_prod {L : Type*} [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℂ} (hc : c ≠ 0) (w : ι → ℂ) (coef : L → ℂ) (y : L → ι → ℂ) (M : ℕ)
    (h : ∀ m : ι → ℕ, ∑ j, m j ≤ M →
      ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) = 0)
    (r : ι → ℂ[X]) (d : ι → ℕ) (hr : ∀ j, (r j).natDegree ≤ d j) (hd : ∑ j, d j ≤ M) :
    ∑ l, coef l * ∏ j, (r j).eval (y l j) = 0 := by
  classical
  choose a ha using fun j ↦ exists_eq_sum_binom (w := w j) hc (d j) (r j) (hr j)
  have hexp : ∀ l, ∏ j, (r j).eval (y l j) = ∑ m ∈ Fintype.piFinset fun j ↦ range (d j + 1),
      ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j))) := by
    intro l
    calc ∏ j, (r j).eval (y l j) = ∏ j, ∑ m ∈ range (d j + 1),
          a j m * (mBinom ℂ m).eval (c * (y l j - w j)) := by
          refine prod_congr rfl fun j _ ↦ ?_
          rw [ha j]
          simp only [eval_finsetSum, eval_mul, eval_C]
          refine sum_congr rfl fun m _ ↦ ?_
          simp [binomB, eval_comp]
      _ = _ := prod_univ_sum _ _
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmM : ∑ j, m j ≤ M := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) hd
    exact Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp hm j))
  have := h m hmM
  calc ∑ l, coef l * ∏ j, (a j (m j) * (mBinom ℂ (m j)).eval (c * (y l j - w j)))
      = (∏ j, a j (m j)) * ∑ l, coef l * ∏ j, (mBinom ℂ (m j)).eval (c * (y l j - w j)) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [prod_mul_distrib]; ring
    _ = 0 := by rw [this, mul_zero]

end Matveev
end
