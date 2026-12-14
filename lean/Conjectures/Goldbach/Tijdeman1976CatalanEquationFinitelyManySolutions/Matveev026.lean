import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev018
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev022
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev023
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Lemma83 -/
section
open Polynomial Finset Real

namespace Matveev

lemma norm_mBinom_le (k : ℕ) (y : ℂ) :
    ‖(mBinom ℂ k).eval y‖ ≤ (‖y‖ + k) ^ k / k.factorial := by
  rw [mBinom, eval_mul, eval_C, eval_prod, norm_mul, norm_inv, Complex.norm_natCast, norm_prod,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ∏ i ∈ range k, ‖(X + C (i : ℂ)).eval y‖ ≤ ∏ _i ∈ range k, (‖y‖ + k) := by
        refine prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
        rw [eval_add, eval_X, eval_C]
        have hik : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        calc ‖y + (i : ℂ)‖ ≤ ‖y‖ + ‖(i : ℂ)‖ := norm_add_le _ _
          _ = ‖y‖ + i := by rw [Complex.norm_natCast]
          _ ≤ ‖y‖ + k := by linarith
    _ = (‖y‖ + k) ^ k := by rw [prod_const, card_range]

lemma sum_piAntidiag_prod_div {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) (n : ℕ) :
    ∑ t ∈ piAntidiag univ n, ∏ j, a j ^ t j / (t j).factorial =
      (∑ j, a j) ^ n / n.factorial := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have hsum : ∑ j, t j = n := (mem_piAntidiag.mp ht).1
  have hspec := Nat.multinomial_spec univ t
  rw [hsum] at hspec
  have hf : (0 : ℝ) < ∏ j, ((t j).factorial : ℝ) := by positivity
  have hn : (n.factorial : ℝ) = (∏ j, ((t j).factorial : ℝ)) * Nat.multinomial univ t := by
    exact_mod_cast hspec.symm
  have hmu : (0 : ℝ) < Nat.multinomial univ t := by exact_mod_cast Nat.multinomial_pos _ _
  rw [hn, prod_div_distrib]
  field_simp

lemma prod_pow_div_le {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (m : J → ℕ) :
    ∏ j, a j ^ m j / (m j).factorial ≤ (∑ j, a j) ^ (∑ j, m j) / (∑ j, m j).factorial := by
  rw [← sum_piAntidiag_prod_div]
  refine single_le_sum (f := fun t : J → ℕ ↦ ∏ j, a j ^ t j / ((t j).factorial : ℝ))
    (fun t _ ↦ prod_nonneg fun j _ ↦ by have := ha j; positivity) ?_
  rw [mem_piAntidiag]; exact ⟨rfl, fun j _ ↦ mem_univ j⟩

lemma pow_div_mul_pow_div_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (p q : ℕ) :
    A ^ p / p.factorial * (B ^ q / q.factorial) ≤ (A + B) ^ (p + q) / (p + q).factorial := by
  have h := prod_pow_div_le (J := Fin 2) ![A, B] (fun j ↦ by fin_cases j <;> simpa) ![p, q]
  rw [div_mul_div_comm]
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using h

theorem lemma83_D_le {J : Type*} [Fintype J] [DecidableEq J] (x y : J → ℂ) (m : J → ℕ)
    (M : ℕ) (hm : ∑ j, m j ≤ M) {γ₀ : ℝ}
    (hγ : (∑ j, (m j : ℝ)) + ∑ j, ‖x j‖ + ∑ j, ‖y j‖ ≤ γ₀) :
    ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      γ₀ ^ M / M.factorial := by
  set q := M - ∑ j, m j with hq
  have hΔ : ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      (∑ j, (‖y j‖ + m j)) ^ (∑ j, m j) / (∑ j, m j).factorial := by
    calc ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤ ∏ j, (‖y j‖ + m j) ^ m j / (m j).factorial :=
          prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ norm_mBinom_le (m j) (y j)
      _ ≤ _ := prod_pow_div_le _ (fun j ↦ by positivity) m
  have hΔ0 : 0 ≤ ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ := prod_nonneg fun j _ ↦ norm_nonneg _
  rw [← sum_mul, sum_piAntidiag_prod_div]
  have hA : 0 ≤ ∑ j, ‖x j‖ := sum_nonneg fun j _ ↦ norm_nonneg _
  have hB : 0 ≤ ∑ j, (‖y j‖ + (m j : ℝ)) := sum_nonneg fun j _ ↦ by positivity
  have hqm : q + ∑ j, m j = M := by omega
  calc (∑ j, ‖x j‖) ^ q / q.factorial * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖
      ≤ (∑ j, ‖x j‖) ^ q / q.factorial *
          ((∑ j, (‖y j‖ + m j)) ^ (∑ j, m j) / (∑ j, m j).factorial) :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ ≤ (∑ j, ‖x j‖ + ∑ j, (‖y j‖ + m j)) ^ (q + ∑ j, m j) / (q + ∑ j, m j).factorial :=
        pow_div_mul_pow_div_le hA hB _ _
    _ = (∑ j, ‖x j‖ + ∑ j, (‖y j‖ + m j)) ^ M / M.factorial := by rw [hqm]
    _ ≤ γ₀ ^ M / M.factorial := by
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hA hB) ?_ M)
          (by positivity)
        rw [sum_add_distrib]; linarith

lemma pow_mul_exp_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    μ ^ (2 * M + 1) * exp (-(2 * μ)) ≤
      ((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1)) := by
  have ha : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hl := log_le_sub_one_of_pos (div_pos hμ ha)
  rw [log_div hμ.ne' ha.ne'] at hl
  have hk : (2 * (M : ℝ) + 1) * (log μ - log ((M : ℝ) + 1 / 2)) ≤ 2 * μ - (2 * M + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * M + 1)
    have h2 : (2 * (M : ℝ) + 1) * (μ / ((M : ℝ) + 1 / 2) - 1) = 2 * μ - (2 * M + 1) := by
      field_simp
    linarith
  rw [← exp_log (pow_pos hμ _), ← exp_log (pow_pos ha _), ← exp_add, ← exp_add, exp_le_exp,
    log_pow, log_pow]
  push_cast
  linarith

lemma two_pi_mul_sq_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    2 * π * μ * (μ ^ M) ^ 2 ≤ 1.21 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := by
  have ht := pow_mul_exp_le M hμ
  have hpi := pi_lt_d4
  have hpi0 := pi_pos
  have he := exp_one_gt_d9
  have hLHS : 2 * π * μ * (μ ^ M) ^ 2 =
      2 * π * (μ ^ (2 * M + 1) * exp (-(2 * μ))) * exp (2 * μ) := by
    have hx : exp (-(2 * μ)) * exp (2 * μ) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    calc 2 * π * μ * (μ ^ M) ^ 2 = 2 * π * μ * (μ ^ M) ^ 2 * (exp (-(2 * μ)) * exp (2 * μ)) := by
          rw [hx, mul_one]
      _ = _ := by ring
  have key : 2 * π * (((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1))) ≤
      1.21 * (M.factorial : ℝ) ^ 2 := by
    rw [exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (exp_pos _)]
    rcases Nat.lt_or_ge M 3 with hM | hM
    · interval_cases M
      · norm_num
        nlinarith
      · norm_num
        have h3 : (2.7182818283 : ℝ) ^ 3 ≤ exp 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← exp_one_pow]
          exact pow_le_pow_left₀ (by norm_num) he.le 3
        nlinarith
      · norm_num
        have h5 : (2.7182818283 : ℝ) ^ 5 ≤ exp 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) by norm_num, ← exp_one_pow]
          exact pow_le_pow_left₀ (by norm_num) he.le 5
        nlinarith
    · 
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hst := Stirling.le_factorial_stirling M
      have hst2 : 2 * π * M * ((M : ℝ) / exp 1) ^ (2 * M) ≤ (M.factorial : ℝ) ^ 2 := by
        have h0 : 0 ≤ √(2 * π * M) * ((M : ℝ) / exp 1) ^ M := by positivity
        have := pow_le_pow_left₀ h0 hst 2
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm M 2] at this
        exact this
      
      have hratio : ((M : ℝ) + 1 / 2) ^ (2 * M + 1) ≤ 1.2 * exp 1 * (M : ℝ) ^ (2 * M + 1) := by
        have h1 : ((M : ℝ) + 1 / 2) = M * (1 + 1 / (2 * M)) := by field_simp
        have h2 : (1 + 1 / (2 * (M : ℝ))) ^ (2 * M + 1) ≤ exp ((2 * M + 1) / (2 * M)) := by
          calc (1 + 1 / (2 * (M : ℝ))) ^ (2 * M + 1) ≤ exp (1 / (2 * M)) ^ (2 * M + 1) := by
                refine pow_le_pow_left₀ (by positivity) ?_ _
                have := add_one_le_exp (1 / (2 * (M : ℝ))); linarith
            _ = exp ((2 * M + 1) / (2 * M)) := by
                rw [← exp_nat_mul]; congr 1; push_cast; field_simp
        have h3 : exp ((2 * (M : ℝ) + 1) / (2 * M)) ≤ 1.2 * exp 1 := by
          have h4 : (2 * (M : ℝ) + 1) / (2 * M) = 1 + 1 / (2 * M) := by field_simp
          rw [h4, exp_add, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos 1).le
          have h5 : 1 / (2 * (M : ℝ)) ≤ 1 / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (3 : ℝ) ≤ M := by exact_mod_cast hM
            linarith
          have h6 := add_one_le_exp (-(1 / 6 : ℝ))
          have h7 : exp (1 / 6 : ℝ) * exp (-(1 / 6 : ℝ)) = 1 := by rw [← exp_add]; norm_num
          have h8 : exp (1 / 6 : ℝ) ≤ 1.2 := by nlinarith [exp_pos (1 / 6 : ℝ)]
          exact (exp_le_exp.mpr h5).trans h8
        rw [h1, mul_pow, mul_comm ((M : ℝ) ^ (2 * M + 1))]
        exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      have hexp : exp (2 * (M : ℝ) + 1) = exp 1 * exp 1 ^ (2 * M) := by
        rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
      have hMe : ((M : ℝ) / exp 1) ^ (2 * M) = (M : ℝ) ^ (2 * M) / exp 1 ^ (2 * M) := div_pow _ _ _
      rw [hMe] at hst2
      have hE0 : 0 < exp 1 ^ (2 * M) := by positivity
      rw [hexp]
      calc 2 * π * ((M : ℝ) + 1 / 2) ^ (2 * M + 1)
          ≤ 2 * π * (1.2 * exp 1 * (M : ℝ) ^ (2 * M + 1)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 1.2 * (exp 1 * exp 1 ^ (2 * M)) *
              (2 * π * M * ((M : ℝ) ^ (2 * M) / exp 1 ^ (2 * M))) := by
            field_simp; ring
        _ ≤ 1.2 * (exp 1 * exp 1 ^ (2 * M)) * (M.factorial : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hst2 (by positivity)
        _ ≤ 1.21 * (M.factorial : ℝ) ^ 2 * (exp 1 * exp 1 ^ (2 * M)) := by
            have : 0 ≤ (exp 1 * exp 1 ^ (2 * M)) * (M.factorial : ℝ) ^ 2 := by positivity
            nlinarith
  rw [hLHS]
  calc 2 * π * (μ ^ (2 * M + 1) * exp (-(2 * μ))) * exp (2 * μ)
      ≤ 2 * π * (((M : ℝ) + 1 / 2) ^ (2 * M + 1) * exp (-(2 * (M : ℝ) + 1))) * exp (2 * μ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (exp_pos _).le
    _ ≤ 1.21 * (M.factorial : ℝ) ^ 2 * exp (2 * μ) :=
        mul_le_mul_of_nonneg_right key (exp_pos _).le
    _ = _ := by ring

theorem pow_div_factorial_le (M : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    μ ^ M / M.factorial ≤ 1.1 / √(2 * π * μ) * exp μ := by
  have hs : 0 < √(2 * π * μ) := Real.sqrt_pos.mpr (by positivity)
  have hf : (0 : ℝ) < M.factorial := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  have h0 : 0 ≤ μ ^ M / M.factorial * √(2 * π * μ) := by positivity
  have h1 : 0 ≤ 1.1 * exp μ := by positivity
  rw [← pow_le_pow_iff_left₀ h0 h1 (two_ne_zero)]
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow, ← exp_nat_mul]
  have hcore := two_pi_mul_sq_le M hμ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  calc (μ ^ M) ^ 2 * (2 * π * μ) = 2 * π * μ * (μ ^ M) ^ 2 := by ring
    _ ≤ 1.21 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := hcore
    _ = 1.1 ^ 2 * exp (2 * μ) * (M.factorial : ℝ) ^ 2 := by norm_num

theorem lemma83 {J : Type*} [Fintype J] [DecidableEq J] (x y : J → ℂ) (m : J → ℕ)
    (M : ℕ) (hm : ∑ j, m j ≤ M) {γ₀ μ : ℝ} (hμ : 0 < μ) (hγ0 : 0 < γ₀)
    (hγ : (∑ j, (m j : ℝ)) + ∑ j, ‖x j‖ + ∑ j, ‖y j‖ ≤ γ₀) :
    (γ₀ / μ) ^ (μ - M) * ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖ ≤
      1.1 / √(2 * π * μ) * (exp 1 * γ₀ / μ) ^ μ := by
  have hD := lemma83_D_le x y m M hm hγ
  have hq : 0 < γ₀ / μ := div_pos hγ0 hμ
  have hpos : 0 < (γ₀ / μ) ^ (μ - M) := rpow_pos_of_pos hq _
  have hcore := pow_div_factorial_le M hμ
  have hsplit : (γ₀ / μ) ^ (μ - M) * (γ₀ ^ M / M.factorial) =
      (γ₀ / μ) ^ μ * (μ ^ M / M.factorial) := by
    rw [rpow_sub hq, rpow_natCast, div_pow]
    field_simp
  have hrhs : (exp 1 * γ₀ / μ) ^ μ = exp μ * (γ₀ / μ) ^ μ := by
    rw [mul_div_assoc, mul_rpow (exp_pos 1).le hq.le, exp_one_rpow]
  calc (γ₀ / μ) ^ (μ - M) * ∑ t ∈ piAntidiag univ (M - ∑ j, m j),
        (∏ j, ‖x j‖ ^ t j / (t j).factorial) * ∏ j, ‖(mBinom ℂ (m j)).eval (y j)‖
      ≤ (γ₀ / μ) ^ (μ - M) * (γ₀ ^ M / M.factorial) := mul_le_mul_of_nonneg_left hD hpos.le
    _ = (γ₀ / μ) ^ μ * (μ ^ M / M.factorial) := hsplit
    _ ≤ (γ₀ / μ) ^ μ * (1.1 / √(2 * π * μ) * exp μ) :=
        mul_le_mul_of_nonneg_left hcore (rpow_pos_of_pos hq _).le
    _ = _ := by rw [hrhs]; ring

end Matveev
end

/- Matveev.LogSpace -/
section
open Finset Height AdmissibleAbsValues

namespace Matveev.LogSpace

variable {K : Type*} [Field K] [NumberField K]

lemma placeSum_eq (T : Finset (nonarchAbsVal (K := K))) (f : AbsoluteValue K ℝ → ℝ)
    (hf : ∀ v : nonarchAbsVal (K := K), v ∉ T → f v.val = 0) :
    placeSum f = ∑ v : NumberField.InfinitePlace K, v.mult * f v.val + ∑ v : T, f v.1.val := by
  rw [placeSum, NumberField.sum_archAbsVal_eq,
    finsum_eq_sum_of_support_subset (s := T) _ fun v hv ↦ by
      by_contra h
      exact hv (hf v h), ← Finset.sum_coe_sort T]
  simp only [nsmul_eq_mul]

lemma log_le_logHeight_infinite (v : NumberField.InfinitePlace K) (x : K) :
    Real.log (v.val x) ≤ logHeight₁ x := by
  have h1 : Real.log (v.val x) ≤ Real.posLog (v.val x) := by
    rw [Real.posLog_def]; exact le_max_right _ _
  have h2 : Real.posLog (v.val x) ≤ v.mult * Real.posLog (v.val x) :=
    le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast NumberField.InfinitePlace.mult_pos)
  have h3 : v.mult * Real.posLog (v.val x) ≤
      ∑ w : NumberField.InfinitePlace K, w.mult * Real.posLog (w.val x) :=
    single_le_sum (f := fun w : NumberField.InfinitePlace K ↦ w.mult * Real.posLog (w.val x))
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (mem_univ v)
  have h4 : 0 ≤ ∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w x) :=
    finsum_nonneg fun w ↦ Real.posLog_nonneg
  have h5 := NumberField.logHeight₁_eq x
  simp only [NumberField.InfinitePlace.coe_apply] at h5
  linarith

lemma log_le_logHeight_finite (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) :
    Real.log (v.val x) ≤ logHeight₁ x := by
  have h1 : Real.log (v.val x) ≤ Real.posLog (v.val x) := by
    rw [Real.posLog_def]; exact le_max_right _ _
  have hfin : (Function.support fun w : nonarchAbsVal (K := K) ↦ Real.posLog (w.val x)).Finite :=
    FinNA.comp hx (φ := Real.posLog) (by simp)
  have h3 : Real.posLog (v.val x) ≤ ∑ᶠ w : nonarchAbsVal (K := K), Real.posLog (w.val x) :=
    single_le_finsum v hfin fun w ↦ Real.posLog_nonneg
  have h4 : 0 ≤ ((archAbsVal (K := K)).map fun w ↦ Real.posLog (w x)).sum :=
    Multiset.sum_nonneg fun y hy ↦ by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hy
      exact Real.posLog_nonneg
  have h5 := Height.logHeight₁_eq x
  linarith

lemma abs_log_le_infinite (v : NumberField.InfinitePlace K) (x : K) :
    |Real.log (v.val x)| ≤ logHeight₁ x := by
  refine abs_le'.mpr ⟨log_le_logHeight_infinite v x, ?_⟩
  have := log_le_logHeight_infinite v x⁻¹
  rwa [map_inv₀, Real.log_inv, logHeight₁_inv] at this

lemma abs_log_le_finite (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) :
    |Real.log (v.val x)| ≤ logHeight₁ x := by
  refine abs_le'.mpr ⟨log_le_logHeight_finite v hx, ?_⟩
  have := log_le_logHeight_finite v (inv_ne_zero hx)
  rwa [map_inv₀, Real.log_inv, logHeight₁_inv] at this

lemma placeSum_sq_le {x : K} (hx : x ≠ 0) :
    placeSum (fun v ↦ Real.log (v x) ^ 2) ≤ 2 * logHeight₁ x ^ 2 := by
  have hle : ∀ y : ℝ, |y| ≤ logHeight₁ x → y ^ 2 ≤ logHeight₁ x * |y| := by
    intro y hy
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg y)
  have h := InterpDet.placeSum_mono_places (K := K)
    (f := fun v ↦ Real.log (v x) ^ 2) (g := fun v ↦ logHeight₁ x * |Real.log (v x)|)
    (FinNA.comp hx (φ := fun y ↦ Real.log y ^ 2) (by simp))
    ((FinNA.comp hx (φ := fun y ↦ |Real.log y|) (by simp)).const_mul _)
    (fun v hv ↦ by
      obtain ⟨u, rfl⟩ := NumberField.isInfinitePlace_iff v |>.mp
        (NumberField.mem_multisetInfinitePlace.mp hv)
      exact hle _ (abs_log_le_infinite u x))
    (fun v ↦ hle _ (abs_log_le_finite v hx))
  rw [placeSum_const_mul, placeSum_abs_log hx] at h
  linarith

lemma log_two_le (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) (hv : Real.log (v.val x) ≠ 0) :
    Real.log 2 ≤ |Real.log (v.val x)| := by
  obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      NumberField.place (NumberField.FinitePlace.embedding w) = v.val := v.prop
  have hval : ∀ y : K, v.val y = ‖NumberField.FinitePlace.embedding (K := K) w y‖ := fun y ↦ by
    rw [← hw]; rfl
  have key : ∀ y : K, 1 < v.val y → Real.log 2 ≤ Real.log (v.val y) := by
    intro y hy
    refine Real.log_le_log (by norm_num) ?_
    rw [hval] at hy ⊢
    exact NumberField.FinitePlace.two_le_norm_of_one_lt_norm (K := K) (x := NumberField.FinitePlace.embedding w y) (h := hy)
  have hpos : 0 < v.val x := v.val.pos hx
  rcases lt_trichotomy (v.val x) 1 with h | h | h
  · have h1 : 1 < v.val x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ hpos).mpr h
    have h2 := key _ h1
    rw [map_inv₀, Real.log_inv] at h2
    exact h2.trans (neg_le_abs _)
  · exact absurd (by rw [h, Real.log_one]) hv
  · exact (key x h).trans (le_abs_self _)

variable (T : Finset (nonarchAbsVal (K := K)))

noncomputable def vec (γ : K) (y : ℝ) :
    EuclideanSpace ℝ (NumberField.InfinitePlace K ⊕ (T ⊕ Unit)) :=
  WithLp.toLp 2 (Sum.elim (fun v ↦ √(v.mult : ℝ) * Real.log (v.val γ))
    (Sum.elim (fun v ↦ Real.log (v.1.val γ)) fun _ ↦ y / 2))

lemma norm_vec_sq (γ : K) (y : ℝ) : ‖vec T γ y‖ ^ 2 =
    ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) ^ 2 +
      ∑ v : T, Real.log (v.1.val γ) ^ 2 + y ^ 2 / 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [vec, Sum.elim_inl, Sum.elim_inr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    univ_unique, sum_singleton, div_pow]
  norm_num
  ring

lemma norm_vec_sq_le {γ : K} (hγ : γ ≠ 0) (hT : ∀ v : nonarchAbsVal (K := K), v ∉ T → v.val γ = 1)
    (ℓ : ℂ) {A : ℝ} (h1 : logHeight₁ γ ≤ A) (h2 : ‖ℓ‖ ≤ A) : ‖vec T γ ℓ.im‖ ^ 2 ≤ 9 / 4 * A ^ 2 := by
  have h3 := placeSum_sq_le hγ
  rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp] at h3
  rw [norm_vec_sq]
  have h4 : logHeight₁ γ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (zero_le_logHeight₁ _) h1 2
  have h5 : ℓ.im ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm ℓ).trans h2) 2
  linarith

lemma le_norm_vec_sq (σ : K →+* ℂ) {γ : K}
    (hT : ∀ v : nonarchAbsVal (K := K), v ∉ T → v.val γ = 1) (ℓ : ℂ)
    (hℓ : Complex.exp ℓ = σ γ) (hℓ0 : ℓ ≠ 0) :
    0.9 / ((Module.finrank ℚ K : ℝ) ^ 3 * (1 + Real.log (Module.finrank ℚ K)) ^ 2) ≤
      ‖vec T γ ℓ.im‖ ^ 2 := by
  have hγ : γ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hℓ
    exact Complex.exp_ne_zero _ hℓ
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set L := 1 + Real.log D with hL
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hD1; linarith
  set a := ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) ^ 2 with ha
  set f := ∑ v : T, Real.log (v.1.val γ) ^ 2 with hf
  have ha0 : 0 ≤ a := sum_nonneg fun v _ ↦ by positivity
  have hf0 : 0 ≤ f := sum_nonneg fun v _ ↦ by positivity
  have hmult : ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) = D := by
    rw [hD]
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
  
  have hCS : ∀ x : NumberField.InfinitePlace K → ℝ,
      (∑ v : NumberField.InfinitePlace K, v.mult * x v) ^ 2 ≤
        D * ∑ v : NumberField.InfinitePlace K, v.mult * x v ^ 2 := by
    intro x
    rw [← hmult]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ ↦ Nat.cast_nonneg _)
      (fun v _ ↦ by positivity) (fun v _ ↦ le_of_eq (by ring))
  rw [norm_vec_sq, ← ha, ← hf]
  classical
  by_cases hroot : ∃ n, 0 < n ∧ γ ^ n = 1
  · 
    obtain ⟨n, hn, hx⟩ := hroot
    have h1 := MahlerBound.pi_le_of_root_of_unity σ γ ℓ hℓ hℓ0 hn hx
    rw [← hD, ← hL] at h1
    have hre : ℓ.re = 0 := by
      have h2 : ‖σ γ‖ = 1 := by
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp ?_
        rw [← norm_pow, ← map_pow, hx, map_one, norm_one]
      rw [← hℓ, Complex.norm_exp] at h2
      exact (Real.exp_eq_one_iff _).mp h2
    have hn2 : ‖ℓ‖ ^ 2 = ℓ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]
      ring
    have h3 : 9 ≤ (D * L) ^ 2 * ℓ.im ^ 2 := by
      rw [← hn2, ← mul_pow]
      have : 3 ≤ D * L * ‖ℓ‖ := by linarith [Real.pi_gt_three]
      nlinarith
    have h4 : 9 ≤ D ^ 3 * L ^ 2 * ℓ.im ^ 2 := by
      have e : D ^ 3 * L ^ 2 * ℓ.im ^ 2 = D * ((D * L) ^ 2 * ℓ.im ^ 2) := by ring
      rw [e]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h5 : 0 ≤ (a + f) * (D ^ 3 * L ^ 2) := by positivity
    linarith
  · push Not at hroot
    by_cases hunit : ∀ v : T, Real.log (v.1.val γ) = 0
    · 
      have h1 := MahlerBound.need_le_logHeight γ hγ fun n hn ↦ hroot n hn
      rw [MahlerBound.need, ← hD, ← hL] at h1
      have h2 := placeSum_abs_log hγ
      rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp] at h2
      simp only [hunit, abs_zero, sum_const_zero, add_zero] at h2
      have h3 := hCS fun v ↦ |Real.log (v.val γ)|
      rw [h2] at h3
      simp only [sq_abs] at h3
      rw [← ha] at h3
      have h4 : 1 ≤ 1.5 * D * L * logHeight₁ γ := by
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      have h5 : 1 ≤ 2.25 * (D ^ 2 * L ^ 2) * logHeight₁ γ ^ 2 := by
        have e : 2.25 * (D ^ 2 * L ^ 2) * logHeight₁ γ ^ 2 = (1.5 * D * L * logHeight₁ γ) ^ 2 := by
          ring
        rw [e]
        exact one_le_pow₀ h4
      rw [div_le_iff₀ (by positivity)]
      have h6 : D ^ 2 * L ^ 2 * (2 * logHeight₁ γ) ^ 2 ≤ D ^ 2 * L ^ 2 * (D * a) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 0 ≤ (f + ℓ.im ^ 2 / 4) * (D ^ 3 * L ^ 2) := by positivity
      nlinarith
    · 
      push Not at hunit
      obtain ⟨v₀, hv₀⟩ := hunit
      have hl2 := Real.log_two_gt_d9
      have hbig : 0.48 ≤ Real.log (v₀.1.val γ) ^ 2 := by
        rw [← sq_abs]
        have := log_two_le v₀.1 hγ hv₀
        nlinarith
      have hv₀f : Real.log (v₀.1.val γ) ^ 2 ≤ f :=
        single_le_sum (f := fun v : T ↦ Real.log (v.1.val γ) ^ 2) (fun v _ ↦ sq_nonneg _)
          (mem_univ v₀)
      have hmain : 0.48 * (D + 1) ≤ D * (a + f) := by
        by_cases hone : ∃ v : T, v ≠ v₀ ∧ Real.log (v.1.val γ) ≠ 0
        · obtain ⟨v, hne, hv⟩ := hone
          have hbig' : 0.48 ≤ Real.log (v.1.val γ) ^ 2 := by
            rw [← sq_abs]
            have := log_two_le v.1 hγ hv
            nlinarith
          have h2 : Real.log (v.1.val γ) ^ 2 + Real.log (v₀.1.val γ) ^ 2 ≤ f := by
            rw [hf, ← sum_pair (f := fun w : T ↦ Real.log (w.1.val γ) ^ 2) hne]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ sq_nonneg _
          nlinarith
        · push Not at hone
          have h2 := placeSum_log hγ
          rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp,
            sum_eq_single (f := fun v : T ↦ Real.log (v.1.val γ)) v₀ (fun v _ hne ↦ hone v hne)
              (fun h ↦ absurd (mem_univ _) h)] at h2
          have h3 := hCS fun v ↦ Real.log (v.val γ)
          rw [← ha] at h3
          have h4 : (∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ)) ^ 2 =
              Real.log (v₀.1.val γ) ^ 2 := by
            have : ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) =
                -Real.log (v₀.1.val γ) := by linarith
            rw [this, neg_sq]
          rw [h4] at h3
          nlinarith
      rw [div_le_iff₀ (by positivity)]
      have h5 : D ≤ D ^ 2 * L ^ 2 := by nlinarith [mul_self_nonneg (L - 1)]
      have h6 : 0.96 ≤ (a + f) * (D ^ 3 * L ^ 2) := by
        have e : (a + f) * (D ^ 3 * L ^ 2) = D * (a + f) * (D ^ 2 * L ^ 2) := by ring
        rw [e]
        have h7 : 1 ≤ D ^ 2 * L ^ 2 := hD1.trans h5
        nlinarith
      have h7 : 0 ≤ ℓ.im ^ 2 / 4 * (D ^ 3 * L ^ 2) := by positivity
      linarith

end Matveev.LogSpace
end

/- Matveev.Params -/
section
open Real Finset

namespace Matveev

structure MData where
  n : ℕ
  κ : ℕ
  D : ℝ
  N : ℕ
  B : ℝ
  Ω : ℝ

namespace MData

variable (P : MData)

structure Valid : Prop where
  hn : 2 ≤ P.n
  hκ : P.κ = 1 ∨ P.κ = 2
  hD : 1 ≤ P.D
  hN : 1 ≤ P.N
  hB : 1 ≤ P.B
  hΩ : 0 < P.Ω
  h51 : 1 < P.Ω * xi0 P.n P.κ * (P.D / P.N) * log (exp (4 + P.n) * P.D)
  h63 : 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 + 2 * log P.D ≤ W0 P.B P.D
  h62 : 1.98 * Cn P.n P.κ * C0 P.n P.D * P.D / (P.n * xi0 (P.n - 1) P.κ) ≤ P.B

noncomputable def eta : ℝ := etaP P.n P.κ
noncomputable def xi : ℝ := xiP P.n P.κ
noncomputable def e0 : ℝ := eps0 P.n P.κ
noncomputable def e1 : ℝ := eps1 P.n P.κ
noncomputable def e2 : ℝ := eps2 P.n

noncomputable def C0N : ℝ :=
  log (exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.N * P.D ^ 2 * log (exp 1 * P.D))

noncomputable def W0N : ℝ := log (1.5 * exp 1 * P.B * P.N * P.D * log (exp 1 * P.D))

noncomputable def gam : ℝ := C0 P.n P.D * W0 P.B P.D * P.N / (P.C0N * P.W0N)

noncomputable def om : ℝ := P.gam / P.N * P.D * P.Ω

noncomputable def G : ℝ := P.C0N * P.W0N * P.xi * P.om

noncomputable def mu : ℝ := P.C0N * P.xi * P.om

noncomputable def c1 : ℝ := 2 * ((P.n : ℝ) + 1) * (1 + P.e0)

noncomputable def Sarg : ℝ := 0.5 * exp (-3) * (P.n : ℝ) ^ 2 * P.xi * P.N * P.D * log (exp 1 * P.D)

noncomputable def S : ℕ := ⌈logb 2 P.Sarg⌉₊

noncomputable def M0 : ℕ := ⌊P.mu⌋₊

noncomputable def T (s : ℕ) : ℕ := ⌊P.mu / P.c1⌋₊ / 2 ^ s

noncomputable def M (s : ℕ) : ℤ := P.M0 - ((P.n : ℤ) + 1) * ∑ t ∈ range s, (P.T t : ℤ)

noncomputable def Mnu (s ν : ℕ) : ℤ := P.M s - ν * P.T s

noncomputable def X (s : ℕ) : ℕ := ⌈2 * P.D * P.G / ((P.T s : ℝ) + 1)⌉₊

noncomputable def Xset (s ν : ℕ) : Finset ℤ :=
  if ν = 0 then
    (if s = 0 then Icc (-(P.X 0 : ℤ)) (P.X 0)
      else (Icc (-(P.X s : ℤ)) ((P.X s : ℤ) - 1)).image fun k ↦ 2 * k + 1)
  else Icc (-(2 ^ ν * (P.X s : ℤ))) (2 ^ ν * (P.X s : ℤ))

noncomputable def L : ℝ := P.mu / P.c1

noncomputable def L0 : ℕ := ⌊P.W0N * P.xi * P.om⌋₊

noncomputable def H : ℕ := ⌊0.96 * log (1.5 * P.B * P.N * P.D * log (exp 1 * P.D))⌋₊

noncomputable def R (s ν : ℕ) : ℝ := 2 ^ s * P.eta * (P.Xset s ν).card * ((P.T s : ℝ) + 1) / P.L

variable {P}

lemma Valid.n_ge (hP : P.Valid) : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.hn

lemma Valid.N_ge (hP : P.Valid) : (1 : ℝ) ≤ P.N := by exact_mod_cast hP.hN

lemma Valid.logD (hP : P.Valid) : 0 ≤ log P.D := log_nonneg hP.hD

lemma Valid.logN (hP : P.Valid) : 0 ≤ log (P.N : ℝ) := log_nonneg hP.N_ge

lemma Valid.logn (hP : P.Valid) : 0 ≤ log (P.n : ℝ) := log_nonneg (by linarith [hP.n_ge])

lemma Valid.logeD (hP : P.Valid) : 1 ≤ log (exp 1 * P.D) := by
  rw [log_mul (exp_pos 1).ne' (by linarith [hP.hD]), log_exp]; linarith [hP.logD]

lemma Valid.C0_ge (hP : P.Valid) : 4.4 * (P.n : ℝ) + 7 + 2 * log P.D ≤ C0 P.n P.D := by
  rw [C0_eq P.n (by have := hP.hn; omega) hP.hD]
  have := hP.logn
  have := log_nonneg (show (1 : ℝ) ≤ 1 + log P.D by linarith [hP.logD])
  linarith

lemma Valid.W0_ge (hP : P.Valid) : 2.25 * (P.n : ℝ) + 13 ≤ W0 P.B P.D := by
  have := hP.h63; have := hP.logn; have := hP.logD; linarith

lemma Valid.xi_pos (hP : P.Valid) : 0 < P.xi := xiP_pos _ _ (by have := hP.hn; omega)

lemma Valid.e0_pos (hP : P.Valid) : 0 < P.e0 := eps0_pos _ _ (by have := hP.hn; omega)

lemma Valid.e1_pos (hP : P.Valid) : 0 < P.e1 := eps1_pos _ _ (by have := hP.hn; omega) hP.hκ

lemma Valid.e2_pos (hP : P.Valid) : 0 < P.e2 := eps2_pos _ (by have := hP.hn; omega)

lemma Valid.c1_pos (hP : P.Valid) : 0 < P.c1 := by
  have := hP.e0_pos; have := hP.n_ge; unfold c1; positivity

lemma Valid.C0N_eq (hP : P.Valid) : P.C0N = C0 P.n P.D + log P.N := by
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have hL := hP.logeD
  have hin : 0 < exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.D ^ 2 * log (exp 1 * P.D) := by
    have := rpow_pos_of_pos hn0 (5.5 : ℝ); have := exp_pos (4.4 * (P.n : ℝ) + 7); positivity
  have e : exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.N * P.D ^ 2 * log (exp 1 * P.D) =
      exp (4.4 * P.n + 7) * (P.n : ℝ) ^ (5.5 : ℝ) * P.D ^ 2 * log (exp 1 * P.D) * P.N := by ring
  rw [C0N, e, log_mul hin.ne' (by linarith [hP.N_ge]), C0]

lemma Valid.W0N_eq (hP : P.Valid) : P.W0N = W0 P.B P.D + log P.N := by
  have hin := W0_inner_pos (by linarith [hP.hB]) hP.hD
  have e : 1.5 * exp 1 * P.B * P.N * P.D * log (exp 1 * P.D) =
      1.5 * exp 1 * P.B * P.D * log (exp 1 * P.D) * P.N := by ring
  rw [W0N, e, log_mul hin.ne' (by linarith [hP.N_ge]), W0]

lemma Valid.C0_le (hP : P.Valid) : C0 P.n P.D ≤ P.C0N := by
  rw [hP.C0N_eq]; linarith [hP.logN]

lemma Valid.W0_le (hP : P.Valid) : W0 P.B P.D ≤ P.W0N := by
  rw [hP.W0N_eq]; linarith [hP.logN]

lemma Valid.C0_pos (hP : P.Valid) : 0 < C0 P.n P.D := by
  have := hP.C0_ge; have := hP.logD; have := hP.n_ge; linarith

lemma Valid.W0_pos (hP : P.Valid) : 0 < W0 P.B P.D := by
  have := hP.W0_ge; have := hP.n_ge; linarith

lemma Valid.C0N_pos (hP : P.Valid) : 0 < P.C0N := lt_of_lt_of_le hP.C0_pos hP.C0_le

lemma Valid.W0N_pos (hP : P.Valid) : 0 < P.W0N := lt_of_lt_of_le hP.W0_pos hP.W0_le

lemma Valid.gam_le (hP : P.Valid) : P.gam ≤ P.N := by
  have h1 := hP.C0_le; have h2 := hP.W0_le
  have := hP.C0_pos; have := hP.W0_pos; have hN := hP.N_ge
  have hp : 0 < P.C0N * P.W0N := mul_pos hP.C0N_pos hP.W0N_pos
  rw [gam, div_le_iff₀ hp]
  have : C0 P.n P.D * W0 P.B P.D ≤ P.C0N * P.W0N := mul_le_mul h1 h2 (by linarith) (by linarith)
  nlinarith

lemma Valid.one_le_gam (hP : P.Valid) : 1 ≤ P.gam := by
  have ha : 2 ≤ C0 P.n P.D := by have := hP.C0_ge; have := hP.logD; have := hP.n_ge; linarith
  have hb : 2 ≤ W0 P.B P.D := by have := hP.W0_ge; have := hP.n_ge; linarith
  have ht := hP.logN
  set a := C0 P.n P.D
  set b := W0 P.B P.D
  set t := log (P.N : ℝ) with htdef
  have hp : 0 < P.C0N * P.W0N := mul_pos hP.C0N_pos hP.W0N_pos
  rw [gam, le_div_iff₀ hp, one_mul, hP.C0N_eq, hP.W0N_eq]
  have h1 : a + t ≤ a * (1 + t / 2) := by nlinarith
  have h2 : b + t ≤ b * (1 + t / 2) := by nlinarith
  have h3 : (1 + t / 2) ^ 2 ≤ P.N := by
    have h := add_one_le_exp (t / 2)
    have e : exp (t / 2) ^ 2 = P.N := by
      rw [← exp_nat_mul, htdef]; push_cast
      rw [show (2 : ℝ) * (log P.N / 2) = log P.N by ring, exp_log (by linarith [hP.N_ge])]
    rw [← e]; gcongr; linarith
  calc (a + t) * (b + t) ≤ (a * (1 + t / 2)) * (b * (1 + t / 2)) :=
        mul_le_mul h1 h2 (by linarith) (by nlinarith)
    _ = a * b * (1 + t / 2) ^ 2 := by ring
    _ ≤ a * b * P.N := by gcongr

lemma Valid.om_pos (hP : P.Valid) : 0 < P.om := by
  have := hP.one_le_gam; have := hP.N_ge; have := hP.hD; have := hP.hΩ
  unfold om; positivity

lemma Valid.mu_pos (hP : P.Valid) : 0 < P.mu := by
  have := hP.C0N_pos; have := hP.xi_pos; have := hP.om_pos; unfold mu; positivity

lemma Valid.G_pos (hP : P.Valid) : 0 < P.G := by
  have := hP.C0N_pos; have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos
  unfold G; positivity

lemma Valid.G_eq (hP : P.Valid) : P.G = C0 P.n P.D * W0 P.B P.D * P.xi * P.D * P.Ω := by
  have := hP.C0N_pos.ne'; have := hP.W0N_pos.ne'
  have : (P.N : ℝ) ≠ 0 := by linarith [hP.N_ge]
  unfold G om gam
  field_simp

lemma Valid.e1_mul_xi (hP : P.Valid) : P.e1 * P.xi = xi0 P.n P.κ / 2 := by
  have : xiP P.n P.κ ≠ 0 := hP.xi_pos.ne'
  unfold e1 xi eps1; field_simp

lemma Valid.one_le_e1_mul (hP : P.Valid) {W : ℝ}
    (hW : 2 * (4 + (P.n : ℝ) + log P.D) ≤ W) : 1 ≤ P.e1 * P.xi * P.om * W := by
  have h51 := hP.h51
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have hlam : log (exp (4 + P.n) * P.D) = 4 + P.n + log P.D := by
    rw [log_mul (exp_pos _).ne' hD0.ne', log_exp]
  rw [hlam] at h51
  have hl0 : 0 < 4 + (P.n : ℝ) + log P.D := by have := hP.logD; have := hP.n_ge; linarith
  have hN0 : (0 : ℝ) < P.N := by linarith [hP.N_ge]
  have hg := hP.one_le_gam
  have e : P.e1 * P.xi * P.om * W =
      (P.Ω * xi0 P.n P.κ * (P.D / P.N)) * (P.gam * W / 2) := by
    rw [hP.e1_mul_xi]; unfold om; field_simp
  rw [e]
  have hA : 0 ≤ P.Ω * xi0 P.n P.κ * (P.D / P.N) := by
    have := hP.hΩ; have := xi0_pos P.n P.κ hP.hκ; positivity
  have hB : 4 + (P.n : ℝ) + log P.D ≤ P.gam * W / 2 := by nlinarith
  exact (h51.trans_le (mul_le_mul_of_nonneg_left hB hA)).le

lemma Valid.one_le_e1_C0N (hP : P.Valid) : 1 ≤ P.e1 * P.xi * P.om * P.C0N := by
  refine hP.one_le_e1_mul ?_
  have := hP.C0_ge; have := hP.C0_le; have := hP.n_ge; linarith

lemma Valid.one_le_e1_W0N (hP : P.Valid) : 1 ≤ P.e1 * P.xi * P.om * P.W0N := by
  refine hP.one_le_e1_mul ?_
  have := hP.h63; have := hP.W0_le; have := hP.n_ge; have := hP.logn; linarith

lemma Valid.half_C0N_lt (hP : P.Valid) : P.C0N / 2 < P.W0N := by
  rw [hP.C0N_eq, hP.W0N_eq, C0_eq P.n (by have := hP.hn; omega) hP.hD]
  have h63 := hP.h63
  have hN := hP.logN
  have hlD := hP.logD
  have hl1 : log (1 + log P.D) ≤ log P.D := by
    have := log_le_sub_one_of_pos (show 0 < 1 + log P.D by linarith); linarith
  
  have hn0 : (0 : ℝ) < P.n := by linarith [hP.n_ge]
  have hln : log (P.n : ℝ) ≤ P.n / 25 + 3 := by
    have h25 : log (25 : ℝ) < 4 := by
      rw [log_lt_iff_lt_exp (by norm_num)]
      have : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      have h1 : (2.7 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
      norm_num at h1; linarith
    have e : (P.n : ℝ) = 25 * (P.n / 25) := by ring
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < P.n / 25 by positivity)
    rw [e, log_mul (by norm_num) (by positivity)]
    linarith
  linarith

lemma Valid.one_le_c1_W0N_e2 (hP : P.Valid) : 1 ≤ 2 * P.c1 * P.W0N * P.e2 := by
  have hW : 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 ≤ P.W0N := by
    have := hP.h63; have := hP.W0_le; have := hP.logD; linarith
  have hn := hP.n_ge
  have hQ : 0 < 2.25 * (P.n : ℝ) + 1.5 * log P.n + 13 := by have := hP.logn; linarith
  have hc : 2 * ((P.n : ℝ) + 1) ≤ P.c1 := by
    have := hP.e0_pos; unfold c1; nlinarith
  have he2 : P.e2 * (4 * ((P.n : ℝ) + 1) * (2.25 * P.n + 1.5 * log P.n + 13)) = 1 := by
    unfold e2 eps2; field_simp
  have h20 := hP.e2_pos
  have := hP.c1_pos
  calc (1 : ℝ) = P.e2 * (4 * ((P.n : ℝ) + 1) * (2.25 * P.n + 1.5 * log P.n + 13)) := he2.symm
    _ = 2 * (2 * ((P.n : ℝ) + 1)) * (2.25 * P.n + 1.5 * log P.n + 13) * P.e2 := by ring
    _ ≤ 2 * P.c1 * P.W0N * P.e2 := by gcongr

lemma Valid.c1_le_mu (hP : P.Valid) : P.c1 ≤ P.mu := by
  have h1 := hP.one_le_e1_C0N
  have hd := eps1_decay P.n P.κ hP.hn hP.hκ
  have he0 := eps0_le P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have h10 := hP.e1_pos
  have hmu := hP.mu_pos
  have hc1e : P.c1 * P.e1 ≤ 1 := by
    have : ((P.n : ℝ) + 1) * P.e1 ≤ 0.012 := by
      have hp : 1 ≤ (P.n : ℝ) * (P.n + 3) := by nlinarith
      have : ((P.n : ℝ) + 1) * P.e1 * 1 ≤ ((P.n : ℝ) + 1) * P.e1 * ((P.n : ℝ) * (P.n + 3)) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      unfold e1 at this ⊢; nlinarith
    unfold c1
    have : (0 : ℝ) < 1 + P.e0 := by linarith [hP.e0_pos]
    unfold e0 at *
    nlinarith
  have e : P.e1 * P.xi * P.om * P.C0N = P.e1 * P.mu := by unfold mu; ring
  rw [e] at h1
  nlinarith [hP.c1_pos]

lemma M_succ (s : ℕ) : P.M (s + 1) = P.M s - ((P.n : ℤ) + 1) * P.T s := by
  unfold M; rw [sum_range_succ]; ring

lemma M_zero : P.M 0 = P.M0 := by simp [M]

lemma T_eq (s : ℕ) : P.T s = ⌊((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1⌋₊ := by
  have e : ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 = P.mu / P.c1 / ((2 ^ s : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, Nat.floor_div_natCast]; rfl

lemma Valid.T_le (hP : P.Valid) (s : ℕ) : (P.T s : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 := by
  rw [T_eq]
  exact Nat.floor_le (by have := hP.mu_pos; have := hP.c1_pos; positivity)

lemma lt_T_add_one (s : ℕ) : ((2 : ℝ) ^ s)⁻¹ * P.mu / P.c1 < P.T s + 1 := by
  rw [T_eq]; exact Nat.lt_floor_add_one _

lemma sum_div_two_pow_add_one_le (s : ℕ) :
    ∀ m : ℕ, 1 ≤ m → ∑ t ∈ range (s + 1), m / 2 ^ t + 1 ≤ 2 * m := by
  induction s with
  | zero => intro m hm; simp; omega
  | succ s ih =>
    intro m hm
    rw [sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have e : ∑ t ∈ range (s + 1), m / 2 ^ (t + 1) = ∑ t ∈ range (s + 1), m / 2 / 2 ^ t := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [e]
    rcases Nat.lt_or_ge (m / 2) 1 with h | h
    · have h0 : m / 2 = 0 := by omega
      simp only [h0, Nat.zero_div, sum_const_zero]; omega
    · have := ih (m / 2) h
      omega

theorem Valid.Mnu_ge (hP : P.Valid) (s : ℕ) :
    P.e0 * P.mu / (1 + P.e0) + P.n ≤ (P.Mnu s P.n : ℝ) := by
  have hmu := hP.c1_le_mu
  have hc1 := hP.c1_pos
  have he0 := hP.e0_pos
  set m := ⌊P.mu / P.c1⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hc1]; linarith)
  have hsum : (∑ t ∈ range (s + 1), (P.T t : ℝ)) + 1 ≤ 2 * m := by
    have : (∑ t ∈ range (s + 1), P.T t) + 1 ≤ 2 * m := sum_div_two_pow_add_one_le s m hm1
    exact_mod_cast this
  have hmle : (m : ℝ) ≤ P.mu / P.c1 := Nat.floor_le (by have := hP.mu_pos; positivity)
  have hM0 : P.mu - 1 ≤ (P.M0 : ℝ) := by
    have := Nat.lt_floor_add_one P.mu; unfold M0; linarith
  have hMnu : (P.Mnu s P.n : ℝ) =
      P.M0 - ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ) + P.T s := by
    unfold Mnu M; push_cast; rw [sum_range_succ]; ring
  have hc1eq : ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1)) = P.mu / (1 + P.e0) := by
    unfold c1; field_simp
  have he0eq : P.e0 * P.mu / (1 + P.e0) = P.mu - P.mu / (1 + P.e0) := by
    field_simp; ring
  have hT0 : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  have hn1 : (0 : ℝ) ≤ P.n + 1 := by positivity
  have h1 : ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ) ≤
      P.mu / (1 + P.e0) - ((P.n : ℝ) + 1) := by
    calc ((P.n : ℝ) + 1) * ∑ t ∈ range (s + 1), (P.T t : ℝ)
        ≤ ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hn1
      _ = ((P.n : ℝ) + 1) * (2 * (P.mu / P.c1)) - ((P.n : ℝ) + 1) := by ring
      _ = _ := by rw [hc1eq]
  rw [hMnu, he0eq]
  linarith

lemma Mnu_anti (s : ℕ) {ν ν' : ℕ} (h : ν ≤ ν') : P.Mnu s ν' ≤ P.Mnu s ν := by
  unfold Mnu
  have : (ν : ℤ) * P.T s ≤ ν' * P.T s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
  linarith

lemma X_mul_ge (s : ℕ) : 2 * P.D * P.G ≤ P.X s * ((P.T s : ℝ) + 1) := by
  have hT : (0 : ℝ) < P.T s + 1 := by positivity
  have h := Nat.le_ceil (2 * P.D * P.G / ((P.T s : ℝ) + 1))
  rw [div_le_iff₀ hT] at h
  exact h

lemma Valid.X_mul_le (hP : P.Valid) (s : ℕ) :
    P.X s * ((P.T s : ℝ) + 1) ≤ 2 * P.D * P.G + P.T s + 1 := by
  have hT : (0 : ℝ) < P.T s + 1 := by positivity
  have h0 : 0 ≤ 2 * P.D * P.G / ((P.T s : ℝ) + 1) := by
    have := hP.G_pos; have := hP.hD; positivity
  have h := Nat.ceil_lt_add_one h0
  have : (P.X s : ℝ) * ((P.T s : ℝ) + 1) ≤
      (2 * P.D * P.G / ((P.T s : ℝ) + 1) + 1) * ((P.T s : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h.le hT.le
  rw [add_mul, div_mul_cancel₀ _ hT.ne'] at this
  linarith

lemma card_Xset (s ν : ℕ) :
    ((P.Xset s ν).card : ℝ) =
      if ν = 0 then (if s = 0 then 2 * (P.X 0 : ℝ) + 1 else 2 * P.X s)
      else 2 ^ (ν + 1) * (P.X s : ℝ) + 1 := by
  unfold Xset
  split_ifs with h1 h2
  · subst h2; rw [Int.card_Icc]
    have : (P.X 0 : ℤ) + 1 - -(P.X 0 : ℤ) = ((2 * P.X 0 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  · rw [card_image_of_injective _ (fun a b h ↦ by simpa using h), Int.card_Icc]
    have : (P.X s : ℤ) - 1 + 1 - -(P.X s : ℤ) = ((2 * P.X s : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring
  · rw [Int.card_Icc]
    have : 2 ^ ν * (P.X s : ℤ) + 1 - -(2 ^ ν * (P.X s : ℤ)) =
        ((2 ^ (ν + 1) * P.X s + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, Int.toNat_natCast]; push_cast; ring

theorem Valid.eq115 (hP : P.Valid) (s ν : ℕ) :
    2 ^ (ν + 2) * P.D * P.G ≤ (P.Xset s ν).card * ((P.T s : ℝ) + 1) ∧
      (P.Xset s ν).card * ((P.T s : ℝ) + 1) ≤ 2 ^ ν * (4 * P.D * P.G + 3 * P.T s + 3) := by
  have hge := X_mul_ge (P := P) s
  have hle := hP.X_mul_le s
  have h0 := X_mul_ge (P := P) 0
  have h0' := hP.X_mul_le 0
  have hT : (0 : ℝ) ≤ P.T s := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ P.T 0 := Nat.cast_nonneg _
  rw [card_Xset]
  split_ifs with h1 h2
  · subst h1; subst h2
    norm_num
    constructor <;> nlinarith
  · subst h1
    norm_num
    constructor <;> nlinarith
  · have hp : (1 : ℝ) ≤ 2 ^ ν := one_le_pow₀ (by norm_num)
    have h2ν : (0 : ℝ) ≤ 2 ^ ν := by positivity
    have k1 := mul_le_mul_of_nonneg_left hge h2ν
    have k2 := mul_le_mul_of_nonneg_left hle h2ν
    have k3 : (P.T s : ℝ) + 1 ≤ 2 ^ ν * ((P.T s : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) hp
    rw [pow_succ, pow_succ]
    constructor <;> nlinarith

lemma Valid.Sarg_ge (hP : P.Valid) : 1 ≤ P.Sarg := by
  have hx := xiP_ge_1e5 P.n P.κ hP.hn hP.hκ
  have hn := hP.n_ge
  have hN := hP.N_ge
  have hD := hP.hD
  have hL := hP.logeD
  have h3 : exp 3 ≤ 20.1 := by
    have e : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [e]
    have h : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
    linarith [show (2.7182818286 : ℝ) ^ 3 ≤ 20.1 by norm_num]
  have hm : exp (-3) * exp 3 = 1 := by rw [← exp_add]; norm_num
  have he : 0.049 ≤ exp (-3) := by nlinarith [exp_pos (-3), exp_pos 3]
  have h1 : 1 ≤ 0.5 * exp (-3) * P.xi := by unfold xi; nlinarith
  have hq : 1 ≤ (P.n : ℝ) ^ 2 * P.N * P.D * log (exp 1 * P.D) := by
    have : (1 : ℝ) ≤ (P.n : ℝ) ^ 2 := by nlinarith
    have a1 := one_le_mul_of_one_le_of_one_le this hN
    have a2 := one_le_mul_of_one_le_of_one_le a1 hD
    exact one_le_mul_of_one_le_of_one_le a2 hL
  have e : P.Sarg = (0.5 * exp (-3) * P.xi) * ((P.n : ℝ) ^ 2 * P.N * P.D * log (exp 1 * P.D)) := by
    unfold Sarg; ring
  rw [e]
  exact one_le_mul_of_one_le_of_one_le h1 hq

lemma le_two_pow_S (hP : P.Valid) : P.Sarg ≤ 2 ^ P.S := by
  have hx : 0 < P.Sarg := lt_of_lt_of_le one_pos hP.Sarg_ge
  calc P.Sarg = (2 : ℝ) ^ (logb 2 P.Sarg) := (rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ ((P.S : ℕ) : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = 2 ^ P.S := rpow_natCast 2 P.S

lemma two_pow_S_lt (hP : P.Valid) : (2 : ℝ) ^ P.S < 2 * P.Sarg := by
  have hx1 := hP.Sarg_ge
  have hx : 0 < P.Sarg := lt_of_lt_of_le one_pos hx1
  have hl : 0 ≤ logb 2 P.Sarg := logb_nonneg (by norm_num) hx1
  calc (2 : ℝ) ^ P.S = (2 : ℝ) ^ ((P.S : ℕ) : ℝ) := (rpow_natCast 2 P.S).symm
    _ < (2 : ℝ) ^ (logb 2 P.Sarg + 1) :=
        rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hl)
    _ = 2 * P.Sarg := by
        rw [rpow_add (by norm_num), rpow_logb (by norm_num) (by norm_num) hx, rpow_one]; ring

end MData

end Matveev
end

/- Matveev.ZeroDer -/
section
open MvPolynomial Finset

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

noncomputable def der (w : ℂ × (ι → ℂ)) : Derivation ℂ (R ι) (R ι) :=
  w.1 • pderiv none + ∑ j, (C (w.2 j) * X (some j)) • pderiv (some j)

lemma der_apply (w : ℂ × (ι → ℂ)) (f : R ι) :
    der w f = w.1 • pderiv none f + ∑ j, C (w.2 j) * X (some j) * pderiv (some j) f := by
  classical
  have h : ∀ s : Finset ι, (∑ j ∈ s, (C (w.2 j) * X (some j)) • pderiv (some j) :
      Derivation ℂ (R ι) (R ι)) f = ∑ j ∈ s, C (w.2 j) * X (some j) * pderiv (some j) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => rw [sum_insert hj, sum_insert hj, add_apply, ih]; rfl
  rw [der, add_apply, smul_apply, h]

@[simp] lemma der_X_none (w : ℂ × (ι → ℂ)) : der w (X none) = C w.1 := by
  classical
  rw [der_apply, pderiv_X_self, sum_eq_zero fun j _ ↦ by
    rw [pderiv_X_of_ne (by simp), mul_zero], add_zero, MvPolynomial.smul_eq_C_mul, mul_one]

@[simp] lemma der_X_some (w : ℂ × (ι → ℂ)) (j : ι) : der w (X (some j)) = C (w.2 j) * X (some j) := by
  classical
  rw [der_apply, pderiv_X_of_ne (by simp), smul_zero, zero_add, sum_eq_single j]
  · rw [pderiv_X_self, mul_one]
  · intro k _ hk
    rw [pderiv_X_of_ne (by simpa using hk.symm), mul_zero]
  · intro h; exact absurd (mem_univ j) h

lemma der_tr (w : ℂ × (ι → ℂ)) (g : G ι) (f : R ι) : der w (tr g f) = tr g (der w f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [tr, MvPolynomial.algHom_C, derivation_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    have hi : der w (tr g (X i)) = tr g (der w (X i)) := by
      cases i with
      | none =>
        have h1 : tr g (X none) = X none + C (Multiplicative.toAdd g.1) := by rw [tr, aeval_X]; rfl
        have h2 : tr g (C w.1) = C w.1 := MvPolynomial.algHom_C (tr g) w.1
        rw [h1, map_add, der_X_none, derivation_C, add_zero, h2]
      | some j =>
        have h1 : tr g (X (some j)) = C (g.2 j : ℂ) * X (some j) := by rw [tr, aeval_X]; rfl
        have h2 : tr g (C (w.2 j)) = C (w.2 j) := MvPolynomial.algHom_C (tr g) (w.2 j)
        rw [h1, Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul, der_X_some, map_mul, h1, h2]
        ring
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, hi, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul]

lemma der_monomial (w : ℂ × (ι → ℂ)) (m : Option ι →₀ ℕ) (c : ℂ) :
    der w (monomial m c) = monomial (m - Finsupp.single none 1) (w.1 * c * m none) +
      monomial m (c * dot (ex m) w.2) := by
  classical
  rw [der_apply, pderiv_monomial, smul_monomial, smul_eq_mul, ← mul_assoc]
  congr 1
  have h : ∀ j, C (w.2 j) * X (some j) * pderiv (some j) (monomial m c) = monomial m (c * (m (some j) * w.2 j)) := by
    intro j
    rw [pderiv_monomial]
    rcases Nat.eq_zero_or_pos (m (some j)) with h0 | h0
    · simp [h0]
    · rw [X, C_mul_monomial, monomial_mul_monomial, mul_one, add_tsub_cancel_of_le
        (Finsupp.single_le_iff.mpr h0)]
      congr 1
      ring
  simp only [h]
  rw [← map_sum, ← mul_sum]
  congr 2

lemma der_mem_box (w : ℂ × (ι → ℂ)) {T : Option ι → ℕ} {f : R ι} (hf : f ∈ box T) : der w f ∈ box T := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hT := mem_box.mp hf m hm
  rw [der_monomial]
  refine Submodule.add_mem _ ?_ ?_
  · refine mem_box.mpr fun m' hm' i ↦ ?_
    have := Finset.mem_singleton.mp (support_monomial_subset hm')
    rw [this]
    exact (Nat.sub_le _ _).trans (hT i)
  · refine mem_box.mpr fun m' hm' i ↦ ?_
    have := Finset.mem_singleton.mp (support_monomial_subset hm')
    rw [this]
    exact hT i

lemma tr_mem_box (g : G ι) {T : Option ι → ℕ} {f : R ι} (hf : f ∈ box T) : tr g f ∈ box T := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hT := mem_box.mp hf m hm
  have hpow : ∀ (U : Option ι → ℕ) (p : R ι), p ∈ box U → ∀ k : ℕ, p ^ k ∈ box (k • U) := by
    intro U p hp k
    induction k with
    | zero =>
      rw [pow_zero, zero_smul]
      refine mem_box.mpr fun m hm i ↦ ?_
      have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := (1 : ℂ)) hm)
      simp [h0]
    | succ k ih =>
      rw [pow_succ, add_smul, one_smul]
      exact mul_mem_box ih hp
  have hone : (1 : R ι) ∈ box (0 : Option ι → ℕ) := by
    refine mem_box.mpr fun m hm i ↦ ?_
    have h0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := (1 : ℂ)) hm)
    simp [h0]
  have hX : ∀ i : Option ι, trX g i ∈ box (Pi.single i 1) := by
    intro i
    have hC : ∀ c : ℂ, (C c : R ι) ∈ box (Pi.single i 1) := fun c ↦ mem_box.mpr fun m hm k ↦ by
      have := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := c) hm)
      simp [this]
    have hXi : (X i : R ι) ∈ box (Pi.single i 1) := mem_box.mpr fun m hm k ↦ by
      rw [support_X] at hm
      rw [Finset.mem_singleton.mp hm]
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    cases i with
    | none => exact Submodule.add_mem _ hXi (hC _)
    | some j =>
      rw [trX, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ hXi
  have hprod : ∀ s : Finset (Option ι), ∏ i ∈ s, trX g i ^ m i ∈ box (∑ i ∈ s, m i • Pi.single i 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert i s his ih =>
      rw [prod_insert his, sum_insert his]
      exact mul_mem_box (hpow _ _ (hX i) _) ih
  have h1 : tr g (monomial m (f.coeff m)) = f.coeff m • ∏ i, trX g i ^ m i := by
    rw [tr, aeval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), MvPolynomial.smul_eq_C_mul]
    rfl
  rw [h1]
  refine Submodule.smul_mem _ _ (box_mono ?_ (hprod univ))
  intro k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true]
  exact hT k

def dirs (b : ι → ℤ) : Set (ℂ × (ι → ℂ)) := {w | dot b w.2 = 0}

noncomputable def op (b : ι → ℤ) (U : Submodule ℂ (R ι)) : Submodule ℂ (R ι) :=
  U ⊔ ⨆ w ∈ dirs b, U.map (der w).toLinearMap

lemma le_op (b : ι → ℤ) (U : Submodule ℂ (R ι)) : U ≤ op b U := le_sup_left

lemma der_mem_op {b : ι → ℤ} {U : Submodule ℂ (R ι)} {w : ℂ × (ι → ℂ)} (hw : w ∈ dirs b) {f : R ι}
    (hf : f ∈ U) : der w f ∈ op b U :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hw ⟨f, hf, rfl⟩))

lemma op_le {b : ι → ℤ} {U V : Submodule ℂ (R ι)} (h1 : U ≤ V) (h2 : ∀ w ∈ dirs b, ∀ f ∈ U, der w f ∈ V) :
    op b U ≤ V := by
  refine sup_le h1 (iSup₂_le fun w hw ↦ ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact h2 w hw f hf

noncomputable def sym (b : ι → ℤ) (p : Ideal (R ι)) : ℕ → Ideal (R ι)
  | 0 => p
  | M + 1 =>
    { add_mem' := fun ha hb ↦ ⟨add_mem ha.1 hb.1, fun w hw ↦ by
        rw [map_add]; exact add_mem (ha.2 w hw) (hb.2 w hw)⟩
      carrier := {g | g ∈ sym b p M ∧ ∀ w ∈ dirs b, der w g ∈ sym b p M}
      zero_mem' := ⟨zero_mem _, fun w _ ↦ by rw [map_zero]; exact zero_mem _⟩
      smul_mem' := fun c a ha ↦ ⟨Ideal.mul_mem_left _ _ ha.1, fun w hw ↦ by
        rw [smul_eq_mul, Derivation.leibniz]
        exact add_mem (Ideal.mul_mem_left _ _ (ha.2 w hw)) (Ideal.mul_mem_right _ _ ha.1)⟩ }

lemma mem_sym_succ {b : ι → ℤ} {p : Ideal (R ι)} {M : ℕ} {g : R ι} :
    g ∈ sym b p (M + 1) ↔ g ∈ sym b p M ∧ ∀ w ∈ dirs b, der w g ∈ sym b p M := Iff.rfl

lemma sym_le (b : ι → ℤ) (p : Ideal (R ι)) (M : ℕ) : sym b p M ≤ p := by
  induction M with
  | zero => exact le_rfl
  | succ M ih => exact fun g hg ↦ ih (mem_sym_succ.mp hg).1

lemma sym_anti (b : ι → ℤ) (p : Ideal (R ι)) {M N : ℕ} (h : M ≤ N) : sym b p N ≤ sym b p M := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => exact fun g hg ↦ ih (mem_sym_succ.mp hg).1

lemma le_sym {b : ι → ℤ} {p : Ideal (R ι)} (M : ℕ) : ∀ U : Submodule ℂ (R ι),
    (∀ f ∈ (op b)^[M] U, f ∈ p) → ∀ f ∈ U, f ∈ sym b p M := by
  induction M with
  | zero => exact fun U h f hf ↦ h f hf
  | succ M ih =>
    intro U h f hf
    have h1 := ih (op b U) (by rw [Function.iterate_succ_apply] at h; exact h)
    exact mem_sym_succ.mpr ⟨h1 f (le_op b U hf), fun w hw ↦ h1 _ (der_mem_op hw hf)⟩

lemma sym_saturated {b : ι → ℤ} {p : Ideal (R ι)} (hp : p.IsPrime) {s : R ι} (hs : s ∉ p) (M : ℕ) :
    ∀ g, s * g ∈ sym b p M → g ∈ sym b p M := by
  induction M with
  | zero => exact fun g hg ↦ (hp.mem_or_mem hg).resolve_left hs
  | succ M ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := mem_sym_succ.mp hg
    have h3 := ih g h1
    refine mem_sym_succ.mpr ⟨h3, fun w hw ↦ ih _ ?_⟩
    have h4 := h2 w hw
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h4
    have h5 : g * der w s ∈ sym b p M := Ideal.mul_mem_right _ _ h3
    have h6 := sub_mem h4 h5
    rwa [add_sub_cancel_right] at h6

lemma der_pow_mem (w : ℂ × (ι → ℂ)) (p : Ideal (R ι)) (n : ℕ) :
    ∀ g ∈ p ^ (n + 1), der w g ∈ p ^ n := by
  induction n with
  | zero => intro g _; rw [pow_zero, Ideal.one_eq_top]; trivial
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha c hc ↦ ?_) (fun a c ha hc ↦ ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ, mul_comm c]
      exact Ideal.mul_mem_mul (ih a ha) hc
    · rw [map_add]; exact add_mem ha hc

lemma pow_le_sym (b : ι → ℤ) (p : Ideal (R ι)) (M : ℕ) : p ^ (M + 1) ≤ sym b p M := by
  induction M with
  | zero => rw [zero_add, pow_one]; exact le_rfl
  | succ M ih =>
    intro g hg
    exact mem_sym_succ.mpr ⟨ih (Ideal.pow_le_pow_right (by omega) hg), fun w _ ↦ ih (der_pow_mem w p _ g hg)⟩

section Transversal

variable {κ : Type*} [Fintype κ] (y : κ → R ι)

noncomputable def rest' (w : ℂ × (ι → ℂ)) (A : MvPolynomial κ (R ι)) : R ι :=
  der w (eval y A) - ∑ j, der w (y j) * eval y (pderiv j A)

lemma rest'_add (w : ℂ × (ι → ℂ)) (A B : MvPolynomial κ (R ι)) :
    rest' y w (A + B) = rest' y w A + rest' y w B := by
  simp only [rest', map_add, mul_add, sum_add_distrib]
  ring

lemma rest'_mul_X (w : ℂ × (ι → ℂ)) (A : MvPolynomial κ (R ι)) (k : κ) :
    rest' y w (A * X k) = y k * rest' y w A := by
  classical
  have h : ∀ j, der w (y j) * eval y (pderiv j (A * X k)) =
      y k * (der w (y j) * eval y (pderiv j A)) + if j = k then der w (y k) * eval y A else 0 := by
    intro j
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hjk : j = k
    · subst hjk
      rw [pderiv_X_self, map_one, ite_eq_left rfl]
      ring
    · rw [pderiv_X_of_ne (Ne.symm hjk), map_zero, ite_eq_right hjk]
      ring
  unfold rest'
  rw [sum_congr rfl fun j _ ↦ h j, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ k), ← mul_sum, map_mul,
    eval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma rest'_monomial (w : ℂ × (ι → ℂ)) (n : ℕ) : ∀ (m : κ →₀ ℕ) (a : R ι), m.degree = n →
    rest' y w (monomial m a) = der w a * eval y (monomial m 1) := by
  classical
  induction n with
  | zero =>
    intro m a hm
    have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    subst hm0
    have h1 : (monomial 0 a : MvPolynomial κ (R ι)) = C a := rfl
    have h2 : (monomial 0 1 : MvPolynomial κ (R ι)) = C 1 := rfl
    rw [h1, h2, rest', eval_C, eval_C, mul_one, sum_eq_zero fun j _ ↦ by
      rw [pderiv_C, map_zero, mul_zero], sub_zero]
  | succ n ih =>
    intro m a hm
    have hne : m ≠ 0 := fun h ↦ by
      rw [h] at hm
      simp at hm
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne
    have hk1 : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    set m' := m - Finsupp.single k 1 with hm'
    have hmm : m = m' + Finsupp.single k 1 := (tsub_add_cancel_of_le hk1).symm
    have hdeg : m'.degree = n := by
      have : m.degree = m'.degree + 1 := by
        conv_lhs => rw [hmm]
        rw [map_add, Finsupp.degree_single]
      omega
    have hX : ∀ c : R ι, (monomial m c : MvPolynomial κ (R ι)) = monomial m' c * X k := fun c ↦ by
      rw [X, monomial_mul_monomial, mul_one, ← hmm]
    rw [hX, hX, rest'_mul_X, ih m' a hdeg, map_mul, eval_X]
    ring

lemma rest'_mem (w : ℂ × (ι → ℂ)) {p : Ideal (R ι)} (hy : ∀ j, y j ∈ p) {n : ℕ}
    {A : MvPolynomial κ (R ι)} (hA : A.IsHomogeneous n) : rest' y w A ∈ p ^ n := by
  classical
  have hsum : ∀ s : Finset (κ →₀ ℕ), rest' y w (∑ m ∈ s, monomial m (A.coeff m)) =
      ∑ m ∈ s, rest' y w (monomial m (A.coeff m)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [rest']
    | insert m s hm ih => rw [sum_insert hm, sum_insert hm, rest'_add, ih]
  rw [A.as_sum, hsum]
  refine sum_mem fun m hm ↦ ?_
  have hdeg : m.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp hm) (hA.coeff_eq_zero hne)
  rw [rest'_monomial y w n m _ hdeg]
  refine Ideal.mul_mem_left _ _ ?_
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  have h1 : ∏ j, y j ^ m j ∈ ∏ j : κ, p ^ m j := Ideal.prod_mem_prod fun j _ ↦ Ideal.pow_mem_pow (hy j) _
  rw [prod_pow_eq_pow_sum] at h1
  rw [Finsupp.degree_eq_sum] at hdeg
  rwa [hdeg] at h1

omit [Fintype ι] in
lemma eval_mem_pow {p : Ideal (R ι)} (hy : ∀ j, y j ∈ p) {n : ℕ} {A : MvPolynomial κ (R ι)}
    (hA : A.IsHomogeneous n) : eval y A ∈ p ^ n := by
  classical
  rw [A.as_sum, map_sum]
  refine sum_mem fun m hm ↦ ?_
  have hdeg : m.degree = n := by
    by_contra hne
    exact (mem_support_iff.mp hm) (hA.coeff_eq_zero hne)
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  refine Ideal.mul_mem_left _ _ ?_
  have h1 : ∏ j, y j ^ m j ∈ ∏ j : κ, p ^ m j := Ideal.prod_mem_prod fun j _ ↦ Ideal.pow_mem_pow (hy j) _
  rw [prod_pow_eq_pow_sum] at h1
  rw [Finsupp.degree_eq_sum] at hdeg
  rwa [hdeg] at h1

theorem coeff_mem {b : ι → ℤ} {p : Ideal (R ι)} (hp : p.IsPrime) (hy : ∀ j, y j ∈ p)
    (w : κ → ℂ × (ι → ℂ)) (hw : ∀ i, w i ∈ dirs b) (hne : ∀ i j, i ≠ j → der (w i) (y j) ∈ p)
    (heq : ∀ i, der (w i) (y i) ∉ p) (n : ℕ) : ∀ A : MvPolynomial κ (R ι), A.IsHomogeneous n →
      eval y A ∈ sym b p n → ∀ m, A.coeff m ∈ p := by
  classical
  induction n with
  | zero =>
    intro A hA hmem m
    by_cases hm : m = 0
    · subst hm
      have hC : A = C (A.coeff 0) := by
        exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hA.totalDegree_le)
      rw [hC, eval_C] at hmem
      exact hmem
    · rw [hA.coeff_eq_zero (fun h ↦ hm ((Finsupp.degree_eq_zero_iff m).mp h))]
      exact zero_mem _
  | succ n ih =>
    intro A hA hmem
    obtain ⟨-, h2⟩ := mem_sym_succ.mp hmem
    
    have key : ∀ i m, (pderiv i A).coeff m ∈ p := by
      intro i m
      set B : MvPolynomial κ (R ι) := ∑ j, C (der (w i) (y j)) * pderiv j A with hB
      have hBh : B.IsHomogeneous n := by
        refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
        have h3 := (isHomogeneous_C κ (der (w i) (y j))).mul (hA.pderiv (i := j))
        rwa [zero_add, Nat.add_sub_cancel] at h3
      have hBe : eval y B ∈ sym b p n := by
        have h3 := h2 (w i) (hw i)
        have h4 : der (w i) (eval y A) = rest' y (w i) A + eval y B := by
          rw [rest', hB, map_sum]
          simp only [map_mul, eval_C]
          ring
        rw [h4] at h3
        have h5 : rest' y (w i) A ∈ sym b p n := pow_le_sym b p n (rest'_mem y (w i) hy hA)
        have h6 := sub_mem h3 h5
        rwa [add_sub_cancel_left] at h6
      have h7 := ih B hBh hBe m
      rw [hB, coeff_sum] at h7
      simp only [coeff_C_mul] at h7
      rw [← add_sum_erase _ _ (mem_univ i)] at h7
      have h8 : ∑ j ∈ univ.erase i, der (w i) (y j) * (pderiv j A).coeff m ∈ p :=
        sum_mem fun j hj ↦ Ideal.mul_mem_right _ _ (hne i j (ne_of_mem_erase hj).symm)
      have h9 := sub_mem h7 h8
      rw [add_sub_cancel_right] at h9
      exact (hp.mem_or_mem h9).resolve_left (heq i)
    intro m
    by_cases hdeg : m.degree = n + 1
    · have hne0 : m ≠ 0 := fun h ↦ by
        rw [h] at hdeg
        simp at hdeg
      obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hne0
      have hk1 : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      have h3 := key k (m - Finsupp.single k 1)
      rw [coeff_pderiv, tsub_add_cancel_of_le hk1] at h3
      generalize (m - Finsupp.single k 1 : κ →₀ ℕ) k = u at h3
      have h4 : ((u : R ι) + 1) ∉ p := by
        intro hmem'
        have h5 : (C ((u : ℂ) + 1) : R ι) ∈ p := by
          rw [map_add, map_natCast, map_one]
          exact hmem'
        have h6 : IsUnit (C ((u : ℂ) + 1) : R ι) :=
          (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero u)).map C
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h5 h6)
      exact (hp.mem_or_mem h3).resolve_right h4
    · rw [hA.coeff_eq_zero hdeg]
      exact zero_mem _

end Transversal

end Matveev.Zero
end
