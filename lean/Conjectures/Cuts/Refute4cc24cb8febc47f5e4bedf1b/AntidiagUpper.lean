import Mathlib
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.Algebra
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.AbelPsi

namespace RefuteMatchingBudget
noncomputable section

open Finset MeasureTheory Set Filter

/-! ### Antidiagonal prime-pair sum and slice decomposition -/

def antidiagSum (p N j : ℕ) (η : ℝ) : ℝ :=
  ((p : ℝ) - 1) * ∑' q : ℕ × ℕ,
    if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then
      aReal N j η q.1 * aReal N j η q.2 *
        (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2
    else 0

def sliceSum (p N j : ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (k * p - 1), aReal N j η n * aReal N j η (k * p - n)

lemma sliceSum_nonneg {p N j : ℕ} {η : ℝ} (hη1 : η ≤ 1 / 16) (k : ℕ) :
    0 ≤ sliceSum p N j η k :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)

lemma sliceSum_zero (p N j : ℕ) (η : ℝ) : sliceSum p N j η 0 = 0 := by
  unfold sliceSum
  simp

private lemma sinc_sq_le_one (x : ℝ) : (Real.sinc x) ^ 2 ≤ 1 := by
  have h1 : |Real.sinc x| ≤ 1 := Real.abs_sinc_le_one x
  rw [← sq_abs]
  nlinarith [abs_nonneg (Real.sinc x)]

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  linarith

private lemma exp_neg_42_lt : Real.exp (-42) < 1 / (10 : ℝ) ^ 18 := by
  have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h4 : (54598 / 1000 : ℝ) < Real.exp 4 := by
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    have h1' : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hpow : (27182818 / 10000000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1' (by norm_num) (by norm_num)
    have hnum : (54598 / 1000 : ℝ) < (27182818 / 10000000 : ℝ) ^ 4 := by norm_num
    linarith
  have h42 : (10 : ℝ) ^ 18 < Real.exp 42 := by
    have he42 : Real.exp 42 = (Real.exp 4) ^ 10 * (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    rw [he42]
    have hp1 : (54598 / 1000 : ℝ) ^ 10 < (Real.exp 4) ^ 10 :=
      pow_lt_pow_left₀ h4 (by norm_num) (by norm_num)
    have hp2 : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hprod : (54598 / 1000 : ℝ) ^ 10 * (2718 / 1000 : ℝ) ^ 2 <
        (Real.exp 4) ^ 10 * (Real.exp 1) ^ 2 :=
      mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)
    have hnum : (10 : ℝ) ^ 18 < (54598 / 1000 : ℝ) ^ 10 * (2718 / 1000 : ℝ) ^ 2 := by norm_num
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by positivity) h42

private lemma exp_neg_126_lt : Real.exp (-126) < 1 / (10 : ℝ) ^ 54 := by
  have he : Real.exp (-126) = (Real.exp (-42)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  have hpow : (Real.exp (-42)) ^ 3 < (1 / (10 : ℝ) ^ 18) ^ 3 :=
    pow_lt_pow_left₀ exp_neg_42_lt (Real.exp_pos _).le (by norm_num)
  have heq : (1 / (10 : ℝ) ^ 18) ^ 3 = 1 / (10 : ℝ) ^ 54 := by norm_num
  linarith

private lemma aReal_mul_le {N j : ℕ} (hN : 0 < N) {η : ℝ} (hη1 : η ≤ 1 / 16)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    aReal N j η n * aReal N j η m ≤
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m *
        (N : ℝ)⁻¹ * (((n : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) *
        Real.exp (-84 * (((n : ℝ) + (m : ℝ)) / (N : ℝ))) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsingle : ∀ u : ℕ, 1 ≤ u →
      aReal N j η u ≤
        ArithmeticFunction.vonMangoldt u * (Real.sqrt (N : ℝ))⁻¹ *
          ((u : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((u : ℝ) / (N : ℝ))) := by
    intro u hu
    have hu0 : u ≠ 0 := by omega
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    unfold aReal
    simp only [hu0, ite_false]
    have hsub : 1 - (u : ℝ) ^ (η - 5 / 2) ≤ 1 := by
      have := Real.rpow_nonneg hu_pos.le (η - 5 / 2)
      linarith
    have hsub_nn : 0 ≤ 1 - (u : ℝ) ^ (η - 5 / 2) := by
      have hu1r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have hne : η - 5 / 2 ≤ 0 := by linarith
      have := Real.rpow_le_one_of_one_le_of_nonpos hu1r hne
      linarith
    have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt u := ArithmeticFunction.vonMangoldt_nonneg
    have h1 : ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) *
        (1 - (u : ℝ) ^ (η - 5 / 2)) ≤ ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) := by
      calc
        ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) * (1 - (u : ℝ) ^ (η - 5 / 2))
            ≤ ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) := mul_one _
    have hpow_eq : (Real.sqrt (u : ℝ))⁻¹ * ((u : ℝ) / (N : ℝ)) ^ (j + 1) =
        (Real.sqrt (N : ℝ))⁻¹ * ((u : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) := by
      have hdiv_pos : 0 < (u : ℝ) / (N : ℝ) := div_pos hu_pos hNr_pos
      have hr : ((u : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) =
          ((u : ℝ) / (N : ℝ)) ^ (j + 1) * (Real.sqrt ((u : ℝ) / (N : ℝ)))⁻¹ := by
        rw [show (j : ℝ) + 1 / 2 = ((j + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
          Real.rpow_add hdiv_pos, Real.rpow_natCast, Real.rpow_neg hdiv_pos.le,
          ← Real.sqrt_eq_rpow]
      rw [hr, Real.sqrt_div hu_pos.le, inv_div]
      have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
      field_simp [hsqN]
    calc
      ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) * (1 - (u : ℝ) ^ (η - 5 / 2)) *
          ((u : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((u : ℝ) / (N : ℝ)))
          ≤ ArithmeticFunction.vonMangoldt u / Real.sqrt (u : ℝ) *
              ((u : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((u : ℝ) / (N : ℝ))) := by
        gcongr
      _ = ArithmeticFunction.vonMangoldt u * ((Real.sqrt (u : ℝ))⁻¹ * ((u : ℝ) / (N : ℝ)) ^ (j + 1)) *
            Real.exp (-84 * ((u : ℝ) / (N : ℝ))) := by
        rw [div_eq_mul_inv]; ring
      _ = ArithmeticFunction.vonMangoldt u * (Real.sqrt (N : ℝ))⁻¹ *
            ((u : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((u : ℝ) / (N : ℝ))) := by
        rw [hpow_eq]; ring
  have h1 := hsingle n hn
  have h2 := hsingle m hm
  have hmul := mul_le_mul h1 h2 (aReal_nonneg hη1 m) (by
    have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    positivity)
  refine hmul.trans_eq ?_
  have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hNr_pos.le]
  have hrp : ((n : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * ((m : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) =
      (((n : ℝ) / (N : ℝ)) * ((m : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  have hexp : Real.exp (-84 * ((n : ℝ) / (N : ℝ))) * Real.exp (-84 * ((m : ℝ) / (N : ℝ))) =
      Real.exp (-84 * (((n : ℝ) + (m : ℝ)) / (N : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ArithmeticFunction.vonMangoldt n * (Real.sqrt (N : ℝ))⁻¹ *
        ((n : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) *
        (ArithmeticFunction.vonMangoldt m * (Real.sqrt (N : ℝ))⁻¹ *
          ((m : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * Real.exp (-84 * ((m : ℝ) / (N : ℝ))))
        = ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m *
            ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            (((n : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2) * ((m : ℝ) / (N : ℝ)) ^ ((j : ℝ) + 1 / 2)) *
            (Real.exp (-84 * ((n : ℝ) / (N : ℝ))) * Real.exp (-84 * ((m : ℝ) / (N : ℝ)))) := by
      ring
    _ = _ := by rw [hsq, hrp, hexp]

/-! ### Even-k antidiagonal slice bound via finite Abel summation -/

private lemma factorial_2j2_le_doubleFactorial_sq (j : ℕ) :
    ((2 * j + 2).factorial : ℝ) ≤
      2 * ((j : ℝ) + 1) * (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 := by
  induction j with
  | zero =>
    norm_num [Nat.factorial, Nat.doubleFactorial]
  | succ j ih =>
    have hfac : ((2 * (j + 1) + 2).factorial : ℝ) =
        (2 * (j : ℝ) + 4) * (2 * (j : ℝ) + 3) * ((2 * j + 2).factorial : ℝ) := by
      have h1 : 2 * (j + 1) + 2 = (2 * j + 3) + 1 := by omega
      have h2 : 2 * j + 3 = (2 * j + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      push_cast
      ring
    have hdf : (Nat.doubleFactorial (2 * (j + 1) + 1) : ℝ) =
        (2 * (j : ℝ) + 3) * (Nat.doubleFactorial (2 * j + 1) : ℝ) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
      push_cast
      ring
    rw [hfac, hdf]
    have hratio : (2 * (j : ℝ) + 4) * ((j : ℝ) + 1) ≤ (2 * (j : ℝ) + 3) * (((j + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      nlinarith
    have hstep : (2 * (j : ℝ) + 4) * (2 * (j : ℝ) + 3) * ((2 * j + 2).factorial : ℝ) ≤
        (2 * (j : ℝ) + 4) * (2 * (j : ℝ) + 3) *
          (2 * ((j : ℝ) + 1) * (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    calc
      (2 * (j : ℝ) + 4) * (2 * (j : ℝ) + 3) * ((2 * j + 2).factorial : ℝ)
          ≤ (2 * (j : ℝ) + 4) * (2 * (j : ℝ) + 3) *
              (2 * ((j : ℝ) + 1) * (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2) := hstep
      _ = 2 * ((2 * (j : ℝ) + 4) * ((j : ℝ) + 1)) * (2 * (j : ℝ) + 3) *
            (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 := by ring
      _ ≤ 2 * ((2 * (j : ℝ) + 3) * (((j + 1 : ℕ) : ℝ) + 1)) * (2 * (j : ℝ) + 3) *
            (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 := by gcongr
      _ = 2 * (((j + 1 : ℕ) : ℝ) + 1) *
            ((2 * (j : ℝ) + 3) * (Nat.doubleFactorial (2 * j + 1) : ℝ)) ^ 2 := by ring

private lemma half_pow_le_beta_coeff (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (r / 2) ^ (2 * j + 1) ≤
      2 * ((j : ℝ) + 1) * r ^ (2 * j + 1) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
        ((2 * j + 2).factorial : ℝ) := by
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfac_pos : (0 : ℝ) < ((2 * j + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (j + 1) := by positivity
  have hdiv : (r / 2) ^ (2 * j + 1) = 2 * r ^ (2 * j + 1) / (4 : ℝ) ^ (j + 1) := by
    rw [div_pow, show (4 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ (2 * j + 1) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        pow_succ]
      ring]
    field_simp
  rw [hdiv, gamma_half_sq j, le_div_iff₀ hfac_pos]
  have hf := factorial_2j2_le_doubleFactorial_sq j
  calc
    2 * r ^ (2 * j + 1) / (4 : ℝ) ^ (j + 1) * ((2 * j + 2).factorial : ℝ)
        ≤ 2 * r ^ (2 * j + 1) / (4 : ℝ) ^ (j + 1) *
            (2 * ((j : ℝ) + 1) * (Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2) := by gcongr
    _ = 2 * ((j : ℝ) + 1) * r ^ (2 * j + 1) *
          (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * 2) := by ring
    _ ≤ 2 * ((j : ℝ) + 1) * r ^ (2 * j + 1) *
          (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * Real.pi) := by
      gcongr

private lemma even_abel_bound (hpsi : SchoenfeldPsiHyp) {N j r : ℕ}
    (hN1 : 4000000000000000000 ≤ N) (hN2 : N ≤ 8000000000000000000)
    (hj : j ≤ 60) (hr : 1 ≤ r) :
    (∑ n ∈ Finset.Icc 1 (r * N - 1),
        ArithmeticFunction.vonMangoldt n *
          (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2)) ≤
      (101 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
        (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1r : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN2r : (N : ℝ) ≤ (8000000000000000000 : ℝ) := by exact_mod_cast hN2
  have hrr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrN_ge : 4000000000000000000 ≤ r * N := by nlinarith only [hr, hN1]
  set K : ℕ := r * N - 1
  have hK1 : 1 ≤ K := by omega
  have hKr_eq : (K : ℝ) = (r : ℝ) * (N : ℝ) - 1 := by
    have : 1 ≤ r * N := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_one]
  have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  let g : ℝ → ℝ := fun t => ((t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ))) ^ ((j : ℝ) + 1 / 2)
  let g' : ℝ → ℝ := fun t =>
    ((j : ℝ) + 1 / 2) * ((t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ))) ^ ((j : ℝ) - 1 / 2) *
      (((r : ℝ) - 2 * (t / (N : ℝ))) / (N : ℝ))
  have hu_pos : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ),
      0 < (t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ)) := by
    intro t ht
    have h1 : 0 < t / (N : ℝ) := div_pos (lt_of_lt_of_le zero_lt_one ht.1) hNr_pos
    have h2 : t / (N : ℝ) < (r : ℝ) := by
      rw [div_lt_iff₀ hNr_pos]
      linarith [ht.2, hKr_eq]
    exact mul_pos h1 (sub_pos.mpr h2)
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s / (N : ℝ)) (1 / (N : ℝ)) t := by
      simpa using (hasDerivAt_id' t).div_const (N : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (r : ℝ) - s / (N : ℝ)) (-(1 / (N : ℝ))) t :=
      (h1.const_sub (r : ℝ)).congr_deriv (by ring)
    have hu : HasDerivAt (fun s : ℝ => (s / (N : ℝ)) * ((r : ℝ) - s / (N : ℝ)))
        (((r : ℝ) - 2 * (t / (N : ℝ))) / (N : ℝ)) t := by
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hrp := (Real.hasDerivAt_rpow_const (p := (j : ℝ) + 1 / 2)
      (Or.inl (hu_pos t ht).ne')).comp t hu
    refine hrp.congr_deriv ?_
    dsimp only [g']
    rw [show (j : ℝ) + 1 / 2 - 1 = (j : ℝ) - 1 / 2 by ring]
  have hc' : ContinuousOn g' (Set.Icc (1 : ℝ) (K : ℝ)) := by
    unfold g'
    have hu_cont : Continuous (fun t : ℝ => (t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ))) := by
      fun_prop
    have hr_cont : ContinuousOn
        (fun t : ℝ => ((t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ))) ^ ((j : ℝ) - 1 / 2))
        (Set.Icc (1 : ℝ) (K : ℝ)) :=
      hu_cont.continuousOn.rpow_const fun t ht => Or.inl (hu_pos t ht).ne'
    have hlin : Continuous (fun t : ℝ => ((r : ℝ) - 2 * (t / (N : ℝ))) / (N : ℝ)) := by fun_prop
    exact (continuousOn_const.mul hr_cont).mul hlin.continuousOn
  have habel := abel_sum_vonMangoldt_fin_real hK1 hd hc'
  -- Bound g t on [0, r * N]
  have hg_nn : ∀ t : ℝ, 0 ≤ t → t ≤ (r : ℝ) * (N : ℝ) → 0 ≤ g t := by
    intro t ht0 ht1
    have hx0 : 0 ≤ t / (N : ℝ) := div_nonneg ht0 hNr_pos.le
    have hx1 : 0 ≤ (r : ℝ) - t / (N : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hNr_pos]
      exact ht1
    exact Real.rpow_nonneg (mul_nonneg hx0 hx1) _
  have hg_le : ∀ t : ℝ, 0 ≤ t → t ≤ (r : ℝ) * (N : ℝ) →
      g t ≤ ((r : ℝ) / 2) ^ (2 * j + 1) := by
    intro t ht0 ht1
    have hprod : (t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ)) ≤ ((r : ℝ) / 2) ^ 2 := by
      nlinarith only [sq_nonneg (t / (N : ℝ) - (r : ℝ) / 2)]
    have hnn : 0 ≤ (t / (N : ℝ)) * ((r : ℝ) - t / (N : ℝ)) := by
      have hx0 : 0 ≤ t / (N : ℝ) := div_nonneg ht0 hNr_pos.le
      have hx1 : 0 ≤ (r : ℝ) - t / (N : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hNr_pos]; exact ht1
      exact mul_nonneg hx0 hx1
    have hrp := Real.rpow_le_rpow hnn hprod (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1 / 2)
    refine hrp.trans_eq ?_
    rw [← Real.rpow_natCast ((r : ℝ) / 2) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℕ) * ((j : ℝ) + 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  -- Evaluate main integral upper bound via beta_half_integral
  have hg_cont : Continuous g := by
    unfold g
    exact ((continuous_id.div_const (N : ℝ)).mul
      (continuous_const.sub (continuous_id.div_const (N : ℝ)))).rpow_const
      (fun _ => Or.inr (by positivity))
  have hmain_int : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), g t) ≤
      (N : ℝ) * (r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
        ((2 * j + 2).factorial : ℝ) := by
    have h01 : 0 ≤ ∫ t : ℝ in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        hg_nn t ht.1 (le_trans ht.2 (by linarith [hK1r, hKr_eq]))
    have hKrN : (K : ℝ) ≤ (r : ℝ) * (N : ℝ) := by linarith [hKr_eq]
    have hKR : 0 ≤ ∫ t : ℝ in (K : ℝ)..((r : ℝ) * (N : ℝ)), g t :=
      intervalIntegral.integral_nonneg hKrN fun t ht =>
        hg_nn t (le_trans (by linarith) ht.1) ht.2
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) 1)
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (1 : ℝ) (K : ℝ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (K : ℝ))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (K : ℝ) ((r : ℝ) * (N : ℝ)))
    have hle_full : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), g t) ≤
        ∫ t : ℝ in (0 : ℝ)..((r : ℝ) * (N : ℝ)), g t := by linarith
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (r : ℝ))
      (c := (N : ℝ)) g
    simp only [mul_zero] at hcomp
    have hlhs : (∫ x : ℝ in (0 : ℝ)..(r : ℝ), g ((N : ℝ) * x)) =
        ∫ x : ℝ in (0 : ℝ)..(r : ℝ), (x * ((r : ℝ) - x)) ^ ((j : ℝ) + 1 / 2) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      dsimp only [g]
      rw [mul_div_cancel_left₀ x hNr_pos.ne']
    rw [hlhs, beta_half_integral j hrr_pos.le, smul_eq_mul, mul_comm (N : ℝ) (r : ℝ)] at hcomp
    have hfull : (∫ t : ℝ in (0 : ℝ)..((r : ℝ) * (N : ℝ)), g t) =
        (N : ℝ) * ((r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
          ((2 * j + 2).factorial : ℝ)) := by
      have := congr_arg (fun z : ℝ => (N : ℝ) * z) (hcomp hNr_pos.ne')
      rw [← mul_assoc, mul_inv_cancel₀ hNr_pos.ne', one_mul] at this
      exact this.symm
    rw [hfull] at hle_full
    calc
      (∫ t : ℝ in (1 : ℝ)..(K : ℝ), g t)
          ≤ (N : ℝ) * ((r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
              ((2 * j + 2).factorial : ℝ)) := hle_full
      _ = (N : ℝ) * (r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
            ((2 * j + 2).factorial : ℝ) := by ring
  -- Total variation ∫_1^K |g'| ≤ 2 * (r / 2)^(2j+1)
  set M : ℝ := (r : ℝ) * (N : ℝ) / 2
  have h1M : (1 : ℝ) ≤ M := by dsimp only [M]; nlinarith only [hN1r, hrr1]
  have hMK : M ≤ (K : ℝ) := by dsimp only [M]; linarith [hKr_eq, h1M]
  have hc'_1M : ContinuousOn g' (Set.Icc (1 : ℝ) M) :=
    hc'.mono (Set.Icc_subset_Icc_right hMK)
  have hc'_MK : ContinuousOn g' (Set.Icc M (K : ℝ)) :=
    hc'.mono (Set.Icc_subset_Icc_left h1M)
  have hi_abs_1M : IntervalIntegrable (fun t : ℝ => |g' t|) MeasureTheory.volume 1 M := by
    have h := hc'_1M.abs
    rw [← Set.uIcc_of_le h1M] at h
    exact h.intervalIntegrable
  have hi_abs_MK : IntervalIntegrable (fun t : ℝ => |g' t|) MeasureTheory.volume M (K : ℝ) := by
    have h := hc'_MK.abs
    rw [← Set.uIcc_of_le hMK] at h
    exact h.intervalIntegrable
  have hi_g'_1M : IntervalIntegrable g' MeasureTheory.volume 1 M := by
    rw [← Set.uIcc_of_le h1M] at hc'_1M
    exact hc'_1M.intervalIntegrable
  have hi_g'_MK : IntervalIntegrable g' MeasureTheory.volume M (K : ℝ) := by
    rw [← Set.uIcc_of_le hMK] at hc'_MK
    exact hc'_MK.intervalIntegrable
  have hvar : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), |g' t|) ≤ 2 * ((r : ℝ) / 2) ^ (2 * j + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_abs_1M hi_abs_MK]
    have hleft : (∫ t : ℝ in (1 : ℝ)..M, |g' t|) = g M - g 1 := by
      have heq : Set.EqOn (fun t : ℝ => |g' t|) g' (Set.uIcc (1 : ℝ) M) := by
        intro t ht
        rw [Set.uIcc_of_le h1M] at ht
        dsimp only
        have hsub : 0 ≤ (r : ℝ) - 2 * (t / (N : ℝ)) := by
          have : t ≤ (r : ℝ) * (N : ℝ) / 2 := ht.2
          have : 2 * (t / (N : ℝ)) ≤ (r : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hNr_pos]; linarith
          linarith
        have hpos : 0 ≤ g' t := by
          dsimp only [g']
          have hu := hu_pos t ⟨ht.1, le_trans ht.2 hMK⟩
          exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _))
            (div_nonneg hsub hNr_pos.le)
        exact abs_of_nonneg hpos
      rw [intervalIntegral.integral_congr heq]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le h1M] at ht; exact hd t ⟨ht.1, le_trans ht.2 hMK⟩)
        hi_g'_1M
    have hright : (∫ t : ℝ in M..(K : ℝ), |g' t|) = g M - g (K : ℝ) := by
      have heq : Set.EqOn (fun t : ℝ => |g' t|) (fun t : ℝ => -g' t) (Set.uIcc M (K : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le hMK] at ht
        dsimp only
        have hsub : (r : ℝ) - 2 * (t / (N : ℝ)) ≤ 0 := by
          have : (r : ℝ) * (N : ℝ) / 2 ≤ t := ht.1
          have : (r : ℝ) ≤ 2 * (t / (N : ℝ)) := by
            rw [mul_div_assoc', le_div_iff₀ hNr_pos]; linarith
          linarith
        have hneg : g' t ≤ 0 := by
          dsimp only [g']
          have hu := hu_pos t ⟨le_trans h1M ht.1, ht.2⟩
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by positivity) (Real.rpow_nonneg hu.le _))
            (div_nonpos_of_nonpos_of_nonneg hsub hNr_pos.le)
        exact abs_of_nonpos hneg
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le hMK] at ht; exact hd t ⟨le_trans h1M ht.1, ht.2⟩)
        hi_g'_MK
      linarith
    rw [hleft, hright]
    have hgM := hg_le M (by linarith) (by dsimp only [M]; nlinarith only [hN1r, hrr1])
    have hg1_nn := hg_nn 1 zero_le_one (by linarith [hK1r, hKr_eq])
    have hgK_nn := hg_nn (K : ℝ) (by linarith) (by linarith [hKr_eq])
    linarith
  -- Uniform psiDef error bound on [1, K]
  set R : ℝ := (r : ℝ) * (N : ℝ)
  have hR74 : (74 : ℝ) ≤ R := by dsimp only [R]; nlinarith only [hN1r, hrr1]
  set E : ℝ := 370 + Real.sqrt R * (Real.log R) ^ 2 / 24
  have hE_ge : (370 : ℝ) ≤ E := by dsimp only [E]; linarith [show 0 ≤ Real.sqrt R * (Real.log R) ^ 2 / 24 by positivity]
  have hpsi_unif : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ), |psiDef t - t| ≤ E := fun t ht =>
    psiDef_sub_bound_Icc hpsi hR74 (by linarith [ht.1]) (by dsimp only [R]; linarith [ht.2, hKr_eq])
  have hi_err : IntervalIntegrable (fun t : ℝ => (psiDef t - t) * g' t)
      MeasureTheory.volume 1 (K : ℝ) := by
    have hi_abs_full : IntervalIntegrable (fun t : ℝ => |g' t|) MeasureTheory.volume 1 (K : ℝ) :=
      hi_abs_1M.trans hi_abs_MK
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hK1r] at hi_abs_full ⊢
    have hdom : IntegrableOn (fun t : ℝ => E * |g' t|) (Set.Ioc (1 : ℝ) (K : ℝ))
        MeasureTheory.volume := hi_abs_full.const_mul E
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (psiDef t - t) * g' t)
        (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) (K : ℝ))) := by
      have hm1 : AEStronglyMeasurable (fun t : ℝ => psiDef t - t)
          (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) (K : ℝ))) :=
        (psiDef_measurable.sub measurable_id).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable g' (MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) (K : ℝ))) :=
        (hc'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hpsi_unif t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
  have herr_int : |∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * g' t| ≤
      2 * E * ((r : ℝ) / 2) ^ (2 * j + 1) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs hK1r
      (μ := MeasureTheory.volume) (f := fun t : ℝ => (psiDef t - t) * g' t)
    have h2 : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), |(psiDef t - t) * g' t|) ≤
        ∫ t : ℝ in (1 : ℝ)..(K : ℝ), E * |g' t| := by
      refine intervalIntegral.integral_mono_on hK1r hi_err.abs
        ((hi_abs_1M.trans hi_abs_MK).const_mul E) fun t ht => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hpsi_unif t ht) (abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    have h3 : E * (∫ t : ℝ in (1 : ℝ)..(K : ℝ), |g' t|) ≤ E * (2 * ((r : ℝ) / 2) ^ (2 * j + 1)) :=
      mul_le_mul_of_nonneg_left hvar (by linarith)
    linarith
  have htermK : (psiDef (K : ℝ) - (K : ℝ)) * g (K : ℝ) ≤ E * ((r : ℝ) / 2) ^ (2 * j + 1) := by
    have h1 : (psiDef (K : ℝ) - (K : ℝ)) * g (K : ℝ) ≤ |psiDef (K : ℝ) - (K : ℝ)| * g (K : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (hg_nn (K : ℝ) (by linarith) (by linarith [hKr_eq]))
    have h2 := mul_le_mul (hpsi_unif (K : ℝ) ⟨hK1r, le_rfl⟩)
      (hg_le (K : ℝ) (by linarith) (by linarith [hKr_eq]))
      (hg_nn (K : ℝ) (by linarith) (by linarith [hKr_eq])) (by linarith)
    linarith
  have hterm1 : g 1 ≤ E * ((r : ℝ) / 2) ^ (2 * j + 1) := by
    have h1 := hg_le 1 zero_le_one (by linarith [hK1r, hKr_eq])
    have h2 : ((r : ℝ) / 2) ^ (2 * j + 1) ≤ E * ((r : ℝ) / 2) ^ (2 * j + 1) := by
      calc
        ((r : ℝ) / 2) ^ (2 * j + 1) = 1 * ((r : ℝ) / 2) ^ (2 * j + 1) := by ring
        _ ≤ E * ((r : ℝ) / 2) ^ (2 * j + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans h2
  have herr_tot : (psiDef (K : ℝ) - (K : ℝ)) * g (K : ℝ) + g 1 -
      ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * g' t ≤
      4 * E * ((r : ℝ) / 2) ^ (2 * j + 1) := by
    have hneg := neg_le_of_abs_le herr_int
    linarith
  -- Compare 4 * E * (r / 2)^(2j+1) against (1/100) * main integral
  have hE_bound : 48800 * E ≤ R := by
    have hR_pos : 0 < R := by positivity
    have hlogN : Real.log (N : ℝ) ≤ 44 := by
      have h1 := Real.log_le_log hNr_pos hN2r
      have h2 := log_8e18_lt
      linarith
    have hlogr : Real.log (r : ℝ) ≤ 4 * (r : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log ((r : ℝ) ^ (1 / 4 : ℝ)) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hrr_pos (1 / 4 : ℝ))
        linarith
      rw [Real.log_rpow hrr_pos] at h1
      linarith
    have hlogR : Real.log R ≤ 44 + 4 * (r : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [R]
      rw [Real.log_mul hrr_pos.ne' hNr_pos.ne']
      linarith
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hr14_sq : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (r : ℝ) := by
      rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hrr_pos.le,
        Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hsqr_ge1 : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      rw [Real.le_sqrt zero_le_one hrr_pos.le]; linarith
    have hlogsq : (Real.log R) ^ 2 ≤ 3904 * Real.sqrt (r : ℝ) := by
      have h1 : (Real.log R) ^ 2 ≤ (44 + 4 * (r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogR_nn hlogR 2
      have h2 : (44 + 4 * (r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ 3872 + 32 * ((r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
        nlinarith only [sq_nonneg (44 - 4 * (r : ℝ) ^ (1 / 4 : ℝ))]
      rw [hr14_sq] at h2
      linarith
    have hsqR : Real.sqrt R = Real.sqrt (r : ℝ) * Real.sqrt (N : ℝ) := by
      dsimp only [R]
      exact Real.sqrt_mul hrr_pos.le (N : ℝ)
    have hterm : Real.sqrt R * (Real.log R) ^ 2 / 24 ≤ 163 * (r : ℝ) * Real.sqrt (N : ℝ) := by
      rw [hsqR]
      have h1 : Real.sqrt (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log R) ^ 2 ≤
          Real.sqrt (r : ℝ) * Real.sqrt (N : ℝ) * (3904 * Real.sqrt (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogsq (by positivity)
      have h2 : Real.sqrt (r : ℝ) * Real.sqrt (N : ℝ) * (3904 * Real.sqrt (r : ℝ)) =
          3904 * (r : ℝ) * Real.sqrt (N : ℝ) := by
        calc
          Real.sqrt (r : ℝ) * Real.sqrt (N : ℝ) * (3904 * Real.sqrt (r : ℝ))
              = 3904 * (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) * Real.sqrt (N : ℝ) := by ring
          _ = 3904 * (r : ℝ) * Real.sqrt (N : ℝ) := by rw [Real.mul_self_sqrt hrr_pos.le]
      have h3 : (3904 : ℝ) / 24 ≤ 163 := by norm_num
      have h4 : (3904 : ℝ) / 24 * ((r : ℝ) * Real.sqrt (N : ℝ)) ≤
          163 * ((r : ℝ) * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hsqN : (2000000000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hNr_pos.le]
      linarith
    have h370_le : (370 : ℝ) ≤ (r : ℝ) * Real.sqrt (N : ℝ) := by
      calc
        (370 : ℝ) ≤ 1 * 2000000000 := by norm_num
        _ ≤ (r : ℝ) * Real.sqrt (N : ℝ) := by gcongr
    have hE_le : E ≤ 164 * (r : ℝ) * Real.sqrt (N : ℝ) := by dsimp only [E]; linarith
    calc
      48800 * E ≤ 48800 * (164 * (r : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = (48800 * 164) * ((r : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ ≤ 2000000000 * ((r : ℝ) * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ Real.sqrt (N : ℝ) * ((r : ℝ) * Real.sqrt (N : ℝ)) := by gcongr
      _ = (r : ℝ) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = R := by rw [Real.mul_self_sqrt hNr_pos.le]
  have herr_small : 4 * E * ((r : ℝ) / 2) ^ (2 * j + 1) ≤
      (1 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
        (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
    have hhp := half_pow_le_beta_coeff j hrr_pos
    have hj61 : (j : ℝ) + 1 ≤ 61 := by exact_mod_cast Nat.succ_le_succ hj
    have hcoef : 4 * E * (2 * ((j : ℝ) + 1)) ≤ (1 / 100 : ℝ) * ((r : ℝ) * (N : ℝ)) := by
      have h1 : 4 * E * (2 * ((j : ℝ) + 1)) ≤ 4 * E * (2 * 61) := by
        have hE_nn : 0 ≤ E := by linarith
        gcongr
      dsimp only [R] at hE_bound
      linarith
    have hfac_nn : 0 ≤ (r : ℝ) ^ (2 * j + 1) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
        ((2 * j + 2).factorial : ℝ) := by positivity
    calc
      4 * E * ((r : ℝ) / 2) ^ (2 * j + 1)
          ≤ 4 * E * (2 * ((j : ℝ) + 1) * (r : ℝ) ^ (2 * j + 1) *
              (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ)) := by
        have hE_nn : 0 ≤ E := by linarith
        exact mul_le_mul_of_nonneg_left hhp (by positivity)
      _ = (4 * E * (2 * ((j : ℝ) + 1))) *
            ((r : ℝ) ^ (2 * j + 1) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
              ((2 * j + 2).factorial : ℝ)) := by ring
      _ ≤ ((1 / 100 : ℝ) * ((r : ℝ) * (N : ℝ))) *
            ((r : ℝ) ^ (2 * j + 1) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
              ((2 * j + 2).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef hfac_nn
      _ = (1 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
            (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
        ring
  have hsum_eq : (∑ n ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt n * g (n : ℝ)) =
      (∫ t : ℝ in (1 : ℝ)..(K : ℝ), g t) +
        ((psiDef (K : ℝ) - (K : ℝ)) * g (K : ℝ) + g 1 -
          ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * g' t) := by
    linarith
  calc
    (∑ n ∈ Finset.Icc 1 (r * N - 1),
        ArithmeticFunction.vonMangoldt n *
          (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2))
        = (∫ t : ℝ in (1 : ℝ)..(K : ℝ), g t) +
            ((psiDef (K : ℝ) - (K : ℝ)) * g (K : ℝ) + g 1 -
              ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * g' t) := hsum_eq
    _ ≤ (N : ℝ) * (r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
            ((2 * j + 2).factorial : ℝ) +
          (1 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
            (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by
      linarith
    _ = (101 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
          (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) := by ring

private lemma even_slice_bound (hpsi : SchoenfeldPsiHyp) {p N j r : ℕ}
    (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) (hr : 1 ≤ r) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    ((p : ℝ) - 1) * sliceSum p N j η (2 * r) ≤
      (101 / 100 : ℝ) * (1 / 2 : ℝ) * Real.log ((r * N : ℕ) : ℝ) * (N : ℝ) *
        (r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
        ((2 * j + 2).factorial : ℝ) * Real.exp (-84 * (r : ℝ)) := by
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN2 : N ≤ 8000000000000000000 := by omega
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have h2rp : 2 * r * p = r * N := by rw [hN]; ring
  have hp_le : (p : ℝ) - 1 ≤ (N : ℝ) / 2 := by
    have : (N : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hN
    linarith
  have hslice_le : sliceSum p N j η (2 * r) ≤
      Real.log ((r * N : ℕ) : ℝ) * (N : ℝ)⁻¹ * Real.exp (-84 * (r : ℝ)) *
        ∑ n ∈ Finset.Icc 1 (r * N - 1),
          ArithmeticFunction.vonMangoldt n *
            (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) := by
    unfold sliceSum
    rw [h2rp, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn2 : n ≤ r * N - 1 := (Finset.mem_Icc.mp hn).2
    have hm1 : 1 ≤ r * N - n := by omega
    have hnm_eq : (n : ℝ) + ((r * N - n : ℕ) : ℝ) = (r : ℝ) * (N : ℝ) := by
      have : n + (r * N - n) = r * N := by omega
      have hcast : ((n + (r * N - n) : ℕ) : ℝ) = ((r * N : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      exact hcast
    have hm_div : ((r * N - n : ℕ) : ℝ) / (N : ℝ) = (r : ℝ) - (n : ℝ) / (N : ℝ) := by
      have : ((r * N - n : ℕ) : ℝ) = (r : ℝ) * (N : ℝ) - (n : ℝ) := by linarith
      rw [this, sub_div, mul_div_cancel_right₀ _ hNr_pos.ne']
    have hsum_div : ((n : ℝ) + ((r * N - n : ℕ) : ℝ)) / (N : ℝ) = (r : ℝ) := by
      rw [hnm_eq, mul_div_cancel_right₀ _ hNr_pos.ne']
    have hvm_m : ArithmeticFunction.vonMangoldt (r * N - n) ≤ Real.log ((r * N : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((r * N - n : ℕ) : ℝ) := by exact_mod_cast hm1
      have hle : ((r * N - n : ℕ) : ℝ) ≤ ((r * N : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (r * N) n
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpos hle)
    have hmul := aReal_mul_le hN_pos hη1 hn1 hm1 (j := j)
    rw [hm_div, hsum_div] at hmul
    refine hmul.trans ?_
    have hnn : 0 ≤ ArithmeticFunction.vonMangoldt n * (N : ℝ)⁻¹ *
        (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) *
        Real.exp (-84 * (r : ℝ)) := by
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hsub_nn : 0 ≤ (r : ℝ) - (n : ℝ) / (N : ℝ) := by rw [← hm_div]; positivity
      positivity
    calc
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (r * N - n) *
          (N : ℝ)⁻¹ * (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) *
          Real.exp (-84 * (r : ℝ))
          = ArithmeticFunction.vonMangoldt (r * N - n) *
              (ArithmeticFunction.vonMangoldt n * (N : ℝ)⁻¹ *
                (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) *
                Real.exp (-84 * (r : ℝ))) := by ring
      _ ≤ Real.log ((r * N : ℕ) : ℝ) *
            (ArithmeticFunction.vonMangoldt n * (N : ℝ)⁻¹ *
              (((n : ℝ) / (N : ℝ)) * ((r : ℝ) - (n : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) *
              Real.exp (-84 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_right hvm_m hnn
      _ = _ := by ring
  have hlog_nn : 0 ≤ Real.log ((r * N : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ r * N := by nlinarith
    exact_mod_cast this
  have habel := even_abel_bound hpsi hN1 hN2 hj hr
  have hp_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    linarith
  calc
    ((p : ℝ) - 1) * sliceSum p N j η (2 * r)
        ≤ ((N : ℝ) / 2) * sliceSum p N j η (2 * r) :=
      mul_le_mul_of_nonneg_right hp_le (sliceSum_nonneg hη1 _)
    _ ≤ ((N : ℝ) / 2) *
          (Real.log ((r * N : ℕ) : ℝ) * (N : ℝ)⁻¹ * Real.exp (-84 * (r : ℝ)) *
            ((101 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
              (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ))) := by
      have h1 : sliceSum p N j η (2 * r) ≤
          Real.log ((r * N : ℕ) : ℝ) * (N : ℝ)⁻¹ * Real.exp (-84 * (r : ℝ)) *
            ((101 / 100 : ℝ) * (N : ℝ) * (r : ℝ) ^ (2 * j + 2) *
              (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ)) :=
        hslice_le.trans (mul_le_mul_of_nonneg_left habel (by positivity))
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (101 / 100 : ℝ) * (1 / 2 : ℝ) * Real.log ((r * N : ℕ) : ℝ) * (N : ℝ) *
          (r : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
          ((2 * j + 2).factorial : ℝ) * Real.exp (-84 * (r : ℝ)) := by
      field_simp [hNr_pos.ne']

private lemma even_tail_geom {j : ℕ} (hj : j ≤ 60) (m : ℕ) :
    ((m + 3 : ℕ) : ℝ) ^ (2 * j + 3) * Real.exp (-84 * ((m + 2 : ℕ) : ℝ)) ≤
      (1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hen84 : Real.exp (-84) ≤ 1 / ((3025 : ℝ) * 10 ^ 33) := exp_neg_84_lt.le
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_zero, mul_one]
    have hpow : ((3 : ℕ) : ℝ) ^ (2 * j + 3) ≤ (3 : ℝ) ^ (123 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hexp : Real.exp (-84 * ((2 : ℕ) : ℝ)) = (Real.exp (-84)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp]
    have hexp_le : (Real.exp (-84)) ^ 2 ≤ (1 / ((3025 : ℝ) * 10 ^ 33)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hen84 2
    calc
      ((3 : ℕ) : ℝ) ^ (2 * j + 3) * (Real.exp (-84)) ^ 2
          ≤ (3 : ℝ) ^ (123 : ℕ) * (1 / ((3025 : ℝ) * 10 ^ 33)) ^ 2 :=
        mul_le_mul hpow hexp_le (by positivity) (by positivity)
      _ ≤ 1 / 2000000 := by norm_num
  | succ m ih =>
    have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hstep_pow : (((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) ≤
        (4 / 3 : ℝ) ^ (123 : ℕ) := by
      have h1 : ((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ hm3_pos (by norm_num)]
        push_cast; linarith
      have h2 : (((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) ≤
          (4 / 3 : ℝ) ^ (2 * j + 3) :=
        pow_le_pow_left₀ (by positivity) h1 _
      exact h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hratio : (4 / 3 : ℝ) ^ (123 : ℕ) * Real.exp (-84) ≤ 1 / 2 := by
      calc
        (4 / 3 : ℝ) ^ (123 : ℕ) * Real.exp (-84)
            ≤ (4 / 3 : ℝ) ^ (123 : ℕ) * (1 / ((3025 : ℝ) * 10 ^ 33)) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have hexp_split : Real.exp (-84 * ((m + 1 + 2 : ℕ) : ℝ)) =
        Real.exp (-84 * ((m + 2 : ℕ) : ℝ)) * Real.exp (-84) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hpow_split : ((m + 1 + 3 : ℕ) : ℝ) ^ (2 * j + 3) =
        (((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) *
          ((m + 3 : ℕ) : ℝ) ^ (2 * j + 3) := by
      rw [div_pow, show m + 1 + 3 = m + 4 by omega, div_mul_cancel₀ _ (by positivity)]
    rw [hpow_split, hexp_split]
    calc
      (((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) *
          ((m + 3 : ℕ) : ℝ) ^ (2 * j + 3) *
          (Real.exp (-84 * ((m + 2 : ℕ) : ℝ)) * Real.exp (-84))
          = ((((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) * Real.exp (-84)) *
              (((m + 3 : ℕ) : ℝ) ^ (2 * j + 3) * Real.exp (-84 * ((m + 2 : ℕ) : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m) := by
        have hstep_le : (((m + 4 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) ^ (2 * j + 3) * Real.exp (-84) ≤
            1 / 2 :=
          (mul_le_mul_of_nonneg_right hstep_pow (Real.exp_pos _).le).trans hratio
        exact mul_le_mul hstep_le ih (by positivity) (by norm_num)
      _ = (1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma even_sum_upper (hpsi : SchoenfeldPsiHyp) {p N j : ℕ}
    (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    Summable (fun r : ℕ => ((p : ℝ) - 1) * sliceSum p N j η (2 * r)) ∧
    (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r)) ≤
      (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) * (N : ℝ) *
        (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) *
        Real.exp (-84) *
        (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
          1 / 1000000) := by
  have hN1 : 4000000000000000000 ≤ N := by omega
  have hN2 : N ≤ 8000000000000000000 := by omega
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    linarith
  set M0 : ℝ :=
    (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) * (N : ℝ) *
      (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) * Real.exp (-84)
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0]; positivity
  have hlogN : Real.log (N : ℝ) ≤ 218 / 5 :=
    (Real.log_le_log hNr_pos (by exact_mod_cast hN2)).trans log_8e18_lt.le
  let f : ℕ → ℝ := fun r => ((p : ℝ) - 1) * sliceSum p N j η (2 * r)
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r => mul_nonneg hp_nn (sliceSum_nonneg hη1 _)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [mul_zero, sliceSum_zero, mul_zero]
  have hf1 : f 1 ≤ M0 * 1 := by
    have h := even_slice_bound hpsi hp1 hp2 hN hj (r := 1) le_rfl hη1
    simp only [one_mul, Nat.cast_one, one_pow, mul_one] at h
    calc
      f 1 ≤ (101 / 100 : ℝ) * (1 / 2 : ℝ) * Real.log (N : ℝ) * (N : ℝ) *
            (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) * Real.exp (-84) := h
      _ ≤ M0 * 1 := by
        dsimp only [M0]
        rw [mul_one]
        gcongr
  have hf2 : f 2 ≤ M0 * ((45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84)) := by
    have h := even_slice_bound hpsi hp1 hp2 hN hj (r := 2) (by omega) hη1
    have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 45 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNr_pos.ne']
      linarith [log_two_lt_one]
    have hexp2 : Real.exp (-84 * ((2 : ℕ) : ℝ)) = Real.exp (-84) * Real.exp (-84) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hexp2] at h
    simp only [Nat.cast_ofNat] at h
    calc
      f 2 ≤ (101 / 100 : ℝ) * (1 / 2 : ℝ) * 45 * (N : ℝ) * (2 : ℝ) ^ (2 * j + 2) *
            (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) *
            (Real.exp (-84) * Real.exp (-84)) := by
        refine h.trans ?_
        gcongr
      _ = M0 * ((45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84)) := by
        dsimp only [M0]; ring
  have htail_pt : ∀ m : ℕ, f (m + 3) ≤ M0 * ((1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m) := by
    intro m
    have h := even_slice_bound hpsi hp1 hp2 hN hj (r := m + 3) (by omega) hη1
    have hm3_pos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have hlogrN : Real.log (((m + 3) * N : ℕ) : ℝ) ≤ (218 / 5 : ℝ) * ((m + 3 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul hm3_pos.ne' hNr_pos.ne']
      have hlr : Real.log ((m + 3 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos hm3_pos
        linarith
      have hm3_ge : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hexp_split : Real.exp (-84 * ((m + 3 : ℕ) : ℝ)) =
        Real.exp (-84) * Real.exp (-84 * ((m + 2 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hgeom := even_tail_geom hj m
    rw [hexp_split] at h
    calc
      f (m + 3)
          ≤ (101 / 100 : ℝ) * (1 / 2 : ℝ) * ((218 / 5 : ℝ) * ((m + 3 : ℕ) : ℝ)) * (N : ℝ) *
              ((m + 3 : ℕ) : ℝ) ^ (2 * j + 2) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 /
              ((2 * j + 2).factorial : ℝ) *
              (Real.exp (-84) * Real.exp (-84 * ((m + 2 : ℕ) : ℝ))) := by
        refine h.trans ?_
        gcongr
      _ = M0 * (((m + 3 : ℕ) : ℝ) ^ (2 * j + 3) * Real.exp (-84 * ((m + 2 : ℕ) : ℝ))) := by
        dsimp only [M0]
        rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, pow_succ]
        ring
      _ ≤ M0 * ((1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hgeom hM0_nn
  have hgeom_sum : Summable (fun m : ℕ => M0 * ((1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m)) := by
    have hs := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (M0 * (1 / 2000000 : ℝ))
    refine hs.congr fun m => by ring
  have htail_sum : Summable (fun m : ℕ => f (m + 3)) :=
    Summable.of_nonneg_of_le (fun m => hf_nn (m + 3)) htail_pt hgeom_sum
  have hf_sum : Summable f := (summable_nat_add_iff 3).mp htail_sum
  refine ⟨hf_sum, ?_⟩
  have hsplit : (∑' r : ℕ, f r) = f 0 + f 1 + f 2 + ∑' m : ℕ, f (m + 3) := by
    rw [hf_sum.tsum_eq_zero_add]
    have h1 := ((summable_nat_add_iff 1).mpr hf_sum).tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 2).mpr hf_sum).tsum_eq_zero_add
    have heq1 : (∑' k : ℕ, f (k + 1)) = f 1 + ∑' k : ℕ, f (k + 2) := by
      simpa [add_assoc] using h1
    have heq2 : (∑' k : ℕ, f (k + 2)) = f 2 + ∑' k : ℕ, f (k + 3) := by
      simpa [add_assoc] using h2
    rw [heq1, heq2]
    ring
  have htail_le : (∑' m : ℕ, f (m + 3)) ≤ M0 * (1 / 1000000 : ℝ) := by
    calc
      (∑' m : ℕ, f (m + 3))
          ≤ ∑' m : ℕ, M0 * ((1 / 2000000 : ℝ) * (1 / 2 : ℝ) ^ m) :=
        htail_sum.tsum_le_tsum htail_pt hgeom_sum
      _ = M0 * (1 / 2000000 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => by ring
      _ = M0 * (1 / 2000000 : ℝ) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      _ = M0 * (1 / 1000000 : ℝ) := by ring
  rw [hsplit, hf0]
  linarith

/-! ### Odd-k antidiagonal slice bound via powers of 2 -/

private lemma odd_slice_bound {p N j r : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1) ≤
      ((64 + (2 * r + 1 : ℝ)) * (44 + (2 * r + 1 : ℝ))) *
        (((2 * r + 1 : ℝ) / 4) ^ (2 * j + 1)) * Real.exp (-42 * (2 * r + 1 : ℝ)) := by
  set k : ℕ := 2 * r + 1
  have hk_odd : Odd k := ⟨r, rfl⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hkp_odd : Odd (k * p) := hk_odd.mul hp_odd
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Split Icc 1 (k * p - 1) into even n and odd n, using symmetry n ↦ k * p - n
  let I := Finset.Icc 1 (k * p - 1)
  let Ieven := I.filter (fun n => Even n)
  let Iodd := I.filter (fun n => ¬ Even n)
  have hsplit : sliceSum p N j η k =
      (∑ n ∈ Ieven, aReal N j η n * aReal N j η (k * p - n)) +
      (∑ n ∈ Iodd, aReal N j η n * aReal N j η (k * p - n)) := by
    unfold sliceSum
    exact (Finset.sum_filter_add_sum_filter_not I (fun n => Even n)
      (fun n => aReal N j η n * aReal N j η (k * p - n))).symm
  have hsymm : (∑ n ∈ Iodd, aReal N j η n * aReal N j η (k * p - n)) =
      ∑ n ∈ Ieven, aReal N j η n * aReal N j η (k * p - n) := by
    refine Finset.sum_bij (fun n _ => k * p - n) ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hI := Finset.mem_Icc.mp hn'.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨t, ht⟩ := hkp_odd
      have hne : Odd n := Nat.not_even_iff_odd.mp hn'.2
      obtain ⟨s, hs⟩ := hne
      exact ⟨t - s, by omega⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      omega
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hI := Finset.mem_Icc.mp hm'.1
      refine ⟨k * p - m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      obtain ⟨t, ht⟩ := hkp_odd
      obtain ⟨s, hs⟩ := hm'.2
      rw [Nat.not_even_iff_odd]
      exact ⟨t - s, by omega⟩
    · intro n hn
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hsub : k * p - (k * p - n) = n := by omega
      rw [hsub, mul_comm]
  rw [hsplit, hsymm]
  -- Filter Ieven to n with vonMangoldt n ≠ 0; those are powers of 2
  let J := Ieven.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hIeven_eq : (∑ n ∈ Ieven, aReal N j η n * aReal N j η (k * p - n)) =
      ∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n) := by
    simp only [J, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hvm
    · rfl
    · push Not at hvm
      unfold aReal
      split_ifs <;> simp [hvm]
  have hcard_J : J.card ≤ 64 + k := by
    have hsub : J ⊆ (Finset.Icc 1 (64 + k)).image (fun a => 2 ^ a) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn_even := (Finset.mem_filter.mp hn'.1).2
      have hn_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn'.2
      obtain ⟨q, a, hq, ha, hqa⟩ := hpp
      have hq' : q.Prime := Nat.prime_iff.mpr hq
      have h2dvd : 2 ∣ q ^ a := by
        rw [hqa]
        obtain ⟨t, ht⟩ := hn_even
        exact ⟨t, by omega⟩
      have hq2 : q = 2 := (hq'.dvd_iff_eq (by norm_num)).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)
      subst hq2
      have hkp_lt : k * p < 2 ^ (64 + k) := by
        have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
        have hp_lt : p < 2 ^ 64 := by
          have : (4000000000000000000 : ℕ) < 2 ^ 64 := by norm_num
          omega
        calc
          k * p < 2 ^ k * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hk_lt hp_lt
          _ = 2 ^ (64 + k) := by rw [← pow_add, add_comm]
      have ha_le : a ≤ 64 + k := by
        by_contra hgt
        push Not at hgt
        have h1 : 2 ^ (64 + k) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt.le
        omega
      exact Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha, ha_le⟩, hqa⟩
    calc
      J.card ≤ ((Finset.Icc 1 (64 + k)).image (fun a => 2 ^ a)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (64 + k)).card := Finset.card_image_le
      _ = 64 + k := by rw [Nat.card_Icc]; omega
  -- Pointwise upper bound on each term in J
  have hterm : ∀ n ∈ J,
      aReal N j η n * aReal N j η (k * p - n) ≤
        (44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
          Real.exp (-42 * (k : ℝ)) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn_even := (Finset.mem_filter.mp hn'.1).2
    have hn_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1
    have hn1 : 1 ≤ n := hn_I.1
    have hm1 : 1 ≤ k * p - n := by omega
    have hmul := aReal_mul_le hN_pos hη1 hn1 hm1 (j := j)
    -- vonMangoldt n = log 2 ≤ 1
    have hvm_n : ArithmeticFunction.vonMangoldt n ≤ 1 := by
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn'.2
      obtain ⟨q, a, hq, ha, hqa⟩ := hpp
      have hq' : q.Prime := Nat.prime_iff.mpr hq
      have h2dvd : 2 ∣ q ^ a := by
        rw [hqa]
        obtain ⟨t, ht⟩ := hn_even
        exact ⟨t, by omega⟩
      have hq2 : q = 2 := (hq'.dvd_iff_eq (by norm_num)).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)
      subst hq2
      rw [← hqa, ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      exact log_two_lt_one.le
    -- vonMangoldt (k * p - n) ≤ 44 + k
    have hvm_m : ArithmeticFunction.vonMangoldt (k * p - n) ≤ 44 + (k : ℝ) := by
      have hpos : (0 : ℝ) < ((k * p - n : ℕ) : ℝ) := by exact_mod_cast hm1
      have hle : ((k * p - n : ℕ) : ℝ) ≤ ((k * p : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k * p) n
      have h1 := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hpos hle)
      rw [Nat.cast_mul, Real.log_mul hk_pos.ne' hp_pos.ne'] at h1
      have hlogp : Real.log (p : ℝ) ≤ 44 := by
        have hlt := log_8e18_lt
        have hp8 : (p : ℝ) ≤ 8000000000000000000 := by
          have : p ≤ 8000000000000000000 := by omega
          exact_mod_cast this
        linarith [Real.log_le_log hp_pos hp8]
      have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos hk_pos
        linarith
      linarith
    -- ((n/N) * ((k*p-n)/N))^(j+1/2) ≤ (k/4)^(2j+1)
    have hsum_eq : (n : ℝ) + ((k * p - n : ℕ) : ℝ) = (k : ℝ) * (p : ℝ) := by
      have : n + (k * p - n) = k * p := by omega
      have hcast : ((n + (k * p - n) : ℕ) : ℝ) = ((k * p : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      exact hcast
    have hdiv_sum : (n : ℝ) / (N : ℝ) + ((k * p - n : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) / 2 := by
      rw [← add_div, hsum_eq, show (N : ℝ) = 2 * (p : ℝ) by exact_mod_cast hN]
      field_simp [hp_pos.ne']
    have hprod_le : ((n : ℝ) / (N : ℝ)) * (((k * p - n : ℕ) : ℝ) / (N : ℝ)) ≤ ((k : ℝ) / 4) ^ 2 := by
      have hb : ((k * p - n : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) / 2 - (n : ℝ) / (N : ℝ) := by linarith
      rw [hb]
      nlinarith only [sq_nonneg ((n : ℝ) / (N : ℝ) - (k : ℝ) / 4)]
    have hrpow_le : (((n : ℝ) / (N : ℝ)) * (((k * p - n : ℕ) : ℝ) / (N : ℝ))) ^ ((j : ℝ) + 1 / 2) ≤
        ((k : ℝ) / 4) ^ (2 * j + 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hprod_le (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1 / 2)
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast ((k : ℝ) / 4) 2, ← Real.rpow_mul (by positivity)]
      have hexp : (2 : ℕ) * ((j : ℝ) + 1 / 2) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hexp_eq : -84 * (((n : ℝ) + ((k * p - n : ℕ) : ℝ)) / (N : ℝ)) = -42 * (k : ℝ) := by
      rw [hsum_eq, show (N : ℝ) = 2 * (p : ℝ) by exact_mod_cast hN]
      field_simp [hp_pos.ne']
      ring
    rw [hexp_eq] at hmul
    refine hmul.trans ?_
    have hvm_mul : ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k * p - n) ≤
        44 + (k : ℝ) := by
      calc
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (k * p - n)
            ≤ 1 * (44 + (k : ℝ)) :=
          mul_le_mul hvm_n hvm_m ArithmeticFunction.vonMangoldt_nonneg zero_le_one
        _ = 44 + (k : ℝ) := one_mul _
    gcongr
  rw [hIeven_eq]
  have hsum_J : (∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n)) ≤
      (64 + (k : ℝ)) * ((44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
        Real.exp (-42 * (k : ℝ))) := by
    calc
      (∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n))
          ≤ ∑ _n ∈ J, (44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
              Real.exp (-42 * (k : ℝ)) := Finset.sum_le_sum hterm
      _ = (J.card : ℝ) * ((44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
            Real.exp (-42 * (k : ℝ))) := by simp
      _ ≤ (64 + (k : ℝ)) * ((44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
            Real.exp (-42 * (k : ℝ))) := by
        have hc : (J.card : ℝ) ≤ 64 + (k : ℝ) := by exact_mod_cast hcard_J
        gcongr
  have hp_le : (p : ℝ) - 1 ≤ (N : ℝ) / 2 := by
    have : (N : ℝ) = 2 * (p : ℝ) := by exact_mod_cast hN
    linarith
  have hJ_nn : 0 ≤ ∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)
  have hkr : (k : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [k]; push_cast; ring
  calc
    ((p : ℝ) - 1) * ((∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n)) +
        ∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n))
        ≤ ((N : ℝ) / 2) * (2 * ((64 + (k : ℝ)) * ((44 + (k : ℝ)) * (N : ℝ)⁻¹ *
            (((k : ℝ) / 4) ^ (2 * j + 1)) * Real.exp (-42 * (k : ℝ))))) := by
      have h1 : (∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n)) +
          (∑ n ∈ J, aReal N j η n * aReal N j η (k * p - n)) ≤
          2 * ((64 + (k : ℝ)) * ((44 + (k : ℝ)) * (N : ℝ)⁻¹ * (((k : ℝ) / 4) ^ (2 * j + 1)) *
            Real.exp (-42 * (k : ℝ)))) := by linarith
      exact mul_le_mul hp_le h1 (by linarith) (by positivity)
    _ = ((64 + (k : ℝ)) * (44 + (k : ℝ))) * (((k : ℝ) / 4) ^ (2 * j + 1)) *
          Real.exp (-42 * (k : ℝ)) := by
      field_simp [hNr_pos.ne']
    _ = _ := by rw [hkr]

private lemma odd_tail_geom {j : ℕ} (hj : j ≤ 60) (m : ℕ) :
    ((64 + (2 * ((m + 1 : ℕ) : ℝ) + 1)) * (44 + (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
        (((2 * ((m + 1 : ℕ) : ℝ) + 1) / 4) ^ (2 * j + 1)) *
        Real.exp (-42 * (2 * ((m + 1 : ℕ) : ℝ) + 1)) ≤
      (67 * 47 : ℝ) * ((3 / 4 : ℝ) ^ (2 * j + 1)) * Real.exp (-126) * (1 / 2 : ℝ) ^ m := by
  have hen84 : Real.exp (-84) ≤ 1 / ((3025 : ℝ) * 10 ^ 33) := exp_neg_84_lt.le
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    set x : ℝ := 2 * ((m + 1 : ℕ) : ℝ) + 1
    have hx3 : (3 : ℝ) ≤ x := by dsimp only [x]; push_cast; linarith
    have hx_pos : 0 < x := by linarith
    have hnext : 2 * ((m + 1 + 1 : ℕ) : ℝ) + 1 = x + 2 := by dsimp only [x]; push_cast; ring
    rw [hnext]
    have h64 : 64 + (x + 2) ≤ 2 * (64 + x) := by linarith
    have h44 : 44 + (x + 2) ≤ 2 * (44 + x) := by linarith
    have hrat : (x + 2) / x ≤ 5 / 3 := by
      rw [div_le_div_iff₀ hx_pos (by norm_num)]
      linarith
    have hpow : ((x + 2) / x) ^ (2 * j + 1) ≤ (5 / 3 : ℝ) ^ (121 : ℕ) := by
      have h1 : ((x + 2) / x) ^ (2 * j + 1) ≤ (5 / 3 : ℝ) ^ (2 * j + 1) :=
        pow_le_pow_left₀ (by positivity) hrat _
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hratio : 4 * (5 / 3 : ℝ) ^ (121 : ℕ) * Real.exp (-84) ≤ 1 / 2 := by
      calc
        4 * (5 / 3 : ℝ) ^ (121 : ℕ) * Real.exp (-84)
            ≤ 4 * (5 / 3 : ℝ) ^ (121 : ℕ) * (1 / ((3025 : ℝ) * 10 ^ 33)) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have hpow_split : ((x + 2) / 4) ^ (2 * j + 1) =
        ((x + 2) / x) ^ (2 * j + 1) * (x / 4) ^ (2 * j + 1) := by
      rw [← mul_pow]
      congr 1
      field_simp [hx_pos.ne']
    have hexp_split : Real.exp (-42 * (x + 2)) = Real.exp (-42 * x) * Real.exp (-84) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpow_split, hexp_split]
    calc
      (64 + (x + 2)) * (44 + (x + 2)) *
          (((x + 2) / x) ^ (2 * j + 1) * (x / 4) ^ (2 * j + 1)) *
          (Real.exp (-42 * x) * Real.exp (-84))
          ≤ (2 * (64 + x)) * (2 * (44 + x)) *
              ((5 / 3 : ℝ) ^ (121 : ℕ) * (x / 4) ^ (2 * j + 1)) *
              (Real.exp (-42 * x) * Real.exp (-84)) := by gcongr
      _ = (4 * (5 / 3 : ℝ) ^ (121 : ℕ) * Real.exp (-84)) *
            ((64 + x) * (44 + x) * (x / 4) ^ (2 * j + 1) * Real.exp (-42 * x)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((67 * 47 : ℝ) * (3 / 4 : ℝ) ^ (2 * j + 1) *
            Real.exp (-126) * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul hratio ih (by positivity) (by norm_num)
      _ = (67 * 47 : ℝ) * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) * (1 / 2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring

private lemma odd_sum_upper {p N j : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ≤ 60) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    Summable (fun r : ℕ => ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)) ∧
    (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)) ≤
      3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) +
        7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) := by
  have hp_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    linarith
  let g : ℕ → ℝ := fun r => ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)
  have hg_nn : ∀ r : ℕ, 0 ≤ g r := fun r => mul_nonneg hp_nn (sliceSum_nonneg hη1 _)
  have hg0 : g 0 ≤ 3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) := by
    have h := odd_slice_bound hp hp1 hp2 hN hη1 (j := j) (r := 0)
    simp only [Nat.cast_zero, mul_zero, zero_add] at h
    calc
      g 0 ≤ (64 + 1) * (44 + 1) * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42 * 1) := h
      _ = 2925 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) := by norm_num
      _ ≤ 3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) := by gcongr; norm_num
  set C3 : ℝ := (67 * 47 : ℝ) * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126)
  have htail_pt : ∀ m : ℕ, g (m + 1) ≤ C3 * (1 / 2 : ℝ) ^ m := fun m =>
    (odd_slice_bound hp hp1 hp2 hN hη1 (j := j) (r := m + 1)).trans (odd_tail_geom hj m)
  have hgeom_sum : Summable (fun m : ℕ => C3 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C3
  have htail_sum : Summable (fun m : ℕ => g (m + 1)) :=
    Summable.of_nonneg_of_le (fun m => hg_nn (m + 1)) htail_pt hgeom_sum
  have hg_sum : Summable g := (summable_nat_add_iff 1).mp htail_sum
  refine ⟨hg_sum, ?_⟩
  rw [hg_sum.tsum_eq_zero_add]
  have htail_le : (∑' m : ℕ, g (m + 1)) ≤ 7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) := by
    calc
      (∑' m : ℕ, g (m + 1))
          ≤ ∑' m : ℕ, C3 * (1 / 2 : ℝ) ^ m := htail_sum.tsum_le_tsum htail_pt hgeom_sum
      _ = C3 * 2 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      _ = 6298 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) := by dsimp only [C3]; ring
      _ ≤ 7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) := by gcongr; norm_num
  linarith

private lemma odd_bound_le_tiny_main {N j : ℕ}
    (hN1 : 4000000000000000000 ≤ N) (hj : j ∈ activeSet) :
    3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) +
      7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) ≤
    (1 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
      ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
        (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
  have hN1r : (4000000000000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hgam : ((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * 3 ≤
      (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 := by
    rw [gamma_half_sq j]
    gcongr
  have hlhs : 3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-42) +
      7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * Real.exp (-126) ≤
      3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * (1 / (10 : ℝ) ^ 18) +
      7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * (1 / (10 : ℝ) ^ 54) := by
    have h1 := exp_neg_42_lt.le
    have h2 := exp_neg_126_lt.le
    gcongr
  have hrhs : (1 / 1000 : ℝ) * 4000000000000000000 *
      (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * 3) *
      ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
        (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) ≤
      (1 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
      ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
        (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
    gcongr
  have hmid : 3000 * (1 / 4 : ℝ) ^ (2 * j + 1) * (1 / (10 : ℝ) ^ 18) +
      7000 * (3 / 4 : ℝ) ^ (2 * j + 1) * (1 / (10 : ℝ) ^ 54) ≤
      (1 / 1000 : ℝ) * 4000000000000000000 *
      (((Nat.doubleFactorial (2 * j + 1) : ℝ) ^ 2 / (4 : ℝ) ^ (j + 1)) * 3) *
      ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
        (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) := by
    simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Nat.doubleFactorial]
  exact (hlhs.trans hmid).trans hrhs

/-! ### Combine even and odd slices into `antidiagSum_upper` -/

private lemma antidiagSum_le_even_add_odd {p N j : ℕ} (hp : 1 ≤ p) {η : ℝ} (hη1 : η ≤ 1 / 16)
    (heven : Summable (fun r : ℕ => ((p : ℝ) - 1) * sliceSum p N j η (2 * r)))
    (hodd : Summable (fun r : ℕ => ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1))) :
    antidiagSum p N j η ≤
      (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r)) +
      (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)) := by
  have hp_pos : 0 < p := by omega
  have hp_nn : 0 ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let term : ℕ × ℕ → ℝ := fun q =>
    if ¬ p ∣ q.1 ∧ ¬ p ∣ q.2 ∧ p ∣ (q.1 + q.2) then
      aReal N j η q.1 * aReal N j η q.2 *
        (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2
    else 0
  have hterm_nn : ∀ q : ℕ × ℕ, 0 ≤ term q := fun q => by
    dsimp only [term]
    split_ifs
    · exact mul_nonneg (mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)) (sq_nonneg _)
    · exact le_rfl
  unfold antidiagSum
  have hfin : ∀ s : Finset (ℕ × ℕ),
      ((p : ℝ) - 1) * (∑ q ∈ s, term q) ≤
        (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r)) +
        (∑' r : ℕ, ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)) := by
    intro s
    let K : ℕ := s.sup (fun q => (q.1 + q.2) / p) + 1
    let S : ℕ → Finset (ℕ × ℕ) := fun k =>
      (Finset.Icc 1 (k * p - 1)).image (fun n => (n, k * p - n))
    let B : Finset (ℕ × ℕ) := (Finset.Icc 1 K).biUnion S
    have hsum_s : (∑ q ∈ s, term q) ≤ ∑ q ∈ B, aReal N j η q.1 * aReal N j η q.2 := by
      have h1 : (∑ q ∈ s, term q) ≤ ∑ q ∈ s.filter (fun q => q ∈ B), aReal N j η q.1 * aReal N j η q.2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun q hqs => ?_
        split_ifs with hqB
        · dsimp only [term]
          split_ifs
          · calc
              aReal N j η q.1 * aReal N j η q.2 *
                  (Real.sinc (Real.pi * ((q.1 : ℝ) - (q.2 : ℝ)) / (N : ℝ))) ^ 2
                  ≤ aReal N j η q.1 * aReal N j η q.2 * 1 :=
                mul_le_mul_of_nonneg_left (sinc_sq_le_one _)
                  (mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _))
              _ = aReal N j η q.1 * aReal N j η q.2 := mul_one _
          · exact mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)
        · dsimp only [term]
          split_ifs with hcond
          · by_cases h0 : q.1 = 0 ∨ q.2 = 0
            · rcases h0 with h1 | h2
              · simp [aReal, h1]
              · simp [aReal, h2]
            · push Not at h0
              exfalso
              apply hqB
              refine Finset.mem_biUnion.mpr ⟨(q.1 + q.2) / p, ?_, ?_⟩
              · have hdvd := hcond.2.2
                have hmul : (q.1 + q.2) / p * p = q.1 + q.2 := Nat.div_mul_cancel hdvd
                have hk1 : 1 ≤ (q.1 + q.2) / p := by
                  by_contra hlt
                  have h0' : (q.1 + q.2) / p = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
                  rw [h0', zero_mul] at hmul
                  omega
                have hkK : (q.1 + q.2) / p ≤ K :=
                  le_trans (Finset.le_sup (f := fun q : ℕ × ℕ => (q.1 + q.2) / p) hqs) (Nat.le_succ _)
                exact Finset.mem_Icc.mpr ⟨hk1, hkK⟩
              · have hmul : (q.1 + q.2) / p * p = q.1 + q.2 := Nat.div_mul_cancel hcond.2.2
                refine Finset.mem_image.mpr ⟨q.1, Finset.mem_Icc.mpr ⟨by omega, by rw [hmul]; omega⟩, ?_⟩
                ext
                · rfl
                · dsimp only; rw [hmul]; omega
          · exact le_rfl
      have h2 : (∑ q ∈ s.filter (fun q => q ∈ B), aReal N j η q.1 * aReal N j η q.2) ≤
          ∑ q ∈ B, aReal N j η q.1 * aReal N j η q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
          fun _ _ _ => mul_nonneg (aReal_nonneg hη1 _) (aReal_nonneg hη1 _)
      exact h1.trans h2
    have hdisj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint S := by
      intro k1 _ k2 _ hne
      change Disjoint (S k1) (S k2)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨n1, hn1, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨n2, hn2, heq⟩ := Finset.mem_image.mp hq2
      have h1 := (Finset.mem_Icc.mp hn1).2
      have h2 := (Finset.mem_Icc.mp hn2).2
      have hfst : n2 = n1 := congr_arg Prod.fst heq
      have hsnd : k2 * p - n2 = k1 * p - n1 := congr_arg Prod.snd heq
      have hsum : k2 * p = k1 * p := by omega
      exact hne ((Nat.mul_right_cancel hp_pos hsum).symm)
    have hB_eq : (∑ q ∈ B, aReal N j η q.1 * aReal N j η q.2) =
        ∑ k ∈ Finset.Icc 1 K, sliceSum p N j η k := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinj : Set.InjOn (fun n : ℕ => (n, k * p - n)) (Finset.Icc 1 (k * p - 1) : Set ℕ) := by
        intro a _ b _ hab
        exact congr_arg Prod.fst hab
      exact Finset.sum_image hinj
    have hsplit_K : (∑ k ∈ Finset.Icc 1 K, ((p : ℝ) - 1) * sliceSum p N j η k) ≤
        (∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r)) +
        (∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k => Even k)
        (fun k => ((p : ℝ) - 1) * sliceSum p N j η k)).symm
      rw [hpart]
      have hev : (∑ k ∈ (Finset.Icc 1 K).filter (fun k => Even k),
            ((p : ℝ) - 1) * sliceSum p N j η k) ≤
          ∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r) := by
        have hsub : (Finset.Icc 1 K).filter (fun k => Even k) ⊆
            (Finset.range (K + 1)).image (fun r => 2 * r) := by
          intro k hk
          have hk' := Finset.mem_filter.mp hk
          obtain ⟨r, hr⟩ := hk'.2
          have hK := (Finset.mem_Icc.mp hk'.1).2
          exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ k ∈ (Finset.Icc 1 K).filter (fun k => Even k), ((p : ℝ) - 1) * sliceSum p N j η k)
              ≤ ∑ k ∈ (Finset.range (K + 1)).image (fun r => 2 * r),
                  ((p : ℝ) - 1) * sliceSum p N j η k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ => mul_nonneg hp_nn (sliceSum_nonneg hη1 _)
          _ = ∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r) :=
            Finset.sum_image (fun a _ b _ hab => by omega)
      have hod : (∑ k ∈ (Finset.Icc 1 K).filter (fun k => ¬ Even k),
            ((p : ℝ) - 1) * sliceSum p N j η k) ≤
          ∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1) := by
        have hsub : (Finset.Icc 1 K).filter (fun k => ¬ Even k) ⊆
            (Finset.range (K + 1)).image (fun r => 2 * r + 1) := by
          intro k hk
          have hk' := Finset.mem_filter.mp hk
          obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hk'.2
          have hK := (Finset.mem_Icc.mp hk'.1).2
          exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          (∑ k ∈ (Finset.Icc 1 K).filter (fun k => ¬ Even k), ((p : ℝ) - 1) * sliceSum p N j η k)
              ≤ ∑ k ∈ (Finset.range (K + 1)).image (fun r => 2 * r + 1),
                  ((p : ℝ) - 1) * sliceSum p N j η k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun _ _ _ => mul_nonneg hp_nn (sliceSum_nonneg hη1 _)
          _ = ∑ r ∈ Finset.range (K + 1), ((p : ℝ) - 1) * sliceSum p N j η (2 * r + 1) :=
            Finset.sum_image (fun a _ b _ hab => by omega)
      exact add_le_add hev hod
    have hev_ts := heven.sum_le_tsum (Finset.range (K + 1))
      (fun r _ => mul_nonneg hp_nn (sliceSum_nonneg hη1 _))
    have hod_ts := hodd.sum_le_tsum (Finset.range (K + 1))
      (fun r _ => mul_nonneg hp_nn (sliceSum_nonneg hη1 _))
    calc
      ((p : ℝ) - 1) * (∑ q ∈ s, term q)
          ≤ ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 K, sliceSum p N j η k) := by
        rw [← hB_eq]
        exact mul_le_mul_of_nonneg_left hsum_s hp_nn
      _ = ∑ k ∈ Finset.Icc 1 K, ((p : ℝ) - 1) * sliceSum p N j η k := Finset.mul_sum _ _ _
      _ ≤ _ := hsplit_K.trans (add_le_add hev_ts hod_ts)
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_le (fun q => mul_nonneg hp_nn (hterm_nn q)) fun s => ?_
  rw [← Finset.mul_sum]
  exact hfin s

lemma antidiagSum_upper (hpsi : SchoenfeldPsiHyp) {p N j : ℕ}
    (hp : p.Prime) (hp1 : 2000000000000000000 < p) (hp2 : p ≤ 4000000000000000000)
    (hN : N = 2 * p) (hj : j ∈ activeSet) {η : ℝ} (hη1 : η ≤ 1 / 16) :
    antidiagSum p N j η ≤
      (1 / 1000 : ℝ) * (N : ℝ) * (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 *
        ((3 / 4 : ℝ) / ((7066 : ℝ) ^ (j + 1) * (8406 / 100 : ℝ)) +
          (1 / 4 : ℝ) / ((7096 : ℝ) ^ (j + 1) * (8424 / 100 : ℝ))) +
      (101 / 100 : ℝ) * (1 / 2 : ℝ) * (218 / 5 : ℝ) * (N : ℝ) *
        (Real.Gamma ((j : ℝ) + 3 / 2)) ^ 2 / ((2 * j + 2).factorial : ℝ) *
        Real.exp (-84) *
        (1 + (45 / (218 / 5 : ℝ)) * (2 : ℝ) ^ (2 * j + 2) * Real.exp (-84) +
          1 / 1000000) := by
  have hj60 : j ≤ 60 := by
    simp only [activeSet, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hN1 : 4000000000000000000 ≤ N := by omega
  obtain ⟨hev_sum, hev_le⟩ := even_sum_upper hpsi hp1 hp2 hN hj60 hη1
  obtain ⟨hod_sum, hod_le⟩ := odd_sum_upper hp hp1 hp2 hN hj60 hη1
  have hcomb := antidiagSum_le_even_add_odd hp.one_le hη1 hev_sum hod_sum
  have hodd_tiny := odd_bound_le_tiny_main hN1 hj
  linarith

end
end RefuteMatchingBudget
