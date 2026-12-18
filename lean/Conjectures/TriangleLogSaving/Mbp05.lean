import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Proof of L-triangle-log-saving-mbp05: approximate recovery of the zero-hit
probability from truncated binomial moments on {0, ..., m}.

Upper bound: explicit degree-<=r polynomial built from Chebyshev zero-canceling
factors on {1, ..., k} multiplied by a shifted Chebyshev polynomial on [k+1, m]
(cf. Linial-Nisan 1990, Kahn-Linial-Samorodnitsky 1996).
Lower bound: exact integer nodes x_0 = 0, x_{k+1} = 1 + 8*k^2 giving constant
Lagrange mass ratio >= 1/4 for m_0 >= 1 + 8*r_0^2, lifted via s-fold polynomial
convolution (and direct (1 - X)^(r+1) for r >= m/20).
-/

namespace Mbp05Proof

open Finset Polynomial
open scoped BigOperators

noncomputable section

/-! ### Part 1: Basic elementary real and natural inequalities -/

private lemma prod_le_one_nn {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 : 0 ≤ f a := hf0 a (mem_insert_self a s)
    have h2 : f a ≤ 1 := hf1 a (mem_insert_self a s)
    have h3 : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => hf0 i (mem_insert_of_mem hi)
    have h4 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => hf0 i (mem_insert_of_mem hi)) (fun i hi => hf1 i (mem_insert_of_mem hi))
    nlinarith

private lemma prod_le_prod_nn {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => hf0 i (mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma prod_Icc_one_eq_factorial (n : ℕ) : ∏ j ∈ Icc 1 n, j = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext x; simp; omega
    rw [this, prod_insert (by simp), ih, Nat.factorial_succ]

private lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hstrong : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; norm_num
        · have hm1 : 1 ≤ m := by omega
          have hmem : m + 1 ∉ Icc 1 m := by simp
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext k
            simp only [mem_Icc, mem_insert]
            omega
          rw [hIcc, sum_insert hmem]
          have ih' := ih hm1
          have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / (m : ℝ) - 1 / (((m + 1 : ℕ) : ℝ)) := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            push_cast
            rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
    have h1 := hstrong n (by omega)
    have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

private lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Icc 1 n, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : n + 1 ∉ Icc 1 n := by simp
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert hmem]
    have hs1 : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hs0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
      nlinarith [hsq1, hsq0]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      rw [div_le_iff₀ hs1]
      nlinarith [hdiff, hle, hs0, hs1]
    linarith

private lemma exp_three_halves_le_frac {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Real.exp (3 * s / 2) ≤ (1 + s) / (1 - s) := by
  have h1 : 1 - s / 2 ≤ Real.exp (-s / 2) := by
    have := Real.add_one_le_exp (-s / 2)
    linarith
  have hpos : 0 < 1 - s / 2 := by linarith
  have hcube : (1 - s / 2) ^ 3 ≤ Real.exp (-3 * s / 2) := by
    calc
      (1 - s / 2) ^ 3 ≤ Real.exp (-s / 2) ^ 3 := pow_le_pow_left₀ hpos.le h1 3
      _ = Real.exp (3 * (-s / 2)) := (Real.exp_nat_mul (-s / 2) 3).symm
      _ = Real.exp (-3 * s / 2) := by ring_nf
  have hmul : (1 - s / 2) ^ 3 * Real.exp (3 * s / 2) ≤ 1 := by
    calc
      (1 - s / 2) ^ 3 * Real.exp (3 * s / 2)
          ≤ Real.exp (-3 * s / 2) * Real.exp (3 * s / 2) :=
        mul_le_mul_of_nonneg_right hcube (Real.exp_pos _).le
      _ = Real.exp (-3 * s / 2 + 3 * s / 2) := (Real.exp_add _ _).symm
      _ = 1 := by rw [show -3 * s / 2 + 3 * s / 2 = 0 by ring, Real.exp_zero]
  have hpoly : 1 - s ≤ (1 + s) * (1 - s / 2) ^ 3 := by
    have hfac : (1 + s) * (1 - s / 2) ^ 3 - (1 - s) =
        (s / 8) * ((2 - s) * ((1 - s) ^ 2 + 1) + s ^ 2) := by ring
    have hnn : 0 ≤ (s / 8) * ((2 - s) * ((1 - s) ^ 2 + 1) + s ^ 2) := by
      have : 0 ≤ 2 - s := by linarith
      positivity
    linarith
  have h1s : 0 < 1 - s := by linarith
  rw [le_div_iff₀ h1s]
  have hinv : Real.exp (3 * s / 2) ≤ 1 / (1 - s / 2) ^ 3 := by
    rw [le_div_iff₀ (pow_pos hpos 3)]
    linarith
  have hle2 : (1 - s) / (1 - s / 2) ^ 3 ≤ 1 + s := by
    rw [div_le_iff₀ (pow_pos hpos 3)]
    linarith
  calc
    Real.exp (3 * s / 2) * (1 - s)
        ≤ (1 / (1 - s / 2) ^ 3) * (1 - s) := mul_le_mul_of_nonneg_right hinv h1s.le
    _ = (1 - s) / (1 - s / 2) ^ 3 := by ring
    _ ≤ 1 + s := hle2

private lemma two_mul_div_one_add_le_exp {M t : ℝ} (hM0 : 0 ≤ M) (ht0 : 0 ≤ t)
    (hMt : M ≤ Real.exp (-t)) :
    2 * M / (1 + M) ≤ Real.exp (-t / 3) := by
  have h1 : 2 * M / (1 + M) ≤ 2 * Real.exp (-t) / (1 + Real.exp (-t)) := by
    have hden1 : 0 < 1 + M := by linarith
    have hden2 : 0 < 1 + Real.exp (-t) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have h2 : 2 * Real.exp (-t) / (1 + Real.exp (-t)) ≤ Real.exp (-t / 3) := by
    set y := Real.exp (t / 3)
    have hy1 : 1 ≤ y := Real.one_le_exp (by linarith)
    have hypos : 0 < y := by linarith
    have hy3 : y ^ 3 = Real.exp t := by
      dsimp [y]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_neg : Real.exp (-t) = (y ^ 3)⁻¹ := by
      rw [Real.exp_neg, hy3]
    have hexp_neg3 : Real.exp (-t / 3) = y⁻¹ := by
      rw [show -t / 3 = -(t / 3) by ring, Real.exp_neg]
    rw [hexp_neg, hexp_neg3]
    have hden : 0 < 1 + (y ^ 3)⁻¹ := by positivity
    rw [div_le_iff₀ hden]
    have hkey : 0 ≤ (y - 1) * (y ^ 2 + y - 1) := by
      have hq : 0 ≤ y ^ 2 + y - 1 := by nlinarith
      exact mul_nonneg (by linarith) hq
    have hrat : 2 * (y ^ 3)⁻¹ ≤ y⁻¹ * (1 + (y ^ 3)⁻¹) := by
      have hgoal : 2 * y ≤ y ^ 3 + 1 := by nlinarith
      have hdiv : (2 * y) / y ^ 4 ≤ (y ^ 3 + 1) / y ^ 4 :=
        div_le_div_of_nonneg_right hgoal (by positivity)
      have hl : (2 * y) / y ^ 4 = 2 * (y ^ 3)⁻¹ := by field_simp [hypos.ne']
      have hr : (y ^ 3 + 1) / y ^ 4 = y⁻¹ * (1 + (y ^ 3)⁻¹) := by field_simp [hypos.ne']
      linarith
    exact hrat
  exact h1.trans h2

/-! ### Part 2: Polynomial binomial basis and moments -/

private def binomPoly (j : ℕ) : Polynomial ℝ :=
  C ((j.factorial : ℝ)⁻¹) * ∏ t ∈ range j, (X - C (t : ℝ))

private lemma natDegree_binomPoly (j : ℕ) : (binomPoly j).natDegree = j := by
  unfold binomPoly
  have hfac : ((j.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  rw [natDegree_C_mul hfac]
  have hmon : (∏ t ∈ range j, (X - C (t : ℝ))).Monic :=
    monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)
  rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]

private lemma leadingCoeff_binomPoly (j : ℕ) :
    (binomPoly j).leadingCoeff = (j.factorial : ℝ)⁻¹ := by
  unfold binomPoly
  have hmon : (∏ t ∈ range j, (X - C (t : ℝ))).Monic :=
    monic_prod_of_monic _ _ (fun t _ => monic_X_sub_C _)
  rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]

private lemma eval_binomPoly_nat (j i : ℕ) :
    (binomPoly j).eval (i : ℝ) = (i.choose j : ℝ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_prod]
  have hprod : (∏ t ∈ range j, (X - C (t : ℝ)).eval (i : ℝ)) =
      ((i.descFactorial j : ℕ) : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, ih, Nat.descFactorial_succ, eval_sub, eval_X, eval_C]
      by_cases h : j ≤ i
      · rw [Nat.cast_mul, Nat.cast_sub h, mul_comm]
      · have hlt : i < j := lt_of_not_ge h
        have hzero : i.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
        simp [hzero]
  rw [hprod]
  have hch := Nat.descFactorial_eq_factorial_mul_choose i j
  have hcast : ((i.descFactorial j : ℕ) : ℝ) = (j.factorial : ℝ) * (i.choose j : ℝ) := by
    exact_mod_cast hch
  rw [hcast]
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hfac]

private lemma poly_eq_sum_binomPoly (P : Polynomial ℝ) (r : ℕ) (hdeg : P.natDegree ≤ r) :
    ∃ a : ℕ → ℝ, P = ∑ j ∈ range (r + 1), C (a j) * binomPoly j := by
  induction r generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [sum_range_one]
    have hP : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    conv_lhs => rw [hP]
    simp [binomPoly]
  | succ r ih =>
    by_cases hle : P.natDegree ≤ r
    · obtain ⟨a, ha⟩ := ih P hle
      refine ⟨fun j => if j ≤ r then a j else 0, ?_⟩
      rw [sum_range_succ]
      simp only [Nat.not_le.mpr (Nat.lt_succ_self r), ite_false, map_zero, zero_mul, add_zero]
      rw [ha]
      refine sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp [hjr]
    · have hdeq : P.natDegree = r + 1 := by omega
      let c := P.leadingCoeff * ((r + 1).factorial : ℝ)
      let Q := P - C c * binomPoly (r + 1)
      have hQdeg : Q.natDegree ≤ r := by
        have hcoeff : ∀ k ≥ r + 1, Q.coeff k = 0 := by
          intro k hk
          dsimp only [Q]
          rw [coeff_sub, coeff_C_mul]
          rcases eq_or_lt_of_le hk with rfl | hgt
          · have h1 : P.coeff (r + 1) = P.leadingCoeff := by rw [← hdeq]; rfl
            have h2 : (binomPoly (r + 1)).coeff (r + 1) = ((r + 1).factorial : ℝ)⁻¹ := by
              have hdegb : (binomPoly (r + 1)).natDegree = r + 1 := natDegree_binomPoly (r + 1)
              have hlc := leadingCoeff_binomPoly (r + 1)
              rw [Polynomial.leadingCoeff, hdegb] at hlc
              exact hlc
            rw [h1, h2]
            have hfac : ((r + 1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
            dsimp only [c]
            rw [mul_assoc, mul_inv_cancel₀ hfac, mul_one, sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),
              coeff_eq_zero_of_natDegree_lt (by rw [natDegree_binomPoly]; omega)]
            ring
        by_contra hgt
        push Not at hgt
        have hne : Q.coeff Q.natDegree ≠ 0 := by
          intro h0
          have hQ0 : Q = 0 := leadingCoeff_eq_zero.mp h0
          rw [hQ0, natDegree_zero] at hgt
          omega
        exact hne (hcoeff Q.natDegree hgt)
      obtain ⟨a, ha⟩ := ih Q hQdeg
      refine ⟨fun j => if j ≤ r then a j else c, ?_⟩
      rw [sum_range_succ]
      simp only [Nat.not_le.mpr (Nat.lt_succ_self r), ite_false]
      have hsum : (∑ j ∈ range (r + 1), C (if j ≤ r then a j else c) * binomPoly j) = Q := by
        rw [ha]
        refine sum_congr rfl fun j hj => ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp [hjr]
      rw [hsum]
      dsimp only [Q]
      ring

private lemma sum_eval_eq_of_obs_eq {m r : ℕ} {p q : ℕ → ℝ}
    (hobs : ∀ j ≤ r, ∑ i ∈ range (m + 1), p i * (i.choose j : ℝ) =
      ∑ i ∈ range (m + 1), q i * (i.choose j : ℝ))
    (P : Polynomial ℝ) (hdeg : P.natDegree ≤ r) :
    ∑ i ∈ range (m + 1), p i * P.eval (i : ℝ) =
      ∑ i ∈ range (m + 1), q i * P.eval (i : ℝ) := by
  obtain ⟨a, rfl⟩ := poly_eq_sum_binomPoly P r hdeg
  have hrew : ∀ f : ℕ → ℝ,
      ∑ i ∈ range (m + 1), f i * (∑ j ∈ range (r + 1), C (a j) * binomPoly j).eval (i : ℝ) =
        ∑ j ∈ range (r + 1), a j * ∑ i ∈ range (m + 1), f i * (i.choose j : ℝ) := by
    intro f
    simp_rw [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_binomPoly_nat, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hrew p, hrew q]
  refine sum_congr rfl fun j hj => ?_
  rw [hobs j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

/-! ### Part 3: Chebyshev evaluation and upper bound polynomial -/

private lemma T_eval_half_add_inv (d : ℕ) {a : ℝ} (ha : a ≠ 0) :
    (Chebyshev.T ℝ d).eval ((a + a⁻¹) / 2) = (a ^ d + (a⁻¹) ^ d) / 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => simp [Chebyshev.T_zero]
    | 1 => simp [Chebyshev.T_one]
    | d + 2 =>
      have hrec : Chebyshev.T ℝ ((d + 2 : ℕ) : ℤ) =
          2 * X * Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (d : ℤ) := by
        have := Chebyshev.T_add_two ℝ (d : ℤ)
        push_cast at this ⊢
        exact this
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
        ih (d + 1) (by omega), ih d (by omega)]
      simp only [inv_pow]
      field_simp [ha]
      ring

private lemma abs_T_eval_le_one {d : ℕ} {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(Chebyshev.T ℝ d).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx1 hx2
  rw [← hcos, Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

private lemma T_eval_ge_one {d : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ (Chebyshev.T ℝ d).eval x := by
  set a := x + Real.sqrt (x ^ 2 - 1)
  have hsq : 0 ≤ x ^ 2 - 1 := by nlinarith
  have ha1 : 1 ≤ a := by
    have : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have ha0 : a ≠ 0 := by linarith
  have hinv : a⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
    have hmul : a * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
      dsimp [a]
      have hss : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hsq
      nlinarith
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hx_eq : (a + a⁻¹) / 2 = x := by
    rw [hinv]
    dsimp [a]
    ring
  rw [← hx_eq, T_eval_half_add_inv d ha0]
  have h1 : 0 ≤ (a ^ d - 1) ^ 2 := sq_nonneg _
  have hpos : 0 < a ^ d := pow_pos (by linarith) d
  have h2 : 2 ≤ a ^ d + (a⁻¹) ^ d := by
    rw [inv_pow]
    have : (a ^ d + (a ^ d)⁻¹) * a ^ d = (a ^ d) ^ 2 + 1 := by field_simp [hpos.ne']
    nlinarith
  linarith

private lemma T_eval_mono {d : ℕ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (Chebyshev.T ℝ d).eval x ≤ (Chebyshev.T ℝ d).eval y := by
  set a := x + Real.sqrt (x ^ 2 - 1)
  set b := y + Real.sqrt (y ^ 2 - 1)
  have hsqx : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hsqy : 0 ≤ y ^ 2 - 1 := by nlinarith
  have ha1 : 1 ≤ a := by have := Real.sqrt_nonneg (x ^ 2 - 1); linarith
  have hb1 : 1 ≤ b := by have := Real.sqrt_nonneg (y ^ 2 - 1); linarith
  have hab : a ≤ b := by
    have hsr : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hx_eq : (a + a⁻¹) / 2 = x := by
    have hmul : a * (x - Real.sqrt (x ^ 2 - 1)) = 1 := by
      dsimp [a]; have := Real.sq_sqrt hsqx; nlinarith
    rw [← eq_inv_of_mul_eq_one_right hmul]; dsimp [a]; ring
  have hy_eq : (b + b⁻¹) / 2 = y := by
    have hmul : b * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by
      dsimp [b]; have := Real.sq_sqrt hsqy; nlinarith
    rw [← eq_inv_of_mul_eq_one_right hmul]; dsimp [b]; ring
  rw [← hx_eq, ← hy_eq, T_eval_half_add_inv d (by linarith), T_eval_half_add_inv d (by linarith)]
  have hpow : a ^ d ≤ b ^ d := pow_le_pow_left₀ (by linarith) hab d
  have ha_p : 1 ≤ a ^ d := one_le_pow₀ ha1
  have hb_p : 1 ≤ b ^ d := one_le_pow₀ hb1
  have hdiff : (b ^ d + (b⁻¹) ^ d) - (a ^ d + (a⁻¹) ^ d) =
      (b ^ d - a ^ d) * (1 - (a ^ d * b ^ d)⁻¹) := by
    rw [inv_pow, inv_pow]
    field_simp [(by linarith : a ^ d ≠ 0), (by linarith : b ^ d ≠ 0)]
    ring
  have hge1 : 1 ≤ a ^ d * b ^ d := by nlinarith
  have hinv_le : (a ^ d * b ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hnn : 0 ≤ (b ^ d - a ^ d) * (1 - (a ^ d * b ^ d)⁻¹) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma T_eval_ratio_ge {d : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (3 * (d : ℝ) * Real.sqrt t / 2) / 2 ≤
      (Chebyshev.T ℝ d).eval ((1 + t) / (1 - t)) := by
  set s := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hs1 : s < 1 := by
    have : Real.sqrt t < Real.sqrt 1 := Real.sqrt_lt_sqrt ht0.le ht1
    simpa [s] using this
  have hss : s ^ 2 = t := Real.sq_sqrt ht0.le
  set a := (1 + s) / (1 - s)
  have ha_pos : 0 < a := div_pos (by linarith) (by linarith)
  have havg : (a + a⁻¹) / 2 = (1 + t) / (1 - t) := by
    dsimp [a]
    rw [← hss]
    have h1 : 1 - s ≠ 0 := by linarith
    have h2 : 1 + s ≠ 0 := by linarith
    have h3 : 1 - s ^ 2 ≠ 0 := by nlinarith
    field_simp [h1, h2, h3]
    ring
  rw [← havg, T_eval_half_add_inv d ha_pos.ne']
  have hexp : Real.exp (3 * s / 2) ≤ a := exp_three_halves_le_frac hs0.le hs1
  have hpow : Real.exp (3 * (d : ℝ) * s / 2) ≤ a ^ d := by
    calc
      Real.exp (3 * (d : ℝ) * s / 2)
          = Real.exp ((d : ℝ) * (3 * s / 2)) := by congr 1; ring
      _ = Real.exp (3 * s / 2) ^ d := Real.exp_nat_mul _ d
      _ ≤ a ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hexp d
  have hinv_nn : 0 ≤ (a⁻¹) ^ d := by positivity
  linarith

private lemma zero_cancel_poly (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    let dj := Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ)))
    ∃ g : Polynomial ℝ,
      g.natDegree ≤ dj ∧
      g.eval 0 = 1 ∧
      g.eval (j : ℝ) = 0 ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ) → |g.eval x| ≤ 1 := by
  intro dj
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hmj : (1 : ℝ) < (m : ℝ) / (j : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (j : ℝ))]
    exact_mod_cast hjm
  have hsqrt_gt1 : 1 < Real.sqrt ((m : ℝ) / (j : ℝ)) := by
    have := Real.sqrt_lt_sqrt (by norm_num) hmj
    simpa using this
  have hdj_real : 2 * Real.sqrt ((m : ℝ) / (j : ℝ)) ≤ (dj : ℝ) := Nat.le_ceil _
  have hdj2 : 2 ≤ dj := by
    have : (2 : ℝ) < (dj : ℝ) := by linarith
    have : 2 < dj := by exact_mod_cast this
    omega
  set θ := Real.pi / (2 * (dj : ℝ))
  set z₀ := Real.cos θ
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_le : θ ≤ Real.pi / 4 := by
    dsimp [θ]
    have h4 : (4 : ℝ) ≤ 2 * (dj : ℝ) := by
      have : (2 : ℝ) ≤ (dj : ℝ) := by exact_mod_cast hdj2
      linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
  have hz₀_pos : 0 ≤ z₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hz₀_le1 : z₀ ≤ 1 := Real.cos_le_one θ
  have h1sub : 1 - z₀ ≤ θ ^ 2 / 2 := by
    have hcos := Real.one_sub_sq_div_two_lt_cos hθ_pos.ne'
    linarith
  have hθ_sq : θ ^ 2 / 2 < (j : ℝ) / (m : ℝ) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hθ_lt : θ < 2 / (dj : ℝ) := by
      dsimp [θ]
      have h1 : Real.pi / (2 * (dj : ℝ)) < 4 / (2 * (dj : ℝ)) :=
        div_lt_div_of_pos_right hpi4 (by positivity)
      have h2 : (4 : ℝ) / (2 * (dj : ℝ)) = 2 / (dj : ℝ) := by ring
      linarith
    have hsq1 : θ ^ 2 / 2 < 2 / ((dj : ℝ) ^ 2) := by
      have h1 : θ ^ 2 < (2 / (dj : ℝ)) ^ 2 := by
        nlinarith [hθ_pos, hθ_lt]
      have h2 : (2 / (dj : ℝ)) ^ 2 / 2 = 2 / ((dj : ℝ) ^ 2) := by ring
      linarith
    have hdj_sq : 4 * ((m : ℝ) / (j : ℝ)) ≤ (dj : ℝ) ^ 2 := by
      have : (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) ^ 2 ≤ (dj : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdj_real 2
      have hsq : (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) ^ 2 = 4 * ((m : ℝ) / (j : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        norm_num
      linarith
    have h2 : 2 / ((dj : ℝ) ^ 2) ≤ (j : ℝ) / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hdj_sq hjpos.le
      have hsimp : (j : ℝ) * (4 * ((m : ℝ) / (j : ℝ))) = 4 * (m : ℝ) := by
        field_simp [hjpos.ne']
      rw [hsimp] at this
      linarith
    have h3 : (j : ℝ) / (2 * (m : ℝ)) < (j : ℝ) / (m : ℝ) := by
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      rw [div_lt_div_iff₀ (by positivity) hmpos]
      nlinarith
    linarith
  set slope : ℝ := (1 + z₀) / ((m : ℝ) - (j : ℝ))
  have hmj_pos : 0 < (m : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (m : ℝ) := by exact_mod_cast hjm
    linarith
  have hslope_pos : 0 < slope := div_pos (by linarith) hmj_pos
  let L : Polynomial ℝ := C (z₀ + slope * (j : ℝ)) - C slope * X
  have hL_eval : ∀ x : ℝ, L.eval x = z₀ - slope * (x - (j : ℝ)) := by
    intro x
    simp only [L, eval_sub, eval_C, eval_mul, eval_X]
    ring
  have hL0_ge1 : 1 ≤ L.eval 0 := by
    rw [hL_eval 0]
    have h1 : 1 - z₀ < (j : ℝ) / (m : ℝ) := lt_of_le_of_lt h1sub hθ_sq
    have h2 : (j : ℝ) / (m : ℝ) ≤ slope * (j : ℝ) := by
      dsimp [slope]
      have h1z : (1 : ℝ) ≤ 1 + z₀ := by linarith
      have hm_ge : (m : ℝ) - (j : ℝ) ≤ (m : ℝ) := by
        have : (0 : ℝ) ≤ (j : ℝ) := by positivity
        linarith
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hdiv : 1 / (m : ℝ) ≤ (1 + z₀) / ((m : ℝ) - (j : ℝ)) := by
        rw [div_le_div_iff₀ hm_pos hmj_pos]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hdiv hj_pos.le
      have hrew : (1 : ℝ) / (m : ℝ) * (j : ℝ) = (j : ℝ) / (m : ℝ) := by ring
      linarith
    linarith
  let Q : Polynomial ℝ := (Chebyshev.T ℝ dj).comp L
  have hQ0_ge1 : 1 ≤ Q.eval 0 := by
    rw [eval_comp]
    exact T_eval_ge_one hL0_ge1
  have hQ0_pos : 0 < Q.eval 0 := by linarith
  refine ⟨C (Q.eval 0)⁻¹ * Q, ?_, ?_, ?_, ?_⟩
  · calc
      (C (Q.eval 0)⁻¹ * Q).natDegree ≤ Q.natDegree := natDegree_C_mul_le _ _
      _ ≤ (Chebyshev.T ℝ dj).natDegree * L.natDegree := natDegree_comp_le
      _ ≤ dj * 1 := by
        rw [Chebyshev.natDegree_T]
        have hLdeg : L.natDegree ≤ 1 := by
          dsimp [L]
          refine (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_C, Nat.zero_le]) ?_)
          exact (natDegree_C_mul_le _ _).trans natDegree_X_le
        simpa using Nat.mul_le_mul_left dj hLdeg
      _ = dj := mul_one dj
  · simp [eval_mul, eval_C, hQ0_pos.ne']
  · simp only [eval_mul, eval_C, Q, eval_comp, hL_eval (j : ℝ), sub_self, mul_zero, sub_zero]
    have hTj : (Chebyshev.T ℝ dj).eval z₀ = 0 := by
      dsimp [z₀]
      rw [Chebyshev.T_real_cos]
      have harg : ((dj : ℤ) : ℝ) * θ = Real.pi / 2 := by
        dsimp [θ]
        have hdj_ne : (dj : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hdj_ne]
      rw [harg, Real.cos_pi_div_two]
    rw [hTj, mul_zero]
  · intro x hx0 hxm
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hQ0_pos, inv_mul_le_iff₀ hQ0_pos, mul_one]
    rw [eval_comp]
    have hL_le : L.eval x ≤ L.eval 0 := by
      rw [hL_eval x, hL_eval 0]
      nlinarith
    have hL_ge : -1 ≤ L.eval x := by
      rw [hL_eval x]
      have hmx : x - (j : ℝ) ≤ (m : ℝ) - (j : ℝ) := by linarith
      have hmul : slope * (x - (j : ℝ)) ≤ slope * ((m : ℝ) - (j : ℝ)) :=
        mul_le_mul_of_nonneg_left hmx hslope_pos.le
      have hsm : slope * ((m : ℝ) - (j : ℝ)) = 1 + z₀ := by
        dsimp [slope]
        field_simp [hmj_pos.ne']
      linarith
    by_cases hle1 : L.eval x ≤ 1
    · exact (abs_T_eval_le_one hL_ge hle1).trans hQ0_ge1
    · have hge1 : 1 ≤ L.eval x := le_of_not_ge hle1
      have hnn : 0 ≤ (Chebyshev.T ℝ dj).eval (L.eval x) := by
        linarith [T_eval_ge_one (d := dj) hge1]
      rw [abs_of_nonneg hnn]
      rw [eval_comp]
      exact T_eval_mono hge1 hL_le

private lemma upper_bound_poly (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r ^ 2) (hrm : r < m) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ r ∧
      P.eval 0 = 1 ∧
      ∀ i ∈ Icc 1 m, |P.eval (i : ℝ)| ≤ Real.exp (-((r : ℝ) ^ 2 / (m : ℝ)) / 800) := by
  set u : ℝ := (r : ℝ) ^ 2 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu1 : 1 ≤ u := by
    dsimp [u]
    rw [one_le_div hm_pos]
    exact_mod_cast hmr
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    omega
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    subst hm2
    have : r ≤ 1 := by omega
    nlinarith
  by_cases hu400 : u < 400
  · -- Use shifted Chebyshev T_r on [1, m]
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    let L : Polynomial ℝ := C (((m : ℝ) + 1) / ((m : ℝ) - 1)) - C (2 / ((m : ℝ) - 1)) * X
    have hL_eval : ∀ x : ℝ, L.eval x = ((m : ℝ) + 1 - 2 * x) / ((m : ℝ) - 1) := by
      intro x
      simp only [L, eval_sub, eval_C, eval_mul, eval_X]
      ring
    have hL0 : L.eval 0 = (1 + (1 / (m : ℝ))) / (1 - (1 / (m : ℝ))) := by
      rw [hL_eval 0]
      have h1 : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
      have h2 : 1 - 1 / (m : ℝ) ≠ 0 := by
        have : 1 / (m : ℝ) < 1 := by
          rw [div_lt_one hm_pos]
          have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
          linarith
        linarith
      field_simp [hm_pos.ne', h1, h2]
      ring
    let Q : Polynomial ℝ := (Chebyshev.T ℝ r).comp L
    have hQ0_ge : Real.exp (3 * (r : ℝ) * Real.sqrt (1 / (m : ℝ)) / 2) / 2 ≤ Q.eval 0 := by
      rw [eval_comp, hL0]
      have ht0 : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      have ht1 : 1 / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        linarith
      exact T_eval_ratio_ge ht0 ht1
    have harg : (3 / 2 : ℝ) ≤ 3 * (r : ℝ) * Real.sqrt (1 / (m : ℝ)) / 2 := by
      have hsr : 1 ≤ (r : ℝ) * Real.sqrt (1 / (m : ℝ)) := by
        have hsq : (1 : ℝ) ≤ ((r : ℝ) * Real.sqrt (1 / (m : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have : (r : ℝ) ^ 2 * (1 / (m : ℝ)) = u := by dsimp [u]; ring
          linarith
        have hprod0 : 0 ≤ (r : ℝ) * Real.sqrt (1 / (m : ℝ)) := by positivity
        nlinarith
      linarith
    have hQ0_ge_exp : Real.exp (1 / 2 : ℝ) ≤ Q.eval 0 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have h1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc
          Real.exp (1 / 2 : ℝ) * 2 ≤ Real.exp (1 / 2 : ℝ) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
          _ = Real.exp (1 / 2 + 1) := (Real.exp_add _ _).symm
          _ = Real.exp (3 / 2 : ℝ) := by norm_num
      exact h1.trans ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) (by norm_num)).trans hQ0_ge)
    have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (Real.exp_pos _) hQ0_ge_exp
    refine ⟨C (Q.eval 0)⁻¹ * Q, ?_, ?_, ?_⟩
    · calc
        (C (Q.eval 0)⁻¹ * Q).natDegree ≤ Q.natDegree := natDegree_C_mul_le _ _
        _ ≤ (Chebyshev.T ℝ r).natDegree * L.natDegree := natDegree_comp_le
        _ ≤ r * 1 := by
          rw [Chebyshev.natDegree_T]
          have hLdeg : L.natDegree ≤ 1 := by
            dsimp [L]
            refine (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_C, Nat.zero_le]) ?_)
            exact (natDegree_C_mul_le _ _).trans natDegree_X_le
          simpa using Nat.mul_le_mul_left r hLdeg
        _ = r := mul_one r
    · simp [eval_mul, eval_C, hQ0_pos.ne']
    · intro i hi
      rw [mem_Icc] at hi
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hQ0_pos]
      have hQi : Q.eval (i : ℝ) = (Chebyshev.T ℝ r).eval (L.eval (i : ℝ)) := eval_comp
      rw [hQi]
      have hLi1 : -1 ≤ L.eval (i : ℝ) := by
        rw [hL_eval (i : ℝ), le_div_iff₀ hm1_pos]
        have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.2
        linarith
      have hLi2 : L.eval (i : ℝ) ≤ 1 := by
        rw [hL_eval (i : ℝ), div_le_iff₀ hm1_pos]
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
        linarith
      have hTle : |(Chebyshev.T ℝ r).eval (L.eval (i : ℝ))| ≤ 1 := abs_T_eval_le_one hLi1 hLi2
      calc
        (Q.eval 0)⁻¹ * |(Chebyshev.T ℝ r).eval (L.eval (i : ℝ))|
            ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left hTle (inv_nonneg.mpr hQ0_pos.le)
        _ = (Q.eval 0)⁻¹ := mul_one _
        _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hQ0_ge_exp
        _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
        _ ≤ Real.exp (-u / 800) := Real.exp_le_exp.mpr (by linarith)
  · -- u >= 400: product of k zero-canceling factors * shifted Chebyshev on [k+1, m]
    have hu400' : 400 ≤ u := le_of_not_gt hu400
    set k : ℕ := Nat.floor (u / 100)
    have hk4 : 4 ≤ k := by
      have : (4 : ℝ) ≤ u / 100 := by linarith
      exact Nat.le_floor this
    have hk_le_u : (k : ℝ) ≤ u / 100 := Nat.floor_le (by linarith)
    have hu_lt_k1 : u / 100 < (k : ℝ) + 1 := Nat.lt_floor_add_one (u / 100)
    have hr_gt_400 : 400 ≤ r := by
      have h1 : (400 : ℝ) * (m : ℝ) ≤ (r : ℝ) ^ 2 := by
        have := (le_div_iff₀ hm_pos).mp hu400'
        linarith
      have hrm_r : (r : ℝ) < (m : ℝ) := by exact_mod_cast hrm
      have : (400 : ℝ) < (r : ℝ) := by nlinarith
      have : 400 < r := by exact_mod_cast this
      omega
    have hk_lt_m : k + 1 < m := by
      have hrm_r : (r : ℝ) < (m : ℝ) := by exact_mod_cast hrm
      have hu_lt_r : u < (r : ℝ) := by
        dsimp [u]
        rw [div_lt_iff₀ hm_pos]
        have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
        nlinarith
      have : (k : ℝ) + 1 < (m : ℝ) := by linarith
      exact_mod_cast this
    -- Build zero-canceling polynomials g_j for j in Icc 1 k
    have hex : ∀ j ∈ Icc 1 k, ∃ g : Polynomial ℝ,
        g.natDegree ≤ Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) ∧
        g.eval 0 = 1 ∧ g.eval (j : ℝ) = 0 ∧
        ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ) → |g.eval x| ≤ 1 := by
      intro j hj
      rw [mem_Icc] at hj
      exact zero_cancel_poly m j hj.1 (by omega)
    choose g hg_deg hg0 hgj hg_abs using hex
    let A : Polynomial ℝ := ∏ j ∈ (Icc 1 k).attach, g j.1 j.2
    have hA_deg : A.natDegree ≤ r / 2 := by
      have h1 : A.natDegree ≤ ∑ j ∈ (Icc 1 k).attach, (g j.1 j.2).natDegree :=
        natDegree_prod_le _ _
      have h2 : ∑ j ∈ (Icc 1 k).attach, (g j.1 j.2).natDegree ≤
          ∑ j ∈ Icc 1 k, Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) := by
        rw [← sum_attach (Icc 1 k) (fun j => Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))))]
        exact sum_le_sum fun j _ => hg_deg j.1 j.2
      have h3 : ((∑ j ∈ Icc 1 k, Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) : ℕ) : ℝ) ≤
          4 * Real.sqrt ((m : ℝ) * (k : ℝ)) + (k : ℝ) := by
        rw [Nat.cast_sum]
        have hterm : ∀ j ∈ Icc 1 k,
            (Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) : ℝ) ≤
              2 * Real.sqrt (m : ℝ) * (1 / Real.sqrt (j : ℝ)) + 1 := by
          intro j hj
          have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) / (j : ℝ)) by positivity)
          have hsq : Real.sqrt ((m : ℝ) / (j : ℝ)) = Real.sqrt (m : ℝ) / Real.sqrt (j : ℝ) :=
            Real.sqrt_div (by positivity) (j : ℝ)
          have hrew : 2 * Real.sqrt ((m : ℝ) / (j : ℝ)) =
              2 * Real.sqrt (m : ℝ) * (1 / Real.sqrt (j : ℝ)) := by
            rw [hsq]; ring
          linarith
        calc
          ∑ j ∈ Icc 1 k, (Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) : ℝ)
              ≤ ∑ j ∈ Icc 1 k, (2 * Real.sqrt (m : ℝ) * (1 / Real.sqrt (j : ℝ)) + 1) :=
            sum_le_sum hterm
          _ = 2 * Real.sqrt (m : ℝ) * (∑ j ∈ Icc 1 k, 1 / Real.sqrt (j : ℝ)) + (k : ℝ) := by
            rw [sum_add_distrib, ← mul_sum]
            simp
          _ ≤ 2 * Real.sqrt (m : ℝ) * (2 * Real.sqrt (k : ℝ)) + (k : ℝ) := by
            gcongr
            exact sum_inv_sqrt_le k
          _ = 4 * Real.sqrt ((m : ℝ) * (k : ℝ)) + (k : ℝ) := by
            rw [Real.sqrt_mul (by positivity)]
            ring
      have hmk_le : Real.sqrt ((m : ℝ) * (k : ℝ)) ≤ (r : ℝ) / 10 := by
        have hsq : (m : ℝ) * (k : ℝ) ≤ ((r : ℝ) / 10) ^ 2 := by
          have : (m : ℝ) * (u / 100) = ((r : ℝ) / 10) ^ 2 := by
            dsimp [u]
            field_simp [hm_pos.ne']
            ring
          nlinarith [mul_le_mul_of_nonneg_left hk_le_u hm_pos.le]
        calc
          Real.sqrt ((m : ℝ) * (k : ℝ)) ≤ Real.sqrt (((r : ℝ) / 10) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = (r : ℝ) / 10 := Real.sqrt_sq (by positivity)
      have hk_le_r : (k : ℝ) ≤ (r : ℝ) / 100 := by
        have hrm_r : (r : ℝ) < (m : ℝ) := by exact_mod_cast hrm
        have hu_lt_r : u < (r : ℝ) := by
          dsimp [u]
          rw [div_lt_iff₀ hm_pos]
          have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
          nlinarith
        linarith
      have hsum_lt : ((∑ j ∈ Icc 1 k, Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) : ℕ) : ℝ) ≤
          (r / 2 : ℕ) := by
        have hr2 : ((r : ℝ) - 1) / 2 ≤ ((r / 2 : ℕ) : ℝ) := by
          have : r ≤ 2 * (r / 2) + 1 := by omega
          have hcast : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hr400r : (400 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_gt_400
        linarith
      have hsum_nat : ∑ j ∈ Icc 1 k, Nat.ceil (2 * Real.sqrt ((m : ℝ) / (j : ℝ))) ≤ r / 2 := by
        exact_mod_cast hsum_lt
      exact h1.trans (h2.trans hsum_nat)
    have hA0 : A.eval 0 = 1 := by
      simp [A, eval_prod, hg0]
    have hAj : ∀ i ∈ Icc 1 k, A.eval (i : ℝ) = 0 := by
      intro i hi
      simp only [A, eval_prod]
      exact prod_eq_zero (mem_attach _ ⟨i, hi⟩) (hgj i hi)
    have hA_abs : ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ) → |A.eval x| ≤ 1 := by
      intro x hx0 hxm
      simp only [A, eval_prod, abs_prod]
      exact prod_le_one_nn _ _ (fun j _ => abs_nonneg _) (fun j _ => hg_abs j.1 j.2 x hx0 hxm)
    -- Shifted Chebyshev T_d on [k+1, m]
    set d : ℕ := r - r / 2
    have hd_ge : (r : ℝ) / 2 ≤ (d : ℝ) := by
      have : r ≤ 2 * d := by omega
      have : (r : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    have hmk1_pos : (0 : ℝ) < (m : ℝ) - ((k + 1 : ℕ) : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hk_lt_m
      linarith
    let L : Polynomial ℝ :=
      C (((m : ℝ) + ((k + 1 : ℕ) : ℝ)) / ((m : ℝ) - ((k + 1 : ℕ) : ℝ))) -
        C (2 / ((m : ℝ) - ((k + 1 : ℕ) : ℝ))) * X
    have hL_eval : ∀ x : ℝ,
        L.eval x = ((m : ℝ) + ((k + 1 : ℕ) : ℝ) - 2 * x) / ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      intro x
      simp only [L, eval_sub, eval_C, eval_mul, eval_X]
      ring
    set t : ℝ := ((k + 1 : ℕ) : ℝ) / (m : ℝ)
    have ht0 : 0 < t := by positivity
    have ht1 : t < 1 := by
      dsimp [t]
      rw [div_lt_one hm_pos]
      exact_mod_cast hk_lt_m
    have hL0 : L.eval 0 = (1 + t) / (1 - t) := by
      rw [hL_eval 0]
      dsimp [t]
      have h1 : (m : ℝ) - ((k + 1 : ℕ) : ℝ) ≠ 0 := hmk1_pos.ne'
      have h2 : 1 - ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≠ 0 := by linarith
      field_simp [hm_pos.ne', h1, h2]
      ring
    let Q : Polynomial ℝ := (Chebyshev.T ℝ d).comp L
    have hQ0_ge : Real.exp (3 * (d : ℝ) * Real.sqrt t / 2) / 2 ≤ Q.eval 0 := by
      rw [eval_comp, hL0]
      exact T_eval_ratio_ge ht0 ht1
    have hsqrt_t : (r : ℝ) / (10 * (m : ℝ)) ≤ Real.sqrt t := by
      have hsq : ((r : ℝ) / (10 * (m : ℝ))) ^ 2 ≤ t := by
        dsimp [t]
        have h1 : u / 100 ≤ ((k + 1 : ℕ) : ℝ) := by
          push_cast
          linarith [hu_lt_k1]
        have h2 : ((r : ℝ) / (10 * (m : ℝ))) ^ 2 = (u / 100) / (m : ℝ) := by
          dsimp [u]
          field_simp [hm_pos.ne']
          ring
        rw [h2]
        exact div_le_div_of_nonneg_right h1 hm_pos.le
      calc
        (r : ℝ) / (10 * (m : ℝ)) = Real.sqrt (((r : ℝ) / (10 * (m : ℝ))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
    have hexp_ge : Real.exp (u / 20) ≤ Q.eval 0 := by
      have harg : 3 * u / 40 ≤ 3 * (d : ℝ) * Real.sqrt t / 2 := by
        have h1 : (r : ℝ) / 2 * ((r : ℝ) / (10 * (m : ℝ))) ≤ (d : ℝ) * Real.sqrt t :=
          mul_le_mul hd_ge hsqrt_t (by positivity) (by positivity)
        have h2 : (r : ℝ) / 2 * ((r : ℝ) / (10 * (m : ℝ))) = u / 20 := by
          dsimp [u]
          field_simp [hm_pos.ne']
          ring
        linarith
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hstep : Real.exp (u / 20) ≤ Real.exp (3 * u / 40) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc
          Real.exp (u / 20) * 2 ≤ Real.exp (u / 20) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
          _ = Real.exp (u / 20 + 1) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (3 * u / 40) := Real.exp_le_exp.mpr (by linarith)
      exact hstep.trans ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) (by norm_num)).trans hQ0_ge)
    have hQ0_pos : 0 < Q.eval 0 := lt_of_lt_of_le (Real.exp_pos _) hexp_ge
    refine ⟨A * (C (Q.eval 0)⁻¹ * Q), ?_, ?_, ?_⟩
    · have hQdeg : (C (Q.eval 0)⁻¹ * Q).natDegree ≤ d := by
        calc
          (C (Q.eval 0)⁻¹ * Q).natDegree ≤ Q.natDegree := natDegree_C_mul_le _ _
          _ ≤ (Chebyshev.T ℝ d).natDegree * L.natDegree := natDegree_comp_le
          _ ≤ d * 1 := by
            rw [Chebyshev.natDegree_T]
            have hLdeg : L.natDegree ≤ 1 := by
              dsimp [L]
              refine (natDegree_sub_le _ _).trans (max_le (by simp only [natDegree_C, Nat.zero_le]) ?_)
              exact (natDegree_C_mul_le _ _).trans natDegree_X_le
            simpa using Nat.mul_le_mul_left d hLdeg
          _ = d := mul_one d
      calc
        (A * (C (Q.eval 0)⁻¹ * Q)).natDegree
            ≤ A.natDegree + (C (Q.eval 0)⁻¹ * Q).natDegree := natDegree_mul_le
        _ ≤ r / 2 + d := Nat.add_le_add hA_deg hQdeg
        _ = r := by dsimp [d]; omega
    · simp [eval_mul, eval_C, hA0, hQ0_pos.ne']
    · intro i hi
      rw [mem_Icc] at hi
      by_cases hik : i ≤ k
      · rw [eval_mul, hAj i (mem_Icc.mpr ⟨hi.1, hik⟩), zero_mul, abs_zero]
        exact (Real.exp_pos _).le
      · have hik1 : k + 1 ≤ i := by omega
        rw [eval_mul, eval_mul, eval_C, abs_mul, abs_mul, abs_inv, abs_of_pos hQ0_pos]
        have hQi : Q.eval (i : ℝ) = (Chebyshev.T ℝ d).eval (L.eval (i : ℝ)) := eval_comp
        rw [hQi]
        have hAi : |A.eval (i : ℝ)| ≤ 1 := hA_abs (i : ℝ) (by positivity) (by exact_mod_cast hi.2)
        have hLi1 : -1 ≤ L.eval (i : ℝ) := by
          rw [hL_eval (i : ℝ), le_div_iff₀ hmk1_pos]
          have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi.2
          linarith
        have hLi2 : L.eval (i : ℝ) ≤ 1 := by
          rw [hL_eval (i : ℝ), div_le_iff₀ hmk1_pos]
          have : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hik1
          linarith
        have hTi : |(Chebyshev.T ℝ d).eval (L.eval (i : ℝ))| ≤ 1 := abs_T_eval_le_one hLi1 hLi2
        calc
          |A.eval (i : ℝ)| * ((Q.eval 0)⁻¹ * |(Chebyshev.T ℝ d).eval (L.eval (i : ℝ))|)
              ≤ 1 * ((Q.eval 0)⁻¹ * 1) := by
                gcongr
          _ = (Q.eval 0)⁻¹ := by ring
          _ ≤ (Real.exp (u / 20))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp_ge
          _ = Real.exp (-u / 20) := by rw [← Real.exp_neg]; congr 1; ring
          _ ≤ Real.exp (-u / 800) := Real.exp_le_exp.mpr (by linarith)

/-! ### Part 4: Polynomial L1 norm, convolution, and exact 1 + 8*k^2 base case -/

private def polyL1 (F : Polynomial ℝ) : ℝ :=
  ∑ i ∈ F.support, |F.coeff i|

private lemma polyL1_eq_sum_range {F : Polynomial ℝ} {n : ℕ} (hdeg : F.natDegree ≤ n) :
    polyL1 F = ∑ i ∈ range (n + 1), |F.coeff i| := by
  unfold polyL1
  refine sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · rw [mem_range]
    have hle : i ≤ F.natDegree := le_natDegree_of_mem_supp i hi
    omega
  · rw [notMem_support_iff.mp hi, abs_zero]

private lemma polyL1_nonneg (F : Polynomial ℝ) : 0 ≤ polyL1 F :=
  sum_nonneg fun _ _ => abs_nonneg _

private lemma polyL1_mul_le (F G : Polynomial ℝ) :
    polyL1 (F * G) ≤ polyL1 F * polyL1 G := by
  set n := F.natDegree + G.natDegree
  have hFG : (F * G).natDegree ≤ n := natDegree_mul_le
  rw [polyL1_eq_sum_range hFG, polyL1_eq_sum_range (Nat.le_add_right F.natDegree G.natDegree),
    polyL1_eq_sum_range (Nat.le_add_left G.natDegree F.natDegree)]
  have hbound : ∀ k ∈ range (n + 1), |(F * G).coeff k| ≤
      ∑ p ∈ Finset.antidiagonal k, |F.coeff p.1| * |G.coeff p.2| := by
    intro k _
    rw [coeff_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => by rw [abs_mul])
  calc
    ∑ k ∈ range (n + 1), |(F * G).coeff k|
        ≤ ∑ k ∈ range (n + 1), ∑ p ∈ Finset.antidiagonal k, |F.coeff p.1| * |G.coeff p.2| :=
      sum_le_sum hbound
    _ ≤ ∑ p ∈ range (n + 1) ×ˢ range (n + 1), |F.coeff p.1| * |G.coeff p.2| := by
      have hdisj : (range (n + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxa hxb
        rw [Finset.mem_antidiagonal] at hxa hxb
        exact hab (hxa.symm.trans hxb)
      rw [← sum_biUnion hdisj]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
      rw [mem_biUnion] at hp
      obtain ⟨k, hk, hpk⟩ := hp
      rw [mem_range] at hk
      rw [Finset.mem_antidiagonal] at hpk
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    _ = (∑ i ∈ range (n + 1), |F.coeff i|) * (∑ j ∈ range (n + 1), |G.coeff j|) := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]

private lemma polyL1_pow_le (F : Polynomial ℝ) (s : ℕ) :
    polyL1 (F ^ s) ≤ polyL1 F ^ s := by
  induction s with
  | zero =>
    rw [pow_zero, pow_zero, polyL1_eq_sum_range (by simp : (1 : Polynomial ℝ).natDegree ≤ 0)]
    simp
  | succ s ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (polyL1_nonneg F))

private lemma coeff_comp_X_add_one (F : Polynomial ℝ) (m j : ℕ) (hdeg : F.natDegree ≤ m) :
    (F.comp (X + 1)).coeff j = ∑ i ∈ range (m + 1), F.coeff i * (i.choose j : ℝ) := by
  have hF : F = ∑ i ∈ range (m + 1), C (F.coeff i) * X ^ i := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k < m + 1
    · rw [sum_ite_eq (range (m + 1)) k (fun i => F.coeff i)]
      simp [hk]
    · rw [sum_eq_zero]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · intro i hi
        rw [mem_range] at hi
        have : k ≠ i := by omega
        simp [this]
  conv_lhs => rw [hF]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  have hpow : ((X + 1 : Polynomial ℝ) ^ i).coeff j = (i.choose j : ℝ) := by
    rw [add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
    by_cases hji : j ≤ i
    · rw [sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj.symm]
      · intro hj
        exact False.elim (hj (mem_range.mpr (by omega)))
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine sum_eq_zero fun b hb => ?_
      rw [mem_range] at hb
      have : j ≠ b := by omega
      simp [this]
  rw [hpow]

private lemma obs_zero_iff_X_pow_dvd (F : Polynomial ℝ) (m r : ℕ) (hdeg : F.natDegree ≤ m) :
    (∀ j ≤ r, ∑ i ∈ range (m + 1), F.coeff i * (i.choose j : ℝ) = 0) ↔
      X ^ (r + 1) ∣ F.comp (X + 1) := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [coeff_comp_X_add_one F m j hdeg]
    exact h j (Nat.lt_succ_iff.mp hj)
  · intro h j hj
    rw [← coeff_comp_X_add_one F m j hdeg]
    exact h j (Nat.lt_succ_iff.mpr hj)

private lemma factorial_sq_le_sub_mul_add (r k : ℕ) (hk : k ≤ r) :
    r.factorial ^ 2 ≤ (r - k).factorial * (r + k).factorial := by
  induction k with
  | zero => simp [sq]
  | succ k ih =>
    have h1 : (r - k) * (r - (k + 1)).factorial = (r - k).factorial := by
      have hsub : r - k = (r - (k + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have h2 : (r + (k + 1)).factorial = (r + k + 1) * (r + k).factorial := by
      rw [show r + (k + 1) = (r + k) + 1 by omega, Nat.factorial_succ]
    have hstep : (r - k).factorial * (r + k).factorial ≤
        (r - (k + 1)).factorial * (r + (k + 1)).factorial := by
      rw [← h1, h2]
      have hle : r - k ≤ r + k + 1 := by omega
      calc
        (r - k) * (r - (k + 1)).factorial * (r + k).factorial
            = (r - k) * ((r - (k + 1)).factorial * (r + k).factorial) := by ring
        _ ≤ (r + k + 1) * ((r - (k + 1)).factorial * (r + k).factorial) :=
          Nat.mul_le_mul_right _ hle
        _ = (r - (k + 1)).factorial * ((r + k + 1) * (r + k).factorial) := by ring
    exact (ih (by omega)).trans hstep

private lemma prod_diff_sq_identity (r k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (2 : ℕ) * k ^ 2 * ∏ j ∈ (Icc 1 r).erase k, |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs =
      (r - k).factorial * (r + k).factorial := by
  have hsplit : (Icc 1 r).erase k = Icc 1 (k - 1) ∪ Icc (k + 1) r := by
    ext j
    simp only [mem_erase, mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 (k - 1)) (Icc (k + 1) r) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_Icc] at hj1 hj2
    omega
  rw [hsplit, prod_union hdisj]
  have hleft : ∏ j ∈ Icc 1 (k - 1), |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs =
      ∏ j ∈ Icc 1 (k - 1), ((k - j) * (k + j)) := by
    refine prod_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    have hnn : (0 : ℤ) ≤ (k : ℤ) ^ 2 - (j : ℤ) ^ 2 := by
      have : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast (show j ≤ k by omega)
      nlinarith
    have heq : (k : ℤ) ^ 2 - (j : ℤ) ^ 2 = (((k - j) * (k + j) : ℕ) : ℤ) := by
      have hjle : j ≤ k := by omega
      rw [Nat.cast_mul, Nat.cast_sub hjle, Nat.cast_add]
      ring
    rw [abs_of_nonneg hnn, heq, Int.natAbs_natCast]
  have hright : ∏ j ∈ Icc (k + 1) r, |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs =
      ∏ j ∈ Icc (k + 1) r, ((j - k) * (j + k)) := by
    refine prod_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    have hnp : (k : ℤ) ^ 2 - (j : ℤ) ^ 2 ≤ 0 := by
      have : (k : ℤ) ≤ (j : ℤ) := by exact_mod_cast (show k ≤ j by omega)
      nlinarith
    have heq : -((k : ℤ) ^ 2 - (j : ℤ) ^ 2) = (((j - k) * (j + k) : ℕ) : ℤ) := by
      have hkle : k ≤ j := by omega
      rw [Nat.cast_mul, Nat.cast_sub hkle, Nat.cast_add]
      ring
    rw [abs_of_nonpos hnp, heq, Int.natAbs_natCast]
  rw [hleft, hright, prod_mul_distrib, prod_mul_distrib]
  -- Evaluate the 4 elementary factorial products
  have hp1 : ∏ j ∈ Icc 1 (k - 1), (k - j) = (k - 1).factorial := by
    have hbij : ∏ j ∈ Icc 1 (k - 1), (k - j) = ∏ t ∈ Icc 1 (k - 1), t := by
      refine prod_nbij (fun j => k - j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_coe, mem_Icc] at ha hb; dsimp only at hab; omega
      · intro t ht; rw [mem_coe, mem_Icc] at ht
        exact ⟨k - t, mem_coe.mpr (mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    rw [hbij]
    exact prod_Icc_one_eq_factorial (k - 1)
  have hp2 : k.factorial * ∏ j ∈ Icc 1 (k - 1), (k + j) = (2 * k - 1).factorial := by
    have hbij : ∏ j ∈ Icc 1 (k - 1), (k + j) = ∏ t ∈ Icc (k + 1) (2 * k - 1), t := by
      refine prod_nbij (fun j => k + j) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro t ht; rw [mem_coe, mem_Icc] at ht
        exact ⟨t - k, mem_coe.mpr (mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    rw [hbij]
    have hfac_prod : ∀ a b : ℕ, a ≤ b → a.factorial * ∏ t ∈ Icc (a + 1) b, t = b.factorial := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; simp
      | succ b ih =>
        by_cases h : a ≤ b
        · have : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
            ext x; simp; omega
          rw [this, prod_insert (by simp), ← mul_assoc, mul_comm a.factorial (b + 1),
            mul_assoc, ih h, Nat.factorial_succ]
        · have : a = b + 1 := by omega
          subst this
          simp
    exact hfac_prod k (2 * k - 1) (by omega)
  have hp3 : ∏ j ∈ Icc (k + 1) r, (j - k) = (r - k).factorial := by
    have hbij : ∏ j ∈ Icc (k + 1) r, (j - k) = ∏ t ∈ Icc 1 (r - k), t := by
      refine prod_nbij (fun j => j - k) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_coe, mem_Icc] at ha hb; dsimp only at hab; omega
      · intro t ht; rw [mem_coe, mem_Icc] at ht
        exact ⟨t + k, mem_coe.mpr (mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    rw [hbij]
    exact prod_Icc_one_eq_factorial (r - k)
  have hp4 : (2 * k).factorial * ∏ j ∈ Icc (k + 1) r, (j + k) = (r + k).factorial := by
    have hbij : ∏ j ∈ Icc (k + 1) r, (j + k) = ∏ t ∈ Icc (2 * k + 1) (r + k), t := by
      refine prod_nbij (fun j => j + k) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro t ht; rw [mem_coe, mem_Icc] at ht
        exact ⟨t - k, mem_coe.mpr (mem_Icc.mpr (by omega)), by dsimp only; omega⟩
    rw [hbij]
    have hfac_prod : ∀ a b : ℕ, a ≤ b → a.factorial * ∏ t ∈ Icc (a + 1) b, t = b.factorial := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; simp
      | succ b ih =>
        by_cases h : a ≤ b
        · have : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
            ext x; simp; omega
          rw [this, prod_insert (by simp), ← mul_assoc, mul_comm a.factorial (b + 1),
            mul_assoc, ih h, Nat.factorial_succ]
        · have : a = b + 1 := by omega
          subst this
          simp
    exact hfac_prod (2 * k) (r + k) (by omega)
  have hk_fac : k * (k - 1).factorial = k.factorial := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have h2k_fac : 2 * k * (2 * k - 1).factorial = (2 * k).factorial := by
    have : 2 * k = (2 * k - 1) + 1 := by omega
    conv_rhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hden_pos : 0 < k.factorial * (2 * k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))
  apply Nat.eq_of_mul_eq_mul_left hden_pos
  calc
    (k.factorial * (2 * k).factorial) *
        (2 * k ^ 2 * ((∏ j ∈ Icc 1 (k - 1), (k - j)) * (∏ j ∈ Icc 1 (k - 1), (k + j)) *
          ((∏ j ∈ Icc (k + 1) r, (j - k)) * (∏ j ∈ Icc (k + 1) r, (j + k)))))
        = (k * (k - 1).factorial) * (2 * k * (k.factorial * ∏ j ∈ Icc 1 (k - 1), (k + j))) *
          ((r - k).factorial * ((2 * k).factorial * ∏ j ∈ Icc (k + 1) r, (j + k))) := by
          rw [hp1, hp3]; ring
    _ = k.factorial * (2 * k).factorial * ((r - k).factorial * (r + k).factorial) := by
          rw [hk_fac, hp2, h2k_fac, hp4]

private lemma base_case_poly (r₀ : ℕ) (hr₀ : 1 ≤ r₀) :
    ∃ F : Polynomial ℝ,
      F.natDegree ≤ 1 + 8 * r₀ ^ 2 ∧
      X ^ (r₀ + 1) ∣ F.comp (X + 1) ∧
      F.coeff 0 ≠ 0 ∧
      polyL1 F ≤ 4 * |F.coeff 0| := by
  let xnat : Fin (r₀ + 2) → ℕ := fun i =>
    if i.val = 0 then 0 else 1 + 8 * (i.val - 1) ^ 2
  let x : Fin (r₀ + 2) → ℝ := fun i => (xnat i : ℝ)
  have hx_strict : StrictMono xnat := by
    intro a b hab
    dsimp only [xnat]
    by_cases ha : a.val = 0
    · have hb : b.val ≠ 0 := by omega
      simp [ha, hb]
    · have hb : b.val ≠ 0 := by omega
      simp only [ha, hb, ite_false]
      have h1 : a.val - 1 < b.val - 1 := by omega
      have h2 : (a.val - 1) ^ 2 < (b.val - 1) ^ 2 := by nlinarith
      omega
  have hx_inj : Function.Injective x := fun a b h =>
    hx_strict.injective (Nat.cast_injective h)
  have hx_le : ∀ i : Fin (r₀ + 2), xnat i ≤ 1 + 8 * r₀ ^ 2 := by
    intro i
    dsimp only [xnat]
    split_ifs with h
    · omega
    · have : i.val - 1 ≤ r₀ := by omega
      have : (i.val - 1) ^ 2 ≤ r₀ ^ 2 := Nat.pow_le_pow_left this 2
      omega
  let w : Fin (r₀ + 2) → ℝ := fun i =>
    (∏ j ∈ univ.erase i, (x i - x j))⁻¹
  have hw_ne : ∀ i, w i ≠ 0 := by
    intro i
    apply inv_ne_zero
    exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx_inj.ne (mem_erase.mp hj).1.symm)
  -- Lagrange orthogonality for all polynomials of degree <= r₀
  have horth : ∀ P : Polynomial ℝ, P.natDegree ≤ r₀ → ∑ i : Fin (r₀ + 2), w i * P.eval (x i) = 0 := by
    intro P hPdeg
    have hdeg_lt : P.degree < (univ : Finset (Fin (r₀ + 2))).card := by
      rw [card_univ, Fintype.card_fin]
      by_cases hP0 : P = 0
      · subst hP0; simp only [degree_zero]; exact WithBot.bot_lt_coe (r₀ + 2)
      · rw [degree_eq_natDegree hP0]
        exact_mod_cast (show P.natDegree < r₀ + 2 by omega)
    have hinterp := Lagrange.eq_interpolate (s := (univ : Finset (Fin (r₀ + 2))))
      (v := x) hx_inj.injOn hdeg_lt
    have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (r₀ + 1)) hinterp
    have hlhs : P.coeff (r₀ + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hlhs, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
    rw [hcoeff]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul]
    have hdeg_b : (Lagrange.basis univ x i).natDegree = r₀ + 1 := by
      rw [Lagrange.natDegree_basis hx_inj.injOn (mem_univ i), card_univ, Fintype.card_fin]
      omega
    have hlc : (Lagrange.basis univ x i).coeff (r₀ + 1) = w i := by
      rw [← hdeg_b]
      exact Lagrange.leadingCoeff_basis hx_inj.injOn (mem_univ i)
    rw [hlc, mul_comm]
  -- Define F = sum_i C (w i) * X ^ (xnat i)
  let F : Polynomial ℝ := ∑ i : Fin (r₀ + 2), C (w i) * X ^ (xnat i)
  have hF_deg : F.natDegree ≤ 1 + 8 * r₀ ^ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    simp only [F, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
    refine sum_eq_zero fun i _ => ?_
    have : n ≠ xnat i := by have := hx_le i; omega
    simp [this]
  have hF_coeff : ∀ n : ℕ, F.coeff n =
      ∑ i : Fin (r₀ + 2), if xnat i = n then w i else 0 := by
    intro n
    simp only [F, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
    refine sum_congr rfl fun i _ => ?_
    simp [eq_comm]
  have hF_coeff_x : ∀ i : Fin (r₀ + 2), F.coeff (xnat i) = w i := by
    intro i
    rw [hF_coeff (xnat i), sum_eq_single i]
    · simp
    · intro j _ hji
      have : xnat j ≠ xnat i := hx_strict.injective.ne hji
      simp [this]
    · intro hi; exact False.elim (hi (mem_univ i))
  have hF0 : F.coeff 0 = w ⟨0, by omega⟩ := by
    have h := hF_coeff_x ⟨0, by omega⟩
    have h0 : xnat ⟨0, by omega⟩ = 0 := by simp [xnat]
    rwa [h0] at h
  have hF_obs : ∀ j ≤ r₀, ∑ n ∈ range (1 + 8 * r₀ ^ 2 + 1), F.coeff n * (n.choose j : ℝ) = 0 := by
    intro j hj
    have hsum : ∑ n ∈ range (1 + 8 * r₀ ^ 2 + 1), F.coeff n * (n.choose j : ℝ) =
        ∑ i : Fin (r₀ + 2), w i * (binomPoly j).eval (x i) := by
      simp_rw [hF_coeff, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single (xnat i)]
      · simp [x, eval_binomPoly_nat]
      · intro n _ hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (mem_range.mpr (by have := hx_le i; omega)))
    rw [hsum]
    exact horth (binomPoly j) (by rw [natDegree_binomPoly]; exact hj)
  have hF_dvd : X ^ (r₀ + 1) ∣ F.comp (X + 1) :=
    (obs_zero_iff_X_pow_dvd F (1 + 8 * r₀ ^ 2) r₀ hF_deg).mp hF_obs
  -- Bound polyL1 F = sum_i |w i| <= 4 * |w 0|
  have hL1_eq : polyL1 F = ∑ i : Fin (r₀ + 2), |w i| := by
    rw [polyL1_eq_sum_range hF_deg]
    have hsub : univ.image xnat ⊆ range (1 + 8 * r₀ ^ 2 + 1) := by
      intro n hn
      rw [mem_image] at hn
      obtain ⟨i, _, rfl⟩ := hn
      exact mem_range.mpr (by have := hx_le i; omega)
    rw [← sum_subset hsub]
    · rw [sum_image (fun a _ b _ h => hx_strict.injective h)]
      exact sum_congr rfl fun i _ => by rw [hF_coeff_x]
    · intro n _ hn
      have h0 : F.coeff n = 0 := by
        rw [hF_coeff]
        refine sum_eq_zero fun i _ => ?_
        have : xnat i ≠ n := fun heq => hn (mem_image.mpr ⟨i, mem_univ i, heq⟩)
        simp [this]
      rw [h0, abs_zero]
  -- Evaluate |w 0|^-1, |w 1|^-1, and |w (k+1)|^-1
  let i0 : Fin (r₀ + 2) := ⟨0, by omega⟩
  let i1 : Fin (r₀ + 2) := ⟨1, by omega⟩
  have hP0 : |w i0|⁻¹ = ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 8 * (j : ℝ) ^ 2) := by
    dsimp only [w]
    rw [abs_inv, inv_inv, abs_prod]
    have hbij : ∏ j ∈ univ.erase i0, |x i0 - x j| =
        ∏ t ∈ Icc 0 r₀, ((1 : ℝ) + 8 * (t : ℝ) ^ 2) := by
      refine prod_nbij (fun j => j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj0 : j ≠ i0 := (mem_erase.mp hj).1
        have hne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · intro a ha b hb hab
        rw [mem_coe] at ha hb
        dsimp only at hab
        have ha0 : a.val ≠ 0 := fun h => (mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (mem_erase.mp hb).1 (Fin.ext h)
        exact Fin.ext (by omega)
      · intro t ht
        rw [mem_coe, mem_Icc] at ht
        refine ⟨⟨t + 1, by omega⟩, mem_coe.mpr (mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp), mem_univ _⟩), by simp⟩
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        simp only [x, xnat, i0, ite_true, hj0, ite_false, Nat.cast_zero, zero_sub, abs_neg]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        ring
    rw [hbij]
    have h0Icc : Icc 0 r₀ = insert 0 (Icc 1 r₀) := by ext t; simp; omega
    rw [h0Icc, prod_insert (by simp)]
    simp
  have hprod_pert : ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) ≤ 2 := by
    have hle_exp : ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) ≤
        Real.exp (∑ j ∈ Icc 1 r₀, 1 / (8 * (j : ℝ) ^ 2)) := by
      rw [Real.exp_sum]
      exact prod_le_prod_nn _ _ _ (fun _ _ => by positivity) (fun j _ => by
        have := Real.add_one_le_exp (1 / (8 * (j : ℝ) ^ 2))
        linarith)
    have hsum_le : ∑ j ∈ Icc 1 r₀, (1 : ℝ) / (8 * (j : ℝ) ^ 2) ≤ 1 / 4 := by
      have hfac : ∑ j ∈ Icc 1 r₀, (1 : ℝ) / (8 * (j : ℝ) ^ 2) =
          (1 / 8 : ℝ) * ∑ j ∈ Icc 1 r₀, 1 / ((j : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hfac]
      have h2 := sum_inv_sq_le_two r₀
      linarith
    have hexp2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ 1 / (1 - 1 / 4 : ℝ) := by
        have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
        have hpos : (0 : ℝ) < 1 - 1 / 4 := by norm_num
        rw [le_div_iff₀ hpos]
        have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (1 / 4 : ℝ)).le
        rw [← Real.exp_add] at hmul
        simp only [add_neg_cancel, Real.exp_zero] at hmul
        linarith
      linarith
    exact hle_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp2)
  have hw1_le : |w i1| ≤ 2 * |w i0| := by
    have hP1 : |w i1|⁻¹ = ∏ j ∈ Icc 1 r₀, ((8 : ℝ) * (j : ℝ) ^ 2) := by
      dsimp only [w]
      rw [abs_inv, inv_inv, abs_prod]
      have hsplit1 : univ.erase i1 = insert i0 ((univ.erase i1).erase i0) := by
        rw [insert_erase]
        exact mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1]), mem_univ _⟩
      rw [hsplit1, prod_insert (notMem_erase _ _)]
      have hdiff0 : |x i1 - x i0| = 1 := by simp [x, xnat, i0, i1]
      rw [hdiff0, one_mul]
      refine prod_nbij (fun j => j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        have hj1 : j.val ≠ 1 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rw [mem_coe] at ha hb
        dsimp only at hab
        have ha0 : a.val ≠ 0 := fun h => (mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (mem_erase.mp hb).1 (Fin.ext h)
        exact Fin.ext (by omega)
      · intro t ht
        rw [mem_coe, mem_Icc] at ht
        refine ⟨⟨t + 1, by omega⟩, mem_coe.mpr ?_, by simp⟩
        exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0] at this,
          mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1] at this; omega, mem_univ _⟩⟩
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        simp only [x, xnat, i1, hj0, ite_false]
        push_cast
        have : (1 : ℝ) - (1 + 8 * (((j.val - 1 : ℕ) : ℝ) ^ 2)) =
            -(8 * (((j.val - 1 : ℕ) : ℝ) ^ 2)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
    have hpos0 : 0 < |w i0| := abs_pos.mpr (hw_ne i0)
    have hpos1 : 0 < |w i1| := abs_pos.mpr (hw_ne i1)
    have hdiv : |w i1| / |w i0| = |w i0|⁻¹ / |w i1|⁻¹ := by
      field_simp [hpos0.ne', hpos1.ne']
    rw [← div_le_iff₀ hpos0, hdiv, hP0, hP1, ← prod_div_distrib]
    have heq : ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 8 * (j : ℝ) ^ 2) / (8 * (j : ℝ) ^ 2) =
        ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) := by
      refine prod_congr rfl fun j hj => ?_
      rw [mem_Icc] at hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hj0]
      ring
    rw [heq]
    exact hprod_pert
  have hwk_le : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkr : k ≤ r₀) →
      |w ⟨k + 1, by omega⟩| ≤ (1 / (2 * (k : ℝ) ^ 2)) * |w i0| := by
    intro k hk1 hkr
    let ik : Fin (r₀ + 2) := ⟨k + 1, by omega⟩
    have hPk : |w ik|⁻¹ = ((1 : ℝ) + 8 * (k : ℝ) ^ 2) * (8 * (k : ℝ) ^ 2) *
        ∏ j ∈ (Icc 1 r₀).erase k, (8 * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
      dsimp only [w]
      rw [abs_inv, inv_inv, abs_prod]
      have hi0k : i0 ∈ univ.erase ik := mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, ik]), mem_univ _⟩
      have hi1k : i1 ∈ (univ.erase ik).erase i0 :=
        mem_erase.mpr ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1]),
          mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1, ik] at this; omega, mem_univ _⟩⟩
      rw [← mul_prod_erase _ _ hi0k, ← mul_prod_erase _ _ hi1k, ← mul_assoc]
      have hd0 : |x ik - x i0| = (1 : ℝ) + 8 * (k : ℝ) ^ 2 := by
        simp only [x, xnat, ik, i0, ite_true, show k + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
          Nat.cast_zero, sub_zero]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        ring
      have hd1 : |x ik - x i1| = 8 * (k : ℝ) ^ 2 := by
        simp only [x, xnat, ik, i1, show k + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
        push_cast
        have : (1 : ℝ) + 8 * (k : ℝ) ^ 2 - 1 = 8 * (k : ℝ) ^ 2 := by ring
        rw [this, abs_of_nonneg (by positivity)]
      rw [hd0, hd1]
      congr 1
      refine prod_nbij (fun j => j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj1 : j.val ≠ 1 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
        have hjk : j.val ≠ k + 1 := fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp hj).2).2).1 (Fin.ext h)
        exact mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · intro a ha b hb hab
        rw [mem_coe] at ha hb
        dsimp only at hab
        have ha0 : a.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp ha).2).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hb).2).1 (Fin.ext h)
        exact Fin.ext (by omega)
      · intro t ht
        rw [mem_coe, mem_erase, mem_Icc] at ht
        refine ⟨⟨t + 1, by omega⟩, mem_coe.mpr ?_, by simp⟩
        exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1] at this; omega,
          mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0] at this,
            mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [ik] at this; omega, mem_univ _⟩⟩⟩
      · intro j hj
        have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
        simp only [x, xnat, ik, show k + 1 ≠ 0 by omega, hj0, ite_false, Nat.add_sub_cancel]
        push_cast
        have : (1 : ℝ) + 8 * (k : ℝ) ^ 2 - (1 + 8 * ((j.val - 1 : ℕ) : ℝ) ^ 2) =
            8 * ((k : ℝ) ^ 2 - ((j.val - 1 : ℕ) : ℝ) ^ 2) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hpos0 : 0 < |w i0| := abs_pos.mpr (hw_ne i0)
    have hposk : 0 < |w ik| := abs_pos.mpr (hw_ne ik)
    have hdiv : |w ik| / |w i0| = |w i0|⁻¹ / |w ik|⁻¹ := by
      field_simp [hpos0.ne', hposk.ne']
    rw [← div_le_iff₀ hpos0, hdiv, hP0, hPk]
    have hP0_split : ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 8 * (j : ℝ) ^ 2) =
        ((1 : ℝ) + 8 * (k : ℝ) ^ 2) *
          ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 8 * (j : ℝ) ^ 2) :=
      (mul_prod_erase (Icc 1 r₀) _ (mem_Icc.mpr ⟨hk1, hkr⟩)).symm
    rw [hP0_split]
    have h1k_pos : (0 : ℝ) < 1 + 8 * (k : ℝ) ^ 2 := by positivity
    have hprod_ne : (∏ j ∈ (Icc 1 r₀).erase k, (8 * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun j hj => mul_ne_zero (by norm_num) ?_
      rw [mem_erase, mem_Icc] at hj
      have hne : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 := by
        intro h0
        have : (k : ℝ) = (j : ℝ) := by nlinarith
        exact hj.1 (Nat.cast_injective this.symm)
      exact abs_ne_zero.mpr hne
    have hcancel : ((1 : ℝ) + 8 * (k : ℝ) ^ 2) * (∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 8 * (j : ℝ) ^ 2)) /
        (((1 : ℝ) + 8 * (k : ℝ) ^ 2) * (8 * (k : ℝ) ^ 2) *
          ∏ j ∈ (Icc 1 r₀).erase k, (8 * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) =
        (1 / (8 * (k : ℝ) ^ 2)) *
          (∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2))) *
          ((∏ j ∈ (Icc 1 r₀).erase k, (j : ℝ) ^ 2) /
            ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by
      have hnum : ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 8 * (j : ℝ) ^ 2) =
          (∏ j ∈ (Icc 1 r₀).erase k, (8 : ℝ)) *
            (∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2))) *
            (∏ j ∈ (Icc 1 r₀).erase k, (j : ℝ) ^ 2) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun j hj => ?_
        rw [mem_erase, mem_Icc] at hj
        have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hj0]
        ring
      have hden : ∏ j ∈ (Icc 1 r₀).erase k, (8 * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
          (∏ j ∈ (Icc 1 r₀).erase k, (8 : ℝ)) *
            ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| := prod_mul_distrib
      rw [hnum, hden]
      have h8ne : (∏ j ∈ (Icc 1 r₀).erase k, (8 : ℝ)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun _ _ => by norm_num
      have hdiff_ne : (∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≠ 0 := by
        rw [hden] at hprod_ne
        exact right_ne_zero_of_mul hprod_ne
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp [h1k_pos.ne', h8ne, hdiff_ne, hk0]
    rw [hcancel]
    have hpert_er : ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) ≤ 2 := by
      have hle : ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) ≤
          ∏ j ∈ Icc 1 r₀, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) := by
        rw [← mul_prod_erase (Icc 1 r₀) _ (mem_Icc.mpr ⟨hk1, hkr⟩)]
        have h1 : (1 : ℝ) ≤ 1 + 1 / (8 * (k : ℝ) ^ 2) := by
          have : (0 : ℝ) ≤ 1 / (8 * (k : ℝ) ^ 2) := by positivity
          linarith
        have h2 : 0 ≤ ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) :=
          prod_nonneg fun _ _ => by positivity
        nlinarith
      exact hle.trans hprod_pert
    have hratio2 : (∏ j ∈ (Icc 1 r₀).erase k, (j : ℝ) ^ 2) /
        (∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
      have hden_pos : 0 < ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
        refine prod_pos fun j hj => abs_pos.mpr ?_
        rw [mem_erase, mem_Icc] at hj
        intro h0
        have : (k : ℝ) = (j : ℝ) := by nlinarith
        exact hj.1 (Nat.cast_injective this.symm)
      rw [div_le_iff₀ hden_pos]
      have hnum_nat : (k : ℕ) ^ 2 * ∏ j ∈ (Icc 1 r₀).erase k, j ^ 2 = r₀.factorial ^ 2 := by
        rw [mul_prod_erase (Icc 1 r₀) (fun j => j ^ 2) (mem_Icc.mpr ⟨hk1, hkr⟩), prod_pow,
          prod_Icc_one_eq_factorial r₀]
      have hden_nat := prod_diff_sq_identity r₀ k hk1 hkr
      have hineq_nat : (k : ℕ) ^ 2 * ∏ j ∈ (Icc 1 r₀).erase k, j ^ 2 ≤
          2 * k ^ 2 * ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs := by
        rw [hnum_nat, hden_nat]
        exact factorial_sq_le_sub_mul_add r₀ k hkr
      have hnat_cancel : ∏ j ∈ (Icc 1 r₀).erase k, j ^ 2 ≤
          2 * ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs := by
        have hk2 : 0 < k ^ 2 := by positivity
        exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc, mul_left_comm] using hineq_nat) hk2
      have hcast_den : ((∏ j ∈ (Icc 1 r₀).erase k, |(k : ℤ) ^ 2 - (j : ℤ) ^ 2|.natAbs : ℕ) : ℝ) =
          ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
        rw [Nat.cast_prod]
        refine prod_congr rfl fun j _ => ?_
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        push_cast
        exact abs_abs _
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat_cancel
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat, hcast_den] at hcast
      simpa only [Nat.cast_pow] using hcast
    calc
      (1 / (8 * (k : ℝ) ^ 2)) *
          (∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2))) *
          ((∏ j ∈ (Icc 1 r₀).erase k, (j : ℝ) ^ 2) /
            ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)
          ≤ (1 / (8 * (k : ℝ) ^ 2)) * 2 * 2 := by
            have h1 : 0 ≤ 1 / (8 * (k : ℝ) ^ 2) := by positivity
            have h2 : 0 ≤ ∏ j ∈ (Icc 1 r₀).erase k, ((1 : ℝ) + 1 / (8 * (j : ℝ) ^ 2)) :=
              prod_nonneg fun _ _ => by positivity
            have h3 : 0 ≤ (∏ j ∈ (Icc 1 r₀).erase k, (j : ℝ) ^ 2) /
                ∏ j ∈ (Icc 1 r₀).erase k, |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| :=
              div_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => abs_nonneg _)
            nlinarith [mul_le_mul hpert_er hratio2 h3 (by norm_num)]
      _ = 1 / (2 * (k : ℝ) ^ 2) := by ring
  refine ⟨F, hF_deg, hF_dvd, by rw [hF0]; exact hw_ne i0, ?_⟩
  rw [hL1_eq, hF0]
  let wk : ℕ → ℝ := fun k => if hk : k + 1 < r₀ + 2 then |w ⟨k + 1, hk⟩| else 0
  have hsum_split : ∑ i : Fin (r₀ + 2), |w i| =
      |w i0| + |w i1| + ∑ k ∈ Icc 1 r₀, wk k := by
    have h01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
    rw [← add_sum_erase _ _ (mem_univ i0),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨h01.symm, mem_univ i1⟩), ← add_assoc]
    congr 1
    refine sum_nbij (fun j => j.val - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj1 : j.val ≠ 1 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      rw [mem_coe] at ha hb
      dsimp only at hab
      have ha0 : a.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp ha).2).1 (Fin.ext h)
      have hb0 : b.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hb).2).1 (Fin.ext h)
      exact Fin.ext (by omega)
    · intro k hk
      rw [mem_coe, mem_Icc] at hk
      refine ⟨⟨k + 1, by omega⟩, mem_coe.mpr ?_, by simp⟩
      exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1] at this; omega,
        mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0] at this, mem_univ _⟩⟩
    · intro j hj
      have hj1 : j.val ≠ 1 := fun h => (mem_erase.mp hj).1 (Fin.ext h)
      have hj0 : j.val ≠ 0 := fun h => (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h)
      have hjlt : j.val - 1 + 1 < r₀ + 2 := by omega
      show |w j| = wk (j.val - 1)
      simp only [wk, hjlt, ↓reduceDIte]
      have hjeq : j = ⟨j.val - 1 + 1, hjlt⟩ := Fin.ext (by dsimp only; omega)
      exact congrArg (fun t => |w t|) hjeq
  rw [hsum_split]
  have htail : ∑ k ∈ Icc 1 r₀, wk k ≤ |w i0| := by
    calc
      ∑ k ∈ Icc 1 r₀, wk k
          ≤ ∑ k ∈ Icc 1 r₀, (1 / (2 * (k : ℝ) ^ 2)) * |w i0| := by
            refine sum_le_sum fun k hk => ?_
            rw [mem_Icc] at hk
            have hklt : k + 1 < r₀ + 2 := by omega
            simp only [wk, hklt, ↓reduceDIte]
            exact hwk_le k hk.1 hk.2
      _ = (1 / 2 : ℝ) * (∑ k ∈ Icc 1 r₀, 1 / ((k : ℝ) ^ 2)) * |w i0| := by
            rw [← sum_mul, mul_sum]
            congr 1
            refine sum_congr rfl fun k _ => ?_
            ring
      _ ≤ (1 / 2 : ℝ) * 2 * |w i0| := by
            have hle2 := sum_inv_sq_le_two r₀
            gcongr
      _ = |w i0| := by ring
  linarith

private lemma lower_bound_poly (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r ^ 2) (hrm : r < m) :
    ∃ F : Polynomial ℝ,
      F.natDegree ≤ m ∧
      X ^ (r + 1) ∣ F.comp (X + 1) ∧
      F.coeff 0 ≠ 0 ∧
      Real.exp (-20 * ((r : ℝ) ^ 2 / (m : ℝ))) ≤ 2 * |F.coeff 0| / polyL1 F := by
  set u : ℝ := (r : ℝ) ^ 2 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu1 : 1 ≤ u := by
    dsimp [u]
    rw [one_le_div hm_pos]
    exact_mod_cast hmr
  by_cases h20 : m ≤ 20 * r
  · -- Case 1: F = (1 - X)^(r + 1)
    let F : Polynomial ℝ := (1 - X) ^ (r + 1)
    have hdeg1 : ((1 : Polynomial ℝ) - X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hdegF : F.natDegree ≤ m := by
      calc
        F.natDegree ≤ (r + 1) * ((1 : Polynomial ℝ) - X).natDegree := natDegree_pow_le
        _ ≤ (r + 1) * 1 := Nat.mul_le_mul_left _ hdeg1
        _ = r + 1 := mul_one _
        _ ≤ m := by omega
    have hcomp : F.comp (X + 1) = (-X) ^ (r + 1) := by
      dsimp [F]
      rw [pow_comp, sub_comp, one_comp, X_comp]
      ring
    have hdvd : X ^ (r + 1) ∣ F.comp (X + 1) := by
      rw [hcomp, neg_pow]
      exact dvd_mul_left _ _
    have hcoeff0 : F.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [F]
    have hL1_base : polyL1 ((1 : Polynomial ℝ) - X) ≤ 2 := by
      rw [polyL1_eq_sum_range hdeg1, sum_range_succ, sum_range_one]
      simp [coeff_one, coeff_X]
      norm_num
    have hL1_F : polyL1 F ≤ 2 ^ (r + 1) :=
      (polyL1_pow_le _ _).trans (pow_le_pow_left₀ (polyL1_nonneg _) hL1_base _)
    have hL1_pos : 0 < polyL1 F := by
      have hge : |F.coeff 0| ≤ polyL1 F := by
        rw [polyL1_eq_sum_range hdegF]
        exact single_le_sum (f := fun i => |F.coeff i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
      rw [hcoeff0, abs_one] at hge
      linarith
    refine ⟨F, hdegF, hdvd, by rw [hcoeff0]; norm_num, ?_⟩
    have hr_le : (r : ℝ) ≤ 20 * u := by
      dsimp [u]
      rw [← mul_div_assoc, le_div_iff₀ hm_pos]
      have h20r : (m : ℝ) ≤ 20 * (r : ℝ) := by exact_mod_cast h20
      nlinarith
    have h2pow : (2 : ℝ) ^ r ≤ Real.exp (20 * u) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc
        (2 : ℝ) ^ r ≤ Real.exp 1 ^ r := pow_le_pow_left₀ (by norm_num) h2e r
        _ = Real.exp (r : ℝ) := by rw [← Real.exp_nat_mul]; simp
        _ ≤ Real.exp (20 * u) := Real.exp_le_exp.mpr hr_le
    calc
      Real.exp (-20 * u) = (Real.exp (20 * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ r)⁻¹ := inv_anti₀ (by positivity) h2pow
      _ = 2 / 2 ^ (r + 1) := by rw [pow_succ]; field_simp
      _ ≤ 2 * |F.coeff 0| / polyL1 F := by
        rw [hcoeff0, abs_one, mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) hL1_pos hL1_F
  · -- Case 2: 20 * r < m; s-fold convolution of base_case_poly
    have h20lt : 20 * r < m := lt_of_not_ge h20
    set s : ℕ := (10 * r ^ 2 + m - 1) / m
    have hs_ge : 10 * r ^ 2 ≤ s * m := by
      have hdm := Nat.div_add_mod (10 * r ^ 2 + m - 1) m
      have hlt := Nat.mod_lt (10 * r ^ 2 + m - 1) (by omega : 0 < m)
      have hsm : s * m = m * ((10 * r ^ 2 + m - 1) / m) := by dsimp [s]; ring
      omega
    have hs_le : s * m ≤ 10 * r ^ 2 + m - 1 := Nat.div_mul_le_self _ _
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
      rw [hs0, zero_mul] at hs_ge
      omega
    have hs_le_r : s ≤ r := by
      have h1 : 10 * r ^ 2 < r * m := by nlinarith
      have h2 : s * m < (r + 1) * m := by
        have h2a : 10 * r ^ 2 + m - 1 < r * m + m := by omega
        have h2b : r * m + m = (r + 1) * m := by ring
        omega
      have : s < r + 1 := Nat.lt_of_mul_lt_mul_right h2
      omega
    set r₀ : ℕ := r / s
    set m₀ : ℕ := m / s
    have hr₀_pos : 1 ≤ r₀ := Nat.div_pos hs_le_r (by omega)
    have hsr₀ : r + 1 ≤ s * (r₀ + 1) := by
      have hdm := Nat.div_add_mod r s
      have hlt := Nat.mod_lt r (by omega : 0 < s)
      have hsr : s * (r₀ + 1) = s * (r / s) + s := by dsimp [r₀]; ring
      omega
    have hsm₀ : s * m₀ ≤ m := by
      rw [mul_comm]
      exact Nat.div_mul_le_self m s
    have hm₀_ge : 1 + 8 * r₀ ^ 2 ≤ m₀ := by
      have hsr_le : s * r₀ ≤ r := by rw [mul_comm]; exact Nat.div_mul_le_self r s
      have hsq : s ^ 2 * r₀ ^ 2 ≤ r ^ 2 := by nlinarith
      have h10 : 10 * s ^ 2 * r₀ ^ 2 ≤ s * m := by nlinarith
      have h10' : 10 * s * r₀ ^ 2 ≤ m := by
        have : s * (10 * s * r₀ ^ 2) ≤ s * m := by nlinarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hdiv : 10 * r₀ ^ 2 ≤ m₀ := by
        dsimp [m₀]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      nlinarith
    obtain ⟨F₀, hF₀_deg, hF₀_dvd, hF₀_c0, hF₀_L1⟩ := base_case_poly r₀ hr₀_pos
    let F : Polynomial ℝ := F₀ ^ s
    have hF_deg : F.natDegree ≤ m := by
      calc
        F.natDegree ≤ s * F₀.natDegree := natDegree_pow_le
        _ ≤ s * m₀ := Nat.mul_le_mul_left s (hF₀_deg.trans hm₀_ge)
        _ ≤ m := hsm₀
    have hF_dvd : X ^ (r + 1) ∣ F.comp (X + 1) := by
      have h1 : F.comp (X + 1) = (F₀.comp (X + 1)) ^ s := by dsimp [F]; rw [pow_comp]
      rw [h1]
      have h2 : (X ^ (r₀ + 1)) ^ s ∣ (F₀.comp (X + 1)) ^ s := pow_dvd_pow_of_dvd hF₀_dvd s
      rw [← pow_mul] at h2
      have h3 : (X : Polynomial ℝ) ^ (r + 1) ∣ (X : Polynomial ℝ) ^ ((r₀ + 1) * s) :=
        pow_dvd_pow (X : Polynomial ℝ) (by rw [mul_comm]; exact hsr₀)
      exact h3.trans h2
    have hF_c0 : F.coeff 0 = (F₀.coeff 0) ^ s := by
      rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
      simp [F]
    have hF_c0_ne : F.coeff 0 ≠ 0 := by rw [hF_c0]; exact pow_ne_zero s hF₀_c0
    have hF_L1 : polyL1 F ≤ (4 * |F₀.coeff 0|) ^ s :=
      (polyL1_pow_le F₀ s).trans (pow_le_pow_left₀ (polyL1_nonneg F₀) hF₀_L1 s)
    have hF_L1_pos : 0 < polyL1 F := by
      have hge : |F.coeff 0| ≤ polyL1 F := by
        rw [polyL1_eq_sum_range hF_deg]
        exact single_le_sum (f := fun i => |F.coeff i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
      exact lt_of_lt_of_le (abs_pos.mpr hF_c0_ne) hge
    refine ⟨F, hF_deg, hF_dvd, hF_c0_ne, ?_⟩
    have hs_le_11u : (s : ℝ) ≤ 11 * u := by
      have hcast : (s : ℝ) * (m : ℝ) ≤ 10 * (r : ℝ) ^ 2 + (m : ℝ) := by
        have : s * m ≤ 10 * r ^ 2 + m := by omega
        exact_mod_cast this
      have hdiv : (s : ℝ) ≤ 10 * u + 1 := by
        have h1 : (s : ℝ) * (m : ℝ) ≤ (10 * u + 1) * (m : ℝ) := by
          have hrew : (10 * u + 1) * (m : ℝ) = 10 * (r : ℝ) ^ 2 + (m : ℝ) := by
            dsimp [u]
            field_simp [hm_pos.ne']
          linarith
        exact le_of_mul_le_mul_right h1 hm_pos
      linarith
    have h4pow : (4 : ℝ) ^ s ≤ Real.exp (20 * u) := by
      -- Since 4 <= (4/3)^5 <= exp(5/3) and 11 * (5/3) < 20
      have h4e : (4 : ℝ) ≤ Real.exp (5 / 3 : ℝ) := by
        have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
          have := Real.add_one_le_exp (1 / 3 : ℝ)
          linarith
        calc
          (4 : ℝ) ≤ (4 / 3 : ℝ) ^ 5 := by norm_num
          _ ≤ Real.exp (1 / 3 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
          _ = Real.exp (5 / 3 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      calc
        (4 : ℝ) ^ s ≤ Real.exp (5 / 3 : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) h4e s
        _ = Real.exp ((s : ℝ) * (5 / 3 : ℝ)) := (Real.exp_nat_mul _ s).symm
        _ ≤ Real.exp (20 * u) := Real.exp_le_exp.mpr (by linarith)
    have hdiv_ge : ((4 : ℝ) ^ s)⁻¹ ≤ 2 * |F.coeff 0| / polyL1 F := by
      have hmul : 1 * polyL1 F ≤ (4 : ℝ) ^ s * (2 * |F.coeff 0|) := by
        rw [one_mul, hF_c0, abs_pow]
        calc
          polyL1 F ≤ (4 * |F₀.coeff 0|) ^ s := hF_L1
          _ = (4 : ℝ) ^ s * |F₀.coeff 0| ^ s := mul_pow _ _ _
          _ ≤ (4 : ℝ) ^ s * (2 * |F₀.coeff 0| ^ s) := by
            have : 0 ≤ (4 : ℝ) ^ s * |F₀.coeff 0| ^ s := by positivity
            linarith
      rw [le_div_iff₀ hF_L1_pos, inv_mul_le_iff₀ (by positivity)]
      linarith
    calc
      Real.exp (-20 * u) = (Real.exp (20 * u))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      _ ≤ ((4 : ℝ) ^ s)⁻¹ := inv_anti₀ (by positivity) h4pow
      _ ≤ 2 * |F.coeff 0| / polyL1 F := hdiv_ge

end

end Mbp05Proof

theorem Conjectures.TriangleLogSaving.Mbp05 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ m r : ℕ, 2 ≤ m → m ≤ r^2 → r < m →
let I := Finset.range (m+1)
let law := fun p : ℕ → ℝ => (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1
let obs := fun (p : ℕ → ℝ) (j : ℕ) => ∑ i ∈ I, p i * (i.choose j : ℝ)
let gap := sSup {v : ℝ | ∃ p q, law p ∧ law q ∧
 (∀ j ≤ r, obs p j = obs q j) ∧ v = |p 0-q 0|}
let u := (r:ℝ)^2/m
Real.exp (-C*u) ≤ gap ∧ gap ≤ Real.exp (-c*u)) := by
  classical
  refine ⟨1 / 2400, 20, by norm_num, by norm_num, ?_⟩
  intro m r hm hmr hrm
  dsimp only
  set I := Finset.range (m + 1)
  set law : (ℕ → ℝ) → Prop := fun p => (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1
  set obs : (ℕ → ℝ) → ℕ → ℝ := fun p j => ∑ i ∈ I, p i * (i.choose j : ℝ)
  set E : Set ℝ := {v : ℝ | ∃ p q, law p ∧ law q ∧
    (∀ j ≤ r, obs p j = obs q j) ∧ v = |p 0 - q 0|}
  set u : ℝ := (r : ℝ) ^ 2 / (m : ℝ)
  have h0I : (0 : ℕ) ∈ I := Finset.mem_range.mpr (by omega)
  have hE_nonempty : E.Nonempty := by
    let p0 : ℕ → ℝ := fun i => if i = 0 then 1 else 0
    refine ⟨0, p0, p0, ?_, ?_, fun j _ => rfl, by simp⟩
    · refine ⟨fun i _ => by dsimp [p0]; split_ifs <;> norm_num, ?_⟩
      simp [p0, I]
    · refine ⟨fun i _ => by dsimp [p0]; split_ifs <;> norm_num, ?_⟩
      simp [p0, I]
  have hE_bdd : BddAbove E := by
    refine ⟨2, ?_⟩
    rintro v ⟨p, q, hp, hq, _, rfl⟩
    have hp0 : p 0 ≤ 1 := by
      have := Finset.single_le_sum (fun i hi => hp.1 i hi) h0I
      linarith [hp.2]
    have hq0 : q 0 ≤ 1 := by
      have := Finset.single_le_sum (fun i hi => hq.1 i hi) h0I
      linarith [hq.2]
    have hp0_nn : 0 ≤ p 0 := hp.1 0 h0I
    have hq0_nn : 0 ≤ q 0 := hq.1 0 h0I
    rw [abs_le]
    constructor <;> linarith
  constructor
  · -- Lower bound: Real.exp (-20 * u) ≤ sSup E
    obtain ⟨F, hF_deg, hF_dvd, hF_c0, hF_bound⟩ := Mbp05Proof.lower_bound_poly m r hm hmr hrm
    have hF_obs : ∀ j ≤ r, ∑ i ∈ I, F.coeff i * (i.choose j : ℝ) = 0 :=
      (Mbp05Proof.obs_zero_iff_X_pow_dvd F m r hF_deg).mpr hF_dvd
    have hsum0 : ∑ i ∈ I, F.coeff i = 0 := by
      simpa using hF_obs 0 (Nat.zero_le r)
    set S := Mbp05Proof.polyL1 F
    have hS_eq : S = ∑ i ∈ I, |F.coeff i| := Mbp05Proof.polyL1_eq_sum_range hF_deg
    have hS_pos : 0 < S := by
      have hge : |F.coeff 0| ≤ S := by
        rw [hS_eq]
        exact Finset.single_le_sum (f := fun i => |F.coeff i|) (fun _ _ => abs_nonneg _) h0I
      exact lt_of_lt_of_le (abs_pos.mpr hF_c0) hge
    set Z := S / 2
    have hZ_pos : 0 < Z := by positivity
    let pos : ℕ → ℝ := fun i => max (F.coeff i) 0
    let neg : ℕ → ℝ := fun i => max (-F.coeff i) 0
    have hsub : ∀ i, pos i - neg i = F.coeff i := by
      intro i
      dsimp [pos, neg]
      rcases le_total 0 (F.coeff i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hadd : ∀ i, pos i + neg i = |F.coeff i| := by
      intro i
      dsimp [pos, neg]
      rcases le_total 0 (F.coeff i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have hsum_sub : ∑ i ∈ I, pos i - ∑ i ∈ I, neg i = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa [hsub] using hsum0
    have hsum_add : ∑ i ∈ I, pos i + ∑ i ∈ I, neg i = S := by
      rw [← Finset.sum_add_distrib, hS_eq]
      exact Finset.sum_congr rfl fun i _ => hadd i
    have hsum_pos : ∑ i ∈ I, pos i = Z := by dsimp [Z]; linarith
    have hsum_neg : ∑ i ∈ I, neg i = Z := by dsimp [Z]; linarith
    let p : ℕ → ℝ := fun i => pos i / Z
    let q : ℕ → ℝ := fun i => neg i / Z
    have hp_law : law p := by
      refine ⟨fun i _ => div_nonneg (le_max_right _ _) hZ_pos.le, ?_⟩
      dsimp only [p]
      rw [← Finset.sum_div, hsum_pos, div_self hZ_pos.ne']
    have hq_law : law q := by
      refine ⟨fun i _ => div_nonneg (le_max_right _ _) hZ_pos.le, ?_⟩
      dsimp only [q]
      rw [← Finset.sum_div, hsum_neg, div_self hZ_pos.ne']
    have hpq_obs : ∀ j ≤ r, obs p j = obs q j := by
      intro j hj
      dsimp only [obs]
      have hdiff : ∑ i ∈ I, p i * (i.choose j : ℝ) - ∑ i ∈ I, q i * (i.choose j : ℝ) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hrew : ∀ i ∈ I, p i * (i.choose j : ℝ) - q i * (i.choose j : ℝ) =
            (F.coeff i * (i.choose j : ℝ)) / Z := by
          intro i _
          dsimp [p, q]
          rw [← sub_mul, ← sub_div, hsub i, div_mul_eq_mul_div]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_div, hF_obs j hj, zero_div]
      linarith
    have hval : |p 0 - q 0| = 2 * |F.coeff 0| / S := by
      dsimp [p, q, Z]
      rw [← sub_div, hsub 0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < S / 2)]
      field_simp [hS_pos.ne']
    have hmemE : 2 * |F.coeff 0| / S ∈ E := ⟨p, q, hp_law, hq_law, hpq_obs, hval.symm⟩
    exact hF_bound.trans (le_csSup hE_bdd hmemE)
  · -- Upper bound: sSup E ≤ Real.exp (-(1 / 2400) * u)
    obtain ⟨P, hP_deg, hP0, hP_bound⟩ := Mbp05Proof.upper_bound_poly m r hm hmr hrm
    set M : ℝ := Real.exp (-u / 800)
    have hM0 : 0 ≤ M := (Real.exp_pos _).le
    have hu_nn : 0 ≤ u := by positivity
    refine csSup_le hE_nonempty ?_
    rintro v ⟨p, q, hp, hq, hobs, rfl⟩
    have heq := Mbp05Proof.sum_eval_eq_of_obs_eq hobs P hP_deg
    have hI_split : I = insert 0 (Finset.Icc 1 m) := by
      ext i
      simp only [I, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not_Icc : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
    have hp_sum : p 0 + ∑ i ∈ Finset.Icc 1 m, p i = 1 := by
      have := hp.2
      rwa [hI_split, Finset.sum_insert h0_not_Icc] at this
    have hq_sum : q 0 + ∑ i ∈ Finset.Icc 1 m, q i = 1 := by
      have := hq.2
      rwa [hI_split, Finset.sum_insert h0_not_Icc] at this
    have heq' : p 0 - q 0 = ∑ i ∈ Finset.Icc 1 m, (q i - p i) * P.eval (i : ℝ) := by
      change ∑ i ∈ I, p i * P.eval (i : ℝ) = ∑ i ∈ I, q i * P.eval (i : ℝ) at heq
      rw [hI_split, Finset.sum_insert h0_not_Icc, Finset.sum_insert h0_not_Icc] at heq
      simp only [Nat.cast_zero, hP0, mul_one] at heq
      have : ∑ i ∈ Finset.Icc 1 m, (q i - p i) * P.eval (i : ℝ) =
          ∑ i ∈ Finset.Icc 1 m, q i * P.eval (i : ℝ) -
            ∑ i ∈ Finset.Icc 1 m, p i * P.eval (i : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hbound1 : |p 0 - q 0| ≤ M * (2 - p 0 - q 0) := by
      rw [heq']
      calc
        |∑ i ∈ Finset.Icc 1 m, (q i - p i) * P.eval (i : ℝ)|
            ≤ ∑ i ∈ Finset.Icc 1 m, |(q i - p i) * P.eval (i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 m, (p i + q i) * M := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiI : i ∈ I := by
            rw [Finset.mem_Icc] at hi
            exact Finset.mem_range.mpr (by omega)
          have hpi : 0 ≤ p i := hp.1 i hiI
          have hqi : 0 ≤ q i := hq.1 i hiI
          rw [abs_mul]
          exact mul_le_mul (by rw [abs_le]; constructor <;> linarith)
            (hP_bound i hi) (abs_nonneg _) (by linarith)
        _ = M * ∑ i ∈ Finset.Icc 1 m, (p i + q i) := by rw [← Finset.sum_mul, mul_comm]
        _ = M * (2 - p 0 - q 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          linarith
    have hp0_nn : 0 ≤ p 0 := hp.1 0 h0I
    have hq0_nn : 0 ≤ q 0 := hq.1 0 h0I
    have habs_le : |p 0 - q 0| ≤ p 0 + q 0 := by
      rw [abs_le]
      constructor <;> linarith
    have hbound2 : |p 0 - q 0| ≤ 2 * M / (1 + M) := by
      have hden : 0 < 1 + M := by linarith
      rw [le_div_iff₀ hden]
      nlinarith
    have hfinal : 2 * M / (1 + M) ≤ Real.exp (-(1 / 2400) * u) := by
      have h := Mbp05Proof.two_mul_div_one_add_le_exp hM0 (show 0 ≤ u / 800 by positivity)
        (by dsimp [M]; rw [show -u / 800 = -(u / 800) by ring])
      have harg : -(u / 800) / 3 = -(1 / 2400) * u := by ring
      simpa [harg] using h
    exact hbound2.trans hfinal
