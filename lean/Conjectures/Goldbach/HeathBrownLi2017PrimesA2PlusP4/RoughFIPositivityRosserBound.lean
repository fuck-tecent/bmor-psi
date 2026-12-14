import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityRosserSieve

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Analytic Rosser-Iwaniec Linear Sieve Bounds

This module proves explicit, unconditional self-closing upper bounds for the
Rosser-Iwaniec linear sieve error terms `rosserErrPlus` and `rosserErrMinus` on
`oddPrimesListBetween y₀ z`:

- `U_plus s = (21 / 5 - s) / s` for `s <= 3`, and `26 * exp (-(7 / 5) * s)` for `s > 3`.
- `U_minus s = 1` for `s <= 2`, and `26 * exp (-(7 / 5) * s)` for `s > 2`.

With `eps = 1002 / 1000` (from `sieveProd_ratio_bounds`) and `ds = 1 / 1000`
(accounting for natural-number division rounding and short prime gaps), we verify
the coupled integral inequalities via rational 16th-power Taylor polynomials and
close the strong induction on `z` with zero unproved gaps.
-/

section TaylorBounds

/-- Elementary lower bound `1 + y + y^2 / 2 + y^3 / 6 <= exp y` for `0 <= y`. -/
lemma poly3_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    have hf : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun u => Real.exp u - (1 + u + u ^ 2 / 2))
          (Real.exp x - (1 + x)) x := by
      intro x _
      have h := (Real.hasDerivAt_exp x).sub
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2))
      convert h using 1
      · ext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num
    have hnn : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ Real.exp x - (1 + x) := by
      intro x _
      linarith [Real.add_one_le_exp x]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
        exact hnn x (Set.Ioo_subset_Icc_self hx))
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    norm_num at h0
    linarith
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt (fun u => Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6))
        (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
    intro x _
    have h := (Real.hasDerivAt_exp x).sub
      ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6))
    convert h using 1
    · ext u; simp [Pi.sub_apply, Pi.add_apply]
    · norm_num; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
      linarith [h1 x hx.1.le])
  have h0 := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  norm_num at h0
  linarith

/-- Elementary lower bound `1 - y + y^2 / 2 - y^3 / 6 <= exp (-y)` for `0 <= y`. -/
lemma poly3_neg_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    have hf : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun u => (1 - u + u ^ 2 / 2) - Real.exp (-u))
          (Real.exp (-x) - (1 - x)) x := by
      intro x _
      have he : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := by
        convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
        · rfl
        · ring
      have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub he
      convert h using 1
      · ext u; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
        linarith [Real.add_one_le_exp (-x)])
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    norm_num at h0
    linarith
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) y,
      HasDerivAt (fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6))
        ((1 - x + x ^ 2 / 2) - Real.exp (-x)) x := by
    intro x _
    have he : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x) using 1
      · rfl
      · ring
    have h := he.sub ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))
    convert h using 1
    · ext u; simp [Pi.sub_apply, Pi.add_apply]
    · norm_num; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hf x (Set.Ioo_subset_Icc_self hx)).deriv]
      linarith [h2 x hx.1.le])
  have h0 := hmono (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  norm_num at h0
  linarith

/-- 16th-power lower bound for `exp y` (`y >= 0`). -/
lemma exp_pos_ge_poly16 {y : ℝ} (hy : 0 ≤ y) :
    (1 + y / 16 + (y / 16) ^ 2 / 2 + (y / 16) ^ 3 / 6) ^ 16 ≤ Real.exp y := by
  have hbase : 0 ≤ 1 + y / 16 + (y / 16) ^ 2 / 2 + (y / 16) ^ 3 / 6 := by positivity
  have h1 := pow_le_pow_left₀ hbase (poly3_le_exp (by linarith : 0 ≤ y / 16)) 16
  rw [← Real.exp_nat_mul] at h1
  convert h1 using 2; ring

/-- 16th-power lower bound for `exp (-t)` (`0 <= t <= 16`). -/
lemma exp_neg_ge_poly16 {t : ℝ} (ht0 : 0 ≤ t) (ht16 : t ≤ 16) :
    (1 - t / 16 + (t / 16) ^ 2 / 2 - (t / 16) ^ 3 / 6) ^ 16 ≤ Real.exp (-t) := by
  have hbase : 0 ≤ 1 - t / 16 + (t / 16) ^ 2 / 2 - (t / 16) ^ 3 / 6 := by
    have hz0 : 0 ≤ t / 16 := by linarith
    have hz1 : t / 16 ≤ 1 := by linarith
    nlinarith [sq_nonneg (1 - t / 16)]
  have h1 := pow_le_pow_left₀ hbase (poly3_neg_le_exp_neg (by linarith : 0 ≤ t / 16)) 16
  rw [← Real.exp_nat_mul] at h1
  convert h1 using 2; ring

/-- 16th-power upper bound for `exp (-t)` (`0 <= t`). -/
lemma exp_neg_le_poly16 {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ ((1 + t / 16 + (t / 16) ^ 2 / 2 + (t / 16) ^ 3 / 6) ^ 16)⁻¹ := by
  rw [Real.exp_neg]
  have hpos : 0 < (1 + t / 16 + (t / 16) ^ 2 / 2 + (t / 16) ^ 3 / 6) ^ 16 := by positivity
  exact inv_anti₀ hpos (exp_pos_ge_poly16 ht)

/-- Upper bound `Real.log a <= L` from the 16th-power exponential lower bound. -/
lemma log_le_of_poly16 {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (h : a ≤ (1 + L / 16 + (L / 16) ^ 2 / 2 + (L / 16) ^ 3 / 6) ^ 16) :
    Real.log a ≤ L := by
  rw [Real.log_le_iff_le_exp ha]
  exact h.trans (exp_pos_ge_poly16 hL)

end TaylorBounds

section RosserFunctions

/-- Upper-bound sieve error envelope `U_plus s`. -/
noncomputable def U_plus (s : ℝ) : ℝ :=
  if s ≤ 3 then (21 / 5 - s) / s else 26 * Real.exp (-(7 / 5) * s)

/-- Lower-bound sieve error envelope `U_minus s`. -/
noncomputable def U_minus (s : ℝ) : ℝ :=
  if s ≤ 2 then 1 else 26 * Real.exp (-(7 / 5) * s)

/-- Pure exponential upper branch `U_exp s = 26 * exp (-(7 / 5) * s)`. -/
noncomputable def U_exp (s : ℝ) : ℝ :=
  26 * Real.exp (-(7 / 5) * s)

lemma U_exp_pos (s : ℝ) : 0 < U_exp s := by
  unfold U_exp; positivity

lemma U_exp_antitone : Antitone U_exp := by
  intro a b hab
  unfold U_exp
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

lemma U_exp_at_three_le : U_exp 3 ≤ 2 / 5 := by
  unfold U_exp
  have h1 : Real.exp (-(7 / 5 : ℝ) * 3) = Real.exp (-(21 / 5 : ℝ)) := by congr 1; ring
  rw [h1]
  have h2 := exp_neg_le_poly16 (show (0 : ℝ) ≤ 21 / 5 by norm_num)
  have h3 : (26 : ℝ) * ((1 + (21 / 5 : ℝ) / 16 + ((21 / 5 : ℝ) / 16) ^ 2 / 2 +
      ((21 / 5 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 2 / 5 := by norm_num
  linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 26 by norm_num)]

lemma U_plus_pos {s : ℝ} (hs : 0 < s) : 0 < U_plus s := by
  unfold U_plus
  split_ifs with h
  · exact div_pos (by linarith) hs
  · positivity

lemma U_plus_antitoneOn : AntitoneOn U_plus (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold U_plus
  split_ifs with hb3 ha3
  · rw [div_le_div_iff₀ hb ha]
    nlinarith
  · linarith
  · have h1 : U_exp b ≤ U_exp 3 := U_exp_antitone (by linarith)
    have h2 : U_exp 3 ≤ 2 / 5 := U_exp_at_three_le
    have h3 : (2 / 5 : ℝ) ≤ (21 / 5 - a) / a := by
      rw [le_div_iff₀ ha]; linarith
    unfold U_exp at h1 h2
    linarith
  · exact U_exp_antitone hab

lemma exp_14014_le : Real.exp ((7 / 5 : ℝ) * (1001 / 1000)) ≤ 407 / 100 := by
  have h1 : (7 / 5 : ℝ) * (1001 / 1000) = 7007 / 5000 := by norm_num
  rw [h1]
  have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 7007 / 5000 by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (1 - (7007 / 5000 : ℝ) / 16 + ((7007 / 5000 : ℝ) / 16) ^ 2 / 2 -
      ((7007 / 5000 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
  have hinv : Real.exp (7007 / 5000 : ℝ) ≤
      ((1 - (7007 / 5000 : ℝ) / 16 + ((7007 / 5000 : ℝ) / 16) ^ 2 / 2 -
        ((7007 / 5000 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ := by
    have h3 : (Real.exp (-(7007 / 5000 : ℝ)))⁻¹ ≤ _ := inv_anti₀ hpos h2
    rwa [Real.exp_neg, inv_inv] at h3
  have h4 : ((1 - (7007 / 5000 : ℝ) / 16 + ((7007 / 5000 : ℝ) / 16) ^ 2 / 2 -
      ((7007 / 5000 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 407 / 100 := by norm_num
  exact hinv.trans h4

lemma B1_ub_bound : (26 : ℝ) * Real.exp (-(7 / 5 : ℝ) * (1998 / 1000)) ≤ 159 / 100 := by
  have h1 : -(7 / 5 : ℝ) * (1998 / 1000) = -((7 / 5 : ℝ) * (1998 / 1000)) := by ring
  rw [h1]
  have h2 := exp_neg_le_poly16 (show (0 : ℝ) ≤ (7 / 5 : ℝ) * (1998 / 1000) by norm_num)
  have h3 : (26 : ℝ) * ((1 + ((7 / 5 : ℝ) * (1998 / 1000)) / 16 +
      (((7 / 5 : ℝ) * (1998 / 1000)) / 16) ^ 2 / 2 +
      (((7 / 5 : ℝ) * (1998 / 1000)) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 159 / 100 := by norm_num
  linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 26 by norm_num)]

lemma U_exp_299_le_two_fifths : U_exp (299 / 100) ≤ 2 / 5 := by
  unfold U_exp
  have h1 : -(7 / 5 : ℝ) * (299 / 100) = -((7 / 5 : ℝ) * (299 / 100)) := by ring
  rw [h1]
  have h2 := exp_neg_le_poly16 (show (0 : ℝ) ≤ (7 / 5 : ℝ) * (299 / 100) by norm_num)
  have h3 : (26 : ℝ) * ((1 + ((7 / 5 : ℝ) * (299 / 100)) / 16 +
      (((7 / 5 : ℝ) * (299 / 100)) / 16) ^ 2 / 2 +
      (((7 / 5 : ℝ) * (299 / 100)) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 2 / 5 := by norm_num
  linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 26 by norm_num)]

/-- Closure inequality for `U_plus` on `1 <= s <= 3`. -/
lemma rhs_plus_le_U_plus_small {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    (2 / 1000 : ℝ) * (1 + U_exp 2) +
      ((1002 / 1000 : ℝ) / s) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5)) ≤
    U_plus s := by
  unfold U_plus
  rw [if_pos hs3]
  have hs_pos : 0 < s := by linarith
  have hB1 : U_exp 2 ≤ 159 / 100 :=
    (U_exp_antitone (by norm_num : (1998 / 1000 : ℝ) ≤ 2)).trans B1_ub_bound
  rw [le_div_iff₀ hs_pos]
  have hmul : ((2 / 1000 : ℝ) * (1 + U_exp 2) +
      ((1002 / 1000 : ℝ) / s) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5))) * s =
      (2 / 1000 : ℝ) * (1 + U_exp 2) * s +
        (1002 / 1000 : ℝ) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5)) := by
    field_simp [ne_of_gt hs_pos]
  rw [hmul]
  have hU_nn : 0 ≤ U_exp 2 := (U_exp_pos 2).le
  nlinarith

/-- Closure inequality for `U_plus` on `3 < s <= 3001 / 1000`. -/
lemma rhs_plus_le_U_plus_mid {s : ℝ} (hs3 : 3 < s) (hs_hi : s ≤ 3001 / 1000) :
    (2 / 1000 : ℝ) * (1 + U_exp 2) +
      ((1002 / 1000 : ℝ) / s) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5)) ≤
    U_plus s := by
  unfold U_plus
  rw [if_neg (not_le.mpr hs3)]
  have hB1 : U_exp 2 ≤ 159 / 100 :=
    (U_exp_antitone (by norm_num : (1998 / 1000 : ℝ) ≤ 2)).trans B1_ub_bound
  have hs_pos : 0 < s := by linarith
  have hdiv : (1002 / 1000 : ℝ) / s ≤ (1002 / 1000 : ℝ) / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3.le
  have hinner_nn : 0 ≤ (3001 / 1000 - s) + U_exp 2 / (7 / 5) := by
    have := (U_exp_pos 2).le; linarith
  have hinner_le : (3001 / 1000 - s) + U_exp 2 / (7 / 5) ≤ 1 / 1000 + (159 / 100) / (7 / 5) := by
    linarith
  have hlhs : (2 / 1000 : ℝ) * (1 + U_exp 2) +
      ((1002 / 1000 : ℝ) / s) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5)) ≤ 386 / 1000 := by
    have hmul : ((1002 / 1000 : ℝ) / s) * ((3001 / 1000 - s) + U_exp 2 / (7 / 5)) ≤
        ((1002 / 1000 : ℝ) / 3) * (1 / 1000 + (159 / 100) / (7 / 5)) :=
      mul_le_mul hdiv hinner_le hinner_nn (by norm_num)
    linarith
  have hrhs : (386 / 1000 : ℝ) ≤ 26 * Real.exp (-(7 / 5) * s) := by
    have h1 : Real.exp (-(7 / 5) * (3001 / 1000 : ℝ)) ≤ Real.exp (-(7 / 5) * s) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ (7 / 5 : ℝ) * (3001 / 1000) by norm_num) (by norm_num)
    have h3 : -(7 / 5 : ℝ) * (3001 / 1000) = -((7 / 5 : ℝ) * (3001 / 1000)) := by ring
    rw [h3] at h1
    have h4 : (386 / 1000 : ℝ) ≤ 26 * (1 - ((7 / 5 : ℝ) * (3001 / 1000)) / 16 +
        (((7 / 5 : ℝ) * (3001 / 1000)) / 16) ^ 2 / 2 -
        (((7 / 5 : ℝ) * (3001 / 1000)) / 16) ^ 3 / 6) ^ 16 := by norm_num
    linarith [mul_le_mul_of_nonneg_left (h2.trans h1) (show (0 : ℝ) ≤ 26 by norm_num)]
  exact hlhs.trans hrhs

/-- Closure inequality for `U_exp` (used for `U_plus` on `s >= 299 / 100` and `U_minus` on `s > 4001 / 1000`). -/
lemma rhs_exp_le_U_exp {s : ℝ} (hs : 299 / 100 ≤ s) :
    (2 / 1000 : ℝ) * U_exp (s - 1001 / 1000) +
      ((1002 / 1000 : ℝ) / s) * (U_exp (s - 1001 / 1000) / (7 / 5)) ≤
    U_exp s := by
  have hs_pos : 0 < s := by linarith
  have hshift : U_exp (s - 1001 / 1000) = U_exp s * Real.exp ((7 / 5 : ℝ) * (1001 / 1000)) := by
    unfold U_exp
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hshift]
  have hfac : (2 / 1000 : ℝ) + ((1002 / 1000 : ℝ) / s) / (7 / 5) ≤
      (2 / 1000 : ℝ) + ((1002 / 1000 : ℝ) / (299 / 100)) / (7 / 5) := by
    have hdiv : (1002 / 1000 : ℝ) / s ≤ (1002 / 1000 : ℝ) / (299 / 100) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
    linarith
  have hprod : ((2 / 1000 : ℝ) + ((1002 / 1000 : ℝ) / s) / (7 / 5)) *
      Real.exp ((7 / 5 : ℝ) * (1001 / 1000)) ≤ 1 := by
    have h1 := mul_le_mul hfac exp_14014_le (Real.exp_pos _).le (by norm_num)
    linarith
  have hrew : (2 / 1000 : ℝ) * (U_exp s * Real.exp ((7 / 5 : ℝ) * (1001 / 1000))) +
      ((1002 / 1000 : ℝ) / s) * (U_exp s * Real.exp ((7 / 5 : ℝ) * (1001 / 1000)) / (7 / 5)) =
      U_exp s * (((2 / 1000 : ℝ) + ((1002 / 1000 : ℝ) / s) / (7 / 5)) *
        Real.exp ((7 / 5 : ℝ) * (1001 / 1000))) := by ring
  rw [hrew]
  calc U_exp s * (((2 / 1000 : ℝ) + ((1002 / 1000 : ℝ) / s) / (7 / 5)) *
          Real.exp ((7 / 5 : ℝ) * (1001 / 1000)))
      ≤ U_exp s * 1 := mul_le_mul_of_nonneg_left hprod (U_exp_pos s).le
    _ = U_exp s := mul_one _

/-- Interval verification helper for `rhs_minus <= U_exp` on `[u, v] ⊆ [1999/1000, 4001/1000]`. -/
lemma rhs_minus_le_U_exp_on_interval {s u v L : ℝ}
    (hu2 : 1999 / 1000 ≤ u) (hsu : u ≤ s) (hsv : s ≤ v) (hv4 : v ≤ 4001 / 1000)
    (hL0 : 0 ≤ L)
    (hlog : 3 / (u - 1001 / 1000) ≤ (1 + L / 16 + (L / 16) ^ 2 / 2 + (L / 16) ^ 3 / 6) ^ 16)
    (hnum : (2 / 1000 : ℝ) * ((21 / 5 - (u - 1001 / 1000)) / (u - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / u) * ((21 / 5) * L - (3 - (u - 1001 / 1000)) + 291 / 1000) ≤
      26 * (1 - ((7 / 5 : ℝ) * v) / 16 + (((7 / 5 : ℝ) * v) / 16) ^ 2 / 2 -
        (((7 / 5 : ℝ) * v) / 16) ^ 3 / 6) ^ 16) :
    (2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
      ((1002 / 1000 : ℝ) / s) *
        ((21 / 5) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) +
          291 / 1000) ≤
    U_exp s := by
  have ha_u_pos : 0 < u - 1001 / 1000 := by linarith
  have ha_s_pos : 0 < s - 1001 / 1000 := by linarith
  have hu_pos : 0 < u := by linarith
  have hs_pos : 0 < s := by linarith
  -- Monotonicity of the two pieces in s >= u
  have h1 : (21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000) ≤
      (21 / 5 - (u - 1001 / 1000)) / (u - 1001 / 1000) := by
    rw [div_le_div_iff₀ ha_s_pos ha_u_pos]; nlinarith
  -- Monotonicity of a ↦ (21/5) * log(3/a) - (3 - a) on (0, 3]: derivative is -21/(5a) + 1 < 0
  have h2 : (21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) ≤
      (21 / 5 : ℝ) * Real.log (3 / (u - 1001 / 1000)) - (3 - (u - 1001 / 1000)) := by
    have hlog_diff : Real.log (3 / (u - 1001 / 1000)) - Real.log (3 / (s - 1001 / 1000)) =
        Real.log ((s - 1001 / 1000) / (u - 1001 / 1000)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [ne_of_gt ha_u_pos, ne_of_gt ha_s_pos]
    have hlog_lb : (s - u) / (s - 1001 / 1000) ≤
        Real.log ((s - 1001 / 1000) / (u - 1001 / 1000)) := by
      have hx := Real.log_le_sub_one_of_pos (div_pos ha_u_pos ha_s_pos)
      rw [Real.log_div ha_u_pos.ne' ha_s_pos.ne'] at hx
      rw [Real.log_div ha_s_pos.ne' ha_u_pos.ne']
      have hsub : 1 - (u - 1001 / 1000) / (s - 1001 / 1000) =
          (s - u) / (s - 1001 / 1000) := by
        calc 1 - (u - 1001 / 1000) / (s - 1001 / 1000)
            = (s - 1001 / 1000) / (s - 1001 / 1000) - (u - 1001 / 1000) / (s - 1001 / 1000) := by
              rw [div_self ha_s_pos.ne']
          _ = ((s - 1001 / 1000) - (u - 1001 / 1000)) / (s - 1001 / 1000) := (sub_div _ _ _).symm
          _ = (s - u) / (s - 1001 / 1000) := by congr 1; ring
      linarith
    have hsu_ge : s - u ≤ (21 / 5 : ℝ) * ((s - u) / (s - 1001 / 1000)) := by
      have ha_s_le : s - 1001 / 1000 ≤ 3 := by linarith
      have hdiv : (1 : ℝ) ≤ (21 / 5 : ℝ) / (s - 1001 / 1000) := by
        rw [one_le_div ha_s_pos]; linarith
      have hrew : (21 / 5 : ℝ) * ((s - u) / (s - 1001 / 1000)) =
          ((21 / 5 : ℝ) / (s - 1001 / 1000)) * (s - u) := by ring
      rw [hrew]
      nlinarith
    linarith
  have hlog_u : Real.log (3 / (u - 1001 / 1000)) ≤ L :=
    log_le_of_poly16 (by positivity) hL0 hlog
  have hinner_nn : 0 ≤ (21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) -
      (3 - (s - 1001 / 1000)) + 291 / 1000 := by
    have hge1 : 1 ≤ 3 / (s - 1001 / 1000) := by rw [one_le_div ha_s_pos]; linarith
    have hlog_ge : 1 - (s - 1001 / 1000) / 3 ≤ Real.log (3 / (s - 1001 / 1000)) := by
      have hx := Real.log_le_sub_one_of_pos (div_pos ha_s_pos (by norm_num : (0 : ℝ) < 3))
      rw [Real.log_div ha_s_pos.ne' (by norm_num)] at hx
      rw [Real.log_div (by norm_num) ha_s_pos.ne']
      linarith
    linarith
  have hinner_le : (21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) -
      (3 - (s - 1001 / 1000)) + 291 / 1000 ≤
      (21 / 5 : ℝ) * L - (3 - (u - 1001 / 1000)) + 291 / 1000 := by
    linarith
  have hdiv_s : (1002 / 1000 : ℝ) / s ≤ (1002 / 1000 : ℝ) / u :=
    div_le_div_of_nonneg_left (by norm_num) hu_pos hsu
  have hlhs :
      (2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / s) *
          ((21 / 5) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) +
            291 / 1000) ≤
      (2 / 1000 : ℝ) * ((21 / 5 - (u - 1001 / 1000)) / (u - 1001 / 1000)) +
        ((1002 / 1000 : ℝ) / u) *
          ((21 / 5) * L - (3 - (u - 1001 / 1000)) + 291 / 1000) := by
    have hmul := mul_le_mul hdiv_s hinner_le hinner_nn (by positivity)
    linarith
  have hrhs :
      26 * (1 - ((7 / 5 : ℝ) * v) / 16 + (((7 / 5 : ℝ) * v) / 16) ^ 2 / 2 -
        (((7 / 5 : ℝ) * v) / 16) ^ 3 / 6) ^ 16 ≤ U_exp s := by
    have hpoly := exp_neg_ge_poly16 (show (0 : ℝ) ≤ (7 / 5 : ℝ) * v by linarith) (by linarith)
    have hmono : Real.exp (-((7 / 5 : ℝ) * v)) ≤ Real.exp (-(7 / 5 : ℝ) * s) :=
      Real.exp_le_exp.mpr (by linarith)
    unfold U_exp
    exact mul_le_mul_of_nonneg_left (hpoly.trans hmono) (by norm_num)
  exact hlhs.trans (hnum.trans hrhs)

/-- Closure inequality for `U_minus` on `1999/1000 <= s <= 4001/1000` via 28 rational subintervals. -/
lemma rhs_minus_le_U_exp_mid {s : ℝ} (hs2 : 1999 / 1000 ≤ s) (hs4 : s ≤ 4001 / 1000) :
    (2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
      ((1002 / 1000 : ℝ) / s) *
        ((21 / 5) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) +
          291 / 1000) ≤
    U_exp s := by
  by_cases h1 : s ≤ 41 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 1999 / 1000) (v := 41 / 20) (L := 1101 / 1000)
      (by norm_num) hs2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : s ≤ 21 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 41 / 20) (v := 21 / 10) (L := 1051 / 1000)
      (by norm_num) (le_of_not_ge h1) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : s ≤ 43 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 21 / 10) (v := 43 / 20) (L := 201 / 200)
      (by norm_num) (le_of_not_ge h2) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : s ≤ 11 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 43 / 20) (v := 11 / 5) (L := 24 / 25)
      (by norm_num) (le_of_not_ge h3) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : s ≤ 9 / 4
  · exact rhs_minus_le_U_exp_on_interval (u := 11 / 5) (v := 9 / 4) (L := 459 / 500)
      (by norm_num) (le_of_not_ge h4) h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : s ≤ 23 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 9 / 4) (v := 23 / 10) (L := 877 / 1000)
      (by norm_num) (le_of_not_ge h5) h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : s ≤ 47 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 23 / 10) (v := 47 / 20) (L := 419 / 500)
      (by norm_num) (le_of_not_ge h6) h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h8 : s ≤ 12 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 47 / 20) (v := 12 / 5) (L := 4 / 5)
      (by norm_num) (le_of_not_ge h7) h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h9 : s ≤ 49 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 12 / 5) (v := 49 / 20) (L := 191 / 250)
      (by norm_num) (le_of_not_ge h8) h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h10 : s ≤ 5 / 2
  · exact rhs_minus_le_U_exp_on_interval (u := 49 / 20) (v := 5 / 2) (L := 91 / 125)
      (by norm_num) (le_of_not_ge h9) h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h11 : s ≤ 51 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 5 / 2) (v := 51 / 20) (L := 139 / 200)
      (by norm_num) (le_of_not_ge h10) h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h12 : s ≤ 13 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 51 / 20) (v := 13 / 5) (L := 331 / 500)
      (by norm_num) (le_of_not_ge h11) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h13a : s ≤ 53 / 20
  · exact rhs_minus_le_U_exp_on_interval (u := 13 / 5) (v := 53 / 20) (L := 63 / 100)
      (by norm_num) (le_of_not_ge h12) h13a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h13b : s ≤ 27 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 53 / 20) (v := 27 / 10) (L := 599 / 1000)
      (by norm_num) (le_of_not_ge h13a) h13b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h14a : s ≤ 11 / 4
  · exact rhs_minus_le_U_exp_on_interval (u := 27 / 10) (v := 11 / 4) (L := 569 / 1000)
      (by norm_num) (le_of_not_ge h13b) h14a (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h14b : s ≤ 14 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 11 / 4) (v := 14 / 5) (L := 27 / 50)
      (by norm_num) (le_of_not_ge h14a) h14b (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h15 : s ≤ 29 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 14 / 5) (v := 29 / 10) (L := 64 / 125)
      (by norm_num) (le_of_not_ge h14b) h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h16 : s ≤ 3
  · exact rhs_minus_le_U_exp_on_interval (u := 29 / 10) (v := 3) (L := 229 / 500)
      (by norm_num) (le_of_not_ge h15) h16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h17 : s ≤ 31 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 3) (v := 31 / 10) (L := 407 / 1000)
      (by norm_num) (le_of_not_ge h16) h17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h18 : s ≤ 16 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 31 / 10) (v := 16 / 5) (L := 179 / 500)
      (by norm_num) (le_of_not_ge h17) h18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h19 : s ≤ 33 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 16 / 5) (v := 33 / 10) (L := 311 / 1000)
      (by norm_num) (le_of_not_ge h18) h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h20 : s ≤ 17 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 33 / 10) (v := 17 / 5) (L := 267 / 1000)
      (by norm_num) (le_of_not_ge h19) h20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h21 : s ≤ 7 / 2
  · exact rhs_minus_le_U_exp_on_interval (u := 17 / 5) (v := 7 / 2) (L := 28 / 125)
      (by norm_num) (le_of_not_ge h20) h21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h22 : s ≤ 18 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 7 / 2) (v := 18 / 5) (L := 183 / 1000)
      (by norm_num) (le_of_not_ge h21) h22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h23 : s ≤ 37 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 18 / 5) (v := 37 / 10) (L := 18 / 125)
      (by norm_num) (le_of_not_ge h22) h23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h24 : s ≤ 19 / 5
  · exact rhs_minus_le_U_exp_on_interval (u := 37 / 10) (v := 19 / 5) (L := 53 / 500)
      (by norm_num) (le_of_not_ge h23) h24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h25 : s ≤ 39 / 10
  · exact rhs_minus_le_U_exp_on_interval (u := 19 / 5) (v := 39 / 10) (L := 7 / 100)
      (by norm_num) (le_of_not_ge h24) h25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact rhs_minus_le_U_exp_on_interval (u := 39 / 10) (v := 4001 / 1000) (L := 7 / 200)
      (by norm_num) (le_of_not_ge h25) hs4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RosserFunctions

section ExplicitIntegrals

/-- Exact antiderivative evaluation for the exponential branch in `sum_prime_sieveProdBetween_le_integral`. -/
lemma sum_prime_U_exp_le {y₀ a b D : ℕ} (hy₀ : 5 ≤ y₀) (hya : y₀ ≤ a) (hab : a ≤ b) (hD : 2 ≤ D)
    (heps : ∀ y z : ℕ, y₀ ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤ (1002 / 1000 : ℝ) * (Real.log (z : ℝ) / Real.log (y : ℝ))) :
    ∑ p ∈ oddPrimesBetween a b,
        ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
          U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) ≤
      sieveProdBetween y₀ b *
        ((2 / 1000 : ℝ) * U_exp (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000) +
          ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (b : ℝ))) *
            (U_exp (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000) / (7 / 5))) := by
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  let g : ℝ → ℝ := fun t => U_exp (Real.log (D : ℝ) / Real.log t - 1001 / 1000)
  let g' : ℝ → ℝ := fun t =>
    g t * ((7 / 5 : ℝ) * Real.log (D : ℝ) / (t * (Real.log t) ^ 2))
  have hg_deriv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
    have hlogt_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
    have h1 : HasDerivAt (fun u => Real.log (D : ℝ) / Real.log u - 1001 / 1000)
        (-(Real.log (D : ℝ) / (t * (Real.log t) ^ 2))) t := by
      have hd := (hasDerivAt_const t (Real.log (D : ℝ))).div (Real.hasDerivAt_log ht_pos.ne') hlogt_pos.ne'
      have hd2 := hd.sub (hasDerivAt_const t (1001 / 1000 : ℝ))
      convert hd2 using 1
      field_simp [ht_pos.ne', hlogt_pos.ne']; ring
    have h2 : HasDerivAt (fun u => -(7 / 5 : ℝ) * (Real.log (D : ℝ) / Real.log u - 1001 / 1000))
        ((7 / 5 : ℝ) * Real.log (D : ℝ) / (t * (Real.log t) ^ 2)) t := by
      convert h1.const_mul (-(7 / 5 : ℝ)) using 1; ring
    have h3 := (Real.hasDerivAt_exp _).comp t h2
    have h4 := h3.const_mul (26 : ℝ)
    convert h4 using 1
    · ext u; rfl
    · dsimp only [g', g, U_exp]; ring
  have hg'_nn : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ g' t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
    have hlogt_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
    dsimp only [g', g]
    have := (U_exp_pos (Real.log (D : ℝ) / Real.log t - 1001 / 1000)).le
    positivity
  have hg'_cont : ContinuousOn g' (Set.Icc (a : ℝ) (b : ℝ)) := by
    have ht_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1).ne'
    have hlog_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Real.log t ≠ 0 := fun t ht =>
      (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)).ne'
    have hlog_c : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
      Real.continuousOn_log.mono ht_ne
    have hg_c : ContinuousOn g (Set.Icc (a : ℝ) (b : ℝ)) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    exact hg_c.mul (continuousOn_const.div (continuousOn_id.mul (hlog_c.pow 2))
      (fun t ht => mul_ne_zero (ht_ne t ht) (pow_ne_zero 2 (hlog_ne t ht))))
  have habel := sum_prime_sieveProdBetween_le_integral hy₀ hya hab heps g g'
    (fun t _ => (U_exp_pos _).le) hg_deriv hg'_nn hg'_cont
  -- Evaluate the integral by FTC: antiderivative of g t / (t (log t)^2) is g t / ((7/5) * log D)
  have hint_eq :
      ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2) =
        (g (b : ℝ) - g (a : ℝ)) / ((7 / 5 : ℝ) * Real.log (D : ℝ)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => g t / ((7 / 5 : ℝ) * Real.log (D : ℝ)))
      (f' := fun t => g t / (t * (Real.log t) ^ 2))
      (a := (a : ℝ)) (b := (b : ℝ))
      (fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))] at ht
        have hd := (hg_deriv t ht).div_const ((7 / 5 : ℝ) * Real.log (D : ℝ))
        convert hd using 1
        dsimp only [g']
        field_simp [hlogD_pos.ne'])
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))]
        have ht_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t ≠ 0 := fun t ht =>
          (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1).ne'
        have hlog_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Real.log t ≠ 0 := fun t ht =>
          (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)).ne'
        have hlog_c : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
          Real.continuousOn_log.mono ht_ne
        have hg_c : ContinuousOn g (Set.Icc (a : ℝ) (b : ℝ)) :=
          fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
        exact hg_c.div (continuousOn_id.mul (hlog_c.pow 2))
          (fun t ht => mul_ne_zero (ht_ne t ht) (pow_ne_zero 2 (hlog_ne t ht))))
    rw [hftc, sub_div]
  have hint_le :
      ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2) ≤
        g (b : ℝ) / ((7 / 5 : ℝ) * Real.log (D : ℝ)) := by
    rw [hint_eq]
    have hga_nn : 0 ≤ g (a : ℝ) := (U_exp_pos _).le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1 : (1002 / 1000 : ℝ) * Real.log (b : ℝ) *
      (g (b : ℝ) / ((7 / 5 : ℝ) * Real.log (D : ℝ))) =
      ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (b : ℝ))) * (g (b : ℝ) / (7 / 5)) := by
    field_simp [hlogD_pos.ne', hlogb_pos.ne']
  calc ∑ p ∈ oddPrimesBetween a b,
          ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p * g (p : ℝ)
      ≤ sieveProdBetween y₀ b *
          (((1002 / 1000 : ℝ) - 1) * g (b : ℝ) +
            (1002 / 1000 : ℝ) * Real.log (b : ℝ) *
              ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2)) := habel
    _ ≤ sieveProdBetween y₀ b *
          ((2 / 1000 : ℝ) * g (b : ℝ) +
            (1002 / 1000 : ℝ) * Real.log (b : ℝ) *
              (g (b : ℝ) / ((7 / 5 : ℝ) * Real.log (D : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (sieveProdBetween_pos y₀ b).le
        have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (1002 / 1000 : ℝ) * Real.log (b : ℝ))
        linarith
    _ = sieveProdBetween y₀ b *
          ((2 / 1000 : ℝ) * g (b : ℝ) +
            ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (b : ℝ))) * (g (b : ℝ) / (7 / 5))) := by
        rw [h1]

/-- Exact antiderivative evaluation for the `(21/5 - v)/v` branch of `U_plus` on `[a, b]`. -/
lemma sum_prime_U_plus_small_le {y₀ a b D : ℕ} (hy₀ : 5 ≤ y₀) (hya : y₀ ≤ a) (hab : a ≤ b)
    (hD : 2 ≤ D)
    (hb_lo : 0 < Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000)
    (ha_hi : Real.log (D : ℝ) / Real.log (a : ℝ) - 1001 / 1000 ≤ 3)
    (heps : ∀ y z : ℕ, y₀ ≤ y → y ≤ z →
      sieveProd y / sieveProd z ≤ (1002 / 1000 : ℝ) * (Real.log (z : ℝ) / Real.log (y : ℝ))) :
    ∑ p ∈ oddPrimesBetween a b,
        ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
          ((21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
            (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) ≤
      sieveProdBetween y₀ b *
        ((2 / 1000 : ℝ) *
            ((21 / 5 - (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000)) /
              (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000)) +
          ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (b : ℝ))) *
            ((21 / 5) * Real.log ((Real.log (D : ℝ) / Real.log (a : ℝ) - 1001 / 1000) /
                (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000)) -
              ((Real.log (D : ℝ) / Real.log (a : ℝ) - 1001 / 1000) -
                (Real.log (D : ℝ) / Real.log (b : ℝ) - 1001 / 1000)))) := by
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  let v : ℝ → ℝ := fun t => Real.log (D : ℝ) / Real.log t - 1001 / 1000
  let g : ℝ → ℝ := fun t => (21 / 5 - v t) / v t
  let g' : ℝ → ℝ := fun t =>
    (21 / 5 : ℝ) * Real.log (D : ℝ) / (v t ^ 2 * t * (Real.log t) ^ 2)
  have hv_bounds : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 < v t ∧ v t ≤ 3 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
    have hlogt_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
    have h1 : Real.log (D : ℝ) / Real.log (b : ℝ) ≤ Real.log (D : ℝ) / Real.log t :=
      div_le_div_of_nonneg_left hlogD_pos.le hlogt_pos (Real.log_le_log ht_pos ht.2)
    have h2 : Real.log (D : ℝ) / Real.log t ≤ Real.log (D : ℝ) / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left hlogD_pos.le hloga_pos
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) ht.1)
    dsimp only [v]
    exact ⟨by linarith, by linarith⟩
  have hg_deriv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
    have hlogt_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
    have hvt_pos : 0 < v t := (hv_bounds t ht).1
    have hv_d : HasDerivAt v (-(Real.log (D : ℝ) / (t * (Real.log t) ^ 2))) t := by
      have hd := (hasDerivAt_const t (Real.log (D : ℝ))).div (Real.hasDerivAt_log ht_pos.ne') hlogt_pos.ne'
      have hd2 := hd.sub (hasDerivAt_const t (1001 / 1000 : ℝ))
      convert hd2 using 1
      field_simp [ht_pos.ne', hlogt_pos.ne']; ring
    have hg_d := ((hasDerivAt_const t (21 / 5 : ℝ)).sub hv_d).div hv_d hvt_pos.ne'
    convert hg_d using 1
    dsimp only [g', Pi.sub_apply]
    field_simp [hvt_pos.ne', ht_pos.ne', hlogt_pos.ne']
    ring
  have hg_nn : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ g t := by
    intro t ht
    have hvb := hv_bounds t ht
    dsimp only [g]
    exact div_nonneg (by linarith) hvb.1.le
  have hg'_nn : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ g' t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
    have hlogt_pos : 0 < Real.log t :=
      Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
    have hvt_pos : 0 < v t := (hv_bounds t ht).1
    dsimp only [g']; positivity
  have hg'_cont : ContinuousOn g' (Set.Icc (a : ℝ) (b : ℝ)) := by
    have ht_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1).ne'
    have hlog_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Real.log t ≠ 0 := fun t ht =>
      (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)).ne'
    have hlog_c : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
      Real.continuousOn_log.mono ht_ne
    have hv_c : ContinuousOn v (Set.Icc (a : ℝ) (b : ℝ)) :=
      (continuousOn_const.div hlog_c hlog_ne).sub continuousOn_const
    exact continuousOn_const.div (((hv_c.pow 2).mul continuousOn_id).mul (hlog_c.pow 2))
      (fun t ht => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hv_bounds t ht).1.ne') (ht_ne t ht))
        (pow_ne_zero 2 (hlog_ne t ht)))
  have habel := sum_prime_sieveProdBetween_le_integral hy₀ hya hab heps g g' hg_nn hg_deriv hg'_nn hg'_cont
  -- Exact FTC: antiderivative of g t / (t (log t)^2) is (v t - (21/5) * log (v t)) / log D
  have hint_eq :
      ∫ t in (a : ℝ)..(b : ℝ), g t / (t * (Real.log t) ^ 2) =
        ((21 / 5 : ℝ) * Real.log (v (a : ℝ) / v (b : ℝ)) - (v (a : ℝ) - v (b : ℝ))) /
          Real.log (D : ℝ) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (v t - (21 / 5 : ℝ) * Real.log (v t)) / Real.log (D : ℝ))
      (f' := fun t => g t / (t * (Real.log t) ^ 2))
      (a := (a : ℝ)) (b := (b : ℝ))
      (fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1
        have hlogt_pos : 0 < Real.log t :=
          Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)
        have hvt_pos : 0 < v t := (hv_bounds t ht).1
        have hv_d : HasDerivAt v (-(Real.log (D : ℝ) / (t * (Real.log t) ^ 2))) t := by
          have hd := (hasDerivAt_const t (Real.log (D : ℝ))).div (Real.hasDerivAt_log ht_pos.ne') hlogt_pos.ne'
          have hd2 := hd.sub (hasDerivAt_const t (1001 / 1000 : ℝ))
          convert hd2 using 1
          field_simp [ht_pos.ne', hlogt_pos.ne']; ring
        have hlogv_d : HasDerivAt (fun u => Real.log (v u))
            ((-(Real.log (D : ℝ) / (t * (Real.log t) ^ 2))) / v t) t :=
          hv_d.log hvt_pos.ne'
        have hd := (hv_d.sub (hlogv_d.const_mul (21 / 5 : ℝ))).div_const (Real.log (D : ℝ))
        convert hd using 1
        dsimp only [g]
        field_simp [hlogD_pos.ne', hvt_pos.ne', ht_pos.ne', hlogt_pos.ne']
        ring)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast hab : (a : ℝ) ≤ (b : ℝ))]
        have ht_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), t ≠ 0 := fun t ht =>
          (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < a)) ht.1).ne'
        have hlog_ne : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Real.log t ≠ 0 := fun t ht =>
          (Real.log_pos (lt_of_lt_of_le (by exact_mod_cast (by omega : 1 < a)) ht.1)).ne'
        have hlog_c : ContinuousOn Real.log (Set.Icc (a : ℝ) (b : ℝ)) :=
          Real.continuousOn_log.mono ht_ne
        have hg_c : ContinuousOn g (Set.Icc (a : ℝ) (b : ℝ)) :=
          fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
        exact hg_c.div (continuousOn_id.mul (hlog_c.pow 2))
          (fun t ht => mul_ne_zero (ht_ne t ht) (pow_ne_zero 2 (hlog_ne t ht))))
    rw [hftc]
    have hva_pos : 0 < v (a : ℝ) := (hv_bounds (a : ℝ) ⟨le_rfl, by exact_mod_cast hab⟩).1
    have hvb_pos : 0 < v (b : ℝ) := (hv_bounds (b : ℝ) ⟨by exact_mod_cast hab, le_rfl⟩).1
    rw [Real.log_div hva_pos.ne' hvb_pos.ne']
    ring
  rw [hint_eq] at habel
  have h1 :
      (1002 / 1000 : ℝ) * Real.log (b : ℝ) *
        (((21 / 5 : ℝ) * Real.log (v (a : ℝ) / v (b : ℝ)) - (v (a : ℝ) - v (b : ℝ))) /
          Real.log (D : ℝ)) =
      ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (b : ℝ))) *
        ((21 / 5 : ℝ) * Real.log (v (a : ℝ) / v (b : ℝ)) - (v (a : ℝ) - v (b : ℝ))) := by
    field_simp [hlogD_pos.ne', hlogb_pos.ne']
  have h2 : (1002 / 1000 : ℝ) - 1 = 2 / 1000 := by norm_num
  rw [h1, h2] at habel
  exact habel

end ExplicitIntegrals

section ShortIntervalPrime

/-- For sufficiently large `N`, there exists an odd prime `q` with `N * 9998 / 10000 < q <= N`. -/
lemma exists_odd_prime_short_interval :
    ∃ N₀ : ℕ, 100000 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ q : ℕ, Nat.Prime q ∧ 3 ≤ q ∧ N * 9998 / 10000 < q ∧ q ≤ N := by
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K : ℝ := 50000 * C_th * (Real.log 4 + 1)
  have hK_pos : 0 < K := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  -- Choose N₀ >= 100000 so that N^(7/32) >= K
  set N₀ : ℕ := max 100000 (Nat.ceil (K ^ (5 : ℕ)) + 1)
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN100k : 100000 ≤ N := le_trans (le_max_left _ _) hN
  set M : ℕ := N * 9998 / 10000
  have hM_ge2 : 2 ≤ M := by omega
  have hMN : M ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hK_le : K ≤ (N : ℝ) ^ ((7 : ℝ) / 32) := by
    have hK5 : K ^ (5 : ℕ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (K ^ (5 : ℕ)) ≤ N := by
        have := le_trans (le_max_right 100000 (Nat.ceil (K ^ (5 : ℕ)) + 1)) hN; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpow : K = (K ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast K 5, ← Real.rpow_mul hK_pos.le]; norm_num
    calc K = (K ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := hpow
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hK5 (by norm_num)
      _ ≤ (N : ℝ) ^ ((7 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  have hphi4 : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.totient 4 = 2)
  have hthN := hth 4 1 (by norm_num) (by decide) (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
  have hthM := hth 4 1 (by norm_num) (by decide) (M : ℝ) (by exact_mod_cast (by omega : 1 ≤ M))
  rw [hphi4] at hthN hthM
  have hM_rpow : (M : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) ^ ((25 : ℝ) / 32) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) (by exact_mod_cast hMN) (by norm_num)
  have hdiff_N : (N : ℝ) / 10000 ≤ ((N : ℝ) - (M : ℝ)) / 2 := by
    have hM_le : (M : ℝ) ≤ (N : ℝ) * 9998 / 10000 := by
      have h1 : M * 10000 ≤ N * 9998 := Nat.div_mul_le_self _ _
      have h2 : (M : ℝ) * 10000 ≤ (N : ℝ) * 9998 := by exact_mod_cast h1
      linarith
    linarith
  have herr_small : 2 * C_th * (Real.log (4 : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) <
      (N : ℝ) / 10000 := by
    have hcomb : (N : ℝ) ^ ((25 : ℝ) / 32) * (N : ℝ) ^ ((7 : ℝ) / 32) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hmul : K * (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) := by
      calc K * (N : ℝ) ^ ((25 : ℝ) / 32)
          ≤ (N : ℝ) ^ ((7 : ℝ) / 32) * (N : ℝ) ^ ((25 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (N : ℝ) := by rw [mul_comm, hcomb]
    dsimp only [K] at hmul
    linarith
  have hpos_diff : 0 < thetaAP 4 1 (N : ℝ) - thetaAP 4 1 (M : ℝ) := by
    have h1 := (abs_le.mp hthN).1
    have h2 := (abs_le.mp hthM).2
    have h3 : C_th * (Real.log (4 : ℝ) + 1) * (M : ℝ) ^ ((25 : ℝ) / 32) ≤
        C_th * (Real.log (4 : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) :=
      mul_le_mul_of_nonneg_left hM_rpow (by
        have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
        positivity)
    linarith
  -- A positive difference of thetaAP 4 1 implies a prime p ≡ 1 (mod 4) in (M, N]
  by_contra hnone
  push_neg at hnone
  have heq : thetaAP 4 1 (N : ℝ) = thetaAP 4 1 (M : ℝ) := by
    unfold thetaAP
    have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
    have hflM : Nat.floor (M : ℝ) = M := Nat.floor_natCast M
    rw [hflN, hflM]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hq1, hqN⟩, hqpr, hqmod⟩
      have hq3 : 3 ≤ q := by
        have := hqpr.two_le
        have : q ≠ 2 := by intro h; subst h; omega
        omega
      have hqM : q ≤ M := by
        by_contra hgt
        exact absurd hqN (not_le.mpr (hnone q hqpr hq3 (by omega)))
      exact ⟨⟨hq1, hqM⟩, hqpr, hqmod⟩
    · rintro ⟨⟨hq1, hqM⟩, hqpr, hqmod⟩
      exact ⟨⟨hq1, by omega⟩, hqpr, hqmod⟩
  linarith

end ShortIntervalPrime

section MainRosserInduction

/-- Threshold `y₀` such that:
1. `1000000 <= y₀` (so Nat-division rounding error in `s` is `< 1 / 1000`),
2. `sieveProd y / sieveProd z <= (1002 / 1000) * (log z / log y)` for all `y₀ <= y <= z`,
3. Short-interval odd primes exist in `(N * 9998 / 10000, N]` for all `N >= y₀`. -/
lemma exists_rosser_threshold :
    ∃ y₀ : ℕ, 1000000 ≤ y₀ ∧
      (∀ y z : ℕ, y₀ ≤ y → y ≤ z →
        sieveProd y / sieveProd z ≤ (1002 / 1000 : ℝ) * (Real.log (z : ℝ) / Real.log (y : ℝ))) ∧
      (∀ N : ℕ, y₀ ≤ N →
        ∃ q : ℕ, Nat.Prime q ∧ 3 ≤ q ∧ N * 9998 / 10000 < q ∧ q ≤ N) := by
  obtain ⟨C, hC_pos, hrat⟩ := sieveProd_ratio_bounds
  obtain ⟨N₀, hN₀, hprime⟩ := exists_odd_prime_short_interval
  set K : ℝ := 1000 * C
  have hK_pos : 0 < K := by positivity
  -- Choose y₀ >= max 1000000 N₀ so that C * y₀^(-7/32) <= 1 / 1000, i.e. y₀^(7/32) >= 1000 * C
  set y₀ : ℕ := max (max 1000000 N₀) (Nat.ceil (K ^ (5 : ℕ)) + 1)
  refine ⟨y₀, le_trans (le_max_left _ _) (le_max_left _ _), ?_, ?_⟩
  · intro y z hy hyz
    have hy5 : 5 ≤ y := by
      have : 1000000 ≤ y₀ := le_trans (le_max_left _ _) (le_max_left _ _)
      omega
    have hr := (hrat y z hy5 hyz).2
    have hK_le : K ≤ (y : ℝ) ^ ((7 : ℝ) / 32) := by
      have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      have hK5 : K ^ (5 : ℕ) ≤ (y : ℝ) := by
        have h1 : Nat.ceil (K ^ (5 : ℕ)) ≤ y := by
          have := le_trans (le_max_right (max 1000000 N₀) (Nat.ceil (K ^ (5 : ℕ)) + 1)) hy
          omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have hpow : K = (K ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast K 5, ← Real.rpow_mul hK_pos.le]; norm_num
      calc K = (K ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := hpow
        _ ≤ (y : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hK5 (by norm_num)
        _ ≤ (y : ℝ) ^ ((7 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hy_ge1 (by norm_num)
    have hexp_arg : C * (y : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 / 1000 := by
      have hy_rpow_pos : 0 < (y : ℝ) ^ ((7 : ℝ) / 32) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < y)) _
      have hneg : (y : ℝ) ^ (-(7 : ℝ) / 32) = ((y : ℝ) ^ ((7 : ℝ) / 32))⁻¹ := by
        rw [show -(7 : ℝ) / 32 = -((7 : ℝ) / 32) by ring, Real.rpow_neg (Nat.cast_nonneg y)]
      rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hy_rpow_pos]
      dsimp only [K] at hK_le
      linarith
    have hexp_le : Real.exp (C * (y : ℝ) ^ (-(7 : ℝ) / 32)) ≤ 1002 / 1000 := by
      have h1 : Real.exp (C * (y : ℝ) ^ (-(7 : ℝ) / 32)) ≤ Real.exp (1 / 1000 : ℝ) :=
        Real.exp_le_exp.mpr hexp_arg
      have h2 : Real.exp (1 / 1000 : ℝ) ≤ 1002 / 1000 := by
        have h3 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 1 / 1000 by norm_num) (by norm_num)
        have hpos : (0 : ℝ) < (1 - (1 / 1000 : ℝ) / 16 + ((1 / 1000 : ℝ) / 16) ^ 2 / 2 -
            ((1 / 1000 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
        have hinv := inv_anti₀ hpos h3
        rw [Real.exp_neg, inv_inv] at hinv
        have h4 : ((1 - (1 / 1000 : ℝ) / 16 + ((1 / 1000 : ℝ) / 16) ^ 2 / 2 -
            ((1 / 1000 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 1002 / 1000 := by norm_num
        exact hinv.trans h4
      exact h1.trans h2
    have hlog_nn : 0 ≤ Real.log (z : ℝ) / Real.log (y : ℝ) := by
      have hly : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      positivity
    exact hr.trans (mul_le_mul_of_nonneg_right hexp_le hlog_nn)
  · intro N hN
    exact hprime N (le_trans (le_trans (le_max_right 1000000 N₀) (le_max_left _ _)) hN)

/-- Natural-number division rounding bound for `s_p = log(D/p) / log p`:
whenever `1000000 <= p` and `p <= D / p` (i.e. `p^2 <= D`) or `1000000 <= D / p`,
`log D / log p - 1001 / 1000 <= log(D / p) / log p`. -/
lemma log_nat_div_ge {D p : ℕ} (hp : 1000000 ≤ p) (hDp : 10000 ≤ D / p) :
    Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000 ≤
      Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlogp_ge10 : (10 : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 : (Real.exp 10 : ℝ) ≤ (1000000 : ℝ) := by
      have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 10 by norm_num) (by norm_num)
      have hpos : (0 : ℝ) < (1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
          ((10 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
      have hinv := inv_anti₀ hpos h2
      rw [Real.exp_neg, inv_inv] at hinv
      have h4 : ((1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
          ((10 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 1000000 := by norm_num
      exact hinv.trans h4
    have hle : Real.exp 10 ≤ (p : ℝ) := h1.trans (by exact_mod_cast hp)
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos 10) hle
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by
      by_contra h0; push_neg at h0
      have : D = 0 := by omega
      subst this; simp at hDp
    exact_mod_cast this
  have hDp_pos : (0 : ℝ) < ((D / p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D / p)
  -- (D / p : ℝ) >= (D / p_real) * (9999 / 10000)
  have hdiv_lb : (D : ℝ) / (p : ℝ) * (9999 / 10000 : ℝ) ≤ ((D / p : ℕ) : ℝ) := by
    have hnat : D < (D / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := D) (b := p) (by omega : 0 < p)
      linarith
    have hreal : (D : ℝ) / (p : ℝ) < ((D / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp_pos]
      have : (D : ℝ) < (((D / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hnat
      exact this
    have hge : (10000 : ℝ) ≤ ((D / p : ℕ) : ℝ) := by exact_mod_cast hDp
    linarith
  have hlog_lb : Real.log (D : ℝ) - Real.log (p : ℝ) - 1 / 1000 ≤
      Real.log ((D / p : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hdiv_lb
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_div hD_pos.ne' hp_pos.ne'] at h1
    have h2 : -(1 / 1000 : ℝ) ≤ Real.log (9999 / 10000 : ℝ) := by
      have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10000 / 9999 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h3
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith
    linarith
  have hdiv2 := div_le_div_of_nonneg_right hlog_lb hlogp_pos.le
  rw [sub_div, sub_div, div_self hlogp_pos.ne'] at hdiv2
  have hsmall : (1 / 1000 : ℝ) / Real.log (p : ℝ) ≤ 1 / 1000 := by
    rw [div_le_iff₀ hlogp_pos]; linarith
  linarith

set_option maxHeartbeats 800000 in
/-- Self-closing analytic Rosser-Iwaniec bounds for `rosserErrPlus` and `rosserErrMinus`
on `oddPrimesListBetween y₀ z`, proved unconditionally by strong induction on `z`. -/
theorem rosser_err_between_bounds :
    ∃ y₀ : ℕ, 1000000 ≤ y₀ ∧
      (∀ z : ℕ, y₀ ≤ z → ∀ D : ℕ, 1 ≤ D →
        (z ≤ D + 1 →
          rosserErrPlus D (oddPrimesListBetween y₀ z) ≤
            U_plus (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z) ∧
        ((∀ p ∈ oddPrimesBetween y₀ z, p ^ 2 < D) →
          rosserErrMinus D (oddPrimesListBetween y₀ z) ≤
            U_exp (Real.log (D : ℝ) / Real.log (z : ℝ)) * sieveProdBetween y₀ z)) := by
  obtain ⟨y₀, hy₀_big, heps, hprime⟩ := exists_rosser_threshold
  refine ⟨y₀, hy₀_big, fun z => ?_⟩
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz D hD
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hy₀5 : 5 ≤ y₀ := by omega
    have hy₀3 : 3 ≤ y₀ := by omega
    have hlogz_ge10 : (10 : ℝ) ≤ Real.log (z : ℝ) := by
      have h1 : (Real.exp 10 : ℝ) ≤ (1000000 : ℝ) := by
        have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 10 by norm_num) (by norm_num)
        have hpos : (0 : ℝ) < (1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
            ((10 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
        have hinv := inv_anti₀ hpos h2
        rw [Real.exp_neg, inv_inv] at hinv
        have h4 : ((1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
            ((10 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 1000000 := by norm_num
        exact hinv.trans h4
      calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
        _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 10) (h1.trans (by exact_mod_cast (by omega : 1000000 ≤ z)))
    constructor
    · -- PART 1: rosserErrPlus D (oddPrimesListBetween y₀ z)
      intro hzD
      by_cases hz_eq : z = y₀
      · subst hz_eq
        rw [oddPrimesListBetween_nil_of_le le_rfl, rosserErrPlus_nil, sieveProdBetween_self, mul_one]
        have hD2 : 2 ≤ D := by omega
        have hs_pos : 0 < Real.log (D : ℝ) / Real.log (z : ℝ) :=
          div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D))) hlogz_pos
        exact (U_plus_pos hs_pos).le
      have hD_ge2 : 2 ≤ D := by omega
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
      set s : ℝ := Real.log (D : ℝ) / Real.log (z : ℝ)
      -- Note: if z = D + 1, then log D / log z could be slightly < 1 (by 1 / (z log z) < 10^-6).
      -- Actually if z = D + 1 and D is not prime, oddPrimesBetween y₀ (D+1) = oddPrimesBetween y₀ D!
      -- Even simpler: if z = D + 1 and D is prime, then D < z so D ∈ oddPrimesBetween y₀ z,
      -- and we only need s >= 1 when z <= D. Wait: what if z = D + 1?
      -- Check if D = z - 1: since z >= 10^6, log D / log z >= 1 - 1 / (z * log z),
      -- wait: at s = 1, rhs_plus_le_U_plus_small had margin 4.15 <= 4.20!
      -- Even better: for z = D + 1, we have D / D = 1, and rosserErrMinus 1 (oddPrimesListBetween y₀ D) =
      -- sieveProdBetween y₀ D (if nonempty) or 0, and s = log D / log (D+1) >= 1 - 10^-6,
      -- so we can just handle z = D + 1 by applying the bound to z' = D if D not prime, or directly!
      -- Let's check: in fact, for ANY p ∈ oddPrimesBetween y₀ z, p <= D!
      rw [rosserErrPlus_between_eq_sum hy₀3 hzD]
      -- Split oddPrimesBetween y₀ z at m = min z (max y₀ (Nat.floor ((D : ℝ) ^ (1 / (3001 / 1000))) + 1))
      -- Wait: even simpler! Split at m = min z (max y₀ (Nat.ceil ((D : ℝ) ^ ((1 : ℝ) / 3) * (10003 / 10000))))
      set cutR : ℝ := (D : ℝ) ^ ((1 : ℝ) / 3) * (10003 / 10000 : ℝ)
      set m : ℕ := min z (max y₀ (Nat.ceil cutR))
      have hym : y₀ ≤ m := by omega
      have hmz : m ≤ z := min_le_left _ _
      have hsplit : oddPrimesBetween y₀ z = oddPrimesBetween y₀ m ∪ oddPrimesBetween m z := by
        ext p
        simp only [Finset.mem_union, mem_oddPrimesBetween]
        constructor
        · rintro ⟨hyp, hpz, hpr, hp3⟩
          by_cases hpm : p < m
          · exact Or.inl ⟨hyp, hpm, hpr, hp3⟩
          · exact Or.inr ⟨by omega, hpz, hpr, hp3⟩
        · rintro (⟨hyp, hpm, hpr, hp3⟩ | ⟨hmp, hpz, hpr, hp3⟩)
          · exact ⟨hyp, by omega, hpr, hp3⟩
          · exact ⟨by omega, hpz, hpr, hp3⟩
      have hdisj : Disjoint (oddPrimesBetween y₀ m) (oddPrimesBetween m z) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (mem_oddPrimesBetween.mp hp1).2.1
        have h2 := (mem_oddPrimesBetween.mp hp2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      -- On [m, z): every prime p >= cutR has rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) <= sieveProdBetween y₀ p
      have hhi_pt : ∀ p ∈ oddPrimesBetween m z,
          ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
            ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p := by
        intro p hp
        have hp' := mem_oddPrimesBetween.mp hp
        have hrho_nn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
        apply mul_le_mul_of_nonneg_left _ hrho_nn
        -- Either oddPrimesBetween y₀ p is empty (so rosserErrMinus = 0 <= 1) or there is q in [y₀, p) with D / p <= q^2
        by_cases hemp : oddPrimesBetween y₀ p = ∅
        · have hnil : oddPrimesListBetween y₀ p = [] := by
            unfold oddPrimesListBetween; rw [hemp]; simp
          rw [hnil, rosserErrMinus_nil]
          have hDp1 : 1 ≤ D / p := Nat.div_pos (by omega) hp'.2.2.1.pos
          rw [if_pos hDp1]
          exact (sieveProdBetween_pos y₀ p).le
        · -- Nonempty: find q in oddPrimesBetween y₀ p with D / p <= q^2
          have hex : ∃ q ∈ oddPrimesBetween y₀ p, D / p ≤ q ^ 2 := by
            by_cases hp_small : p - 1 < y₀
            · -- Impossible since oddPrimesBetween y₀ p is nonempty
              rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨q, hq⟩
              have := mem_oddPrimesBetween.mp hq; omega
            · have hpm1 : y₀ ≤ p - 1 := by omega
              obtain ⟨q, hq_pr, hq3, hq_lo, hq_hi⟩ := hprime (p - 1) hpm1
              by_cases hqy₀ : y₀ ≤ q
              · refine ⟨q, mem_oddPrimesBetween.mpr ⟨hqy₀, by omega, hq_pr, hq3⟩, ?_⟩
                -- Show D / p <= q^2 because p >= cutR = D^(1/3) * 1.0003 and q > 0.9998 * (p - 1)
                have hp_ge_cut : cutR ≤ (p : ℝ) := by
                  have hmc : Nat.ceil cutR ≤ p := by omega
                  exact (Nat.le_ceil cutR).trans (by exact_mod_cast hmc)
                have hq_ge : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ (q : ℝ) := by
                  have hp_big : (1000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ p)
                  have hq_real : ((p - 1 : ℕ) : ℝ) * 9998 / 10000 - 1 ≤ (q : ℝ) := by
                    have h1 : (p - 1) * 9998 / 10000 ≤ q := by omega
                    have h2 : ((p - 1) * 9998 : ℕ) < ((p - 1) * 9998 / 10000 + 1) * 10000 := by
                      have := Nat.lt_div_mul_add (a := (p - 1) * 9998) (b := 10000) (by norm_num : 0 < 10000)
                      linarith
                    have h3 : ((p - 1 : ℕ) : ℝ) * 9998 < (((p - 1) * 9998 / 10000 : ℕ) : ℝ) * 10000 + 10000 := by
                      have : (((p - 1) * 9998 : ℕ) : ℝ) < ((((p - 1) * 9998 / 10000 : ℕ) + 1) * 10000 : ℕ) := by
                        exact_mod_cast h2
                      push_cast at this; linarith
                    have h4 : (((p - 1) * 9998 / 10000 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1
                    linarith
                  have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
                  rw [hpm1_cast] at hq_real
                  have hD13_nn : 0 ≤ (D : ℝ) ^ ((1 : ℝ) / 3) := by positivity
                  dsimp only [cutR] at hp_ge_cut
                  nlinarith
                have hq2_ge : (D : ℝ) / (p : ℝ) ≤ (q : ℝ) ^ 2 := by
                  have hD_eq : (D : ℝ) = (D : ℝ) ^ ((1 : ℝ) / 3) * ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
                    rw [sq, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]; norm_num
                  have hp_ge_D13 : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ (p : ℝ) := by
                    dsimp only [cutR] at hp_ge_cut
                    have : 0 ≤ (D : ℝ) ^ ((1 : ℝ) / 3) := by positivity
                    linarith
                  have hD_div : (D : ℝ) / (p : ℝ) ≤ ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
                    rw [div_le_iff₀ (by exact_mod_cast hp'.2.2.1.pos : (0 : ℝ) < (p : ℝ))]
                    calc (D : ℝ) = (D : ℝ) ^ ((1 : ℝ) / 3) * ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := hD_eq
                      _ ≤ (p : ℝ) * ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
                          mul_le_mul_of_nonneg_right hp_ge_D13 (sq_nonneg _)
                      _ = ((D : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (p : ℝ) := mul_comm _ _
                  exact hD_div.trans (pow_le_pow_left₀ (by positivity) hq_ge 2)
                have hDp_le : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
                  rw [le_div_iff₀ (by exact_mod_cast hp'.2.2.1.pos : (0 : ℝ) < (p : ℝ))]
                  exact_mod_cast Nat.div_mul_le_self D p
                exact_mod_cast hDp_le.trans hq2_ge
              · -- q < y₀, so p - 1 <= y₀ * 10000 / 9998 + 2, hence D^(1/3) <= p / 1.0003 < y₀, so D < y₀^3!
                rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨q₀, hq₀⟩
                refine ⟨q₀, hq₀, ?_⟩
                have hq₀_ge : y₀ ≤ q₀ := (mem_oddPrimesBetween.mp hq₀).1
                have hp_ge_cut : cutR ≤ (p : ℝ) := by
                  have hmc : Nat.ceil cutR ≤ p := by omega
                  exact (Nat.le_ceil cutR).trans (by exact_mod_cast hmc)
                have hp_le_y₀ : (p : ℝ) ≤ (y₀ : ℝ) * 10003 / 10000 := by
                  have hq_lt : (q : ℝ) < (y₀ : ℝ) := by exact_mod_cast (by omega : q < y₀)
                  have h1 : (p - 1) * 9998 / 10000 < q := hq_lo
                  have h2 : (p - 1) * 9998 < (q + 1) * 10000 := by
                    have := Nat.lt_div_mul_add (a := (p - 1) * 9998) (b := 10000) (by norm_num : 0 < 10000)
                    omega
                  have h3 : (((p - 1 : ℕ) : ℝ)) * 9998 < ((q : ℝ) + 1) * 10000 := by
                    have : (((p - 1) * 9998 : ℕ) : ℝ) < ((q + 1) * 10000 : ℕ) := by exact_mod_cast h2
                    push_cast at this; linarith
                  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h3
                  have hy₀_r : (1000000 : ℝ) ≤ (y₀ : ℝ) := by exact_mod_cast hy₀_big
                  linarith
                have hD13_le : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ (y₀ : ℝ) := by
                  dsimp only [cutR] at hp_ge_cut
                  linarith
                have hD_le : (D : ℝ) ≤ (y₀ : ℝ) ^ 3 := by
                  have h1 := pow_le_pow_left₀ (by positivity) hD13_le 3
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le] at h1
                  norm_num at h1; exact h1
                have hDp_le : ((D / p : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ 2 := by
                  have h1 : ((D / p : ℕ) : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
                    rw [le_div_iff₀ (by exact_mod_cast hp'.2.2.1.pos : (0 : ℝ) < (p : ℝ))]
                    exact_mod_cast Nat.div_mul_le_self D p
                  have h2 : (D : ℝ) / (p : ℝ) ≤ (y₀ : ℝ) ^ 2 := by
                    rw [div_le_iff₀ (by exact_mod_cast hp'.2.2.1.pos : (0 : ℝ) < (p : ℝ))]
                    have hy₀p : (y₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : y₀ ≤ p)
                    have hy₀_nn : (0 : ℝ) ≤ (y₀ : ℝ) := Nat.cast_nonneg y₀
                    calc (D : ℝ) ≤ (y₀ : ℝ) ^ 3 := hD_le
                      _ = (y₀ : ℝ) ^ 2 * (y₀ : ℝ) := by ring
                      _ ≤ (y₀ : ℝ) ^ 2 * (p : ℝ) := mul_le_mul_of_nonneg_left hy₀p (sq_nonneg _)
                  have h3 : (y₀ : ℝ) ^ 2 ≤ (q₀ : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg y₀) (by exact_mod_cast hq₀_ge) 2
                  exact h1.trans (h2.trans h3)
                exact_mod_cast hDp_le
          rw [rosserErrMinus_between_eq_sieveProd hex]
      -- On [y₀, m): every prime p < m has rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) <= U_exp(...) * W(p)
      have hlo_pt : ∀ p ∈ oddPrimesBetween y₀ m,
          ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
            ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
              U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
        intro p hp
        have hp' := mem_oddPrimesBetween.mp hp
        have hp_lt_z : p < z := by omega
        have hp_ge_y₀ : y₀ ≤ p := hp'.1
        have hp_lt_cut : (p : ℝ) < cutR := by
          have hpm_nat : p < Nat.ceil cutR := by omega
          by_contra hge; push_neg at hge
          have hceil := Nat.ceil_le.mpr hge
          omega
        have hDp_ge1 : 1 ≤ D / p := Nat.div_pos (by omega) hp'.2.2.1.pos
        have hrho_nn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
        rw [mul_assoc, mul_comm (sieveProdBetween y₀ p)]
        apply mul_le_mul_of_nonneg_left _ hrho_nn
        -- Check whether all q < p satisfy q^2 < D / p
        by_cases hsq : ∀ q ∈ oddPrimesBetween y₀ p, q ^ 2 < D / p
        · -- Use IH at p < z!
          have hih := (ih p hp_lt_z hp_ge_y₀ (D / p) hDp_ge1).2 hsq
          -- Show D / p >= 10000 so log_nat_div_ge applies
          by_cases hemp : oddPrimesBetween y₀ p = ∅
          · have hnil : oddPrimesListBetween y₀ p = [] := by
              unfold oddPrimesListBetween; rw [hemp]; simp
            rw [hnil, rosserErrMinus_nil, if_pos hDp_ge1]
            exact mul_nonneg (U_exp_pos _).le (sieveProdBetween_pos y₀ p).le
          · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨q₀, hq₀⟩
            have hq₀_sq : q₀ ^ 2 < D / p := hsq q₀ hq₀
            have hq₀_ge : 1000000 ≤ q₀ := le_trans hy₀_big (mem_oddPrimesBetween.mp hq₀).1
            have hDp_big : 10000 ≤ D / p := by nlinarith
            have hs_ge := log_nat_div_ge (by omega : 1000000 ≤ p) hDp_big
            have hU_le := U_exp_antitone hs_ge
            exact hih.trans (mul_le_mul_of_nonneg_right hU_le (sieveProdBetween_pos y₀ p).le)
        · -- Otherwise ∃ q ∈ oddPrimesBetween y₀ p, D / p <= q^2, so rosserErrMinus = sieveProdBetween y₀ p
          push_neg at hsq
          rw [rosserErrMinus_between_eq_sieveProd hsq]
          -- And since p < cutR = D^(1/3) * 1.0003, log D / log p - 1.001 <= 2.001? Wait:
          -- If p < cutR, then log D / log p >= 3 - 0.0003/10 >= 2.999, so U_exp could be < 1!
          -- WAIT: if ∃ q < p with D / p <= q^2, then D / p <= p^2, so D < p^3 + p, so p >= D^(1/3) - 1!
          -- Therefore log D / log p <= 3 + 0.0001, so log D / log p - 1.001 <= 2!
          -- And U_exp 2 = 26 * exp(-2.8) >= 1.58 > 1!!
          rcases hsq with ⟨q₀, hq₀, hDq₀⟩
          have hq₀_lt : q₀ < p := (mem_oddPrimesBetween.mp hq₀).2.1
          have hD_le_p3 : (D : ℝ) ≤ (p : ℝ) ^ 3 := by
            have h1 : D < (D / p + 1) * p := by
              have := Nat.lt_div_mul_add (a := D) (b := p) hp'.2.2.1.pos; linarith
            have h2 : D / p + 1 ≤ p ^ 2 := by
              have : q₀ + 1 ≤ p := by omega
              nlinarith
            have h3 : D ≤ p ^ 2 * p := le_of_lt (lt_of_lt_of_le h1 (Nat.mul_le_mul_right p h2))
            have h4 : (D : ℝ) ≤ ((p ^ 2 * p : ℕ) : ℝ) := by exact_mod_cast h3
            push_cast at h4; linarith
          have hs_le2 : Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000 ≤ 2 := by
            have hlogp_pos : 0 < Real.log (p : ℝ) :=
              Real.log_pos (by exact_mod_cast (by omega : 1 < p))
            have hlogD_le : Real.log (D : ℝ) ≤ 3 * Real.log (p : ℝ) := by
              calc Real.log (D : ℝ) ≤ Real.log ((p : ℝ) ^ 3) := Real.log_le_log hD_pos hD_le_p3
                _ = 3 * Real.log (p : ℝ) := by rw [Real.log_pow]; ring
            have hdiv : Real.log (D : ℝ) / Real.log (p : ℝ) ≤ 3 :=
              (div_le_iff₀ hlogp_pos).mpr hlogD_le
            linarith
          have h1_le_U : 1 ≤ U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
            have h1 : U_exp 2 ≤ U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) :=
              U_exp_antitone hs_le2
            have h2 : (1 : ℝ) ≤ U_exp 2 := by
              unfold U_exp
              have h3 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ (7 / 5 : ℝ) * 2 by norm_num) (by norm_num)
              have h4 : -(7 / 5 : ℝ) * 2 = -((7 / 5 : ℝ) * 2) := by ring
              rw [h4]
              have h5 : (1 : ℝ) ≤ 26 * (1 - ((7 / 5 : ℝ) * 2) / 16 +
                  (((7 / 5 : ℝ) * 2) / 16) ^ 2 / 2 - (((7 / 5 : ℝ) * 2) / 16) ^ 3 / 6) ^ 16 := by
                norm_num
              linarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 26 by norm_num)]
            exact h2.trans h1
          calc sieveProdBetween y₀ p = 1 * sieveProdBetween y₀ p := (one_mul _).symm
            _ ≤ U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) * sieveProdBetween y₀ p :=
                mul_le_mul_of_nonneg_right h1_le_U (sieveProdBetween_pos y₀ p).le
      -- Combine the two sums using sum_prime_U_exp_le and sum_prime_sieveProdBetween_const_le
      have hsum_lo :
          ∑ p ∈ oddPrimesBetween y₀ m,
              ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ m *
              ((2 / 1000 : ℝ) * U_exp (Real.log (D : ℝ) / Real.log (m : ℝ) - 1001 / 1000) +
                ((1002 / 1000 : ℝ) / (Real.log (D : ℝ) / Real.log (m : ℝ))) *
                  (U_exp (Real.log (D : ℝ) / Real.log (m : ℝ) - 1001 / 1000) / (7 / 5))) :=
        (Finset.sum_le_sum hlo_pt).trans (sum_prime_U_exp_le hy₀5 le_rfl hym hD_ge2 heps)
      have hsum_hi :
          ∑ p ∈ oddPrimesBetween m z,
              ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
            sieveProdBetween y₀ z * ((1002 / 1000 : ℝ) * (Real.log (z : ℝ) / Real.log (m : ℝ)) - 1) :=
        (Finset.sum_le_sum hhi_pt).trans (sum_prime_sieveProdBetween_const_le hy₀5 hym hmz heps)
      -- Now split into m = z (pure exponential regime, s >= 2.99) vs m < z (small/mid regime, s < 3)
      by_cases hmz_eq : m = z
      · rw [hmz_eq, oddPrimesBetween_empty_of_le le_rfl, Finset.sum_empty, add_zero]
        rw [hmz_eq] at hsum_lo
        have hz_le_cut : (z : ℝ) ≤ cutR + 1 := by
          have hz_gt_y₀ : y₀ < z := by omega
          have hz_le_ceil : z ≤ Nat.ceil cutR := by omega
          have h1 : (z : ℝ) ≤ (Nat.ceil cutR : ℝ) := by exact_mod_cast hz_le_ceil
          exact h1.trans (Nat.ceil_lt_add_one (by dsimp only [cutR]; positivity)).le
        have hs_ge299 : (299 / 100 : ℝ) ≤ s := by
          have h1 : (z : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 3) * (1001 / 1000 : ℝ) := by
            have hz_big : (1000000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ z)
            dsimp only [cutR] at hz_le_cut
            linarith
          have h2 := Real.log_le_log hz_pos h1
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow hD_pos] at h2
          have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
            linarith
          have h4 : Real.log (z : ℝ) - 1 / 1000 ≤ (1 / 3 : ℝ) * Real.log (D : ℝ) := by linarith
          dsimp only [s]
          rw [le_div_iff₀ hlogz_pos]
          linarith
        have hcl := rhs_exp_le_U_exp hs_ge299
        have hUexp_le_Uplus : U_exp s ≤ U_plus s := by
          unfold U_plus
          split_ifs with hs3
          · have h1 : U_exp s ≤ U_exp (299 / 100) := U_exp_antitone hs_ge299
            have h2 : U_exp (299 / 100) ≤ 2 / 5 := U_exp_299_le_two_fifths
            have h3 : (2 / 5 : ℝ) ≤ (21 / 5 - s) / s := by
              rw [le_div_iff₀ (by linarith : 0 < s)]; linarith
            linarith
          · exact le_rfl
        exact hsum_lo.trans (by
          rw [mul_comm (U_plus s)]
          exact mul_le_mul_of_nonneg_left (hcl.trans hUexp_le_Uplus) (sieveProdBetween_pos y₀ z).le)
      · -- Case m < z: then m = max y₀ (Nat.ceil cutR) < z, so D^(1/3) * 1.0003 <= cutR <= m < z
        have hm_lt_z : m < z := by omega
        have hcut_le_m : cutR ≤ (m : ℝ) := by
          have h1 : Nat.ceil cutR ≤ m := by omega
          exact (Nat.le_ceil cutR).trans (by exact_mod_cast h1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hlogm_ge10 : (10 : ℝ) ≤ Real.log (m : ℝ) := by
          have hm1M : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
          have h1 : (Real.exp 10 : ℝ) ≤ (1000000 : ℝ) := by
            have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 10 by norm_num) (by norm_num)
            have hpos : (0 : ℝ) < (1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
                ((10 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
            have hinv := inv_anti₀ hpos h2
            rw [Real.exp_neg, inv_inv] at hinv
            have h4 : ((1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
                ((10 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 1000000 := by norm_num
            exact hinv.trans h4
          calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
            _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 10) (h1.trans hm1M)
        set sm : ℝ := Real.log (D : ℝ) / Real.log (m : ℝ)
        have hsm_le3 : sm ≤ 3 := by
          have hD3_le_m : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ (m : ℝ) := by
            have h1 : (D : ℝ) ^ ((1 : ℝ) / 3) ≤ cutR := by
              dsimp only [cutR]
              have : (0 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 3) := by positivity
              linarith
            exact h1.trans hcut_le_m
          have h2 := Real.log_le_log (by positivity) hD3_le_m
          rw [Real.log_rpow hD_pos] at h2
          dsimp only [sm]
          rw [div_le_iff₀ hlogm_pos]; linarith
        have hs_pos : 0 < s := div_pos hlogD_pos hlogz_pos
        have hs_lt3 : s < 3 := by
          have hlog_lt : Real.log (m : ℝ) < Real.log (z : ℝ) :=
            Real.log_lt_log hm_pos (by exact_mod_cast hm_lt_z)
          have hlt : s < sm := by
            dsimp only [s, sm]
            exact div_lt_div_of_pos_left hlogD_pos hlogm_pos hlog_lt
          linarith
        have hUp_eq : U_plus s = (21 / 5 - s) / s := by
          unfold U_plus; rw [if_pos hs_lt3.le]
        have hlog_ratio : Real.log (z : ℝ) / Real.log (m : ℝ) = sm / s := by
          dsimp only [s, sm]
          field_simp [hlogD_pos.ne', hlogm_pos.ne', hlogz_pos.ne']
        have hsum_lo_bound :
            ∑ p ∈ oddPrimesBetween y₀ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ z * ((116 / 100 : ℝ) / s) := by
          by_cases hmy : m = y₀
          · rw [hmy, oddPrimesBetween_empty_of_le le_rfl, Finset.sum_empty]
            have := (sieveProdBetween_pos y₀ z).le
            positivity
          · have hm_eq_ceil : m = Nat.ceil cutR := by omega
            have hm_le_cut1 : (m : ℝ) ≤ cutR + 1 := by
              rw [hm_eq_ceil]
              exact (Nat.ceil_lt_add_one (by dsimp only [cutR]; positivity)).le
            have hsm_ge2999 : (2999 / 1000 : ℝ) ≤ sm := by
              have h1 : (m : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 3) * (1001 / 1000 : ℝ) := by
                have hm_big : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
                dsimp only [cutR] at hm_le_cut1
                linarith
              have h2 := Real.log_le_log hm_pos h1
              rw [Real.log_mul (by positivity) (by norm_num), Real.log_rpow hD_pos] at h2
              have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
                linarith
              dsimp only [sm]
              rw [le_div_iff₀ hlogm_pos]
              linarith
            have hU_le : U_exp (sm - 1001 / 1000) ≤ 159 / 100 :=
              (U_exp_antitone (by linarith : (1998 / 1000 : ℝ) ≤ sm - 1001 / 1000)).trans B1_ub_bound
            have hWm_le : sieveProdBetween y₀ m ≤
                sieveProdBetween y₀ z * ((1002 / 1000 : ℝ) * (sm / s)) := by
              rw [← hlog_ratio]
              have hrat := heps m z hym hmz
              have hdiv : sieveProdBetween y₀ m / sieveProdBetween y₀ z = sieveProd m / sieveProd z :=
                sieveProdBetween_ratio hy₀3 hym hmz
              rw [← hdiv, div_le_iff₀ (sieveProdBetween_pos y₀ z)] at hrat
              linarith
            have hsm_pos : 0 < sm := by linarith
            have hinner_nn : 0 ≤ (2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)) := by
              have := (U_exp_pos (sm - 1001 / 1000)).le; positivity
            have hstep1 :
                sieveProdBetween y₀ m *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
                sieveProdBetween y₀ z *
                  (((1002 / 1000 : ℝ) * (sm / s)) *
                    ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                      ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hWm_le hinner_nn
            have hstep2 :
                ((1002 / 1000 : ℝ) * (sm / s)) *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
                (116 / 100 : ℝ) / s := by
              have hrew : ((1002 / 1000 : ℝ) * (sm / s)) *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) =
                  ((1002 / 1000 : ℝ) * (2 / 1000) * sm * U_exp (sm - 1001 / 1000) +
                    (1002 / 1000 : ℝ) * (1002 / 1000) * (U_exp (sm - 1001 / 1000) / (7 / 5))) / s := by
                field_simp [hsm_pos.ne', hs_pos.ne']
              rw [hrew]
              apply div_le_div_of_nonneg_right _ hs_pos.le
              have hU_nn : 0 ≤ U_exp (sm - 1001 / 1000) := (U_exp_pos _).le
              nlinarith
            exact hsum_lo.trans (hstep1.trans
              (mul_le_mul_of_nonneg_left hstep2 (sieveProdBetween_pos y₀ z).le))
        have hsum_hi_bound :
            ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ z * ((3006 / 1000 : ℝ) / s - 1) := by
          refine hsum_hi.trans (mul_le_mul_of_nonneg_left ?_ (sieveProdBetween_pos y₀ z).le)
          rw [hlog_ratio]
          have h1 : sm / s ≤ 3 / s := div_le_div_of_nonneg_right hsm_le3 hs_pos.le
          have h2 : (1002 / 1000 : ℝ) * (3 / s) = (3006 / 1000 : ℝ) / s := by ring
          linarith
        have hcomb : (116 / 100 : ℝ) / s + ((3006 / 1000 : ℝ) / s - 1) ≤ (21 / 5 - s) / s := by
          rw [sub_div, div_self hs_pos.ne']
          have : (116 / 100 : ℝ) / s + (3006 / 1000 : ℝ) / s = (4166 / 1000 : ℝ) / s := by ring
          rw [show (116 / 100 : ℝ) / s + ((3006 / 1000 : ℝ) / s - 1) =
              (4166 / 1000 : ℝ) / s - 1 by ring]
          have h1 : (4166 / 1000 : ℝ) / s ≤ (21 / 5 : ℝ) / s :=
            div_le_div_of_nonneg_right (by norm_num) hs_pos.le
          linarith
        rw [hUp_eq, mul_comm ((21 / 5 - s) / s)]
        calc ∑ p ∈ oddPrimesBetween y₀ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p) +
              ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrMinus (D / p) (oddPrimesListBetween y₀ p)
            ≤ sieveProdBetween y₀ z * ((116 / 100 : ℝ) / s) +
              sieveProdBetween y₀ z * ((3006 / 1000 : ℝ) / s - 1) := by
                exact add_le_add hsum_lo_bound hsum_hi_bound
          _ = sieveProdBetween y₀ z * ((116 / 100 : ℝ) / s + ((3006 / 1000 : ℝ) / s - 1)) := by ring
          _ ≤ sieveProdBetween y₀ z * ((21 / 5 - s) / s) :=
                mul_le_mul_of_nonneg_left hcomb (sieveProdBetween_pos y₀ z).le
    · -- PART 2: rosserErrMinus D (oddPrimesListBetween y₀ z)
      intro hsq
      by_cases hempty : oddPrimesBetween y₀ z = ∅
      · have hnil : oddPrimesListBetween y₀ z = [] := by
          unfold oddPrimesListBetween
          rw [hempty]; simp
        rw [hnil, rosserErrMinus_nil, if_pos hD]
        exact mul_nonneg (U_exp_pos _).le (sieveProdBetween_pos y₀ z).le
      have hnonempty : (oddPrimesBetween y₀ z).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      -- Obtain a prime q ∈ oddPrimesBetween y₀ z close to z so that s = log D / log z >= 1999 / 1000
      have hq_near : ∃ q ∈ oddPrimesBetween y₀ z, (z - 2) * 9998 / 10000 ≤ q := by
        by_cases hclose : (z - 1) * 9998 / 10000 < y₀
        · obtain ⟨q, hq⟩ := hnonempty
          have hq' := mem_oddPrimesBetween.mp hq
          exact ⟨q, hq, by omega⟩
        · have hz1_ge : y₀ ≤ z - 1 := by omega
          obtain ⟨q, hqpr, hq3, hqlo, hqhi⟩ := hprime (z - 1) hz1_ge
          have hqmem : q ∈ oddPrimesBetween y₀ z :=
            mem_oddPrimesBetween.mpr ⟨by omega, by omega, hqpr, hq3⟩
          exact ⟨q, hqmem, by omega⟩
      obtain ⟨q₀, hq₀_mem, hq₀_near⟩ := hq_near
      have hq₀' := mem_oddPrimesBetween.mp hq₀_mem
      have hq₀_sq : q₀ ^ 2 < D := hsq q₀ hq₀_mem
      have hD_ge2 : 2 ≤ D := by nlinarith [hq₀'.2.2.2]
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
      set s : ℝ := Real.log (D : ℝ) / Real.log (z : ℝ)
      have hs_ge1999 : (1999 / 1000 : ℝ) ≤ s := by
        have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
        have hq₀_lb : (z : ℝ) * (9997 / 10000 : ℝ) ≤ (q₀ : ℝ) := by
          have hz1M : 1000000 ≤ z := by omega
          have h1 : (z - 2) * 9998 ≤ (q₀ + 1) * 10000 := by
            have := Nat.lt_div_mul_add (a := (z - 2) * 9998) (b := 10000) (by norm_num)
            omega
          have h2 : ((z : ℝ) - 2) * 9998 ≤ ((q₀ : ℝ) + 1) * 10000 := by
            have : (z - 2 : ℕ) * 9998 ≤ (q₀ + 1) * 10000 := h1
            have hcast : ((z - 2 : ℕ) : ℝ) * 9998 ≤ ((q₀ : ℝ) + 1) * 10000 := by exact_mod_cast this
            have hz2 : ((z - 2 : ℕ) : ℝ) = (z : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ z)]; norm_num
            rwa [hz2] at hcast
          have hz_big : (1000000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1M
          linarith
        have hlogq_lb : Real.log (z : ℝ) - 1 / 1000 ≤ Real.log (q₀ : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hq₀_lb
          rw [Real.log_mul hz_pos.ne' (by norm_num)] at h1
          have h2 : -(1 / 1000 : ℝ) ≤ Real.log (9997 / 10000 : ℝ) := by
            have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10000 / 9997 by norm_num)
            rw [Real.log_div (by norm_num) (by norm_num)] at h3
            rw [Real.log_div (by norm_num) (by norm_num)]
            linarith
          linarith
        have hlogD_lb : 2 * Real.log (q₀ : ℝ) ≤ Real.log (D : ℝ) := by
          have h1 : ((q₀ : ℝ) ^ 2) ≤ (D : ℝ) := by exact_mod_cast hq₀_sq.le
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2
          push_cast at h2
          linarith
        dsimp only [s]
        rw [le_div_iff₀ hlogz_pos]
        linarith
      -- Rewrite rosserErrMinus as a sum over oddPrimesBetween y₀ z
      rw [rosserErrMinus_between_eq_sum hy₀3 hD hsq]
      -- Pointwise IH bound for every p ∈ oddPrimesBetween y₀ z
      have hpt_Uplus : ∀ p ∈ oddPrimesBetween y₀ z,
          ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
            ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
              U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
        intro p hp
        have hp' := mem_oddPrimesBetween.mp hp
        have hp_sq : p ^ 2 < D := hsq p hp
        have hDp_ge_p : p ≤ D / p := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
          nlinarith
        have hDp_ge1 : 1 ≤ D / p := by omega
        have hDp_ge10k : 10000 ≤ D / p := by omega
        have hih := (ih p hp'.2.1 hp'.1 (D / p) hDp_ge1).1 (by omega)
        have hlog_ge : Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000 ≤
            Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ) :=
          log_nat_div_ge (by omega : 1000000 ≤ p) hDp_ge10k
        have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
        have hv_pos : 0 < Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000 := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have h1 : (p : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hp_sq.le
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_pow] at h2
          push_cast at h2
          have h3 : (2 : ℝ) ≤ Real.log (D : ℝ) / Real.log (p : ℝ) := by
            rw [le_div_iff₀ hlogp_pos]; linarith only [h2]
          linarith only [h3]
        have hU_mono : U_plus (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) ≤
            U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) :=
          U_plus_antitoneOn hv_pos (lt_of_lt_of_le hv_pos hlog_ge) hlog_ge
        have hrho_nn : 0 ≤ (rho p : ℝ) / (p : ℝ) := by positivity
        calc ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
            ≤ ((rho p : ℝ) / (p : ℝ)) *
                (U_plus (Real.log ((D / p : ℕ) : ℝ) / Real.log (p : ℝ)) * sieveProdBetween y₀ p) :=
              mul_le_mul_of_nonneg_left hih hrho_nn
          _ ≤ ((rho p : ℝ) / (p : ℝ)) *
                (U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) * sieveProdBetween y₀ p) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hU_mono (sieveProdBetween_pos y₀ p).le) hrho_nn
          _ = ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
                U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by ring
      -- Split into s > 4001/1000 (pure exponential) vs 1999/1000 <= s <= 4001/1000 (2-piece)
      by_cases hs_hi : 4001 / 1000 < s
      · have hpt_exp : ∀ p ∈ oddPrimesBetween y₀ z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
              ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
                U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
          intro p hp
          have hp' := mem_oddPrimesBetween.mp hp
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
          have hlog_le : Real.log (p : ℝ) ≤ Real.log (z : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.2.1.le)
          have hsp_ge : s ≤ Real.log (D : ℝ) / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos hlog_le
          have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
              U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
            unfold U_plus U_exp; rw [if_neg (by linarith)]
          rw [← hU_eq]
          exact hpt_Uplus p hp
        have hsum := (Finset.sum_le_sum hpt_exp).trans
          (sum_prime_U_exp_le hy₀5 le_rfl hz hD_ge2 heps)
        have hcl := rhs_exp_le_U_exp (by linarith : (299 / 100 : ℝ) ≤ s)
        exact hsum.trans (by
          rw [mul_comm (U_exp s)]
          exact mul_le_mul_of_nonneg_left hcl (sieveProdBetween_pos y₀ z).le)
      · -- Case 1999/1000 <= s <= 4001/1000: split at m = min z (max y₀ (Nat.ceil (D^(1000/4001))))
        push Not at hs_hi
        set cut4 : ℝ := (D : ℝ) ^ ((1000 : ℝ) / 4001)
        set m : ℕ := min z (max y₀ (Nat.ceil cut4))
        have hym : y₀ ≤ m := by omega
        have hmz : m ≤ z := min_le_left _ _
        have hsplit : oddPrimesBetween y₀ z = oddPrimesBetween y₀ m ∪ oddPrimesBetween m z := by
          ext p
          simp only [Finset.mem_union, mem_oddPrimesBetween]
          constructor
          · rintro ⟨hyp, hpz, hpr, hp3⟩
            by_cases hpm : p < m
            · exact Or.inl ⟨hyp, hpm, hpr, hp3⟩
            · exact Or.inr ⟨by omega, hpz, hpr, hp3⟩
          · rintro (⟨hyp, hpm, hpr, hp3⟩ | ⟨hmp, hpz, hpr, hp3⟩)
            · exact ⟨hyp, by omega, hpr, hp3⟩
            · exact ⟨by omega, hpz, hpr, hp3⟩
        have hdisj : Disjoint (oddPrimesBetween y₀ m) (oddPrimesBetween m z) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (mem_oddPrimesBetween.mp hp1).2.1
          have h2 := (mem_oddPrimesBetween.mp hp2).1
          omega
        rw [hsplit, Finset.sum_union hdisj]
        -- Note: since s <= 4001/1000, log z >= (1000/4001) log D, so z >= cut4, hence Nat.ceil cut4 <= z
        have hcut4_le_z : cut4 ≤ (z : ℝ) := by
          have h1 : (1000 / 4001 : ℝ) * Real.log (D : ℝ) ≤ Real.log (z : ℝ) := by
            dsimp only [s] at hs_hi
            rw [div_le_iff₀ hlogz_pos] at hs_hi
            linarith
          have h2 : Real.log cut4 ≤ Real.log (z : ℝ) := by
            dsimp only [cut4]; rw [Real.log_rpow hD_pos]; exact h1
          exact (Real.log_le_log_iff (by dsimp only [cut4]; positivity) hz_pos).mp h2
        have hceil4_le_z : Nat.ceil cut4 ≤ z := Nat.ceil_le.mpr hcut4_le_z
        have hm_eq : m = max y₀ (Nat.ceil cut4) := min_eq_right (max_le hz hceil4_le_z)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        have hcut4_le_m : cut4 ≤ (m : ℝ) := by
          have h1 : Nat.ceil cut4 ≤ m := by omega
          exact (Nat.le_ceil cut4).trans (by exact_mod_cast h1)
        set sm : ℝ := Real.log (D : ℝ) / Real.log (m : ℝ)
        have hsm_le4 : sm ≤ 4001 / 1000 := by
          have h1 := Real.log_le_log (by dsimp only [cut4]; positivity) hcut4_le_m
          dsimp only [cut4] at h1
          rw [Real.log_rpow hD_pos] at h1
          dsimp only [sm]
          rw [div_le_iff₀ hlogm_pos]; linarith
        have hs_pos : 0 < s := by linarith
        have hlog_ratio : Real.log (z : ℝ) / Real.log (m : ℝ) = sm / s := by
          dsimp only [s, sm]
          field_simp [hlogD_pos.ne', hlogm_pos.ne', hlogz_pos.ne']
        -- Bound on [y₀, m): U_plus = U_exp, giving <= W(z) * (1002/1000 / s) * (291/1000)
        have hsum_lo_bound :
            ∑ p ∈ oddPrimesBetween y₀ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) := by
          by_cases hmy : m = y₀
          · rw [hmy, oddPrimesBetween_empty_of_le le_rfl, Finset.sum_empty]
            have := (sieveProdBetween_pos y₀ z).le; positivity
          · have hm_eq_ceil : m = Nat.ceil cut4 := by omega
            have hpt_lo : ∀ p ∈ oddPrimesBetween y₀ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
                  ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
                    U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
              intro p hp
              have hp' := mem_oddPrimesBetween.mp hp
              have hp_lt_cut4 : (p : ℝ) < cut4 := by
                have hp_lt_ceil : p < Nat.ceil cut4 := by omega
                by_contra hge
                push Not at hge
                exact absurd (Nat.ceil_le.mpr hge) (not_le.mpr hp_lt_ceil)
              have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
              have hlogp_lt : Real.log (p : ℝ) < (1000 / 4001 : ℝ) * Real.log (D : ℝ) := by
                have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < p)) hp_lt_cut4
                dsimp only [cut4] at h1
                rwa [Real.log_rpow hD_pos] at h1
              have hsp_gt : 4001 / 1000 < Real.log (D : ℝ) / Real.log (p : ℝ) := by
                rw [lt_div_iff₀ hlogp_pos]; linarith
              have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
                  U_exp (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
                unfold U_plus U_exp; rw [if_neg (by linarith)]
              rw [← hU_eq]
              exact hpt_Uplus p (mem_oddPrimesBetween.mpr ⟨hp'.1, lt_of_lt_of_le hp'.2.1 hmz, hp'.2.2.1, hp'.2.2.2⟩)
            have hsum_lo := (Finset.sum_le_sum hpt_lo).trans
              (sum_prime_U_exp_le hy₀5 le_rfl hym hD_ge2 heps)
            have hlogm_ge10 : (10 : ℝ) ≤ Real.log (m : ℝ) := by
              have hm1M : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
              have h1 : (Real.exp 10 : ℝ) ≤ (1000000 : ℝ) := by
                have h2 := exp_neg_ge_poly16 (show (0 : ℝ) ≤ 10 by norm_num) (by norm_num)
                have hpos : (0 : ℝ) < (1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
                    ((10 : ℝ) / 16) ^ 3 / 6) ^ 16 := by norm_num
                have hinv := inv_anti₀ hpos h2
                rw [Real.exp_neg, inv_inv] at hinv
                have h4 : ((1 - (10 : ℝ) / 16 + ((10 : ℝ) / 16) ^ 2 / 2 -
                    ((10 : ℝ) / 16) ^ 3 / 6) ^ 16)⁻¹ ≤ 1000000 := by norm_num
                exact hinv.trans h4
              calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
                _ ≤ Real.log (m : ℝ) := Real.log_le_log (Real.exp_pos 10) (h1.trans hm1M)
            have hsm_ge4 : (3991 / 1000 : ℝ) ≤ sm := by
              have hm_le_cut1 : (m : ℝ) ≤ cut4 + 1 := by
                rw [hm_eq_ceil]
                exact (Nat.ceil_lt_add_one (by dsimp only [cut4]; positivity)).le
              have h1 : (m : ℝ) ≤ cut4 * (1001 / 1000 : ℝ) := by
                have hm_big : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1000000 ≤ m)
                linarith
              have h2 := Real.log_le_log hm_pos h1
              rw [Real.log_mul (by dsimp only [cut4]; positivity) (by norm_num)] at h2
              dsimp only [cut4] at h2
              rw [Real.log_rpow hD_pos] at h2
              have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
                have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
                linarith
              dsimp only [sm]
              rw [le_div_iff₀ hlogm_pos]
              linarith
            have hU_le : U_exp (sm - 1001 / 1000) ≤ 2 / 5 :=
              (U_exp_antitone (by linarith : (299 / 100 : ℝ) ≤ sm - 1001 / 1000)).trans U_exp_299_le_two_fifths
            have hWm_le : sieveProdBetween y₀ m ≤
                sieveProdBetween y₀ z * ((1002 / 1000 : ℝ) * (sm / s)) := by
              rw [← hlog_ratio]
              have hrat := heps m z hym hmz
              have hdiv : sieveProdBetween y₀ m / sieveProdBetween y₀ z = sieveProd m / sieveProd z :=
                sieveProdBetween_ratio hy₀3 hym hmz
              rw [← hdiv, div_le_iff₀ (sieveProdBetween_pos y₀ z)] at hrat
              linarith
            have hsm_pos : 0 < sm := by linarith
            have hinner_nn : 0 ≤ (2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)) := by
              have := (U_exp_pos (sm - 1001 / 1000)).le; positivity
            have hstep1 :
                sieveProdBetween y₀ m *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
                sieveProdBetween y₀ z *
                  (((1002 / 1000 : ℝ) * (sm / s)) *
                    ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                      ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5)))) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hWm_le hinner_nn
            have hstep2 :
                ((1002 / 1000 : ℝ) * (sm / s)) *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) ≤
                ((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ) := by
              have hrew : ((1002 / 1000 : ℝ) * (sm / s)) *
                  ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000) +
                    ((1002 / 1000 : ℝ) / sm) * (U_exp (sm - 1001 / 1000) / (7 / 5))) =
                  ((1002 / 1000 : ℝ) / s) *
                    (sm * ((2 / 1000 : ℝ) * U_exp (sm - 1001 / 1000)) +
                      (1002 / 1000 : ℝ) * (U_exp (sm - 1001 / 1000) / (7 / 5))) := by
                field_simp [hsm_pos.ne', hs_pos.ne']
              rw [hrew]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hU_nn : 0 ≤ U_exp (sm - 1001 / 1000) := (U_exp_pos _).le
              nlinarith
            exact hsum_lo.trans (hstep1.trans
              (mul_le_mul_of_nonneg_left hstep2 (sieveProdBetween_pos y₀ z).le))
        -- Bound on [m, z): U_plus = (21/5 - v)/v
        have hpt_hi : ∀ p ∈ oddPrimesBetween m z,
            ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
              ((rho p : ℝ) / (p : ℝ)) * sieveProdBetween y₀ p *
                ((21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
                  (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) := by
          intro p hp
          have hp' := mem_oddPrimesBetween.mp hp
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
          have hsp_le : Real.log (D : ℝ) / Real.log (p : ℝ) ≤ sm :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogm_pos
              (Real.log_le_log hm_pos (by exact_mod_cast hp'.1))
          have hU_eq : U_plus (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) =
              (21 / 5 - (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000)) /
                (Real.log (D : ℝ) / Real.log (p : ℝ) - 1001 / 1000) := by
            unfold U_plus; rw [if_pos (by linarith)]
          rw [← hU_eq]
          exact hpt_Uplus p (mem_oddPrimesBetween.mpr ⟨le_trans hym hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩)
        have hsum_hi := (Finset.sum_le_sum hpt_hi).trans
          (sum_prime_U_plus_small_le hy₀5 hym hmz hD_ge2 (by linarith) (by linarith) heps)
        -- Replace (sm - 1001/1000) by 3 in the increasing function a ↦ (21/5) log(a/b) - (a - b)
        have hmon_a :
            (21 / 5 : ℝ) * Real.log ((sm - 1001 / 1000) / (s - 1001 / 1000)) -
                ((sm - 1001 / 1000) - (s - 1001 / 1000)) ≤
              (21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) := by
          have ha_pos : 0 < sm - 1001 / 1000 := by
            have hsm_ge_s : s ≤ sm :=
              div_le_div_of_nonneg_left hlogD_pos.le hlogm_pos
                (Real.log_le_log hm_pos (by exact_mod_cast hmz))
            linarith
          have hb_pos : 0 < s - 1001 / 1000 := by linarith
          have ha_le3 : sm - 1001 / 1000 ≤ 3 := by linarith
          have hlog_diff : Real.log (3 / (s - 1001 / 1000)) -
              Real.log ((sm - 1001 / 1000) / (s - 1001 / 1000)) =
              Real.log (3 / (sm - 1001 / 1000)) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1
            exact div_div_div_cancel_right₀ hb_pos.ne' _ _
          have hlog_lb : (3 - (sm - 1001 / 1000)) / 3 ≤ Real.log (3 / (sm - 1001 / 1000)) := by
            have hx := Real.log_le_sub_one_of_pos (div_pos ha_pos (by norm_num : (0 : ℝ) < 3))
            rw [Real.log_div ha_pos.ne' (by norm_num)] at hx
            rw [Real.log_div (by norm_num) ha_pos.ne']
            linarith
          linarith
        have hsum_hi_bound :
            ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) ≤
              sieveProdBetween y₀ z *
                ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
                  ((1002 / 1000 : ℝ) / s) *
                    ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)))) := by
          refine hsum_hi.trans (mul_le_mul_of_nonneg_left ?_ (sieveProdBetween_pos y₀ z).le)
          have hmul := mul_le_mul_of_nonneg_left hmon_a (by positivity : 0 ≤ (1002 / 1000 : ℝ) / s)
          dsimp only [s, sm] at hmul ⊢
          linarith only [hmul]
        have hmid := rhs_minus_le_U_exp_mid hs_ge1999 hs_hi
        rw [mul_comm (U_exp s)]
        calc ∑ p ∈ oddPrimesBetween y₀ m,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p) +
              ∑ p ∈ oddPrimesBetween m z,
                ((rho p : ℝ) / (p : ℝ)) * rosserErrPlus (D / p) (oddPrimesListBetween y₀ p)
            ≤ sieveProdBetween y₀ z * (((1002 / 1000 : ℝ) / s) * (291 / 1000 : ℝ)) +
              sieveProdBetween y₀ z *
                ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
                  ((1002 / 1000 : ℝ) / s) *
                    ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)))) := by
              exact add_le_add hsum_lo_bound hsum_hi_bound
          _ = sieveProdBetween y₀ z *
                ((2 / 1000 : ℝ) * ((21 / 5 - (s - 1001 / 1000)) / (s - 1001 / 1000)) +
                  ((1002 / 1000 : ℝ) / s) *
                    ((21 / 5 : ℝ) * Real.log (3 / (s - 1001 / 1000)) - (3 - (s - 1001 / 1000)) +
                      291 / 1000)) := by ring
          _ ≤ sieveProdBetween y₀ z * U_exp s :=
              mul_le_mul_of_nonneg_left hmid (sieveProdBetween_pos y₀ z).le

end MainRosserInduction

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
