import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothedExplicitFormula

section

noncomputable section
open Polynomial
namespace HighTail

private theorem glue_monomial (x : ℝ) (j : ℕ) :
    0 ≤ x⁻¹ ^ j * expNegInvGlue x ∧
      x⁻¹ ^ j * expNegInvGlue x ≤ (j.factorial : ℝ) := by
  rcases le_or_gt x 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  have hy : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x⁻¹ hy j)
  constructor
  · exact mul_nonneg (pow_nonneg hy j) (expNegInvGlue.nonneg x)
  · rw [expNegInvGlue, ite_eq_right hx.not_ge, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using h)

private abbrev kernelPoly (p : ℝ[X]) (x : ℝ) : ℝ := p.eval x⁻¹ * expNegInvGlue x

private theorem glue_step {n : ℕ} {p q : ℝ[X]}
    (hp : iteratedDeriv n expNegInvGlue = kernelPoly p)
    (hq : ∀ y : ℝ, (X ^ 2 * (p - derivative p)).eval y = q.eval y) :
    iteratedDeriv (n+1) expNegInvGlue = kernelPoly q := by
  rw [iteratedDeriv_succ, hp]
  funext x
  exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv.trans
    (congrArg (· * expNegInvGlue x) (hq x⁻¹))

private def flatP0 : ℝ[X] := (C (1 : ℝ) * X ^ 0)

private theorem flat_deriv_0 : iteratedDeriv 0 expNegInvGlue = kernelPoly flatP0 := by
  ext x
  simp [flatP0, kernelPoly]

theorem flat_bound_0 (x : ℝ) : |iteratedDeriv 0 expNegInvGlue x| ≤ 1 := by
  rw [flat_deriv_0, abs_le]
  simp only [kernelPoly, flatP0, eval_mul, eval_C, eval_pow, eval_X]
  have h0 := glue_monomial x 0
  norm_num only [Nat.factorial] at h0
  constructor <;> linarith only [h0.1, h0.2]

private def flatP1 : ℝ[X] := (C (1 : ℝ) * X ^ 2)

private theorem flat_deriv_1 : iteratedDeriv 1 expNegInvGlue = kernelPoly flatP1 := by
  apply glue_step flat_deriv_0
  intro y
  norm_num [flatP1, flatP0, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]

theorem flat_bound_1 (x : ℝ) : |iteratedDeriv 1 expNegInvGlue x| ≤ 2 := by
  rw [flat_deriv_1, abs_le]
  simp only [kernelPoly, flatP1, eval_mul, eval_C, eval_pow, eval_X]
  have h2 := glue_monomial x 2
  norm_num only [Nat.factorial] at h2
  constructor <;> linarith only [h2.1, h2.2]

private def flatP2 : ℝ[X] := (C (-2 : ℝ) * X ^ 3) + (C (1 : ℝ) * X ^ 4)

private theorem flat_deriv_2 : iteratedDeriv 2 expNegInvGlue = kernelPoly flatP2 := by
  apply glue_step flat_deriv_1
  intro y
  norm_num [flatP2, flatP1, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_2 (x : ℝ) : |iteratedDeriv 2 expNegInvGlue x| ≤ 36 := by
  rw [flat_deriv_2, abs_le]
  simp only [kernelPoly, flatP2, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h3 := glue_monomial x 3
  norm_num only [Nat.factorial] at h3
  have h4 := glue_monomial x 4
  norm_num only [Nat.factorial] at h4
  constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2]

private def flatP3 : ℝ[X] := (C (6 : ℝ) * X ^ 4) + (C (-6 : ℝ) * X ^ 5) + (C (1 : ℝ) * X ^ 6)

private theorem flat_deriv_3 : iteratedDeriv 3 expNegInvGlue = kernelPoly flatP3 := by
  apply glue_step flat_deriv_2
  intro y
  norm_num [flatP3, flatP2, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_3 (x : ℝ) : |iteratedDeriv 3 expNegInvGlue x| ≤ 1584 := by
  rw [flat_deriv_3, abs_le]
  simp only [kernelPoly, flatP3, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h4 := glue_monomial x 4
  norm_num only [Nat.factorial] at h4
  have h5 := glue_monomial x 5
  norm_num only [Nat.factorial] at h5
  have h6 := glue_monomial x 6
  norm_num only [Nat.factorial] at h6
  constructor <;> linarith only [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

private def flatP4 : ℝ[X] := (C (-24 : ℝ) * X ^ 5) + (C (36 : ℝ) * X ^ 6) + (C (-12 : ℝ) * X ^ 7) + (C (1 : ℝ) * X ^ 8)

private theorem flat_deriv_4 : iteratedDeriv 4 expNegInvGlue = kernelPoly flatP4 := by
  apply glue_step flat_deriv_3
  intro y
  norm_num [flatP4, flatP3, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_4 (x : ℝ) : |iteratedDeriv 4 expNegInvGlue x| ≤ 129600 := by
  rw [flat_deriv_4, abs_le]
  simp only [kernelPoly, flatP4, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h5 := glue_monomial x 5
  norm_num only [Nat.factorial] at h5
  have h6 := glue_monomial x 6
  norm_num only [Nat.factorial] at h6
  have h7 := glue_monomial x 7
  norm_num only [Nat.factorial] at h7
  have h8 := glue_monomial x 8
  norm_num only [Nat.factorial] at h8
  constructor <;> linarith only [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

private def flatP5 : ℝ[X] := (C (120 : ℝ) * X ^ 6) + (C (-240 : ℝ) * X ^ 7) + (C (120 : ℝ) * X ^ 8) + (C (-20 : ℝ) * X ^ 9) + (C (1 : ℝ) * X ^ 10)

private theorem flat_deriv_5 : iteratedDeriv 5 expNegInvGlue = kernelPoly flatP5 := by
  apply glue_step flat_deriv_4
  intro y
  norm_num [flatP5, flatP4, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_5 (x : ℝ) : |iteratedDeriv 5 expNegInvGlue x| ≤ 17020800 := by
  rw [flat_deriv_5, abs_le]
  simp only [kernelPoly, flatP5, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h6 := glue_monomial x 6
  norm_num only [Nat.factorial] at h6
  have h7 := glue_monomial x 7
  norm_num only [Nat.factorial] at h7
  have h8 := glue_monomial x 8
  norm_num only [Nat.factorial] at h8
  have h9 := glue_monomial x 9
  norm_num only [Nat.factorial] at h9
  have h10 := glue_monomial x 10
  norm_num only [Nat.factorial] at h10
  constructor <;> linarith only [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2]

private def flatP6 : ℝ[X] := (C (-720 : ℝ) * X ^ 7) + (C (1800 : ℝ) * X ^ 8) + (C (-1200 : ℝ) * X ^ 9) + (C (300 : ℝ) * X ^ 10) + (C (-30 : ℝ) * X ^ 11) + (C (1 : ℝ) * X ^ 12)

private theorem flat_deriv_6 : iteratedDeriv 6 expNegInvGlue = kernelPoly flatP6 := by
  apply glue_step flat_deriv_5
  intro y
  norm_num [flatP6, flatP5, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_6 (x : ℝ) : |iteratedDeriv 6 expNegInvGlue x| ≤ 3276806400 := by
  rw [flat_deriv_6, abs_le]
  simp only [kernelPoly, flatP6, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h7 := glue_monomial x 7
  norm_num only [Nat.factorial] at h7
  have h8 := glue_monomial x 8
  norm_num only [Nat.factorial] at h8
  have h9 := glue_monomial x 9
  norm_num only [Nat.factorial] at h9
  have h10 := glue_monomial x 10
  norm_num only [Nat.factorial] at h10
  have h11 := glue_monomial x 11
  norm_num only [Nat.factorial] at h11
  have h12 := glue_monomial x 12
  norm_num only [Nat.factorial] at h12
  constructor <;> linarith only [h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

private def flatP7 : ℝ[X] := (C (5040 : ℝ) * X ^ 8) + (C (-15120 : ℝ) * X ^ 9) + (C (12600 : ℝ) * X ^ 10) + (C (-4200 : ℝ) * X ^ 11) + (C (630 : ℝ) * X ^ 12) + (C (-42 : ℝ) * X ^ 13) + (C (1 : ℝ) * X ^ 14)

private theorem flat_deriv_7 : iteratedDeriv 7 expNegInvGlue = kernelPoly flatP7 := by
  apply glue_step flat_deriv_6
  intro y
  norm_num [flatP7, flatP6, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_7 (x : ℝ) : |iteratedDeriv 7 expNegInvGlue x| ≤ 869547571200 := by
  rw [flat_deriv_7, abs_le]
  simp only [kernelPoly, flatP7, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h8 := glue_monomial x 8
  norm_num only [Nat.factorial] at h8
  have h9 := glue_monomial x 9
  norm_num only [Nat.factorial] at h9
  have h10 := glue_monomial x 10
  norm_num only [Nat.factorial] at h10
  have h11 := glue_monomial x 11
  norm_num only [Nat.factorial] at h11
  have h12 := glue_monomial x 12
  norm_num only [Nat.factorial] at h12
  have h13 := glue_monomial x 13
  norm_num only [Nat.factorial] at h13
  have h14 := glue_monomial x 14
  norm_num only [Nat.factorial] at h14
  constructor <;> linarith only [h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2]

private def flatP8 : ℝ[X] := (C (-40320 : ℝ) * X ^ 9) + (C (141120 : ℝ) * X ^ 10) + (C (-141120 : ℝ) * X ^ 11) + (C (58800 : ℝ) * X ^ 12) + (C (-11760 : ℝ) * X ^ 13) + (C (1176 : ℝ) * X ^ 14) + (C (-56 : ℝ) * X ^ 15) + (C (1 : ℝ) * X ^ 16)

private theorem flat_deriv_8 : iteratedDeriv 8 expNegInvGlue = kernelPoly flatP8 := by
  apply glue_step flat_deriv_7
  intro y
  norm_num [flatP8, flatP7, derivative_add, derivative_C_mul_X_pow, eval_add, eval_sub, eval_mul, eval_pow]
  ring

theorem flat_bound_8 (x : ℝ) : |iteratedDeriv 8 expNegInvGlue x| ≤ 304229070028800 := by
  rw [flat_deriv_8, abs_le]
  simp only [kernelPoly, flatP8, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have h9 := glue_monomial x 9
  norm_num only [Nat.factorial] at h9
  have h10 := glue_monomial x 10
  norm_num only [Nat.factorial] at h10
  have h11 := glue_monomial x 11
  norm_num only [Nat.factorial] at h11
  have h12 := glue_monomial x 12
  norm_num only [Nat.factorial] at h12
  have h13 := glue_monomial x 13
  norm_num only [Nat.factorial] at h13
  have h14 := glue_monomial x 14
  norm_num only [Nat.factorial] at h14
  have h15 := glue_monomial x 15
  norm_num only [Nat.factorial] at h15
  have h16 := glue_monomial x 16
  norm_num only [Nat.factorial] at h16
  constructor <;> linarith only [h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2]

end HighTail

end
end

section

namespace HighTail

def glueBudget : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 36
  | 3 => 1584
  | 4 => 129600
  | 5 => 17020800
  | 6 => 3276806400
  | 7 => 869547571200
  | 8 => 304229070028800
  | _ => 0

def transitionBudget : ℕ → ℕ
  | 0 => 1
  | 1 => 54
  | 2 => 4860
  | 3 => 672624
  | 4 => 125411328
  | 5 => 29407743360
  | 6 => 8312427982080
  | 7 => 2752023046348800
  | 8 => 1045379334119178240
  | _ => 0

private noncomputable def transitionDen (x : ℝ) := expNegInvGlue x + expNegInvGlue (1 - x)

private theorem transitionDen_lower (x : ℝ) : 1/9 ≤ transitionDen x := by
  have h2 : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    have he := Real.exp_one_lt_three
    have hp := Real.exp_pos 1
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3-Real.exp 1) (by linarith : 0 ≤ 3+Real.exp 1)]
  have hhalf : 1/9 ≤ expNegInvGlue (1/2) := by
    norm_num [expNegInvGlue, Real.exp_neg]
    simpa [one_div] using (one_div_le_one_div_of_le (Real.exp_pos 2) h2)
  unfold transitionDen
  rcases le_total (1/2 : ℝ) x with hx | hx
  · exact (hhalf.trans (expNegInvGlue.monotone hx)).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (hhalf.trans (expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith))).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private theorem transitionDen_smooth (n : ℕ) : ContDiff ℝ n transitionDen := by
  exact expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem transitionDen_bound (n : ℕ) (x : ℝ)
    (h : ∀ y : ℝ, |iteratedDeriv n expNegInvGlue y| ≤ (glueBudget n : ℝ)) :
    |iteratedDeriv n transitionDen x| ≤ 2 * (glueBudget n : ℝ) := by
  change |iteratedDeriv n (expNegInvGlue + fun z : ℝ => expNegInvGlue (1-z)) x| ≤ _
  have hshift : ContDiffAt ℝ n (fun z : ℝ => expNegInvGlue (1-z)) x :=
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffAt
  rw [iteratedDeriv_add expNegInvGlue.contDiff.contDiffAt hshift,
    iteratedDeriv_comp_const_sub]
  calc
    _ ≤ |iteratedDeriv n expNegInvGlue x| +
        |(-1:ℝ)^n • iteratedDeriv n expNegInvGlue (1-x)| := abs_add_le _ _
    _ ≤ _ := by
      simp only [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [h x, h (1-x)]

private theorem transition_identity :
    transitionDen * Real.smoothTransition = expNegInvGlue := by
  funext x
  change transitionDen x * (expNegInvGlue x / transitionDen x) = _
  have hp : transitionDen x ≠ 0 := (Real.smoothTransition.pos_denom x).ne'
  field_simp

private theorem transition_budget_step (n : ℕ) (hn : n ≤ 8) (hn0 : 0 < n) :
    9 * (glueBudget n + ∑ j ∈ Finset.range n, n.choose (j+1) *
      (2 * glueBudget (j+1)) * transitionBudget (n-(j+1))) ≤ transitionBudget n := by
  interval_cases n <;> decide

theorem transition_bound
    (h : ∀ n ≤ 8, ∀ x : ℝ, |iteratedDeriv n expNegInvGlue x| ≤ (glueBudget n : ℝ))
    (n : ℕ) (hn : n ≤ 8) (x : ℝ) :
    |iteratedDeriv n Real.smoothTransition x| ≤ (transitionBudget n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst n
      simpa only [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x),
        transitionBudget, Nat.cast_one] using Real.smoothTransition.le_one x
    have hp := transitionDen_lower x
    have hpos : 0 ≤ transitionDen x := by linarith
    let t (i : ℕ) : ℝ := (n.choose i : ℝ) * iteratedDeriv i transitionDen x *
      iteratedDeriv (n-i) Real.smoothTransition x
    have hleib : iteratedDeriv n expNegInvGlue x =
        (∑ j ∈ Finset.range n, t (j+1)) + transitionDen x * iteratedDeriv n Real.smoothTransition x := by
      conv_lhs => rw [← transition_identity]
      rw [iteratedDeriv_mul (transitionDen_smooth n).contDiffAt Real.smoothTransition.contDiffAt]
      change ∑ i ∈ Finset.range (n+1), t i = _
      rw [Finset.sum_range_succ']
      simp [t]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        |t (j+1)| ≤ (n.choose (j+1) : ℝ) * (2*(glueBudget (j+1) : ℝ)) *
          (transitionBudget (n-(j+1)) : ℝ) := by
      have hjn : j < n := Finset.mem_range.mp hj
      have hsub : n-(j+1) < n := by omega
      have hD := transitionDen_bound (j+1) x (h _ (by omega))
      have hS := ih _ hsub (by omega)
      have hchoose : (0 : ℝ) ≤ (n.choose (j+1) : ℝ) := Nat.cast_nonneg _
      simp only [t, abs_mul, abs_of_nonneg hchoose]
      gcongr
    have hsum := (Finset.abs_sum_le_sum_abs (fun j => t (j+1)) (Finset.range n)).trans
      (Finset.sum_le_sum hterm)
    have heq : transitionDen x * iteratedDeriv n Real.smoothTransition x =
        iteratedDeriv n expNegInvGlue x - ∑ j ∈ Finset.range n, t (j+1) := by linarith
    have habs : |iteratedDeriv n expNegInvGlue x - ∑ j ∈ Finset.range n, t (j+1)| ≤
        |iteratedDeriv n expNegInvGlue x| + |∑ j ∈ Finset.range n, t (j+1)| := by
      simpa [sub_eq_add_neg] using abs_add_le (iteratedDeriv n expNegInvGlue x) (-(∑ j ∈ Finset.range n, t (j+1)))
    rw [← heq, abs_mul, abs_of_nonneg hpos] at habs
    have hbudget : (9:ℝ) * ((glueBudget n : ℝ) + ∑ j ∈ Finset.range n,
        (n.choose (j+1) : ℝ) * (2*(glueBudget (j+1) : ℝ)) *
        (transitionBudget (n-(j+1)) : ℝ)) ≤ (transitionBudget n : ℝ) := by
      exact_mod_cast transition_budget_step n hn (by omega)
    have hmul := mul_le_mul_of_nonneg_right hp (abs_nonneg (iteratedDeriv n Real.smoothTransition x))
    linarith [h n hn x]


end HighTail
end

section

open MeasureTheory Set GoldbachR581
open scoped ContDiff

namespace FixedTransfer
noncomputable section
def window (u : ℝ) : ℝ :=
  Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))

def logWindow (X t : ℝ) : ℝ := window (Real.exp t / X)

theorem window_bounds (u : ℝ) : 0 ≤ window u ∧ window u ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
     (Real.smoothTransition.le_one _)⟩

theorem window_support {u : ℝ} (hu : window u ≠ 0) : 3/8 < u ∧ u < 5/8 := by
  constructor
  · by_contra! h
    exact hu (by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : 16*(u-3/8) ≤ 0), zero_mul])
  · by_contra! h
    exact hu (by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith : 16*(5/8-u) ≤ 0), mul_zero])

theorem window_smooth : ContDiff ℝ ∞ window := by
  unfold window
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem logWindow_smooth (X : ℝ) : ContDiff ℝ ∞ (logWindow X) :=
  window_smooth.comp (Real.contDiff_exp.div_const X)

theorem logWindow_support {X : ℝ} (hX : 0 < X) :
    tsupport (logWindow X) ⊆ Icc (Real.log (3*X/8)) (Real.log (5*X/8)) := by
  refine isClosed_Icc.closure_subset_iff.mpr ?_
  intro t ht
  have hw := window_support (show window (Real.exp t / X) ≠ 0 from ht)
  constructor
  · rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [(lt_div_iff₀ hX).mp hw.1]
  · rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [(div_lt_iff₀ hX).mp hw.2]

theorem primitive_formula {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hp : χ.IsPrimitive) {X : ℝ} (hX : 3 ≤ X) :
    mangoldtSum χ (logWindow X) = (if d = 1 then laplaceTransform (logWindow X) 1 else 0) -
      (∑' n, laplaceTransform (logWindow X) (dirichletTrivialZero χ n)) -
      ∑' z, dirichletCriticalZeroTerm χ (laplaceTransform (logWindow X)) z :=
  mangoldtSum_eq_full_zero_sums hp (logWindow_smooth X) (logWindow_support (by linarith))
    (Real.log_pos (by linarith))

theorem window_summable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) :
    Summable fun z => ‖dirichletCriticalZeroTerm χ (laplaceTransform (logWindow X)) z‖ :=
  summable_norm_laplace_dirichletCriticalZero χ (logWindow_smooth X) (logWindow_support hX)

end
end FixedTransfer
end

section

open Set
open scoped ContDiff
noncomputable section
namespace HighTail

private def basisBudget : ℕ → ℕ → ℕ
  | 0, j => 10 ^ j * transitionBudget j
  | n+1, j => j * basisBudget n j + basisBudget n (j+1)

private def expBasis (a b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (b * Real.exp t)^j * iteratedDeriv j Real.smoothTransition (a + b * Real.exp t)

private theorem smoothIteratedTransition (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j Real.smoothTransition) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using Real.smoothTransition.contDiff
  | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private theorem smoothExpBasis (a b : ℝ) (j : ℕ) : ContDiff ℝ ∞ (expBasis a b j) :=
  ((contDiff_const.mul Real.contDiff_exp).pow j).mul
    ((smoothIteratedTransition j).comp (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)))

private theorem derivExpBasis (a b : ℝ) (j : ℕ) :
    deriv (expBasis a b j) = fun t => (j : ℝ) * expBasis a b j t + expBasis a b (j+1) t := by
  funext t
  have hv := (Real.hasDerivAt_exp t).const_mul b
  have hs := (((smoothIteratedTransition j).differentiable (by simp)).differentiableAt
    (x := a + b * Real.exp t)).hasDerivAt
  have hd := ((hv.fun_pow j).mul (hs.comp t (hv.const_add a))).deriv
  change deriv (fun t => (b * Real.exp t)^j *
    iteratedDeriv j Real.smoothTransition (a + b * Real.exp t)) t = _
  refine hd.trans ?_
  cases j with
  | zero => simp [expBasis, iteratedDeriv_succ, mul_comm]
  | succ j =>
    simp only [expBasis, iteratedDeriv_succ, Nat.succ_sub_one, pow_succ, Nat.cast_succ,
      Function.comp_apply]
    ring

private theorem boundExpBasis
    (hS : ∀ j ≤ 8, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤
      (transitionBudget j : ℝ)) (a b t : ℝ) (hv : |b * Real.exp t| ≤ 10)
    (n j : ℕ) (hj : n+j ≤ 8) :
    |iteratedDeriv n (expBasis a b j) t| ≤ (basisBudget n j : ℝ) := by
  induction n generalizing j with
  | zero =>
    simp only [iteratedDeriv_zero, expBasis, abs_mul, abs_pow, basisBudget, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← abs_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv j) (hS j (by omega) _)
      (abs_nonneg _) (by positivity)
  | succ n ih =>
    have h1 := ih j (by omega)
    have h2 := ih (j+1) (by omega)
    have hs1 : ContDiffAt ℝ n (fun t => (j : ℝ) * expBasis a b j t) t :=
      (contDiff_const.mul ((smoothExpBasis a b j).of_le (by simp))).contDiffAt
    have hs2 : ContDiffAt ℝ n (expBasis a b (j+1)) t :=
      ((smoothExpBasis a b (j+1)).of_le (by simp)).contDiffAt
    rw [iteratedDeriv_succ', derivExpBasis, iteratedDeriv_fun_add hs1 hs2,
      iteratedDeriv_const_mul_field]
    simp only [basisBudget, Nat.cast_add, Nat.cast_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2

private theorem logWindowProduct :
    FixedTransfer.logWindow 1 = expBasis (-6) 16 0 * expBasis 10 (-16) 0 := by
  funext t
  simp only [FixedTransfer.logWindow, FixedTransfer.window, expBasis, Pi.mul_apply,
    div_one, pow_zero, one_mul, iteratedDeriv_zero]
  congr 2 <;> ring

theorem logWindowEightBound
    (hS : ∀ j ≤ 8, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤
      (transitionBudget j : ℝ)) (t : ℝ)
    (ht : t ∈ Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ))) :
    ‖iteratedDeriv 8 (FixedTransfer.logWindow 1) t‖ ≤ 1011369270382904829515559480 := by
  have he := (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < 5/8)).mp ht.2
  have hp : |(16:ℝ) * Real.exp t| ≤ 10 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hm : |(-16:ℝ) * Real.exp t| ≤ 10 := by simpa only [neg_mul, abs_neg] using hp
  rw [Real.norm_eq_abs, logWindowProduct,
    iteratedDeriv_mul ((smoothExpBasis (-6) 16 0).of_le (by simp)).contDiffAt
      ((smoothExpBasis 10 (-16) 0).of_le (by simp)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (8+1), (Nat.choose 8 i : ℝ) *
        (basisBudget i 0 : ℝ) * (basisBudget (8-i) 0 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp only [abs_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg (Nat.choose 8 i) : (0:ℝ) ≤ ↑(Nat.choose 8 i))]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (boundExpBasis hS (-6) 16 t hp i 0 (by omega)) (Nat.cast_nonneg (Nat.choose 8 i)))
        (boundExpBasis hS 10 (-16) t hm (8-i) 0 (by omega)) (abs_nonneg _) (by positivity)
    _ = 1011369270382904829515559480 := by
      exact_mod_cast (show (∑ i ∈ Finset.range (8+1), Nat.choose 8 i *
        basisBudget i 0 * basisBudget (8-i) 0) = 1011369270382904829515559480 by decide)

end HighTail
end
end

section

open Finset
namespace FixedTransfer
noncomputable section
open scoped Classical
def LocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
abbrev Zeros {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :=
  {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
def zeroTerm (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : ℂ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z : ℂ) * (N : ℂ)^(Complex.I * (z.im : ℂ)) *
  (∫ u in Set.Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
def zeroSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ, zeroTerm N χ z.val
def primeSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  (1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Icc 1 N,
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) * (window ((n : ℝ)/N) : ℂ)
def moment {N : ℕ} [NeZero N] (f : DirichletCharacter ℂ N → ℂ) : ℝ :=
  (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1 : ZMod N) = -1 then ‖f χ‖^2 else 0
def budget (N : ℕ) : ℝ := 2 * Real.log N / Real.sqrt N

def AnalyticInput : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N → LocalGRH N →
  ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
    (Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖) ∧ ‖zeroSum χ + primeSum χ‖ ≤ budget N
def Stability : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N →
  ∀ (f g : DirichletCharacter ℂ N → ℂ),
    (∀ χ, χ (-1 : ZMod N) = -1 → ‖f χ + g χ‖ ≤ budget N) →
    |moment f - moment g| ≤ 2 * budget N * Real.sqrt (moment g) + (budget N)^2
def Projection : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N →
  Real.sqrt (moment (primeSum (N := N))) ≤ Real.log N
def Scalar : Prop := ∀ N : ℕ, 625001627654 ≤ N →
  2 * budget N * Real.log N + (budget N)^2 ≤ 1/32
theorem assemble (ha : AnalyticInput) (hs : Stability) (hp : Projection) (hb : Scalar) : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let C : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖∑' z : zeroSet N χ, zeroTerm N χ z.val‖^2 else 0
        let P : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then
            ‖(1 / Real.sqrt (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N) *
              (window ((n : ℝ)/N) : ℂ)‖^2 else 0
        converges ∧ |C-P| ≤ 1/32) := by
  dsimp only
  intro N hN he hgrh inst
  let : NeZero N := inst
  have h := ha N hN he hgrh
  constructor
  · exact fun χ ho => (h χ ho).1
  · change |moment (zeroSum (N := N)) - moment (primeSum (N := N))| ≤ _
    have hpos : 0 ≤ budget N := by
      unfold budget
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) (Real.sqrt_nonneg _)
    exact (hs N hN he _ _ (fun χ ho => (h χ ho).2)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hp N hN he) (by positivity : 0 ≤ 2 * budget N)) (le_refl _)).trans (hb N hN))
end
end FixedTransfer
end

section

open Finset
namespace FixedTransfer
noncomputable section
open scoped Classical

def oddFamily (N : ℕ) : Finset (DirichletCharacter ℂ N) :=
  univ.filter (fun χ => χ (-1 : ZMod N) = -1)

theorem oddFamily_card (N : ℕ) [NeZero N] (hN : 2 < N) :
    2 * (oddFamily N).card = N.totient := by
  let : Fact (2 < N) := ⟨hN⟩
  have hall := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
  rw [Nat.card_eq_fintype_card] at hall
  have hz := DirichletCharacter.sum_characters_eq_zero ℂ (ZMod.neg_one_ne_one (n := N))
  have hc : 2 * ((oddFamily N).card : ℂ) = (N.totient : ℂ) := calc
    2 * ((oddFamily N).card : ℂ) = ∑ χ ∈ oddFamily N, (2 : ℂ) := by
      simp [nsmul_eq_mul, mul_comm]
    _ = ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1 : ZMod N)) := by
      rw [oddFamily, sum_filter]
      apply sum_congr rfl
      intro χ _
      rcases χ.even_or_odd with he | ho
      · have hh : χ (-1 : ZMod N) = 1 := he
        norm_num [hh]
      · have hh : χ (-1 : ZMod N) = -1 := ho
        norm_num [hh]
    _ = (N.totient : ℂ) := by rw [sum_sub_distrib, hz]; simp [hall]
  exact_mod_cast hc

theorem stability_verified : Stability := by
  classical
  intro N _ hN _ f g hfg
  let s := oddFamily N
  let p : ℝ := 2 / (N.totient : ℝ)
  let B := budget N
  have ht : (0 : ℝ) < N.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < N by omega))
  have hp : 0 ≤ p := (div_pos (by norm_num) ht).le
  have hcard : 2 * (s.card : ℝ) = (N.totient : ℝ) := by
    exact_mod_cast oddFamily_card N (by omega)
  have hmass : p * s.card = 1 := by
    dsimp [p]
    field_simp
    linarith
  have hB : 0 ≤ B := div_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
    (Real.sqrt_nonneg _)
  have hm (u : DirichletCharacter ℂ N → ℂ) :
      moment u = p * ∑ χ ∈ s, ‖u χ‖^2 := by
    simp only [moment,p,s,oddFamily,Finset.sum_filter]
  have hpoint (χ : DirichletCharacter ℂ N) (hχ : χ ∈ s) :
      |‖f χ‖^2 - ‖g χ‖^2| ≤ 2 * B * ‖g χ‖ + B^2 := by
    have ho : χ (-1 : ZMod N) = -1 := (Finset.mem_filter.mp hχ).2
    have hdiff : |‖f χ‖ - ‖g χ‖| ≤ B :=
      (show |‖f χ‖ - ‖g χ‖| ≤ ‖f χ + g χ‖ by
        simpa using abs_norm_sub_norm_le (f χ) (-g χ)).trans (hfg χ ho)
    have hline := (le_abs_self (‖f χ‖ - ‖g χ‖)).trans hdiff
    calc
      |‖f χ‖^2 - ‖g χ‖^2| = |‖f χ‖ - ‖g χ‖| * (‖f χ‖ + ‖g χ‖) := by
        rw [show ‖f χ‖^2 - ‖g χ‖^2 = (‖f χ‖-‖g χ‖)*(‖f χ‖+‖g χ‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      _ ≤ B * (2 * ‖g χ‖ + B) :=
        mul_le_mul hdiff (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hB
      _ = _ := by ring
  have hc : (∑ χ ∈ s, ‖g χ‖)^2 ≤ s.card * ∑ χ ∈ s, ‖g χ‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun χ => ‖g χ‖)
  have hmean : p * (∑ χ ∈ s, ‖g χ‖) ≤ Real.sqrt (moment g) := by
    apply Real.le_sqrt_of_sq_le
    rw [hm g, mul_pow]
    calc
      p^2 * (∑ χ ∈ s, ‖g χ‖)^2 ≤ p^2 * (s.card * ∑ χ ∈ s, ‖g χ‖^2) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg p)
      _ = (p * s.card) * (p * ∑ χ ∈ s, ‖g χ‖^2) := by ring
      _ = _ := by rw [hmass, one_mul]
  calc
    |moment f - moment g| = p * |∑ χ ∈ s, (‖f χ‖^2 - ‖g χ‖^2)| := by
      rw [hm f,hm g,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg hp]
    _ ≤ p * ∑ χ ∈ s, |‖f χ‖^2 - ‖g χ‖^2| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ s) hp
    _ ≤ p * ∑ χ ∈ s, (2 * B * ‖g χ‖ + B^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hp
    _ = 2 * B * (p * ∑ χ ∈ s, ‖g χ‖) + (p * s.card) * B^2 := by
      rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [hmass,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmean (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB)) (le_refl (B^2))

end
end FixedTransfer
end

section
open Finset FixedTransfer
namespace HighTail
noncomputable section
open scoped Classical
def low {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ, if z.val.im ≠ 0 ∧ |z.val.im| ≤ (Real.log N)^4 then zeroTerm N χ z.val else 0
def high {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑' z : Zeros χ, if z.val.im ≠ 0 ∧ (Real.log N)^4 < |z.val.im| then zeroTerm N χ z.val else 0

def Budgets : Prop := ∀ (N : ℕ) [NeZero N], 625001627654 ≤ N → Even N → LocalGRH N →
  ∃ A B : ℝ, B^2 + 2*A*B ≤ 1/32 ∧ ∀ χ : DirichletCharacter ℂ N,
    χ (-1 : ZMod N) = -1 → ‖low χ‖ ≤ A ∧ ‖high χ‖ ≤ B

theorem point {u v : ℂ} {A B : ℝ} (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ B) :
    ‖v‖^2 + 2*(u * (starRingEnd ℂ) v).re ≤ B^2 + 2*A*B := by
  have h := Complex.re_le_norm (u * (starRingEnd ℂ) v)
  rw [norm_mul, Complex.norm_conj] at h
  have hab := mul_le_mul hu hv (norm_nonneg v) ((norm_nonneg u).trans hu)
  have hs := mul_self_le_mul_self (norm_nonneg v) hv
  nlinarith

theorem assemble (H : Budgets) : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let T : ℝ := (Real.log N)^4
        let lowSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
        let highSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ T < |z.val.im| then zeroTerm N χ z.val else 0
        let difference : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then ‖highSum χ‖^2 + 2*(lowSum χ * (starRingEnd ℂ) (highSum χ)).re else 0
        converges → difference ≤ 1/32) := by
  classical
  dsimp only
  intro N hN he hg inst _
  let : NeZero N := inst
  obtain ⟨A,B,hb,hχ⟩ := H N hN he hg
  let s := oddFamily N
  let F := fun χ : DirichletCharacter ℂ N => ‖high χ‖^2 + 2*(low χ * (starRingEnd ℂ) (high χ)).re
  change 2 / (N.totient : ℝ) * ∑ χ, (if χ (-1 : ZMod N) = -1 then F χ else 0) ≤ 1/32
  have ht : (0 : ℝ) < N.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < N by omega)
  have hc : 2 * (s.card : ℝ) = (N.totient : ℝ) := by exact_mod_cast oddFamily_card N (by omega)
  rw [← Finset.sum_filter]
  calc
    _ ≤ 2 / (N.totient : ℝ) * ∑ _χ ∈ s, (1/32 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro χ hh
      obtain ⟨hu,hv⟩ := hχ χ (Finset.mem_filter.mp hh).2
      exact (point hu hv).trans hb
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp; linarith
end
end HighTail
end

section

open Complex Filter Set DirichletCharacter GoldbachR581
open scoped Topology
namespace FixedTransfer
noncomputable section
def eulerFactor {d : ℕ} (χ : DirichletCharacter ℂ d) (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ)^(-s))

theorem eulerFactor_ne_zero {d N : ℕ} (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0 < s.re) :
    eulerFactor χ N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have ht : ‖(p : ℂ)^(-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (by simpa)
  have hh := (mul_le_of_le_one_left (norm_nonneg ((p : ℂ)^(-s))) (χ.norm_le_one p)).trans_lt ht
  intro he
  rw [← norm_mul, ← sub_eq_zero.mp he, norm_one] at hh
  exact lt_irrefl _ hh

theorem eulerFactor_analytic {d N : ℕ} (χ : DirichletCharacter ℂ d) (s : ℂ) :
    AnalyticAt ℂ (eulerFactor χ N) s := by
  apply Differentiable.analyticAt
  intro t
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  fun_prop

theorem changeLevel_zero_order {d N : ℕ} [NeZero d] [NeZero N] (hd : d ∣ N)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hr : 0 < s.re) (hs : s ≠ 1) :
    ((changeLevel hd χ).LFunction s = 0 ↔ χ.LFunction s = 0) ∧
    analyticOrderNatAt (changeLevel hd χ).LFunction s = analyticOrderNatAt χ.LFunction s := by
  have he := eulerFactor_ne_zero (N := N) χ hr
  constructor
  · rw [LFunction_changeLevel hd χ (.inr hs), mul_eq_zero]
    exact or_iff_left he
  · have hg : (changeLevel hd χ).LFunction =ᶠ[𝓝 s] χ.LFunction * eulerFactor χ N := by
      filter_upwards [eventually_ne_nhds hs] with z hz
      exact LFunction_changeLevel hd χ (.inr hz)
    simp only [analyticOrderNatAt, analyticOrderAt_congr hg,
      analyticOrderAt_mul (analyticAt_dirichletL_of_regular_parameter (.inl hs))
        (eulerFactor_analytic χ s), analyticOrderAt_eq_zero.mpr (Or.inr he), add_zero]
end
end FixedTransfer
end

section
open Finset FixedTransfer DirichletCharacter
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCircleMajorant
namespace HighTail

theorem count {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (ho : χ (-1 : ZMod N) = -1)
    (hL : 8 ≤ Real.log N) {R : ℝ} (hR : 2 ≤ R) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z.re = 1/2 ∧ χ.LFunction z = 0 ∧ |z.im| ≤ R) :
    (∑ z ∈ s, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤ 2*R*(Real.log N + Real.log R) := by
  classical
  have hd0 := χ.conductor_ne_zero
  let : NeZero χ.conductor := ⟨hd0⟩
  have hd1 : χ.conductor ≠ 1 := by
    intro hh
    have he := χ.eq_one_iff_conductor_eq_one.mpr hh
    have ho₁ : (1 : DirichletCharacter ℂ N).Odd := he ▸ ho
    exact (DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ N)) ⟨DirichletCharacter.even_one, ho₁⟩
  obtain ⟨Z, hZ, hnum⟩ := dir_zero_count_all (q := χ.conductor) (by omega) χ.primitiveCharacter_isPrimitive hR
  have htrans (z : ℂ) (hz : z ∈ s) := by
    obtain ⟨hr,_,_⟩ := hs z hz
    have h := changeLevel_zero_order χ.conductor_dvd_level χ.primitiveCharacter (s := z)
      (by rw [hr]; norm_num) (by intro e; norm_num [e] at hr)
    rw [χ.changeLevel_primitiveCharacter] at h
    exact h
  have hsub : s ⊆ Z := by
    intro z hz
    obtain ⟨hr, hzero, him⟩ := hs z hz
    exact (hZ z).mpr ⟨by rw [hr]; norm_num, by rw [hr]; norm_num, him, (htrans z hz).1.mp hzero⟩
  have heq : (∑ z ∈ s, (analyticOrderNatAt χ.LFunction z : ℝ)) =
      ∑ z ∈ s, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) :=
    sum_congr rfl fun z hz => by rw [(htrans z hz).2]
  rw [heq]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
  push_cast at hnum
  have hh := (abs_le.mp hnum).2
  have hpos : 0 < (χ.conductor : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hN : (χ.conductor : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level
  have hlog := Real.log_le_log hpos hN
  have hRpos : 0 < R := by linarith
  have hmain : Real.log (χ.conductor * R / (2 * Real.pi * Real.exp 1)) ≤ Real.log (χ.conductor * R) := by
    apply Real.log_le_log (by positivity)
    apply div_le_self (by positivity)
    nlinarith [Real.pi_gt_three, Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num),
      mul_le_mul_of_nonneg_left (Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)) Real.pi_pos.le]
  rw [Real.log_mul hpos.ne' hRpos.ne'] at hh hmain
  have hlogR := Real.log_nonneg (show 1 ≤ R by linarith)
  have hcoef : R / Real.pi ≤ R := div_le_self hRpos.le (by linarith [Real.pi_gt_three])
  have hp1 := mul_le_mul_of_nonneg_left (hmain.trans (add_le_add hlog (le_refl _)))
    (by positivity : 0 ≤ R / Real.pi)
  have hp2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ Real.log N + Real.log R by linarith)
  have hlarge := mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.log N + Real.log R by linarith)
  nlinarith
end HighTail
end

section
open Finset
namespace HighTail
theorem finite_tail {ι : Type*} {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (r : ℕ) (hr : 2 ≤ r) (t m f : ι → ℝ) (ht : ∀ z, 0 ≤ t z) (hm : ∀ z, 0 ≤ m z)
    (hc : ∀ R : ℝ, 2 ≤ R → ∀ s : Finset ι, (∀ z ∈ s, t z ≤ R) →
      ∑ z ∈ s, m z ≤ 2*R*(L + Real.log R))
    (hd : ∀ z, 0 < t z → f z ≤ m z * (C / (t z)^(r+1))) {R : ℝ} (hR : 2 ≤ R)
    (s : Finset ι) (hs : ∀ z ∈ s, R < t z) :
    ∑ z ∈ s, f z ≤ 16*C*(L+Real.log R)/R^r := by
  classical
  have aux (n : ℕ) : ∀ (Y : ℝ), 2 ≤ Y → ∀ (a : Finset ι),
      (∀ z ∈ a, Y < t z ∧ t z ≤ 2^n * Y) →
      ∑ z ∈ a, f z ≤ 16*C*(L+Real.log Y)/Y^r := by
    induction n with
    | zero =>
      intro Y hY a ha
      have he : a = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => by
        obtain ⟨u,v⟩ := ha z hz
        exact (not_le_of_gt u) (by simpa using v)
      rw [he, sum_empty]
      have := Real.log_nonneg (show 1 ≤ Y by linarith)
      positivity
    | succ n ih =>
      intro Y hY a ha
      let b := a.filter (fun z => t z ≤ 2*Y)
      let d := a.filter (fun z => ¬ t z ≤ 2*Y)
      have posY : 0 < Y := by linarith
      have hly := Real.log_nonneg (show 1 ≤ Y by linarith)
      have hj : 0 ≤ L + Real.log Y := by linarith
      have hlog : L+Real.log (2*Y) ≤ 2*(L+Real.log Y) := by
        rw [Real.log_mul (by norm_num) posY.ne']
        linarith [Real.log_two_lt_d9]
      have htwo : (4 : ℝ) ≤ 2^r := by
        exact_mod_cast (Nat.pow_le_pow_right (n := 2) (by decide) hr)
      have hb := hc (2*Y) (by linarith) b (fun _ hz => (mem_filter.mp hz).2)
      have h₁ : ∑ z ∈ b, f z ≤ 8*C*(L+Real.log Y)/Y^r := calc
        _ ≤ ∑ z ∈ b, m z * (C / Y^(r+1)) := by
          apply sum_le_sum
          intro z hz
          have hy := (ha z (mem_filter.mp hz).1).1
          exact (hd z (posY.trans hy)).trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hC (pow_pos posY _) (pow_le_pow_left₀ posY.le hy.le _)) (hm z))
        _ = (∑ z ∈ b, m z) * (C/Y^(r+1)) := (sum_mul ..).symm
        _ ≤ (2*(2*Y)*(2*(L+Real.log Y))) * (C/Y^(r+1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hb.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
        _ = _ := by rw [pow_succ]; field_simp; ring
      have h₂ := ih (2*Y) (by linarith) d (by
        intro z hz
        obtain ⟨hz, hn⟩ := mem_filter.mp hz
        exact ⟨lt_of_not_ge hn, (ha z hz).2.trans_eq (by rw [pow_succ]; ring)⟩)
      have h₃ : 16*C*(L+Real.log (2*Y))/(2*Y)^r ≤ 8*C*(L+Real.log Y)/Y^r := by
        rw [mul_pow]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hx := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 16*C by positivity)
        have hy := mul_le_mul_of_nonneg_left htwo (show 0 ≤ 8*C*(L+Real.log Y) by positivity)
        calc
          _ ≤ (16*C*(2*(L+Real.log Y)))*Y^r := mul_le_mul_of_nonneg_right hx (by positivity)
          _ = (8*C*(L+Real.log Y)*4)*Y^r := by ring
          _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hy (pow_nonneg posY.le r)
      have hsplit : (∑ z ∈ b, f z) + ∑ z ∈ d, f z = ∑ z ∈ a, f z := by
        exact sum_filter_add_sum_filter_not ..
      rw [← hsplit]
      exact (add_le_add h₁ (h₂.trans h₃)).trans_eq (by ring)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ z ∈ s, t z) (by norm_num : (1:ℝ)<2)
  apply aux n R hR s
  intro z hz
  exact ⟨hs z hz, (single_le_sum (f := t) (fun i _ => ht i) hz).trans
    (hn.le.trans (le_mul_of_one_le_right (by positivity) (by linarith)))⟩
end HighTail
end

section
open MeasureTheory Set Complex GoldbachR581
namespace FixedTransfer
noncomputable section

def mellinWindow (z : ℂ) : ℂ :=
  ∫ u in Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(z-1)

theorem laplace_mellin {X : ℝ} (hX : 0 < X) (z : ℂ) :
    laplaceTransform (logWindow X) z = (X : ℂ)^z * mellinWindow z := by
  let f (u : ℝ) : ℂ := (window u : ℂ) * (u : ℂ)^(z-1)
  have hrest : (∫ u in Ioi (0 : ℝ), f u) = mellinWindow z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/8) hu.1
    · intro u hu
      have hz : window u = 0 := by
        by_contra hn
        have hh := window_support hn
        exact hu.2 ⟨hh.1.le,hh.2.le⟩
      simp [f,hz]
  rw [← hrest, ← MeasureTheory.integral_comp_exp f, ← integral_const_mul]
  unfold laplaceTransform
  rw [← integral_add_right_eq_self (fun t : ℝ => (logWindow X t : ℂ) *
    Complex.exp (z * (t : ℂ))) (Real.log X)]
  apply integral_congr_ae
  filter_upwards with t
  have hx : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  have ht : (↑(Real.exp t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hlog : Complex.log (Real.exp t : ℝ) = (t : ℂ) := by
    rw [← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  simp only [logWindow, f, Real.exp_add, Real.exp_log hX, mul_div_cancel_right₀ _ hX.ne',
    Complex.real_smul, Complex.cpow_def_of_ne_zero ht, Complex.cpow_def_of_ne_zero hx,
    ← Complex.ofReal_log hX.le, hlog, ofReal_add, mul_add, Complex.exp_add]
  rw [Complex.ofReal_exp, show (t : ℂ)*(z-1) = z*t-t by ring, Complex.exp_sub]
  field_simp
theorem laplace_on_line {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : z.re = 1/2) :
    laplaceTransform (logWindow X) z = (Real.sqrt X : ℂ) *
      ((X : ℂ)^(I * (z.im : ℂ)) *
       ∫ u in Icc (3/8 : ℝ) (5/8), (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ)+I*(z.im : ℂ))) := by
  have e : z = 1/2 + I*(z.im : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have ez : z-1 = -(1/2 : ℂ)+I*(z.im : ℂ) := by linear_combination e
  have es : (X : ℂ)^(1/2 : ℂ) = (Real.sqrt X : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hX.le]
    norm_num
  rw [laplace_mellin hX, mellinWindow, ez]
  conv_lhs => arg 1; rw [e, Complex.cpow_add _ _ (ofReal_ne_zero.mpr hX.ne'),es]
  ring
end
end FixedTransfer
end

section

open Complex GoldbachR581 DirichletCharacter Set

namespace FixedTransfer
noncomputable section

theorem order_eq_natOrder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he
    norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

theorem critical_on_actual_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : z.re = 1/2) :
    dirichletCriticalZeroTerm χ (laplaceTransform (logWindow N)) z =
      (Real.sqrt N : ℂ) * zeroTerm N χ z := by
  have hs : z.re ∈ Ioo (0 : ℝ) 1 := by rw [hz]; constructor <;> norm_num
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [dirichletCriticalZeroTerm, ite_eq_left hs, order_eq_natOrder χ hs.2,
    Int.cast_natCast, laplace_on_line hN hz]
  simp only [zeroTerm, Complex.ofReal_natCast]
  ring

theorem summable_zeroTerm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Summable fun z : Zeros χ => ‖zeroTerm N χ z.val‖ := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := (window_summable χ hN).subtype (fun z => z.re = 1/2 ∧ χ.LFunction z = 0)
  apply (h.mul_left (Real.sqrt N)⁻¹).congr
  intro z
  change (Real.sqrt N)⁻¹ * ‖dirichletCriticalZeroTerm χ (laplaceTransform (logWindow N)) z.val‖ = _
  rw [critical_on_actual_line χ z.property.1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hN), inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']

end
end FixedTransfer
end

section
open Finset FixedTransfer
namespace HighTail
noncomputable section
open scoped Classical
def charge : ℝ := 2 * 10^27
def Decay : Prop := ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (z : Zeros χ),
    ‖zeroTerm N χ z‖ ≤ analyticOrderNatAt χ.LFunction z ∧ (0 < |z.val.im| →
    ‖zeroTerm N χ z‖ ≤ analyticOrderNatAt χ.LFunction z * (charge/|z.val.im|^8))

theorem scalar (L : ℝ) (h : 27 ≤ L) :
    (32*charge/L^27)^2 + 2*(4*L^5)*(32*charge/L^27) ≤ 1/32 := by
  have hp : 0 < L := by linarith
  have hb : 32*charge/L^27 ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h27 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27) h 27
    norm_num [charge] at *
    linarith
  have hab : 2*(4*L^5)*(32*charge/L^27) ≤ 1/48 := by
    have he : 2*(4*L^5)*(32*charge/L^27) = 256*charge/L^22 := by field_simp; ring
    rw [he]
    apply (div_le_iff₀ (by positivity)).mpr
    have h22 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27) h 22
    norm_num [charge] at *
    linarith
  have hnon : 0 ≤ 32*charge/L^27 := by unfold charge; positivity
  nlinarith [mul_self_le_mul_self hnon hb]

theorem finite_to_tsum {α : Type*} (f : α → ℂ) (P : α → Prop) [DecidablePred P]
    (hf : Summable fun z => ‖f z‖) (b : ℝ)
    (h : ∀ s : Finset α, (∀ z ∈ s, P z) → ∑ z ∈ s, ‖f z‖ ≤ b) :
    ‖∑' z, if P z then f z else 0‖ ≤ b := by
  have hg : Summable fun z => ‖if P z then f z else 0‖ := by
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    split_ifs <;> simp
  apply (norm_tsum_le_tsum_norm hg).trans
  apply hg.tsum_le_of_sum_le
  intro s
  simpa only [Finset.sum_filter, apply_ite norm, norm_zero] using h (s.filter P) (fun _ hz => (mem_filter.mp hz).2)

theorem budgets_of_decay (hw : Decay) : Budgets := by
  intro N inst hN _ _ 
  let L := Real.log (N:ℝ)
  let T := L^4
  have hL : 27 ≤ L := by
    have hN' : (2:ℝ)^39 ≤ N := by exact_mod_cast (show (2:ℕ)^39 ≤ N by omega)
    have ht := Real.log_le_log (show (0:ℝ)<2^39 by positivity) hN'
    rw [Real.log_pow] at ht
    dsimp [L]
    norm_num at ht
    linarith [Real.log_two_gt_d9]
  have hpos : 0 < L := by linarith
  have hT : 2 ≤ T := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27) hL 4
    dsimp [T]; norm_num at hh; linarith
  have hlogT : Real.log T ≤ L := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < L/8 by positivity)
    rw [Real.log_div hpos.ne' (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at hh
    rw [show T = L^4 from rfl, Real.log_pow]
    norm_num at hh ⊢
    linarith [Real.log_two_lt_d9]
  refine ⟨4*L^5, 32*charge/L^27, scalar L hL, ?_⟩
  intro χ ho
  let m := fun z : Zeros χ => (analyticOrderNatAt χ.LFunction z.val : ℝ)
  let f := fun z : Zeros χ => zeroTerm N χ z.val
  have hc (R : ℝ) (hR : 2 ≤ R) (s : Finset (Zeros χ)) (hs : ∀ z ∈ s, |z.val.im| ≤ R) :
      ∑ z ∈ s, m z ≤ 2*R*(L+Real.log R) := by
    have h := count χ ho (by change 8 ≤ L; linarith) hR (s.map (Function.Embedding.subtype _)) (by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hv
      exact ⟨z.property.1,z.property.2,hs z hz⟩)
    simpa [m] using h
  constructor
  · apply finite_to_tsum f _ (summable_zeroTerm χ)
    intro s hs
    have hh := hc T hT s (fun z hz => (hs z hz).2)
    calc
      _ ≤ ∑ z ∈ s, m z := sum_le_sum fun z _ => (hw N χ z).1
      _ ≤ 2*T*(L+Real.log T) := hh
      _ ≤ 2*T*(L+L) := mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hlogT) (by positivity)
      _ = _ := by dsimp [T]; ring
  · apply finite_to_tsum f _ (summable_zeroTerm χ)
    intro s hs
    have hh := finite_tail (show 1 ≤ L by linarith) (show 0 ≤ charge by unfold charge; positivity)
      7 (by decide) (fun z : Zeros χ => |z.val.im|) m (fun z => ‖f z‖)
      (fun _ => abs_nonneg _) (fun _ => Nat.cast_nonneg _) hc (fun z => (hw N χ z).2)
      hT s (fun z hz => (hs z hz).2)
    calc
      _ ≤ 16*charge*(L+Real.log T)/T^7 := hh
      _ ≤ 16*charge*(L+L)/T^7 := by gcongr; unfold charge; positivity
      _ = _ := by dsimp [T]; field_simp; ring
end
end HighTail
end

section

open MeasureTheory Set FixedTransfer
open GoldbachR581 (laplaceTransform laplaceTransform_contour_bound)

namespace HighTail
noncomputable section

private theorem log_interval_length :
    volume.real (Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ))) ≤ 1 := by
  rw [Real.volume_real_Icc, max_le_iff]
  constructor
  · rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 3 by norm_num)
    linarith
  · norm_num

private theorem norm_integral_log_interval (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hs : tsupport f ⊆ Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ)))
    (hb : ∀ t ∈ Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ)), ‖f t‖ ≤ C) :
    (∫ t : ℝ, ‖f t‖) ≤ C := by
  let s := Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ))
  have hi : (∫ t in s, ‖f t‖) = ∫ t : ℝ, ‖f t‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : f t = 0 := by
      by_contra hn
      exact ht (hs (subset_closure (show t ∈ Function.support f from hn)))
    simp [hz]
  rw [← hi]
  calc
    _ ≤ ‖∫ t in s, ‖f t‖‖ := Real.le_norm_self _
    _ ≤ C * volume.real s := norm_setIntegral_le_of_norm_le_const
      (isCompact_Icc.measure_lt_top) (fun t ht => by simpa using hb t ht)
    _ ≤ C := mul_le_of_le_one_right hC log_interval_length

set_option maxHeartbeats 1200000 in
theorem decay_of_eighth_bound
    (h8 : ∀ t ∈ Icc (Real.log (3/8 : ℝ)) (Real.log (5/8 : ℝ)),
      ‖iteratedDeriv 8 (logWindow 1) t‖ ≤ 1011369270382904829515559480) : Decay := by
  intro N inst χ z
  let h := logWindow 1
  let a := Real.log (3/8 : ℝ)
  let b := Real.log (5/8 : ℝ)
  have hs : tsupport h ⊆ Icc a b := by
    simpa [h,a,b] using (logWindow_support (X := 1) (by norm_num))
  have h0 : (∫ t : ℝ, ‖h t‖) ≤ 1 := by
    apply norm_integral_log_interval h (by norm_num) hs
    intro t _
    obtain ⟨hl,hr⟩ := window_bounds (Real.exp t / 1)
    simpa only [h, logWindow, Real.norm_eq_abs, abs_of_nonneg hl] using hr
  have hds (k : ℕ) : tsupport (iteratedDeriv k h) ⊆ Icc a b := by
    induction k with
    | zero => simpa using hs
    | succ k hk => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans hk
  have hd : (∫ t : ℝ, ‖iteratedDeriv 8 h t‖) ≤ 1011369270382904829515559480 :=
    norm_integral_log_interval _ (by norm_num) (hds 8) h8
  have hneg : Real.exp (max (z.val.re * a) (z.val.re * b)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [max_le_iff, z.property.1]
    constructor <;> apply mul_nonpos_of_nonneg_of_nonpos (by norm_num) <;>
      apply Real.log_nonpos (by norm_num) (by norm_num)
  have hbase : ‖laplaceTransform h z.val‖ ≤ 1 := by
    have hc := laplaceTransform_contour_bound (logWindow_smooth 1) hs 0 z.val
    simp only [pow_zero, iteratedDeriv_zero] at hc
    have hm := mul_le_of_le_one_right
      (add_nonneg (integral_nonneg (μ := volume) fun t => norm_nonneg (h t)) (integral_nonneg (μ := volume) fun t => norm_nonneg (h t))) hneg
    change (1+1) * ‖laplaceTransform h z.val‖ ≤ _ at hc
    linarith [hc.trans hm]
  have htail (hy : 0 < |z.val.im|) : ‖laplaceTransform h z.val‖ ≤ charge / |z.val.im|^8 := by
    apply (le_div_iff₀ (pow_pos hy _)).mpr
    have hc := laplaceTransform_contour_bound (logWindow_smooth 1) hs 8 z.val
    have hm := mul_le_of_le_one_right
      (add_nonneg (integral_nonneg (μ := volume) fun t => norm_nonneg (h t))
        (integral_nonneg (μ := volume) fun t => norm_nonneg (iteratedDeriv 8 h t))) hneg
    have hu := hc.trans hm
    change (1 + |z.val.im| ^ 8) * ‖laplaceTransform h z.val‖ ≤ _ at hu
    unfold charge
    linarith [norm_nonneg (laplaceTransform h z.val)]
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hu : ‖(N : ℂ)^(Complex.I * (z.val.im : ℂ))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hN]
    simp
  have htransform := laplace_on_line (X := 1) (by norm_num) z.property.1
  simp only [Real.sqrt_one, Complex.ofReal_one, Complex.one_cpow, one_mul] at htransform
  rw [zeroTerm, norm_mul, norm_mul, hu, mul_one, norm_natCast, ← htransform]
  constructor
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) hbase
  · intro hy
    exact mul_le_mul_of_nonneg_left (htail hy) (Nat.cast_nonneg _)

end
end HighTail

end

section

namespace HighTail

theorem glue_bound (n : ℕ) (hn : n ≤ 8) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ (glueBudget n : ℝ) := by
  interval_cases n
  · exact flat_bound_0 x
  · exact flat_bound_1 x
  · exact flat_bound_2 x
  · exact flat_bound_3 x
  · exact flat_bound_4 x
  · exact flat_bound_5 x
  · exact flat_bound_6 x
  · exact flat_bound_7 x
  · exact flat_bound_8 x

theorem verifiedDecay : Decay :=
  decay_of_eighth_bound (logWindowEightBound (transition_bound glue_bound))

end HighTail

end

theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothHighZeroTail : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let T : ℝ := (Real.log N)^4
        let lowSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
        let highSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ T < |z.val.im| then zeroTerm N χ z.val else 0
        let difference : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then ‖highSum χ‖^2 + 2*(lowSum χ * (starRingEnd ℂ) (highSum χ)).re else 0
        converges → difference ≤ 1/32) := by
  exact HighTail.assemble (HighTail.budgets_of_decay HighTail.verifiedDecay)
