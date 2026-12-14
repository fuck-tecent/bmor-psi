import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.GainBasic

/-!
One-sided trigonometric polynomial bounds. Successively integrating the inequality
`cos x ≤ 1` on the positive half-line gives global alternating bounds there.
-/

noncomputable section
open Set

namespace CesOsc.GainTaylor

private def term (n : ℕ) (x : ℝ) : ℝ := x ^ n / n.factorial

private def C (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * term (2*j) x

private def S (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * term (2*j + 1) x

private theorem dterm (n : ℕ) (x : ℝ) : HasDerivAt (term (n + 1)) (term n x) x := by
  have h := ((hasDerivAt_id' x).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
  have he : ((↑(n + 1) : ℝ) * x ^ (n + 1 - 1) * 1) / (↑(n + 1).factorial : ℝ) =
      term n x := by
    simp only [term, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_one]
    exact mul_div_mul_left _ _ (by positivity)
  rw [he] at h
  exact h

private theorem dS (n : ℕ) (x : ℝ) : HasDerivAt (S n) (C n x) x := by
  unfold S C
  exact HasDerivAt.fun_sum fun j _ => (dterm (2*j) x).const_mul _

private theorem dC (n : ℕ) (x : ℝ) : HasDerivAt (C (n + 1)) (-S n x) x := by
  have h : C (n + 1) = fun y =>
      1 - ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * term (2*j + 1 + 1) y := by
    funext y
    unfold C
    rw [Finset.sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
      show ∀ j : ℕ, 2 * (j + 1) = 2*j + 1 + 1 by intro j; omega]
    simp [term, sub_eq_add_neg, add_comm]
  rw [h]
  have hsum : HasDerivAt (fun y =>
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * term (2*j + 1 + 1) y) (S n x) x :=
    HasDerivAt.fun_sum fun j _ => (dterm (2*j + 1) x).const_mul _
  simpa only [zero_sub] using! (hasDerivAt_const x (1 : ℝ)).fun_sub hsum

private theorem C_zero (n : ℕ) : C n 0 = 1 := by
  unfold C
  rw [Finset.sum_range_succ']
  have hn (j : ℕ) : 2 * (j + 1) ≠ 0 := by positivity
  simp [term, hn]

private theorem S_zero (n : ℕ) : S n 0 = 0 := by
  simp [S, term]

private theorem compare {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0)
    (h : ∀ x, 0 ≤ x → f' x ≤ g' x) : ∀ x, 0 ≤ x → f x ≤ g x := by
  have hd (x : ℝ) := (hg x).fun_sub (hf x)
  have hm : MonotoneOn (fun x => g x - f x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact sub_nonneg.mpr (h x (interior_subset hx)))
  intro x hx
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx))

private theorem cos_below (n : ℕ) (h : ∀ x, 0 ≤ x → Real.cos x ≤ C n x) :
    (∀ x, 0 ≤ x → Real.sin x ≤ S n x) ∧
    (∀ x, 0 ≤ x → C (n + 1) x ≤ Real.cos x) := by
  have hs := compare Real.hasDerivAt_sin (dS n) (by rw [S_zero, Real.sin_zero]) h
  exact ⟨hs, compare (dC n) Real.hasDerivAt_cos (by rw [C_zero, Real.cos_zero])
    (fun x hx => neg_le_neg (hs x hx))⟩

private theorem cos_above (n : ℕ) (h : ∀ x, 0 ≤ x → C n x ≤ Real.cos x) :
    (∀ x, 0 ≤ x → S n x ≤ Real.sin x) ∧
    (∀ x, 0 ≤ x → Real.cos x ≤ C (n + 1) x) := by
  have hs := compare (dS n) Real.hasDerivAt_sin (by rw [S_zero, Real.sin_zero]) h
  exact ⟨hs, compare Real.hasDerivAt_cos (dC n) (by rw [C_zero, Real.cos_zero])
    (fun x hx => neg_le_neg (hs x hx))⟩

private theorem cos_even (n : ℕ) : ∀ x, 0 ≤ x → Real.cos x ≤ C (2*n) x := by
  induction n with
  | zero =>
    intro x _
    simpa [C, term] using Real.cos_le_one x
  | succ n ih =>
    rw [show 2 * (n + 1) = 2*n + 1 + 1 by omega]
    exact (cos_above _ (cos_below _ ih).2).2

theorem cos_lower (r : ℝ) : cosLower r ≤ Real.cos r := by
  have hc : C 7 |r| ≤ Real.cos |r| := (cos_below 6 (cos_even 3)).2 _ (abs_nonneg _)
  rw [Real.cos_abs] at hc
  have he : C 7 |r| = cosLower r := by
    norm_num [C, term, Finset.sum_range_succ, Nat.factorial, cosLower]
    rcases abs_choice r with hr | hr <;> rw [hr] <;> ring
  rwa [he] at hc

theorem sin_upper (r : ℝ) : Real.sin r ≤ sinUpper r := by
  obtain ⟨hs, hc⟩ := cos_below 6 (cos_even 3)
  rcases le_total 0 r with h | h
  · refine (hs r h).trans ?_
    have he : sinUpper r = S 6 r + |r| ^ 15 / 1307674368000 := by
      norm_num [S, term, Finset.sum_range_succ, Nat.factorial, sinUpper]
      ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · have hl := (cos_above 7 hc).1 (-r) (neg_nonneg.mpr h)
    rw [Real.sin_neg] at hl
    have he : sinUpper r = -S 7 (-r) := by
      rw [sinUpper, abs_of_nonpos h]
      norm_num [S, term, Finset.sum_range_succ, Nat.factorial]
      ring
    rw [he]
    linarith

end CesOsc.GainTaylor
