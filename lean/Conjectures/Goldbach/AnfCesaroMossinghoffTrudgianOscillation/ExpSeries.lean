import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpDefs

/-! The Horner recurrence and its geometric remainder estimate.
We use the real cosine power series from Mathlib. -/

noncomputable section
namespace CesOsc.ExpEval

open Fixed

def exactHorner (u : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, j => u * (1 - exactHorner u n (j + 1)) / cosDen j

private def coeff (u : ℝ) (j : ℕ) : ℝ := (-u)^j / (2*j).factorial

private theorem coeff_succ (u : ℝ) (j : ℕ) :
    coeff u (j+1) = -coeff u j * u / cosDen j := by
  rw [coeff, coeff, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, pow_succ, cosDen]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

private theorem exactHorner_sum (u : ℝ) (n j : ℕ) :
    (∑ l ∈ Finset.range (n+1), coeff u (j+l)) =
      coeff u j * (1 - exactHorner u n j) := by
  induction n generalizing j with
  | zero => simp [exactHorner]
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.add_zero]
    have h : (∑ l ∈ Finset.range (n+1), coeff u (j+(l+1))) =
        ∑ l ∈ Finset.range (n+1), coeff u (j+1+l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [show j + (l + 1) = j + 1 + l by omega]
    rw [h, ih, exactHorner, coeff_succ]
    ring_nf

private theorem coeff_sum (x : ℝ) :
    HasSum (coeff (x^2)) (Real.cos x) := by
  convert Real.hasSum_cos x using 1
  funext j
  simp only [coeff, pow_mul, neg_eq_neg_one_mul (x ^ 2), mul_pow]

private theorem abs_coeff_le (u : ℝ) (hu : 0 ≤ u) (j : ℕ) :
    ‖coeff u j‖ ≤ u^j := by
  rw [Real.norm_eq_abs, coeff, abs_div, abs_pow, abs_neg, abs_of_nonneg hu,
    abs_of_nonneg (Nat.cast_nonneg _)]
  have h : (1 : ℝ) ≤ (2*j).factorial := by exact_mod_cast Nat.factorial_pos (2*j)
  exact div_le_self (by positivity) h

theorem exactHorner_error (x : ℝ) (hx : x^2 ≤ 1/2) (n : ℕ) :
    |Real.cos x - (1 - exactHorner (x^2) n 0)| ≤ 2 * (x^2)^(n+1) := by
  have h := (hasSum_nat_add_iff' (n+1)).mpr (coeff_sum x)
  have hsum := exactHorner_sum (x^2) n 0
  simp only [zero_add, show coeff (x^2) 0 = 1 by simp [coeff], one_mul] at hsum
  rw [hsum] at h
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg x) (by linarith)).mul_left ((x^2)^(n+1))
  have hle : ∀ j, ‖coeff (x^2) (j+(n+1))‖ ≤ (x^2)^(n+1) * (x^2)^j := by
    intro j
    rw [← pow_add, Nat.add_comm (n+1)]
    exact abs_coeff_le _ (sq_nonneg _) _
  rw [← Real.norm_eq_abs]
  refine (h.norm_le_of_bounded hgeo hle).trans ?_
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x^2)).mpr (by linarith)) (by positivity)

end CesOsc.ExpEval
