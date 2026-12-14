import Mathlib

private theorem lower_factor {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp (-(x + x^2)) ≤ 1 - x := by
  have h2 := pow_le_pow_left₀ h0 hx 2
  have h3 := pow_le_pow_left₀ h0 hx 3
  have hrest : 0 ≤ 1 - x - x^2 - x^3 := by norm_num at h2 h3; linarith
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x + x^2 by positivity)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-x by linarith),
    mul_nonneg (sq_nonneg x) hrest]

theorem Conjectures.Goldbach.ExploreMertensEulerProductToPrimeSumExponentialLink : (letI := Classical.propDecidable;
∀ (P : Finset ℕ), (∀ p ∈ P, 2 ≤ p) → Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤ Finset.prod P (fun p => 1 - 1 / (p : ℝ)) ∧ Finset.prod P (fun p => 1 - 1 / (p : ℝ)) ≤ Real.exp (-Finset.sum P (fun p => 1 / (p : ℝ)))) := by
  classical
  intro P hp
  have hpos (p : ℕ) (h : p ∈ P) : (2 : ℝ) ≤ p := by exact_mod_cast hp p h
  have hx (p : ℕ) (h : p ∈ P) : 1 / (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (hpos p h)
  constructor
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro p h
    simpa only [div_pow, one_pow] using lower_factor (by positivity : 0 ≤ 1/(p:ℝ)) (hx p h)
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p h; linarith [hx p h]
    · intro p _
      linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]
