import Mathlib

private lemma arg4eq (w : ℂ) (h : w.re ≠ 0) (hi : w.re < 0 → w.im < 0) :
    w.arg + (if w.re < 0 then Real.pi else 0) = Real.arctan (w.im / w.re) := by
  have posArg (z : ℂ) (hz : 0 < z.re) : z.arg = Real.arctan (z.im / z.re) := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz))
    rw [← Complex.tan_arg, Real.arctan_tan h₁ h₂]
  rcases h.lt_or_gt with hn | hp
  · rw [ite_eq_left hn, ← Complex.arg_neg_eq_arg_add_pi_of_im_neg (hi hn),
      posArg (-w) (by simpa using hn), Complex.neg_im, Complex.neg_re, neg_div_neg_eq]
  · rw [ite_eq_right hp.not_gt, add_zero, posArg w hp]

theorem Conjectures.Erdos.SmoothTriplesPrimeCutoffArgumentApproximation : (by
  classical
  exact ∀ (I : Finset ℕ) (u : ℕ → ℝ) (ε : ℝ), 0 < ε →
    (∀ j ∈ I, 0 ≤ u j ∧ Real.sqrt ε < |u j - 1 / 2|) →
    (∑ j ∈ I, u j) ≤ 1 →
    let z := (2 : ℂ) + (ε : ℂ) * Complex.I
    |(∑ j ∈ I, Complex.arg (1 - z * (u j : ℂ))) +
      Real.pi * ((I.filter (fun j => 1 / 2 < u j)).card : ℝ)| ≤ Real.sqrt ε / 2) := by
  classical
  intro I u ε he hu hs z
  have he' := Real.sqrt_pos.mpr he
  have point (j : ℕ) (hj : j ∈ I) :
      |Complex.arg (1 - z * (u j : ℂ)) + (if 1 / 2 < u j then Real.pi else 0)| ≤
        Real.sqrt ε / 2 * u j := by
    let w := 1 - z * (u j : ℂ)
    have h₁ : w.re = 1 - 2 * u j := by simp [w, z]
    have h₂ : w.im = -(ε * u j) := by simp [w, z]
    obtain ⟨hj0, hd⟩ := hu j hj
    have hl : 2 * Real.sqrt ε < |w.re| := by
      rw [h₁, show 1 - 2 * u j = (-2) * (u j - 1/2) by ring, abs_mul]
      norm_num
      linarith
    have hpos : 0 < |w.re| := by linarith
    have hneg : w.re < 0 ↔ 1 / 2 < u j := by rw [h₁]; constructor <;> intro <;> linarith
    have him : w.re < 0 → w.im < 0 := by
      intro h
      rw [h₂]
      exact neg_neg_of_pos (mul_pos he (by linarith [hneg.mp h]))
    change |w.arg + _| ≤ _
    simp only [← hneg, arg4eq w (abs_pos.mp hpos) him]
    refine Real.abs_arctan_le_abs.trans ?_
    rw [abs_div, h₂, abs_neg, abs_of_nonneg (mul_nonneg he.le hj0), div_le_iff₀ hpos]
    calc
      _ = Real.sqrt ε / 2 * u j * (2 * Real.sqrt ε) := by
        nlinarith [congrArg (fun x => x * u j) (Real.sq_sqrt he.le)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl.le (by positivity)
  have hpi : Real.pi * ((I.filter (fun j => 1 / 2 < u j)).card : ℝ) =
      ∑ j ∈ I, if 1 / 2 < u j then Real.pi else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hpi, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum point).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) hs
