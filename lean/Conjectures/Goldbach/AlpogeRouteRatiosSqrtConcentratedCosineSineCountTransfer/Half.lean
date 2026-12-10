import Mathlib
namespace CountTransfer
noncomputable def hc (H : ℝ → ℂ) (t : ℝ) := (H t + H (-t))/2
noncomputable def hs (H : ℝ → ℂ) (t : ℝ) := (H t - H (-t))/(2*Complex.I)
noncomputable def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

theorem hc_abs (H : ℝ → ℂ) (t : ℝ) : hc H |t| = hc H t := by
  rcases le_total 0 t with ht | ht
  · simp [hc, abs_of_nonneg ht]
  · simp [hc, abs_of_nonpos ht, add_comm]

theorem hs_abs (H : ℝ → ℂ) (t : ℝ) : (sgn t : ℂ) * hs H |t| = hs H t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [sgn, ht, not_lt.mpr (le_of_lt ht), hs, abs_of_neg ht]
    ring
  · subst t; simp [sgn, hs]
  · simp [sgn, ht, hs, abs_of_pos ht]

private theorem avg_bound (a b : ℂ) (c : ℝ) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    ‖(a+b)/2‖ ≤ c := by
  rw [norm_div]
  norm_num
  have := norm_add_le a b
  linarith
private theorem diff_bound (a b : ℂ) (c : ℝ) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) :
    ‖(a-b)/(2*Complex.I)‖ ≤ c := by
  rw [norm_div, norm_mul]
  norm_num
  have := norm_sub_le a b
  linarith

theorem half_bounds (H : ℝ → ℂ) (cap rate : ℝ → ℝ) (hf : ContDiff ℝ 1 H)
    (h : ∀ t, ‖H t‖ ≤ cap t ∧ ‖deriv H t‖ ≤ rate t)
    (he : ∀ t, cap (-t) = cap t) (he' : ∀ t, rate (-t) = rate t) :
    (ContDiff ℝ 1 (hc H) ∧ (∀ t, ‖hc H t‖ ≤ cap t) ∧
      (∀ t, ‖deriv (hc H) t‖ ≤ rate t)) ∧
    (ContDiff ℝ 1 (hs H) ∧ (∀ t, ‖hs H t‖ ≤ cap t) ∧
      (∀ t, ‖deriv (hs H) t‖ ≤ rate t)) := by
  have hd : Differentiable ℝ H := hf.differentiable (by norm_num)
  have hn : ContDiff ℝ 1 (fun t : ℝ => H (-t)) := hf.comp contDiff_neg
  have dh (t : ℝ) : HasDerivAt (fun x => H (-x)) (-deriv H (-t)) t := by
    convert (hd (-t)).hasDerivAt.scomp t (hasDerivAt_neg' (x := t)) using 1 <;> first | rfl | simp
  constructor
  · refine ⟨(hf.add hn).div_const 2, ?_, ?_⟩
    · intro t
      exact avg_bound _ _ _ (h t).1 (by simpa [he] using (h (-t)).1)
    · intro t
      have de := (((hd t).hasDerivAt.add (dh t)).div_const 2).deriv
      change ‖deriv (fun x => (H x + H (-x))/2) t‖ ≤ rate t
      simp only [Pi.add_apply, Pi.sub_apply] at de
      rw [de]
      exact avg_bound _ _ _ (h t).2 (by simpa only [norm_neg, he'] using (h (-t)).2)
  · refine ⟨(hf.sub hn).div_const (2*Complex.I), ?_, ?_⟩
    · intro t
      exact diff_bound _ _ _ (h t).1 (by simpa [he] using (h (-t)).1)
    · intro t
      have de := (((hd t).hasDerivAt.sub (dh t)).div_const (2*Complex.I)).deriv
      change ‖deriv (fun x => (H x - H (-x))/(2*Complex.I)) t‖ ≤ rate t
      simp only [Pi.add_apply, Pi.sub_apply] at de
      rw [de]
      exact diff_bound _ _ _ (h t).2 (by simpa only [norm_neg, he'] using (h (-t)).2)
end CountTransfer
