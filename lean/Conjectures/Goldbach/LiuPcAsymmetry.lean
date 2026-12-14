import Mathlib

theorem Conjectures.Goldbach.LiuPcAsymmetry : (by
  classical
  exact
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    ∀ W X h, (R W X h).im=0) := by
  classical
  intro V R W X h
  let f := fun m : ℕ => (ArithmeticFunction.vonMangoldt m : ℂ) *
    ArithmeticFunction.vonMangoldt (h-m) * W (m/X) * star (W ((h-m:ℕ)/X))
  change (∑ m ∈ Finset.Icc 1 (h-1), f m).im = 0
  have hc : star (∑ m ∈ Finset.Icc 1 (h-1), f m) = ∑ m ∈ Finset.Icc 1 (h-1), f m := by
    rw [star_sum]
    refine Finset.sum_nbij' (fun m => h-m) (fun m => h-m) ?_ ?_ ?_ ?_ ?_
    all_goals intro m hm; simp only [Finset.mem_Icc] at hm
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc]; omega
    · omega
    · omega
    · simp only [f, show h-(h-m) = m by omega, star_mul, star_star]
      simp only [Complex.star_def,
        Complex.conj_ofReal]
      ring
  have hi := congrArg Complex.im hc
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith
