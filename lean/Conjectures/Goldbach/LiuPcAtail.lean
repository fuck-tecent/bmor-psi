import Mathlib

theorem Conjectures.Goldbach.LiuPcAtail : (by
  classical
  exact
    let Good := fun W : ℝ → ℂ => ContDiff ℝ ⊤ W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let P := fun (W : ℝ → ℂ) (N : ℕ) => ∑ m ∈ Finset.Icc 1 (N-1), if m.Prime ∧ (N-m).Prime then (V m:ℂ)*V (N-m)*W (m/(N:ℝ))*star (W ((N-m:ℕ)/(N:ℝ))) else 0
    ∀ W, Small W → ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n →
     ‖R W n n-P W n‖ ≤ C*Real.sqrt n*(Real.log n)^3) := by
  intro Good Small D J V R P W hW
  obtain ⟨⟨hcd, _, _⟩, hsub⟩ := hW
  have h2 : (2:ℝ) ∉ tsupport W := fun hm => by
    have := hsub hm
    norm_num [Set.mem_Ioo] at this
  have hev : W =ᶠ[nhds (2:ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp h2
  have hW0 : W = 0 := AnalyticOnNhd.eq_of_eventuallyEq (ContDiff.analyticOnNhd hcd)
    (analyticOnNhd_const (v := (0:ℂ))) hev
  refine ⟨1, one_pos, fun n hn => ?_⟩
  have hR : R W n n = 0 := by
    simp only [R, hW0, Pi.zero_apply, mul_zero, zero_mul, star_zero, Finset.sum_const_zero]
  have hP : P W n = 0 := by
    simp only [P, hW0, Pi.zero_apply, mul_zero, zero_mul, star_zero, ite_self, Finset.sum_const_zero]
  rw [hR, hP, sub_zero, norm_zero]
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  positivity
