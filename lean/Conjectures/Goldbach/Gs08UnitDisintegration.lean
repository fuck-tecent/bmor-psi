import Mathlib

theorem Conjectures.Goldbach.Gs08UnitDisintegration : (by
  classical
  exact
    ∀ f : ℝ → ℝ, MeasureTheory.IntegrableOn f (Set.Icc (0:ℝ) 1) → ∀ p : ℕ, 0 < p → (∫ t in (Set.Icc (0:ℝ) 1), f t) = (∑ j ∈ Finset.range p, (∫ t in (Set.Icc (0:ℝ) 1), f ((t+j)/p))) / p) := by
  intro f hf p hp
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  let a : ℕ → ℝ := fun j => (j : ℝ) / p
  have hi : ∀ j < p, IntervalIntegrable f MeasureTheory.volume (a j) (a (j+1)) := by
    intro j hj
    have hle : a j ≤ a (j+1) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) h.le
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hle]
    apply hf.mono_set
    apply Set.Icc_subset_Icc
    · exact div_nonneg (Nat.cast_nonneg _) h.le
    · exact (div_le_one h).2 (by exact_mod_cast Nat.succ_le_of_lt hj)
  have hs := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show a 0 = 0 by simp [a], show a p = 1 by exact div_self h.ne'] at hs
  have hu (g : ℝ → ℝ) :
      (∫ t in Set.Icc (0:ℝ) 1, g t) = ∫ t in (0:ℝ)..1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hu f, ← hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [hu, intervalIntegral.integral_comp_add_right (fun x => f (x / p)),
    intervalIntegral.integral_comp_div f h.ne', smul_eq_mul, mul_div_cancel_left₀ _ h.ne']
  simp [a, add_comm]
