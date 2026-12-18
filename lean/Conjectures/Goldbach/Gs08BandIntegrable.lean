import Mathlib

theorem Conjectures.Goldbach.Gs08BandIntegrable : (by
  classical
  exact
    let H := fun (p : ℕ) (a d t : ℝ) => ∃ z : ℤ, |(p:ℝ)*t-a-z| ≤ d; let I := fun (p : ℕ) (a d t : ℝ) => if H p a d t then (1:ℝ) else 0; ∀ (p : ℕ) (a d : ℝ), MeasureTheory.IntegrableOn (I p a d) (Set.Icc (0:ℝ) 1)) := by
  classical
  intro H I p a d
  let S := {t : ℝ | ∃ z : ℤ, |(p : ℝ) * t - a - z| ≤ d}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z =>
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  have h : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.integrableOn_const isCompact_Icc.measure_lt_top.ne
  exact h.indicator hs
