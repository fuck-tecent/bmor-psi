import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv

theorem Conjectures.Goldbach.Gs02OriginLinearization : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      HasDerivAt F (∑ i ∈ S, A i*B i) 0) := by
  intro S A B _ _
  refine HasDerivAt.fun_sum (A := fun i t => A i * Real.tanh (B i * t))
    (A' := fun i => A i * B i) (u := S) ?_
  intro i _
  have h : HasDerivAt (fun t : ℝ => B i * t) (B i) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (B i)
  simpa [Real.tanh_eq_sinh_div_cosh] using
    (h.sinh.fun_div h.cosh (by simp)).const_mul (A i)
