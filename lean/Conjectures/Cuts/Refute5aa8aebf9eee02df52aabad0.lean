import Mathlib

theorem Conjectures.Cuts.Refute5aa8aebf9eee02df52aabad0 : ¬ (∀ (K : Type) [Field K] [CharP K 2] (F : Polynomial K), (∃! p : Polynomial K × Polynomial K, F = p.1 ^ 2 + Polynomial.X * p.2 ^ 2) ∧ (∀ (F₀ F₁ : Polynomial K), Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) → IsCoprime F₀ F₁)) := by
  intro h
  obtain ⟨⟨A, B⟩, hAB⟩ :=
    (h (RatFunc (ZMod 2)) (Polynomial.C (RatFunc.X : RatFunc (ZMod 2)))).1.exists
  have hs : (RatFunc.X : RatFunc (ZMod 2)) = (A.eval 0) ^ 2 := by
    simpa only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero] using
      congrArg (Polynomial.eval (0 : RatFunc (ZMod 2))) hAB
  have hne : A.eval 0 ≠ 0 := by
    intro hz
    have hx : (RatFunc.X : RatFunc (ZMod 2)) = 0 := by simpa [hz] using hs
    exact RatFunc.X_ne_zero (K := ZMod 2) hx
  have hd := congrArg (fun y : RatFunc (ZMod 2) => RatFunc.intDegree y) hs
  change RatFunc.intDegree (RatFunc.X : RatFunc (ZMod 2)) = RatFunc.intDegree ((A.eval 0) ^ 2) at hd
  rw [RatFunc.intDegree_X, pow_two, RatFunc.intDegree_mul hne hne] at hd
  omega
