import Mathlib

theorem Conjectures.Goldbach.OaiStepPrimeLog : (by
  classical
  exact
    LinearIndependent ℚ (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ)) → LinearIndependent ℚ ![(Real.log 2 : ℂ),(Real.log 3 : ℂ)]) := by
  intro h
  let f : Fin 2 → Nat.Primes := ![⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
      have := congrArg Subtype.val hij
      norm_num [f] at this)
  convert h.comp f hf using 1
  funext i
  fin_cases i <;> norm_num [Function.comp, f]
