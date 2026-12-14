import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeSelbergDelange.JointDickman.SquarefreeSelbergDelange

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SquarefreeSelbergDelange.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeSelbergDelange :
    (by
  classical
  exact
    ∀ z : ℝ, 0 < z → z < 1 →
      ∃ c : ℕ → ℝ,
        c 0 = (∏' p : Nat.Primes,
          (1 + z / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ z) / Real.Gamma z ∧ 0 < c 0 ∧
        ∀ H : ℕ, Asymptotics.IsBigO Filter.atTop
          (fun x : ℝ =>
            (Finset.Ioc 0 ⌊x⌋₊).sum
              (fun n => if Squarefree n then z ^ ArithmeticFunction.cardFactors n else 0) -
            x * (Finset.range (H + 1)).sum (fun j => c j * (Real.log x) ^ (z - 1 - j)))
          (fun x : ℝ => x * (Real.log x) ^ (z - 2 - H))) := by
  intro z hz hz1
  exact OAI.JointDickman.squarefreeSummatory_expansion hz hz1
