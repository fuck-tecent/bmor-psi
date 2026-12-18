import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part080

theorem Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a :
    ¬ (open Filter Asymptotics in
open scoped ArithmeticFunction.sigma in
let S (x : ℝ) : ℝ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun (a, b) ↦
      a + b ≤ x ∧ σ 1 a + σ 1 b = σ 1 (a + b)).card;
∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ ↦ c * x)) := by
  exact Jsp000881.erdos_1061
