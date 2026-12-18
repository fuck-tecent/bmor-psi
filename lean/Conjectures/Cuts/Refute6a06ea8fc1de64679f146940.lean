import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Combine
import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.End

/-
Original counterexample to the prime-uniform exponent in Green 56.
Adapted statement from The Formal Conjectures Authors, Apache-2.0,
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/GreensOpenProblems/56.lean
The phase is quadratic on a short integer interval. For each derivative,
either the Fourier frequency or its scaled error can be used as an
independent coordinate. Tensor powers eliminate the prime-dependent prefactor.
-/
theorem Conjectures.Cuts.Refute6a06ea8fc1de64679f146940 : ¬ (by
  classical
  exact
    ∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (s+1) → (Fin n → ZMod p) => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(s+1)) ≤ ((((p:ℂ)^n)^(s+2))⁻¹ * ∑ x : (Fin n → ZMod p), ∑ h : Fin (s+1) → (Fin n → ZMod p), D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧ c*δ^C ≤ ‖(1/(p^n : ℂ)) * ∑ x : (Fin n → ZMod p), f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  exact GU.finish GU.bound GU.u3 GU.corr
