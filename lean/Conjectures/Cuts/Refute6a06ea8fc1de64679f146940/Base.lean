import Mathlib
noncomputable section
namespace GU
def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
def atom {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ZMod p) : ℂ :=
  if x.val < p/4 then e ((x.val : ℝ)^2 / (2*(m:ℝ)*p)) else 0
def exampleFn (m p n : ℕ) [Fact p.Prime] (x : Fin n → ZMod p) : ℂ :=
  ∏ i, atom m (x i)
def inner (m : ℕ) {p : ℕ} [Fact p.Prime] (h b : ZMod p) : ℂ :=
  ∑ x : ZMod p, atom m (x+h) * star (atom m x) * ZMod.stdAddChar (-(b*x))
end GU
