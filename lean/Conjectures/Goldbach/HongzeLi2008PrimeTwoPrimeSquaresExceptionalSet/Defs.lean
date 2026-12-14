import Mathlib

/-! Ramanujan approximation and two prime squares. -/
namespace HLi

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

def wt (m : ℕ) : ℝ := if m.Prime then Real.log (m : ℝ) else 0

def Pr (Y : ℕ) : Finset ℕ := (Icc 5 Y).filter Nat.Prime

def res (d : ℕ) : Finset ℕ := (range d).filter (fun a => Nat.Coprime a d)

def rho (d n : ℕ) : ℝ :=
  ((((res d) ×ˢ (res d)).filter
    (fun z : ℕ × ℕ => (z.1 ^ 2 + z.2 ^ 2) % d = n % d)).card : ℝ)

def mu (q : ℕ) : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ)

def term (q n : ℕ) : ℝ :=
  mu q / (q.totient : ℝ) *
    ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * (rho d n / (d.totient : ℝ) ^ 2)

def model (R m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R, mu q / (q.totient : ℝ) *
    ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * (if d ∣ m then 1 else 0)

def corr (Y n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Pr Y, ∑ b ∈ Pr Y,
    Real.log (a : ℝ) * Real.log (b : ℝ) * w (n - (a ^ 2 + b ^ 2))

def phase (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

def wave (X : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 X, (w m : ℂ) * phase (t * (m : ℝ))

end
end HLi
