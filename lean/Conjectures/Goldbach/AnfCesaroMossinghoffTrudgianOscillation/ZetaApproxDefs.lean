import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
The integer weights for the Chebyshev acceleration of Dirichlet's eta function.
The method is due to Peter Borwein, *An efficient algorithm for the Riemann zeta function*.
The recurrence computes the coefficients of Tₙ(1+2X) together with their running sums.
-/

namespace CesOsc.ZetaApprox

def coeffPrefix (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := coeffPrefix n k
    let c := p.1 * (2 * (n - k) * (n + k)) / ((k + 1) * (2 * k + 1))
    (c, p.2 + c)

def coeff (n k : ℕ) : ℕ := (coeffPrefix n k).1

def denom (n : ℕ) : ℕ := (coeffPrefix n n).2

def weight (n j : ℕ) : ℕ := denom n - (coeffPrefix n j).2

def sweight (n j : ℕ) : ℤ := (-1 : ℤ) ^ j * (weight n j : ℤ)

noncomputable def eta (s : ℂ) : ℂ := (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s

noncomputable def approx (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (sweight n j : ℂ) * ((j : ℂ) + 1) ^ (-s)

end CesOsc.ZetaApprox
