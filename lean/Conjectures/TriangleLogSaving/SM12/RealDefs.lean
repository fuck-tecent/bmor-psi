import Conjectures.TriangleLogSaving.SM12.Defs
import Conjectures.TriangleLogSaving.SM23

noncomputable section

namespace Mesh12

def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

def F (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)

def Y (G : ℂ → ℂ) (K : ℕ) (x : Fin (K+1) → ℝ) (z : ℂ) : ℂ :=
  SM23.Rr K z + Complex.exp (Complex.I*SM23.th G z)*F K x z +
    Complex.exp (-Complex.I*SM23.th G z)*star (F K x (star z))

end Mesh12
