import Mathlib

/-!
Named definitions for Theorem 1.1 of Gou, Wang, Xu (arXiv 2611.18825v1).
Every definition in this file is, after unfolding, the corresponding `let` of the frozen statement.
-/

namespace GouB2

noncomputable section

/-- The twin prime constant: product over odd primes of `1 - 1/(p-1)^2`. -/
def C0 : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The Goldbach singular series (for even `N`). -/
def SS (N : ℕ) : ℝ :=
  2 * C0 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Zeta with the Euler factors at primes dividing `q` removed, paper Section 2.1. -/
def zetaQ (q : ℕ) (s : ℂ) : ℂ := riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))

/-- The arithmetic factor `A_q(a,b;c,d)`, paper (2.1). -/
def Aq (q : ℕ) (a b c d : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1

/-- The kernel `Z_q(a,b;c,d)`, paper (2.2). -/
def Zq (q : ℕ) (a b c d : ℂ) : ℂ :=
  zetaQ q (a + b) * zetaQ q (c + d) / (zetaQ q (a + d) * zetaQ q (b + c)) * Aq q a b c d

/-- Primitive Dirichlet characters modulo `q`. -/
def prim (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

/-- Number of primitive characters of parity `e`. -/
def Me (q : ℕ) [NeZero q] (e : ℕ) : ℕ := by
  classical
  exact ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card

/-- The functional-equation factor `X_{q,e}(s)`, paper Section 3. -/
def Xqe (q e : ℕ) (s : ℂ) : ℂ :=
  ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)

/-- `H_q(a,b)`: sum over primitive characters of the products of functional-equation factors. -/
def Hq (q : ℕ) [NeZero q] (a b : ℂ) : ℂ :=
  (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b

/-- The combined main term `M_q(a,b;s,t)` as written (junk value on `a+b=1`). -/
def raw (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t

/-- The range of Hypothesis 1.1. -/
def box (q : ℕ) (η : ℝ) (a b s t : ℂ) : Prop :=
  a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
    max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))

/-- `V` is the value of the main term, continued across `a+b=1`. -/
def Mlim (q : ℕ) [NeZero q] (a b s t V : ℂ) : Prop := by
  classical
  exact if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
    (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t

/-- The untwisted ratios sum over primitive characters. -/
def Rsum (q : ℕ) [NeZero q] (a b s t : ℂ) : ℂ :=
  ∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
    (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)

/-- Hypothesis 1.1, `RC(ω)`. -/
def RC (ω : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
        Mlim q a b s t V ∧
        ‖Rsum q a b s t - V‖ ≤
          C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B

/-- GRH for all Dirichlet L-functions, as in the frozen statement. -/
def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ), 0 < z.re → z.re < 1 →
    DirichletCharacter.LFunction χ z = 0 → z.re = 1 / 2

/-- The Goldbach sum with von Mangoldt weights. -/
def gsum (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1),
    (ArithmeticFunction.vonMangoldt m : ℝ) * (ArithmeticFunction.vonMangoldt (N - m) : ℝ)

end

end GouB2
