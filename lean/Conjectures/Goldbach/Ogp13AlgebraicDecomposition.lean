import Mathlib
import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.OdSolve

/- Algebraic Skolem reduction. We clear denominators at every
   transition, then take the squared norm of the integer coordinates
   in the power basis. A tensor square yields a known order.
   A finite-window search recovers computable recurrence data.
   Integer zero sets use the effective Skolem–Mahler–Lech argument
   of Anon., OurGoldbachProofs/general-skolem-decidability, cb108ea1b.
   SzPeriod and SzLists adapt the reductions by lifesize. -/

theorem Conjectures.Goldbach.Ogp13AlgebraicDecomposition : (by
  classical
  exact
    let val := fun (α : ℂ) (u : List ℤ) => ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ)*α^i
    let poly := fun (u : List ℤ) => ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ)*Polynomial.X^i
    ∃ alg : List ℤ × ℕ × List (List ℤ) × List (List ℤ) → List ℕ × List (ℕ × ℕ), Computable alg ∧
    ∀ (P : List ℤ) (d : ℕ) (c v : List (List ℤ)) (α : ℂ) (u : ℕ → ℂ),
    Irreducible (poly P) → val α P = 0 → 0 < d → 0 < c.length → v.length = c.length →
    (∀ i < c.length, (d : ℂ)*u i = val α (List.getD v i [])) →
    (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ Finset.range c.length, val α (List.getD c i []) * u (n+i)) →
    let out := alg (P,d,c,v)
    (∀ p ∈ out.2, 0 < p.2) ∧ ∀ n, (u n = 0 ↔ n ∈ out.1 ∨ ∃ p ∈ out.2, ∃ j : ℕ, n = p.1+p.2*j)) := by
  exact Od13.solve
