import Mathlib
import Conjectures.Goldbach.Ogp13DominantGlobal.DgEnd
import Conjectures.Goldbach.Anon13Positive.Bridge
import Conjectures.Goldbach.Anon13Positive.Search
import Conjectures.Goldbach.Anon13Positive.ModelBound

/- Effective global positivity, after the manuscript of Anon. and the verified work
of gfhdhytghd (193d5ccee) and quietsmile (40d7b1e70). DgGate and DgBuild adapt
the elimination tests of Ogp13DominantTail. Each progression receives an algebraic
height certificate, a gap for the lower frequencies and a bound on the coefficients.
The quantitative power estimate and a finite real decision then suffice. -/

theorem Conjectures.Goldbach.Ogp13DominantGlobal : (by
  classical
  exact
    let val := fun (α : ℂ) (u : List ℤ) => ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ)*α^i
    let poly := fun (u : List ℤ) => ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ)*Polynomial.X^i
    ∃ alg : List ℤ × ℤ × ℤ × ℕ × List (List ℤ) × List (List ℤ) → Bool, Computable alg ∧
    ∀ (P : List ℤ) (l r : ℤ) (d : ℕ) (c v : List (List ℤ)) (α : ℝ) (u : ℕ → ℝ),
    let root := fun x : ℝ => val x P = 0 ∧ l < x*d ∧ x*d < r
    Irreducible (poly P) → root α → (∀ x, root x → x = α) → 0 < d → 0 < c.length → v.length = c.length →
    (∀ i < c.length, (d : ℂ)*u i = val α (List.getD v i [])) →
    (∀ n, (d : ℂ)*u (n+c.length) = ∑ i ∈ Finset.range c.length, val α (List.getD c i []) * u (n+i)) →
    (∃ m : ℕ, 0 < m ∧ ∀ b < m, ∃ (S : Finset ℂ) (Q : ℂ → Polynomial ℂ),
      (∀ x ∈ S, x ≠ 0 ∧ Q x ≠ 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j : ℕ, 0 < j → x^j ≠ y^j) ∧
      (∀ x ∈ S, (∀ y ∈ S, ‖y‖ ≤ ‖x‖) → (Q x).natDegree = 0) ∧
      ∃ N : ℕ, ∀ n ≥ N, (u (m*n+b) : ℂ) = ∑ x ∈ S, (Q x).eval (n : ℂ)*x^n) →
    (alg (P,l,r,d,c,v) = true ↔ ∀ n, 0 ≤ u n)) := by
  exact DG.solve (APos.powerEstimate (APos.estimate (@APos.modelBound)))
