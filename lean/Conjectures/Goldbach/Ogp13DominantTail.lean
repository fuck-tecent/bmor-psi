import Mathlib
import Conjectures.Goldbach.Ogp13DominantTail.OgAlgorithm

theorem Conjectures.Goldbach.Ogp13DominantTail : (by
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
    (alg (P,l,r,d,c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n)) := by
  obtain ⟨alg, halg, h⟩ := OG.algorithm
  refine ⟨alg, halg, ?_⟩
  intro P l r d c v α u
  dsimp only
  intro hp ha huniq hd hk hv hinit hrec hpr
  exact h P l r d c v α u hp ha huniq hd hk hv ⟨hinit,hrec⟩ hpr
