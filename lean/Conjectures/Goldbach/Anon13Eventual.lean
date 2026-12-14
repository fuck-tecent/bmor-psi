import Mathlib
import Conjectures.Goldbach.Anon13Eventual.ApAlgorithm

theorem Conjectures.Goldbach.Anon13Eventual : (by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∃ alg : List ℤ × List ℤ → Bool, Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length → R c v u →
    Squarefree ((Polynomial.X : Polynomial ℚ)^c.length - ∑ i ∈ Finset.range c.length, Polynomial.C (List.getD c i 0 : ℚ) * Polynomial.X^i) →
    (alg (c,v) = true ↔ ∃ N : ℕ, ∀ n ≥ N, 0 ≤ u n)) := by
  obtain ⟨alg, halg, h⟩ := AP.algorithm
  refine ⟨alg, halg, ?_⟩
  intro c v u hc hv hu hs
  apply h c v u hc hv hu
  have hmap (l : List ℤ) : l.flatMap (fun a : ℤ => [(a : ℚ)]) =
      l.map (fun a : ℤ => (a : ℚ)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hget (x : Option ℤ) : (x.map (fun a : ℤ => (a : ℚ))).getD 0 =
      (↑(x.getD 0) : ℚ) := by
    cases x <;> simp
  change Squarefree ((Polynomial.X : Polynomial ℚ)^c.length -
    ∑ i ∈ Finset.range c.length, Polynomial.C
      ((c.flatMap fun a : ℤ => [(a : ℚ)]).getD i 0) * Polynomial.X^i) at hs
  rw [hmap] at hs
  simpa only [AP.charP, List.getD, List.getElem?_map, hget] using hs
