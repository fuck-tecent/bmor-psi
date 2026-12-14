import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyTail

/-!
# Simultaneous radical tails

We apply the linear forms bound to many primitive splits at once.
The common height cost is shared across the family. Polynomial
interpolation in the split coordinates and independent small
translations controls the exceptional locus. This yields a uniform
count in terms of the product of the two radicals.
-/

theorem Conjectures.Goldbach.AlpogeResearchHeightPairTail : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    let A := (Finset.Icc (1:ℕ) (N-1)).filter fun x => x.Coprime N
    (((A.filter fun x => R x^3 ≤ (x:ℝ)^2 ∧ R (N-x)^3 ≤ ((N-x:ℕ):ℝ)^2).card):ℝ) ≤ (N:ℝ)^((1:ℝ)/3+ε)) := by
  classical
  intro ε hε
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1 (Goldbach.SplitFamily.pair_tail hε)
  refine ⟨N₀, fun N hN _ => ?_⟩
  dsimp only
  apply h N hN
  intro x hx
  obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hx
  exact ⟨hp, by omega, hc, hr⟩
