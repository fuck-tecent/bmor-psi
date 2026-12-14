import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitCount

/-!
# Exceptional primitive splits

We apply the uniform linear forms theorem to a pair of splits and the
additional form y − x + 1. A nonzero homogeneous polynomial accounts
for pairs that escape the separation bound. Restricting to short
intervals on the logarithmic scale, polynomial interpolation bounds
the number of splits in each interval uniformly.
-/

theorem Conjectures.Goldbach.AlpogeResearchHeightExceptionCount : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let R : ℕ → ℝ := fun n => ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
    let L := Real.log (N:ℝ)
    let A := (Finset.Icc (1:ℕ) (N-1)).filter fun x => x.Coprime N
    (((A.filter fun x => R (x*(N-x)*N) ≤ (N:ℝ)).card):ℝ) ≤ (N:ℝ)^ε) := by
  classical
  intro ε hε
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1 (Goldbach.Splits.count_small hε)
  refine ⟨N₀, fun N hN _ => ?_⟩
  dsimp only
  apply h N hN
  intro x hx
  obtain ⟨hx, hrad⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx, hcop⟩ := Finset.mem_filter.mp hx
  obtain ⟨hpos, hlt⟩ := Finset.mem_Icc.mp hx
  exact ⟨hpos, by omega, hcop, hrad⟩
