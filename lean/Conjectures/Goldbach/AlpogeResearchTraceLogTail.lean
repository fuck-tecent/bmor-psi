import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ExplicitFormula

theorem Conjectures.Goldbach.AlpogeResearchTraceLogTail : (by
  classical
  exact
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let P := (Finset.Icc (24:ℕ) X).filter Nat.Prime
    let w : ℕ → ℝ := fun p => (((Finset.range p).filter fun z => z^3 % p=(z+1) % p).card:ℝ)-1
    let L := Real.log (X:ℝ)
    ∀ t : ℝ, |t| ≤ (X:ℝ) →
     |∑ p ∈ P, if X < 2*p then w p*Real.log p*Real.cos (t*Real.log p)/(p:ℝ) else 0| *
        Real.sqrt X ≤ L^2) := by
  classical
  obtain ⟨X₀, hX₀⟩ := TraceLogTail.alpoge_research_trace_log_tail
  refine ⟨X₀, fun X hX => ?_⟩
  dsimp only
  intro t ht
  have h := hX₀ X hX t ht
  convert h using 3
  refine Finset.sum_congr (by ext p; simp) fun p _ => ?_
  split_ifs
  · congr 4
  · rfl
