import Conjectures.ArxivProblems.DeanGeneral.Four
import Conjectures.ArxivProblems.DeanGeneral.PathCounterexample
import Conjectures.ArxivProblems.DeanGeneral.Six
import Conjectures.ArxivProblems.DeanGeneral.Even

/- Dean's conjecture for finite simple graphs. The modulus five case shares
   the admissible path theorem with the larger moduli. -/
theorem Conjectures.ArxivProblems.DeanGeneral : (by
  classical
  exact
    ∀ k : ℕ, 3 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], k ≤ G.minDegree → ∃ (x : V) (P : G.Walk x x), P.IsCycle ∧ k ∣ P.length) := by
  intro k hk V _ _ G _ hd
  have h : ∃ n ∈ G.cycleLengths, k ∣ n := by
    by_cases h3 : k = 3
    · subst k
      exact deanThree G hd
    by_cases h4 : k = 4
    · subst k
      exact deanFour G hd
    by_cases h5 : k = 5
    · subst k
      exact deanFive V G hd
    exact OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.dean_six_le
      deanSix deanRooted deanEven deanOdd (by omega) G hd
  obtain ⟨_, ⟨v, p, hp, rfl⟩, hlen⟩ := h
  exact ⟨v, p, hp, hlen⟩
