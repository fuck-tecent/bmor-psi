import Mathlib
import Conjectures.Goldbach.Weyl1916PolynomialEquidistributionModOne

namespace Conjectures.Goldbach.Weyl1916EquidistributionPolynomialSequencesAux

theorem linsum (α : ℝ) (n : ℕ) :
    Finset.sum Finset.univ (fun j : Fin (1 + 1) =>
      (![0, α] : Fin (1 + 1) → ℝ) j * ((n : ℝ) ^ j.val)) = α * (n : ℝ) := by
  rw [Fin.sum_univ_two]
  simp

theorem filt (α a b : ℝ) (N : ℕ)
    (i1 : DecidablePred (fun n : ℕ =>
      a ≤ Int.fract (α * (n : ℝ)) ∧ Int.fract (α * (n : ℝ)) ≤ b))
    (i2 : DecidablePred (fun n : ℕ =>
      let val : ℝ := Finset.sum Finset.univ (fun j : Fin (1 + 1) =>
        (![0, α] : Fin (1 + 1) → ℝ) j * ((n : ℝ) ^ j.val))
      a ≤ Int.fract val ∧ Int.fract val ≤ b)) :
    @Finset.filter ℕ (fun n : ℕ =>
      a ≤ Int.fract (α * (n : ℝ)) ∧ Int.fract (α * (n : ℝ)) ≤ b) i1 (Finset.Icc 1 N) =
    @Finset.filter ℕ (fun n : ℕ =>
      let val : ℝ := Finset.sum Finset.univ (fun j : Fin (1 + 1) =>
        (![0, α] : Fin (1 + 1) → ℝ) j * ((n : ℝ) ^ j.val))
      a ≤ Int.fract val ∧ Int.fract val ≤ b) i2 (Finset.Icc 1 N) := by
  ext n
  simp only [Finset.mem_filter]
  rw [linsum α n]

theorem main (α : ℝ) (hα : Irrational α) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (ε : ℝ) (hε : ε > 0)
    (i1 : DecidablePred (fun n : ℕ =>
      a ≤ Int.fract (α * (n : ℝ)) ∧ Int.fract (α * (n : ℝ)) ≤ b)) :
    ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
    |(((@Finset.filter ℕ (fun n : ℕ =>
        a ≤ Int.fract (α * (n : ℝ)) ∧ Int.fract (α * (n : ℝ)) ≤ b) i1
        (Finset.Icc 1 N)).card : ℝ) / (N : ℝ)) - (b - a)| ≤ ε := by
  have hirr : ∃ j : Fin (1 + 1), 1 ≤ j.val ∧
      Irrational ((![0, α] : Fin (1 + 1) → ℝ) j) :=
    ⟨1, by decide, by simpa using hα⟩
  have h := Conjectures.Goldbach.Weyl1916PolynomialEquidistributionModOne 1 le_rfl
    (![0, α] : Fin (1 + 1) → ℝ) hirr a b ha hab.le hb
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp h) ε hε
  refine ⟨max N0 1, le_max_right _ _, fun N hN => ?_⟩
  have h3 := hN0 N (le_trans (le_max_left _ _) hN)
  rw [Real.dist_eq] at h3
  rw [filt α a b N i1 (fun _ => Classical.propDecidable _)]
  convert h3.le

end Conjectures.Goldbach.Weyl1916EquidistributionPolynomialSequencesAux

theorem Conjectures.Goldbach.Weyl1916EquidistributionPolynomialSequences : (letI := Classical.propDecidable;
∀ α : ℝ, Irrational α → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
  ∀ ε : ℝ, ε > 0 → ∃ N₀ : ℕ, N₀ ≥ 1 ∧ ∀ N : ℕ, N ≥ N₀ →
    |((((Finset.Icc 1 N).filter (fun n : ℕ =>
        a ≤ Int.fract (α * (n : ℝ)) ∧ Int.fract (α * (n : ℝ)) ≤ b)).card : ℝ) / (N : ℝ))
      - (b - a)| ≤ ε) := by
  intro α hα a b ha hab hb ε hε
  exact Conjectures.Goldbach.Weyl1916EquidistributionPolynomialSequencesAux.main α hα a b ha hab hb ε hε _
