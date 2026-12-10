import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FouvryIwaniecRange
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ShortRankSaving

theorem Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426 : (letI := Classical.propDecidable;
∀ c : ℝ, 1 < c → c < (2817 : ℝ) / 2426 →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |((((Finset.Icc 2 ⌊x⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧
                ∃ n ∈ Finset.Icc 2 ⌊x⌋₊, ⌊(n : ℝ) ^ c⌋₊ = p)).card : ℝ)) -
         ((x ^ ((1 : ℝ) / c)) / Real.log x)| ≤
          ε * ((x ^ ((1 : ℝ) / c)) / Real.log x)) := by
  apply RivatSargos2001.frozen_of_short_free_cells
  intro g hg hg'
  obtain ⟨η, hη, ha, hgap⟩ := RivatSargos2001.hb_choose_free_margin hg
  exact ⟨η, hη, ha, hgap, RivatSargos2001.hb_short_typeI_cells_saving hg hg'.le hη⟩
