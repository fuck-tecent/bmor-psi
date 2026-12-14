import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.ScoreSplit
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.ScoreGood

namespace PreGcd

open Finset Filter

theorem score_bound : ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ, Suitable W →
    ∀ᶠ X : ℕ in Filter.atTop, (∑ t ∈ times W X, score (target W t)) ≤
      C * ((X:ℝ)^2 * Real.sqrt X) +
      (∑ d ∈ unitsTo W X.sqrt, (d:ℝ) * (low X W d).card) +
      2 * (∑ v ∈ unitsTo W X.sqrt, ∑ u ∈ unitsTo W (v-1),
        ((X:ℝ)/v) * (high X W u v).card) := by
  obtain ⟨C,hC,h⟩ := score_good
  refine ⟨C,hC,fun W hW => ?_⟩
  filter_upwards [h W hW, eventually_ge_atTop (W^16)] with X he hX
  exact (he.trans (add_le_add le_rfl (good_score_split hW hX))).trans_eq
    (add_assoc _ _ _).symm

end PreGcd
