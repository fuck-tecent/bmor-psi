import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSepDefs

/-! Input estimates for exchanging the level with the complementary divisor. -/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom

def CoverStep (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
    ∀ ω : ℝ → ℝ, LevelCut ω → ∃ β : Beta, GoodBeta β ∧
      E M R T ≤ C * (M * R * T) ^ ε * (R + M) +
        ‖∑ r ∈ Icc 1 ⌊3 * R⌋₊, (ω ((r : ℝ) / R) : ℂ) * off M T r β β‖

def OffStep (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
    ∀ β γ : Beta, GoodBeta β → GoodBeta γ →
      ∑ r ∈ levels R, ‖off M T r β γ‖ ≤ C * (M * R * T) ^ ε * E M R T

end Dwork.Tau.Mean.Geom
