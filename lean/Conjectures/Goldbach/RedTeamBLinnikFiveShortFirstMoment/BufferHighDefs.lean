import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! A translated periodic comparison weight for the buffer in Five.Line. -/
noncomputable section
namespace Five.Line
open Finset
open scoped BigOperators
open LinnikK3Outside.SteppedVariance (model)

def modelAvg {T : ℕ} [NeZero T] (M E : ℕ) (I : Finset ℕ) (r : ℕ → ℕ)
    (v : ℕ → ZMod T) (t : ZMod T) : ℝ :=
  𝔼 i ∈ I, model E (r i + M*(t+v i).val)

end Five.Line
