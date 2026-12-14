import Conjectures.Tfc.Tf153.Base
open TF153Prior TF153Prior.TfcTf000 MeasureTheory Filter Topology
noncomputable section
namespace Gap153
def pairD (f : Profile 3) : ℝ := ∫ x, f x * SmallSetInteraction.densityPotential 3 1 f x
def BubbleOpt : Prop := ∀ (a : X) (b c : ℝ), 0 < b → 0 < c →
    MemLp (bubble a b c) (ENNReal.ofReal ((3:ℝ)/2)) volume ∧
    pairD (bubble a b c) = C * (nr (bubble a b c))^2
end Gap153
