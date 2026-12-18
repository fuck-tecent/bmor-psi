import Conjectures.Cuts.Refute20a9f61063251284452456cd.PrimeDefs

noncomputable section
namespace Shift20

def tiltFactor (P : ℕ) (h : ℝ) : ℝ :=
  ∏ p ∈ ((Finset.range (P+1)).filter Nat.Prime),
    (1 + (1 + 2 * Real.cos (h * Real.log p)) / (p : ℝ))

def TiltGap : Prop :=
  ∃ P : ℕ, (0:ℝ) < (∫ h in Set.Icc (-(1/20:ℝ)) (1/20), tiltFactor P h) -
    1000 * ((∫ h in Set.Icc (-7:ℝ) 7, tiltFactor P h) -
      (∫ h in Set.Icc (-(1/20:ℝ)) (1/20), tiltFactor P h))

end Shift20
