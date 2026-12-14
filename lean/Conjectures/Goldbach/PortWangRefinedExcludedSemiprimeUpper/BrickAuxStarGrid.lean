import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadFee

/- BrickAuxStarGrid -/
section

/-! Variable mesh for the short odd prefixes, following Wang2.Tail.Quad. -/
noncomputable section
namespace EXBrick.Star

structure Grid (lo : ℕ → ℕ) (n : ℕ) : Prop where
  first : lo 0 = 37940
  last : lo n = 198290
  mono : Monotone lo

def mem (lo : ℕ → ℕ) (i : ℕ) (a : ℝ) : Prop :=
  (lo i : ℝ)/10^6 ≤ a ∧ a ≤ (lo (i+1) : ℝ)/10^6

def wt (lo : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((lo (i+1) : ℝ) - lo i) / lo i + 1/10^10

def Tri.fail (a b t : ℝ) : Prop :=
  a ≤ 0.19829 ∧ b ≤ a ∧ t ≤ b ∧ 0.03794 ≤ t ∧
    0 ≤ 0.5949-a-b-3*t ∧ 0.5949-a-b-3*t < 1.5*t-0.05691 ∧
    ¬ Fits (t ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℝ)) t

def Five.fail (a b c d t : ℝ) : Prop :=
  a ≤ 0.19829 ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ t ≤ d ∧ 0.03794 ≤ t ∧
    0 ≤ 0.5949-a-b-c-d-3*t ∧ 0.5949-a-b-c-d-3*t < 1.5*t-0.05691 ∧
    ¬ Fits (t ::ₘ a ::ₘ b ::ₘ c ::ₘ d ::ₘ (0 : Multiset ℝ)) t

end EXBrick.Star
end

end
