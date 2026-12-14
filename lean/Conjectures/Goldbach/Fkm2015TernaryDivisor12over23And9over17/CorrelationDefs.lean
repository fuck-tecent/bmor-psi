import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauFourier

/-! The unnormalized binary Kloosterman sum and its projective correlation. -/
noncomputable section
open scoped ComplexConjugate
namespace Dwork.FKM

def kl {p : ℕ} [Fact p.Prime] (a : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ, Dwork.Tau.phase ((x : ZMod p) + a / (x : ZMod p))

def CorrBound : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ) [Fact p.Prime] (a b c d : ZMod p),
    a*d - b*c ≠ 0 → (c ≠ 0 ∨ b ≠ 0 ∨ a ≠ d) →
    ‖∑ x : ZMod p, if c*x+d = 0 then 0 else kl x * conj (kl ((a*x+b)/(c*x+d)))‖ ≤
      C * p * Real.sqrt p

end Dwork.FKM
