import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveDefs

/-! Normal monomials and admissible parameter data for positive-coordinate division. -/

noncomputable section
namespace Dwork.FKM

def S0 (_ : Idx) : Prop := True
def S1 (v : Idx) : Prop := S0 v ∧ v 0 < 1
def S2 (v : Idx) : Prop := S1 v ∧ v 1 < 1
def S3 (v : Idx) : Prop := S2 v ∧ v 2 < 1
def S4 (v : Idx) : Prop := S3 v ∧ v 3 < 2
def S5 (large : Bool) (v : Idx) : Prop := S4 v ∧ v 4 < (if large then 2 else 1)
def S6 (large : Bool) (v : Idx) : Prop := S5 large v ∧ v 5 < (if large then 2 else 3)

def rad (p : ℕ) : ℝ := (p:ℝ)^(1/6:ℝ)

variable {p : ℕ} [Fact p.Prime] {τ : Type}

structure Params (large : Bool) (T : τ → ℂ_[p]) where
  a : τ → ℂ_[p]
  b : τ → ℂ_[p]
  l : τ → ℂ_[p]
  ap : ∃ F : Polynomial ℂ_[p], ∀ t, a t = F.eval (T t)
  bp : ∃ F : Polynomial ℂ_[p], ∀ t, b t = F.eval (T t)
  lp : ∃ F : Polynomial ℂ_[p], ∀ t, l t = F.eval (T t)
  ha : ∀ t, ‖a t‖ ≤ rad p ^ 2
  hb : ∀ t, ‖b t‖ ≤ rad p ^ 2
  hl : ∀ t, ‖l t‖ ≤ rad p ^ 2
  small : large = false → ∀ t, b t = 1
  big : large = true → ∃ c : ℂ_[p], ‖c‖ = 1 ∧ ‖1-c‖ = 1 ∧ ∀ t, l t = c

def ex (e : Bool) : EndW p := (dworkGamma p)⁻¹ • dxe e
def ey (large e : Bool) : EndW p := (dworkGamma p)⁻¹ • dye large e
def ez : EndW p := (dworkGamma p)⁻¹ • dz

end Dwork.FKM
