import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineDefs

/-! The exponents on the three middle steps each have a fixed class and
an independent long coordinate. An edge is useful for every cyclic carry. -/
noncomputable section
open Finset Filter GBLin GBLin.Fiber
open scoped BigOperators Classical
namespace Five.Line

def middle (Q T d m : ℕ) [NeZero T] (x y : ZMod Q) (a b c : Fin d)
    (z : ZMod T) : ℝ :=
  let V := shifts T (2*Q) d m
  𝔼 i : Fin m, 𝔼 k : Fin m, 𝔼 l : Fin m, 𝔼 t : ZMod T,
    signal Q T (d*m) x t * signal Q T (d*m) y (z - V a i - V b k - V c l - t)

def Ready (Q T d m : ℕ) [NeZero T] : Prop :=
  ∀ n : ZMod Q, ∃ (x y : ZMod Q) (a b c : Fin d),
    x + y + 2^a.val + 2^b.val + 2^c.val = n ∧
    0 < Aux.active Q d x ∧ 0 < Aux.active Q d y ∧
    ∀ z : ZMod T, 0.001 ≤ middle Q T d m x y a b c z

def Fitted (Q d : ℕ) : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
    aligned d m (2*Q) T → Real.log ((2*Q*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) →
    Ready Q T d m

end Five.Line
