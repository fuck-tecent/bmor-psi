import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeDefs

/-! Representatives of a translated endpoint and their injectivity. -/

noncomputable section
open GBLin GBLin.Fiber
namespace Five.Line

def arg (Q T : ℕ) [NeZero T] (x : ZMod Q) (e : ℕ) (t : ZMod T) : ℕ :=
  site Q x e + 2*Q*(t + offset Q T x e).val

theorem arg_inj {Q T : ℕ} [NeZero Q] [NeZero T] (x : ZMod Q) (e : ℕ) :
    Function.Injective (arg Q T x e) := by
  intro t u h
  apply add_right_cancel (b := offset Q T x e)
  exact ZMod.val_injective T (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos Nat.zero_lt_two (NeZero.pos Q))
    (Nat.add_left_cancel h))

theorem arg_lt {Q T : ℕ} [NeZero Q] [NeZero T] (_ho : Odd Q)
    (x : ZMod Q) (e : ℕ) (t : ZMod T) : arg Q T x e t < 2*Q*T := by
  have hr : site Q x e < 2*Q := rep_lt _
  have ht := Nat.mul_le_mul_left (2*Q) (show (t + offset Q T x e).val + 1 ≤ T
    from ZMod.val_lt _)
  rw [Nat.mul_add,mul_one] at ht
  unfold arg
  omega

end Five.Line
