import Conjectures.Goldbach.Anon13Eventual.ApQDefs

/-! Primitive recursive natural number operations used by the coefficient algorithms. -/
namespace AP.Q

theorem pr_add : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add

theorem pr_sub : Primrec₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub

theorem pr_mul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul

theorem pr_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem pr_fact : Primrec Nat.factorial := by
  have hs : Primrec₂ fun n m : ℕ => (n+1)*m :=
    pr_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd
  refine (Primrec.nat_rec₁ 1 hs).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => (n+1)*x) ih

theorem pr_lt : PrimrecRel ((· < ·) : ℕ → ℕ → Prop) := Primrec.nat_lt

theorem pr_le : PrimrecRel ((· ≤ ·) : ℕ → ℕ → Prop) := Primrec.nat_le

theorem pr_div : Primrec₂ ((· / ·) : ℕ → ℕ → ℕ) := Primrec.nat_div

theorem pr_mod : Primrec₂ ((· % ·) : ℕ → ℕ → ℕ) := Primrec.nat_mod

theorem pr_max : Primrec₂ (max : ℕ → ℕ → ℕ) := Primrec.nat_max

end AP.Q
