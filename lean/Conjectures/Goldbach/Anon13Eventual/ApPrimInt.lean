import Conjectures.Goldbach.Anon13Eventual.ApQDefs

namespace AP.Q
open Encodable

private theorem code_nat (n : ℕ) : encode (Int.ofNat n) = 2*n := rfl

private theorem code_neg (n : ℕ) : encode (Int.negSucc n) = 2*n + 1 := rfl

theorem pr_zcast : Primrec (fun n : ℕ => (n : ℤ)) :=
  Primrec.encode_iff.mp Primrec.nat_double

private theorem pr_pos : Primrec (fun a : ℤ => a.toNat) := by
  have h : Primrec (fun a : ℤ => if encode a % 2 = 0 then encode a / 2 else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0))
      (Primrec.nat_div.comp Primrec.encode (.const 2)) (.const 0)
  refine h.of_eq ?_
  rintro (n | n)
  · rw [code_nat, ite_eq_left (by omega), show Int.ofNat n = (n : ℤ) from rfl]
    omega
  · rw [code_neg, ite_eq_right (by omega)]
    omega

private theorem pr_neg : Primrec (fun a : ℤ => (-a).toNat) := by
  have h : Primrec (fun a : ℤ => if encode a % 2 = 0 then 0 else encode a / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (.const 2)) (.const 0))
      (.const 0) (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (.const 2)))
  refine h.of_eq ?_
  rintro (n | n)
  · rw [code_nat, ite_eq_left (by omega), show Int.ofNat n = (n : ℤ) from rfl]
    omega
  · rw [code_neg, ite_eq_right (by omega)]
    omega

private theorem pr_diff : Primrec₂ (fun a b : ℕ => (a : ℤ) - b) := by
  have h : Primrec₂ (fun a b : ℕ => 2*(a-b) + (2*(b-a)-1)) :=
    Primrec.nat_add.comp₂ (Primrec.nat_double.comp₂ Primrec.nat_sub)
      (Primrec.nat_sub.comp₂ (Primrec.nat_double.comp₂ Primrec.nat_sub.swap) (.const 1))
  refine Primrec₂.encode_iff.mp (h.of_eq ?_)
  intro a b
  cases e : (a : ℤ) - b with
  | ofNat n =>
    rw [code_nat]
    change (a : ℤ) - b = (n : ℤ) at e
    omega
  | negSucc n => rw [code_neg]; omega

theorem pr_zneg : Primrec (fun x : ℤ => -x) :=
  (pr_diff.comp pr_neg pr_pos).of_eq fun x => by omega

theorem pr_zadd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun a b : ℤ =>
      ((a.toNat + b.toNat : ℕ) : ℤ) - ((-a).toNat + (-b).toNat : ℕ)) :=
    pr_diff.comp₂ (Primrec.nat_add.comp₂ (pr_pos.comp₂ .left) (pr_pos.comp₂ .right))
      (Primrec.nat_add.comp₂ (pr_neg.comp₂ .left) (pr_neg.comp₂ .right))
  exact h.of_eq fun a b => by omega

theorem pr_zsub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (pr_zadd.comp₂ .left (pr_zneg.comp₂ .right)).of_eq fun _ _ => (sub_eq_add_neg _ _).symm

private theorem decomp (a : ℤ) : (a.toNat : ℤ) - (-a).toNat = a := by omega

private theorem pr_nmulz : Primrec₂ (fun n : ℕ => fun a : ℤ => (n : ℤ) * a) := by
  have h : Primrec₂ (fun n : ℕ => fun a : ℤ =>
      ((n * a.toNat : ℕ) : ℤ) - ((n * (-a).toNat : ℕ) : ℤ)) :=
    pr_diff.comp₂ (Primrec.nat_mul.comp₂ .left (pr_pos.comp₂ .right))
      (Primrec.nat_mul.comp₂ .left (pr_neg.comp₂ .right))
  exact h.of_eq fun n a => by rw [Int.natCast_mul, Int.natCast_mul, ← mul_sub, decomp]

theorem pr_zmul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  (pr_zsub.comp₂ (pr_nmulz.comp₂ (pr_pos.comp₂ .left) .right)
    (pr_nmulz.comp₂ (pr_neg.comp₂ .left) .right)).of_eq fun a b => by
      rw [← sub_mul, decomp]

theorem pr_zlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  have h : PrimrecRel (fun a b : ℤ => 0 < (b-a).toNat) :=
    Primrec.nat_lt.comp₂ (.const 0) (pr_pos.comp₂ pr_zsub.swap)
  exact h.of_eq fun a b => by omega

end AP.Q
