import Mathlib

/- Arithmetic adapted from the Anon13Eventual helpers of gfhdhytghd, 197f7e934. -/
namespace AP.Q
open Polynomial

abbrev Env := ℕ → ℝ
abbrev MP := List (ℤ × List ℕ)
abbrev UP := List (MP × ℕ)
abbrev Clause := List (MP × ℤ)
abbrev Cond := List Clause
abbrev Path (α : Type) := List (Clause × α)
abbrev Tests := List (UP × ℤ)

noncomputable def sg (x : ℝ) : ℤ := if x = 0 then 0 else if 0 < x then 1 else -1

noncomputable def ev (e : Env) (p : MP) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map e).prod).sum

noncomputable def uv (e : Env) (p : UP) : Polynomial ℝ :=
  (p.map fun t => C (ev e t.1) * X ^ t.2).sum

def Holds (e : Env) (c : Clause) : Prop := ∀ t ∈ c, sg (ev e t.1) = t.2
def Sat (e : Env) (l : Cond) : Prop := ∃ c ∈ l, Holds e c
def Fits (e : Env) (ts : Tests) (x : ℝ) : Prop :=
  ∀ t ∈ ts, sg ((uv e t.1).eval x) = t.2

def Out {α : Type} (e : Env) (p : Path α) (a : α) : Prop :=
  ∃ c : Clause, (c, a) ∈ p ∧ Holds e c
def Exact {α : Type} (e : Env) (p : Path α) (a : α) : Prop :=
  ∀ b, Out e p b ↔ b = a

def pureP {α : Type} (a : α) : Path α := [([],a)]
def bindP {α β : Type} (p : Path α) (f : α → Path β) : Path β :=
  p.flatMap fun t => (f t.2).map fun u => (t.1 ++ u.1, u.2)
def readP (p : MP) : Path ℤ := [([(p,0)],0), ([(p,1)],1), ([(p,-1)],-1)]

def oneM : MP := [(1, [])]
def oneU : UP := [(oneM,0)]

noncomputable def infSign (p : Polynomial ℝ) (pos : Bool) : ℤ :=
  if pos then sg p.leadingCoeff else (-1) ^ p.natDegree * sg p.leadingCoeff

noncomputable def tq (p q : Polynomial ℝ) : ℤ :=
  2 * ∑ x ∈ p.roots.toFinset, sg (q.eval x)
end AP.Q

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
