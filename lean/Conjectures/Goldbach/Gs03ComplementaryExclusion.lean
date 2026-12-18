import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

namespace GsEx

-- Mark the second cell of the clockwise pair just before the final jump.
-- A closed walk reads one site per edge. The two bits are marker and occupancy.
-- The marker joins one of three possible pairs of states, from pre to post.
-- The walk splitting and cyclic indexing arguments adapt Gs03OddSingleVacancy.
inductive Q where
  | ua | ub | uc | ur | us | ut | qa | qb | qc | qr | qs | qt | qx
inductive M where
  | ma | mb | mc
def pre : M → Q
  | .ma => .qa
  | .mb => .qb
  | .mc => .qc
def post : M → Q
  | .ma => .ua
  | .mb => .uc
  | .mc => .ub

inductive E : Bool → Bool → Q → Q → Prop where
  | e0 : E false false .qx .qx
  | e1 : E false true .qx .qa
  | e2 : E false true .qa .qt
  | e3 : E false false .qt .qa
  | e4 : E false true .qt .qb
  | e5 : E false false .qa .qs
  | e6 : E false true .qs .qc
  | e7 : E false true .qb .qr
  | e8 : E false false .qr .qc
  | e9 : E false true .qc .qs
  | e10 : E false true .ua .qx
  | e11 : E false true .ut .ua
  | e12 : E false false .ua .ut
  | e13 : E false true .ub .ut
  | e14 : E false false .us .ua
  | e15 : E false true .uc .us
  | e16 : E false true .ur .ub
  | e17 : E false false .uc .ur
  | e18 : E false true .us .uc
  | e19 : E true true .qa .qx
  | e20 : E true false .qa .ut
  | e21 : E true true .qb .us
  | e22 : E true false .qb .ur
  | e23 : E true true .qc .ut

def go : Q → Bool → Option Q
  | .qx, false => some .qx
  | .qx, true => some .qa
  | .qa, true => some .qt
  | .qt, false => some .qa
  | .qt, true => some .qb
  | .qa, false => some .qs
  | .qs, true => some .qc
  | .qb, true => some .qr
  | .qr, false => some .qc
  | .qc, true => some .qs
  | .ua, true => some .qx
  | .ut, true => some .ua
  | .ua, false => some .ut
  | .ub, true => some .ut
  | .us, false => some .ua
  | .uc, true => some .us
  | .ur, true => some .ub
  | .uc, false => some .ur
  | .us, true => some .uc
  | _, _ => none

theorem goE {a b : Q} {i : Bool} (h : E false i a b) : go a i = some b := by
  cases h <;> rfl

theorem marked {a b : Q} {i : Bool} (h : E true i a b) :
    ∃ m : M, a = pre m ∧ E false i (post m) b := by
  cases h
  · exact ⟨.ma, rfl, .e10⟩
  · exact ⟨.ma, rfl, .e12⟩
  · exact ⟨.mb, rfl, .e15⟩
  · exact ⟨.mb, rfl, .e17⟩
  · exact ⟨.mc, rfl, .e13⟩

def every (f : Q → Bool) : Bool :=
  [.ua, .ub, .uc, .ur, .us, .ut, .qa, .qb, .qc, .qr, .qs, .qt, .qx].all f

theorem every_ok {f : Q → Bool} (h : every f = true) (q : Q) : f q = true := by
  apply List.all_eq_true.mp h q
  cases q <;> simp

-- In a pair of walks, follow the arc from one marker up to the next.
-- Weight is the number of holes minus the number of pegs.
-- A cap records an upper bound on weight plus 12 and on length plus 1.
-- Weight codes 0 and 32 mean unreachable and unrestricted respectively.
-- Length code 0 means unrestricted.
structure Cap where
  w : ℕ
  l : ℕ

def Fits (c : Cap) (w : ℤ) (n : ℕ) : Prop :=
  c.w ≠ 0 ∧ (c.w = 32 ∨ w + 12 ≤ (c.w : ℤ)) ∧ (c.l = 0 ∨ n+1 ≤ c.l)

def stepOK (i : Bool) (a b : Cap) : Bool :=
  a.w == 0 || (b.w != 0 && (b.w == 32 ||
    (a.w != 32 && (if i then a.w ≤ b.w+1 else a.w+1 ≤ b.w))) &&
    (b.l == 0 || (a.l != 0 && a.l+1 ≤ b.l)))

def wt (i : Bool) : ℤ := if i then -1 else 1

theorem step_ok {i : Bool} {a b : Cap} {w : ℤ} {n : ℕ}
    (h : stepOK i a b = true) (hw : Fits a w n) : Fits b (w + wt i) (n+1) := by
  cases i <;> simp [stepOK, Fits, wt] at * <;> omega

def check (tab : Q → Q → Cap) (a b : Q) (c : Cap) (i : Bool) : Bool :=
  match go a i, go b i with
  | some u, some v => stepOK i c (tab u v)
  | _, _ => true

def valid (m : M) (p : Q) (tab : Q → Q → Cap) : Bool :=
  (check tab (post m) p ⟨12,1⟩ false && check tab (post m) p ⟨12,1⟩ true) &&
  every (fun a => every (fun b =>
    check tab a b (tab a b) false && check tab a b (tab a b) true))

def joinOK (c d : Cap) : Bool :=
  c.w == 0 || d.w == 0 || (c.w + d.w < 24) ||
    (c.l != 0 && d.l != 0 && c.l + d.l ≤ 10)

theorem join_ok {c d : Cap} {w v : ℤ} {n k : ℕ} (h : joinOK c d = true)
    (hc : Fits c w n) (hd : Fits d v k) (hl : 9 ≤ n+k) : w+v < 0 := by
  simp [joinOK, Fits] at *
  omega

-- Each row gives a bound for every pair of end states from one fixed start.
-- The checks above verify the initial edge and closure under every common bit.
-- Only one start needs length bounds to rule out a tie on a short ring.
def rowAA : Q → Q → Cap
  | .ua, .ua => ⟨12,0⟩
  | .ut, .ut => ⟨13,0⟩
  | .qa, .qa => ⟨32,0⟩
  | .qb, .qb => ⟨32,0⟩
  | .qc, .qc => ⟨32,0⟩
  | .qr, .qr => ⟨32,0⟩
  | .qs, .qs => ⟨32,0⟩
  | .qt, .qt => ⟨32,0⟩
  | .qx, .qx => ⟨32,0⟩
  | _, _ => ⟨0,0⟩
theorem validAA : valid .ma .ua rowAA = true := by decide
def rowAB : Q → Q → Cap
  | .qa, .ua => ⟨10,0⟩
  | .qa, .qs => ⟨10,0⟩
  | .qa, .qx => ⟨10,0⟩
  | .qb, .qa => ⟨8,0⟩
  | .qb, .qs => ⟨8,0⟩
  | .qb, .qt => ⟨8,0⟩
  | .qc, .ua => ⟨10,0⟩
  | .qc, .qa => ⟨10,0⟩
  | .qc, .qb => ⟨8,0⟩
  | .qr, .qb => ⟨7,0⟩
  | .qr, .qc => ⟨7,0⟩
  | .qr, .qt => ⟨7,0⟩
  | .qs, .ut => ⟨11,0⟩
  | .qs, .qr => ⟨7,0⟩
  | .qs, .qt => ⟨9,0⟩
  | .qs, .qx => ⟨11,0⟩
  | .qt, .qa => ⟨9,0⟩
  | .qt, .qc => ⟨9,0⟩
  | .qt, .qx => ⟨9,0⟩
  | .qx, .ut => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAB : valid .ma .ub rowAB = true := by decide
def rowAC : Q → Q → Cap
  | .ua, .ub => ⟨12,0⟩
  | .ut, .ur => ⟨13,0⟩
  | .qa, .ua => ⟨12,0⟩
  | .qa, .uc => ⟨10,0⟩
  | .qa, .qs => ⟨12,0⟩
  | .qa, .qx => ⟨12,0⟩
  | .qb, .uc => ⟨8,0⟩
  | .qb, .qa => ⟨10,0⟩
  | .qb, .qs => ⟨10,0⟩
  | .qb, .qt => ⟨10,0⟩
  | .qc, .ua => ⟨12,0⟩
  | .qc, .ub => ⟨10,0⟩
  | .qc, .qa => ⟨12,0⟩
  | .qc, .qb => ⟨10,0⟩
  | .qr, .us => ⟨7,0⟩
  | .qr, .qb => ⟨9,0⟩
  | .qr, .qc => ⟨9,0⟩
  | .qr, .qt => ⟨9,0⟩
  | .qs, .ur => ⟨11,0⟩
  | .qs, .ut => ⟨13,0⟩
  | .qs, .qr => ⟨9,0⟩
  | .qs, .qt => ⟨11,0⟩
  | .qs, .qx => ⟨13,0⟩
  | .qt, .us => ⟨9,0⟩
  | .qt, .qa => ⟨11,0⟩
  | .qt, .qc => ⟨11,0⟩
  | .qt, .qx => ⟨11,0⟩
  | .qx, .ua => ⟨12,0⟩
  | .qx, .us => ⟨11,0⟩
  | .qx, .ut => ⟨13,0⟩
  | _, _ => ⟨0,0⟩
theorem validAC : valid .ma .uc rowAC = true := by decide
def rowAR : Q → Q → Cap
  | .qa, .ut => ⟨10,0⟩
  | .qb, .qx => ⟨8,0⟩
  | .qc, .qs => ⟨8,0⟩
  | .qr, .qa => ⟨7,0⟩
  | .qs, .qc => ⟨7,0⟩
  | .qt, .ua => ⟨9,0⟩
  | .qx, .ub => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAR : valid .ma .ur rowAR = true := by decide
def rowAS : Q → Q → Cap
  | .ua, .qa => ⟨12,0⟩
  | .ua, .qc => ⟨12,0⟩
  | .ua, .qx => ⟨12,0⟩
  | .ut, .ua => ⟨13,0⟩
  | .ut, .qs => ⟨13,0⟩
  | .ut, .qx => ⟨13,0⟩
  | .qa, .ub => ⟨11,0⟩
  | .qa, .ur => ⟨10,0⟩
  | .qa, .us => ⟨10,0⟩
  | .qa, .qb => ⟨10,0⟩
  | .qa, .qc => ⟨12,0⟩
  | .qa, .qt => ⟨11,0⟩
  | .qb, .ua => ⟨9,0⟩
  | .qb, .us => ⟨8,0⟩
  | .qb, .ut => ⟨8,0⟩
  | .qb, .qc => ⟨10,0⟩
  | .qb, .qr => ⟨9,0⟩
  | .qc, .ur => ⟨8,0⟩
  | .qc, .ut => ⟨8,0⟩
  | .qc, .qr => ⟨9,0⟩
  | .qc, .qt => ⟨11,0⟩
  | .qc, .qx => ⟨10,0⟩
  | .qr, .ua => ⟨7,0⟩
  | .qr, .uc => ⟨7,0⟩
  | .qr, .qs => ⟨9,0⟩
  | .qr, .qx => ⟨8,0⟩
  | .qs, .ua => ⟨11,0⟩
  | .qs, .ub => ⟨7,0⟩
  | .qs, .qa => ⟨12,0⟩
  | .qs, .qb => ⟨10,0⟩
  | .qt, .ub => ⟨9,0⟩
  | .qt, .uc => ⟨9,0⟩
  | .qt, .ut => ⟨10,0⟩
  | .qt, .qb => ⟨10,0⟩
  | .qt, .qr => ⟨9,0⟩
  | .qt, .qs => ⟨11,0⟩
  | .qx, .uc => ⟨11,0⟩
  | .qx, .ur => ⟨12,0⟩
  | .qx, .qa => ⟨12,0⟩
  | .qx, .qs => ⟨13,0⟩
  | .qx, .qt => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAS : valid .ma .us rowAS = true := by decide
def rowAT : Q → Q → Cap
  | .qa, .ua => ⟨11,0⟩
  | .qa, .qs => ⟨11,0⟩
  | .qa, .qx => ⟨11,0⟩
  | .qb, .qa => ⟨9,0⟩
  | .qb, .qs => ⟨9,0⟩
  | .qb, .qt => ⟨9,0⟩
  | .qc, .ua => ⟨11,0⟩
  | .qc, .qa => ⟨11,0⟩
  | .qc, .qb => ⟨9,0⟩
  | .qr, .qb => ⟨8,0⟩
  | .qr, .qc => ⟨8,0⟩
  | .qr, .qt => ⟨8,0⟩
  | .qs, .ut => ⟨12,0⟩
  | .qs, .qr => ⟨8,0⟩
  | .qs, .qt => ⟨10,0⟩
  | .qs, .qx => ⟨12,0⟩
  | .qt, .qa => ⟨10,0⟩
  | .qt, .qc => ⟨10,0⟩
  | .qt, .qx => ⟨10,0⟩
  | .qx, .ua => ⟨11,0⟩
  | .qx, .ut => ⟨12,0⟩
  | _, _ => ⟨0,0⟩
theorem validAT : valid .ma .ut rowAT = true := by decide
def rowAa : Q → Q → Cap
  | .ua, .qc => ⟨12,0⟩
  | .ut, .qs => ⟨13,0⟩
  | .qa, .qb => ⟨10,0⟩
  | .qa, .qc => ⟨12,0⟩
  | .qa, .qt => ⟨11,0⟩
  | .qb, .qc => ⟨10,0⟩
  | .qb, .qr => ⟨9,0⟩
  | .qc, .qr => ⟨9,0⟩
  | .qc, .qt => ⟨11,0⟩
  | .qr, .qs => ⟨9,0⟩
  | .qs, .qa => ⟨12,0⟩
  | .qs, .qb => ⟨10,0⟩
  | .qt, .qb => ⟨10,0⟩
  | .qt, .qr => ⟨9,0⟩
  | .qt, .qs => ⟨11,0⟩
  | .qx, .qa => ⟨12,0⟩
  | .qx, .qs => ⟨13,0⟩
  | .qx, .qt => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAa : valid .ma .qa rowAa = true := by decide
def rowAb : Q → Q → Cap
  | .qa, .qs => ⟨11,0⟩
  | .qb, .qs => ⟨9,0⟩
  | .qr, .qc => ⟨8,0⟩
  | .qt, .qc => ⟨10,0⟩
  | .qx, .qc => ⟨12,0⟩
  | .qx, .qr => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAb : valid .ma .qb rowAb = true := by decide
def rowAc : Q → Q → Cap
  | .qa, .qc => ⟨10,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .qs => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAc : valid .ma .qc rowAc = true := by decide
def rowAr : Q → Q → Cap
  | .ua, .qs => ⟨12,0⟩
  | .ut, .qc => ⟨13,0⟩
  | .qa, .qs => ⟨10,0⟩
  | .qb, .qs => ⟨8,0⟩
  | .qr, .qc => ⟨7,0⟩
  | .qt, .qc => ⟨9,0⟩
  | .qx, .qc => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAr : valid .ma .qr rowAr = true := by decide
def rowAs : Q → Q → Cap
  | .qa, .qs => ⟨10,0⟩
  | .qb, .qs => ⟨8,0⟩
  | .qr, .qc => ⟨7,0⟩
  | .qt, .qc => ⟨9,0⟩
  | .qx, .qc => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAs : valid .ma .qs rowAs = true := by decide
def rowAt : Q → Q → Cap
  | .ua, .qt => ⟨12,0⟩
  | .ut, .qa => ⟨13,0⟩
  | .qa, .qr => ⟨10,0⟩
  | .qc, .qs => ⟨10,0⟩
  | .qs, .qc => ⟨11,0⟩
  | .qx, .qb => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validAt : valid .ma .qt rowAt = true := by decide
def rowAx : Q → Q → Cap
  | .ua, .qa => ⟨12,3⟩
  | .ua, .qc => ⟨12,0⟩
  | .ut, .qs => ⟨13,0⟩
  | .ut, .qx => ⟨13,2⟩
  | .qa, .qb => ⟨10,0⟩
  | .qa, .qc => ⟨12,0⟩
  | .qa, .qt => ⟨11,0⟩
  | .qb, .qc => ⟨10,0⟩
  | .qb, .qr => ⟨9,0⟩
  | .qc, .qr => ⟨9,0⟩
  | .qc, .qt => ⟨11,0⟩
  | .qr, .qs => ⟨9,0⟩
  | .qs, .qa => ⟨12,0⟩
  | .qs, .qb => ⟨10,0⟩
  | .qt, .qb => ⟨10,0⟩
  | .qt, .qr => ⟨9,0⟩
  | .qt, .qs => ⟨11,0⟩
  | .qx, .qa => ⟨12,5⟩
  | .qx, .qs => ⟨13,0⟩
  | .qx, .qt => ⟨11,4⟩
  | _, _ => ⟨0,0⟩
theorem validAx : valid .ma .qx rowAx = true := by decide
def rowCA : Q → Q → Cap
  | .ua, .qa => ⟨12,0⟩
  | .ua, .qc => ⟨12,0⟩
  | .ua, .qx => ⟨12,0⟩
  | .ub, .ua => ⟨12,0⟩
  | .ub, .qc => ⟨10,0⟩
  | .uc, .qa => ⟨10,0⟩
  | .uc, .qb => ⟨8,0⟩
  | .ur, .ut => ⟨13,0⟩
  | .ur, .qs => ⟨11,0⟩
  | .us, .qr => ⟨7,0⟩
  | .us, .qt => ⟨9,0⟩
  | .us, .qx => ⟨11,0⟩
  | .ut, .qs => ⟨13,0⟩
  | .ut, .qx => ⟨13,0⟩
  | .qa, .qb => ⟨10,0⟩
  | .qa, .qc => ⟨12,0⟩
  | .qa, .qt => ⟨11,0⟩
  | .qb, .qc => ⟨10,0⟩
  | .qb, .qr => ⟨9,0⟩
  | .qc, .qr => ⟨9,0⟩
  | .qc, .qt => ⟨11,0⟩
  | .qr, .qs => ⟨9,0⟩
  | .qs, .qa => ⟨12,0⟩
  | .qs, .qb => ⟨10,0⟩
  | .qt, .qb => ⟨10,0⟩
  | .qt, .qr => ⟨9,0⟩
  | .qt, .qs => ⟨11,0⟩
  | .qx, .qa => ⟨12,0⟩
  | .qx, .qs => ⟨13,0⟩
  | .qx, .qt => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validCA : valid .mb .ua rowCA = true := by decide
def rowCB : Q → Q → Cap
  | .ua, .qa => ⟨10,0⟩
  | .ua, .qc => ⟨10,0⟩
  | .ua, .qx => ⟨10,0⟩
  | .ub, .ua => ⟨10,0⟩
  | .ub, .qc => ⟨8,0⟩
  | .uc, .ua => ⟨10,0⟩
  | .uc, .qa => ⟨8,0⟩
  | .uc, .qb => ⟨6,0⟩
  | .ur, .ut => ⟨11,0⟩
  | .ur, .qs => ⟨9,0⟩
  | .us, .ut => ⟨11,0⟩
  | .us, .qr => ⟨5,0⟩
  | .us, .qt => ⟨7,0⟩
  | .us, .qx => ⟨9,0⟩
  | .ut, .qs => ⟨11,0⟩
  | .ut, .qx => ⟨11,0⟩
  | .qa, .qb => ⟨8,0⟩
  | .qa, .qc => ⟨10,0⟩
  | .qa, .qt => ⟨9,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qb, .qr => ⟨7,0⟩
  | .qc, .qr => ⟨7,0⟩
  | .qc, .qt => ⟨9,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qs, .qa => ⟨10,0⟩
  | .qs, .qb => ⟨8,0⟩
  | .qt, .qb => ⟨8,0⟩
  | .qt, .qr => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .qa => ⟨10,0⟩
  | .qx, .qs => ⟨11,0⟩
  | .qx, .qt => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validCB : valid .mb .ub rowCB = true := by decide
def rowCC : Q → Q → Cap
  | .ua, .ua => ⟨12,0⟩
  | .ub, .ub => ⟨12,0⟩
  | .uc, .uc => ⟨10,0⟩
  | .ur, .ur => ⟨13,0⟩
  | .us, .us => ⟨11,0⟩
  | .ut, .ut => ⟨13,0⟩
  | .qa, .qa => ⟨32,0⟩
  | .qb, .qb => ⟨32,0⟩
  | .qc, .qc => ⟨32,0⟩
  | .qr, .qr => ⟨32,0⟩
  | .qs, .qs => ⟨32,0⟩
  | .qt, .qt => ⟨32,0⟩
  | .qx, .qx => ⟨32,0⟩
  | _, _ => ⟨0,0⟩
theorem validCC : valid .mb .uc rowCC = true := by decide
def rowCR : Q → Q → Cap
  | .ua, .ut => ⟨10,0⟩
  | .ua, .qb => ⟨6,0⟩
  | .ua, .qr => ⟨4,0⟩
  | .ua, .qs => ⟨8,0⟩
  | .ub, .qa => ⟨8,0⟩
  | .ub, .qs => ⟨4,0⟩
  | .ub, .qt => ⟨6,0⟩
  | .uc, .ut => ⟨10,0⟩
  | .uc, .qr => ⟨4,0⟩
  | .uc, .qt => ⟨6,0⟩
  | .uc, .qx => ⟨8,0⟩
  | .ur, .qa => ⟨7,0⟩
  | .ur, .qc => ⟨5,0⟩
  | .ur, .qx => ⟨9,0⟩
  | .us, .ua => ⟨9,0⟩
  | .us, .ub => ⟨11,0⟩
  | .us, .qa => ⟨7,0⟩
  | .us, .qb => ⟨5,0⟩
  | .ut, .qb => ⟨5,0⟩
  | .ut, .qc => ⟨5,0⟩
  | .ut, .qt => ⟨7,0⟩
  | .qa, .ua => ⟨9,0⟩
  | .qa, .qs => ⟨9,0⟩
  | .qa, .qx => ⟨9,0⟩
  | .qb, .qa => ⟨7,0⟩
  | .qb, .qs => ⟨7,0⟩
  | .qb, .qt => ⟨7,0⟩
  | .qc, .ua => ⟨9,0⟩
  | .qc, .qa => ⟨9,0⟩
  | .qc, .qb => ⟨7,0⟩
  | .qr, .qb => ⟨6,0⟩
  | .qr, .qc => ⟨6,0⟩
  | .qr, .qt => ⟨6,0⟩
  | .qs, .ut => ⟨10,0⟩
  | .qs, .qr => ⟨6,0⟩
  | .qs, .qt => ⟨8,0⟩
  | .qs, .qx => ⟨10,0⟩
  | .qt, .qa => ⟨8,0⟩
  | .qt, .qc => ⟨8,0⟩
  | .qt, .qx => ⟨8,0⟩
  | .qx, .ua => ⟨9,0⟩
  | .qx, .ut => ⟨10,0⟩
  | .qx, .qc => ⟨7,0⟩
  | .qx, .qr => ⟨5,0⟩
  | _, _ => ⟨0,0⟩
theorem validCR : valid .mb .ur rowCR = true := by decide
def rowCS : Q → Q → Cap
  | .ua, .ur => ⟨12,0⟩
  | .ua, .qt => ⟨10,0⟩
  | .ub, .qx => ⟨12,0⟩
  | .uc, .us => ⟨10,0⟩
  | .ur, .ua => ⟨13,0⟩
  | .us, .uc => ⟨11,0⟩
  | .ut, .qa => ⟨11,0⟩
  | .qa, .ut => ⟨10,0⟩
  | .qa, .qr => ⟨8,0⟩
  | .qb, .qx => ⟨8,0⟩
  | .qc, .qs => ⟨8,0⟩
  | .qr, .qa => ⟨7,0⟩
  | .qs, .qc => ⟨9,0⟩
  | .qt, .ua => ⟨9,0⟩
  | .qx, .ub => ⟨11,0⟩
  | .qx, .qb => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validCS : valid .mb .us rowCS = true := by decide
def rowCT : Q → Q → Cap
  | .ua, .ut => ⟨12,0⟩
  | .ua, .qb => ⟨8,0⟩
  | .ua, .qr => ⟨6,0⟩
  | .ua, .qs => ⟨10,0⟩
  | .ub, .qa => ⟨10,0⟩
  | .ub, .qs => ⟨6,0⟩
  | .ub, .qt => ⟨8,0⟩
  | .uc, .qr => ⟨6,0⟩
  | .uc, .qt => ⟨8,0⟩
  | .uc, .qx => ⟨10,0⟩
  | .ur, .qa => ⟨9,0⟩
  | .ur, .qc => ⟨7,0⟩
  | .ur, .qx => ⟨11,0⟩
  | .us, .ua => ⟨11,0⟩
  | .us, .qa => ⟨9,0⟩
  | .us, .qb => ⟨7,0⟩
  | .ut, .qb => ⟨7,0⟩
  | .ut, .qc => ⟨7,0⟩
  | .ut, .qt => ⟨9,0⟩
  | .qa, .ua => ⟨11,0⟩
  | .qa, .qs => ⟨11,0⟩
  | .qa, .qx => ⟨11,0⟩
  | .qb, .qa => ⟨9,0⟩
  | .qb, .qs => ⟨9,0⟩
  | .qb, .qt => ⟨9,0⟩
  | .qc, .ua => ⟨11,0⟩
  | .qc, .qa => ⟨11,0⟩
  | .qc, .qb => ⟨9,0⟩
  | .qr, .qb => ⟨8,0⟩
  | .qr, .qc => ⟨8,0⟩
  | .qr, .qt => ⟨8,0⟩
  | .qs, .ut => ⟨12,0⟩
  | .qs, .qr => ⟨8,0⟩
  | .qs, .qt => ⟨10,0⟩
  | .qs, .qx => ⟨12,0⟩
  | .qt, .qa => ⟨10,0⟩
  | .qt, .qc => ⟨10,0⟩
  | .qt, .qx => ⟨10,0⟩
  | .qx, .ua => ⟨11,0⟩
  | .qx, .ut => ⟨12,0⟩
  | .qx, .qc => ⟨9,0⟩
  | .qx, .qr => ⟨7,0⟩
  | _, _ => ⟨0,0⟩
theorem validCT : valid .mb .ut rowCT = true := by decide
def rowCa : Q → Q → Cap
  | .ua, .qa => ⟨12,0⟩
  | .ua, .qc => ⟨12,0⟩
  | .ub, .qc => ⟨12,0⟩
  | .uc, .qb => ⟨10,0⟩
  | .ur, .qs => ⟨13,0⟩
  | .us, .qr => ⟨9,0⟩
  | .us, .qt => ⟨11,0⟩
  | .ut, .qs => ⟨13,0⟩
  | .qa, .qb => ⟨10,0⟩
  | .qa, .qc => ⟨12,0⟩
  | .qa, .qt => ⟨11,0⟩
  | .qb, .qc => ⟨10,0⟩
  | .qb, .qr => ⟨9,0⟩
  | .qc, .qr => ⟨9,0⟩
  | .qc, .qt => ⟨11,0⟩
  | .qr, .qs => ⟨9,0⟩
  | .qs, .qa => ⟨12,0⟩
  | .qs, .qb => ⟨10,0⟩
  | .qt, .qb => ⟨10,0⟩
  | .qt, .qr => ⟨9,0⟩
  | .qt, .qs => ⟨11,0⟩
  | .qx, .qa => ⟨12,0⟩
  | .qx, .qs => ⟨13,0⟩
  | .qx, .qt => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validCa : valid .mb .qa rowCa = true := by decide
def rowCb : Q → Q → Cap
  | .ua, .qc => ⟨12,0⟩
  | .us, .qr => ⟨11,0⟩
  | .qa, .qc => ⟨10,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .qs => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validCb : valid .mb .qb rowCb = true := by decide
def rowCc : Q → Q → Cap
  | .uc, .qc => ⟨10,0⟩
  | .us, .qs => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validCc : valid .mb .qc rowCc = true := by decide
def rowCr : Q → Q → Cap
  | .ua, .qs => ⟨10,0⟩
  | .ub, .qs => ⟨12,0⟩
  | .ur, .qc => ⟨13,0⟩
  | .ut, .qc => ⟨11,0⟩
  | .qa, .qs => ⟨8,0⟩
  | .qb, .qs => ⟨6,0⟩
  | .qr, .qc => ⟨5,0⟩
  | .qt, .qc => ⟨7,0⟩
  | .qx, .qc => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validCr : valid .mb .qr rowCr = true := by decide
def rowCs : Q → Q → Cap
  | .uc, .qs => ⟨10,0⟩
  | .us, .qc => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validCs : valid .mb .qs rowCs = true := by decide
def rowCt : Q → Q → Cap
  | .ua, .qr => ⟨10,0⟩
  | .ua, .qs => ⟨10,0⟩
  | .ub, .qs => ⟨10,0⟩
  | .ub, .qt => ⟨12,0⟩
  | .uc, .qr => ⟨10,0⟩
  | .ur, .qa => ⟨13,0⟩
  | .ur, .qc => ⟨11,0⟩
  | .us, .qb => ⟨11,0⟩
  | .ut, .qb => ⟨11,0⟩
  | .ut, .qc => ⟨11,0⟩
  | .qa, .qs => ⟨8,0⟩
  | .qb, .qs => ⟨6,0⟩
  | .qr, .qc => ⟨5,0⟩
  | .qt, .qc => ⟨7,0⟩
  | .qx, .qc => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validCt : valid .mb .qt rowCt = true := by decide
def rowCx : Q → Q → Cap
  | .ua, .qb => ⟨10,0⟩
  | .ua, .qr => ⟨8,0⟩
  | .ua, .qs => ⟨12,0⟩
  | .ub, .qa => ⟨12,0⟩
  | .ub, .qs => ⟨8,0⟩
  | .ub, .qt => ⟨10,0⟩
  | .uc, .qr => ⟨8,0⟩
  | .uc, .qt => ⟨10,0⟩
  | .ur, .qa => ⟨11,0⟩
  | .ur, .qc => ⟨9,0⟩
  | .ur, .qx => ⟨13,0⟩
  | .us, .qa => ⟨11,0⟩
  | .us, .qb => ⟨9,0⟩
  | .ut, .qb => ⟨9,0⟩
  | .ut, .qc => ⟨9,0⟩
  | .ut, .qt => ⟨11,0⟩
  | .qa, .qs => ⟨10,0⟩
  | .qb, .qs => ⟨8,0⟩
  | .qr, .qc => ⟨7,0⟩
  | .qt, .qc => ⟨9,0⟩
  | .qx, .qc => ⟨11,0⟩
  | .qx, .qr => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validCx : valid .mb .qx rowCx = true := by decide
def rowBA : Q → Q → Cap
  | .ua, .qa => ⟨10,0⟩
  | .ua, .qc => ⟨10,0⟩
  | .ut, .qs => ⟨11,0⟩
  | .ut, .qx => ⟨11,0⟩
  | .qa, .qb => ⟨8,0⟩
  | .qa, .qc => ⟨10,0⟩
  | .qa, .qt => ⟨9,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qb, .qr => ⟨7,0⟩
  | .qc, .qr => ⟨7,0⟩
  | .qc, .qt => ⟨9,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qs, .qa => ⟨10,0⟩
  | .qs, .qb => ⟨8,0⟩
  | .qt, .qb => ⟨8,0⟩
  | .qt, .qr => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .qa => ⟨10,0⟩
  | .qx, .qs => ⟨11,0⟩
  | .qx, .qt => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBA : valid .mc .ua rowBA = true := by decide
def rowBB : Q → Q → Cap
  | .ua, .ua => ⟨10,0⟩
  | .ut, .ut => ⟨11,0⟩
  | .qa, .qa => ⟨32,0⟩
  | .qb, .qb => ⟨32,0⟩
  | .qc, .qc => ⟨32,0⟩
  | .qr, .qr => ⟨32,0⟩
  | .qs, .qs => ⟨32,0⟩
  | .qt, .qt => ⟨32,0⟩
  | .qx, .qx => ⟨32,0⟩
  | _, _ => ⟨0,0⟩
theorem validBB : valid .mc .ub rowBB = true := by decide
def rowBC : Q → Q → Cap
  | .ua, .ub => ⟨10,0⟩
  | .ua, .uc => ⟨10,0⟩
  | .ut, .ur => ⟨11,0⟩
  | .ut, .us => ⟨11,0⟩
  | .qa, .ua => ⟨10,0⟩
  | .qa, .uc => ⟨8,0⟩
  | .qa, .qs => ⟨10,0⟩
  | .qa, .qx => ⟨10,0⟩
  | .qb, .uc => ⟨6,0⟩
  | .qb, .qa => ⟨8,0⟩
  | .qb, .qs => ⟨8,0⟩
  | .qb, .qt => ⟨8,0⟩
  | .qc, .ua => ⟨10,0⟩
  | .qc, .ub => ⟨8,0⟩
  | .qc, .qa => ⟨10,0⟩
  | .qc, .qb => ⟨8,0⟩
  | .qr, .us => ⟨5,0⟩
  | .qr, .qb => ⟨7,0⟩
  | .qr, .qc => ⟨7,0⟩
  | .qr, .qt => ⟨7,0⟩
  | .qs, .ur => ⟨9,0⟩
  | .qs, .ut => ⟨11,0⟩
  | .qs, .qr => ⟨7,0⟩
  | .qs, .qt => ⟨9,0⟩
  | .qs, .qx => ⟨11,0⟩
  | .qt, .us => ⟨7,0⟩
  | .qt, .qa => ⟨9,0⟩
  | .qt, .qc => ⟨9,0⟩
  | .qt, .qx => ⟨9,0⟩
  | .qx, .ua => ⟨10,0⟩
  | .qx, .us => ⟨9,0⟩
  | .qx, .ut => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validBC : valid .mc .uc rowBC = true := by decide
def rowBR : Q → Q → Cap
  | .ua, .ut => ⟨10,0⟩
  | .ut, .ub => ⟨11,0⟩
  | .qa, .ua => ⟨9,0⟩
  | .qa, .qs => ⟨9,0⟩
  | .qa, .qx => ⟨9,0⟩
  | .qb, .qa => ⟨7,0⟩
  | .qb, .qs => ⟨7,0⟩
  | .qb, .qt => ⟨7,0⟩
  | .qc, .ua => ⟨9,0⟩
  | .qc, .qa => ⟨9,0⟩
  | .qc, .qb => ⟨7,0⟩
  | .qr, .qb => ⟨6,0⟩
  | .qr, .qc => ⟨6,0⟩
  | .qr, .qt => ⟨6,0⟩
  | .qs, .ut => ⟨10,0⟩
  | .qs, .qr => ⟨6,0⟩
  | .qs, .qt => ⟨8,0⟩
  | .qs, .qx => ⟨10,0⟩
  | .qt, .qa => ⟨8,0⟩
  | .qt, .qc => ⟨8,0⟩
  | .qt, .qx => ⟨8,0⟩
  | .qx, .ua => ⟨9,0⟩
  | .qx, .ut => ⟨10,0⟩
  | _, _ => ⟨0,0⟩
theorem validBR : valid .mc .ur rowBR = true := by decide
def rowBS : Q → Q → Cap
  | .ua, .us => ⟨10,0⟩
  | .ua, .qa => ⟨10,0⟩
  | .ua, .qc => ⟨10,0⟩
  | .ua, .qx => ⟨10,0⟩
  | .ut, .ua => ⟨11,0⟩
  | .ut, .uc => ⟨11,0⟩
  | .ut, .qs => ⟨11,0⟩
  | .ut, .qx => ⟨11,0⟩
  | .qa, .ub => ⟨9,0⟩
  | .qa, .ur => ⟨8,0⟩
  | .qa, .us => ⟨8,0⟩
  | .qa, .qb => ⟨8,0⟩
  | .qa, .qc => ⟨10,0⟩
  | .qa, .qt => ⟨9,0⟩
  | .qb, .ua => ⟨7,0⟩
  | .qb, .us => ⟨6,0⟩
  | .qb, .ut => ⟨6,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qb, .qr => ⟨7,0⟩
  | .qc, .ur => ⟨6,0⟩
  | .qc, .ut => ⟨6,0⟩
  | .qc, .qr => ⟨7,0⟩
  | .qc, .qt => ⟨9,0⟩
  | .qc, .qx => ⟨8,0⟩
  | .qr, .ua => ⟨5,0⟩
  | .qr, .uc => ⟨5,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qr, .qx => ⟨6,0⟩
  | .qs, .ua => ⟨9,0⟩
  | .qs, .ub => ⟨5,0⟩
  | .qs, .qa => ⟨10,0⟩
  | .qs, .qb => ⟨8,0⟩
  | .qt, .ub => ⟨7,0⟩
  | .qt, .uc => ⟨7,0⟩
  | .qt, .ut => ⟨8,0⟩
  | .qt, .qb => ⟨8,0⟩
  | .qt, .qr => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .uc => ⟨9,0⟩
  | .qx, .ur => ⟨10,0⟩
  | .qx, .qa => ⟨10,0⟩
  | .qx, .qs => ⟨11,0⟩
  | .qx, .qt => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBS : valid .mc .us rowBS = true := by decide
def rowBT : Q → Q → Cap
  | .ua, .qa => ⟨10,0⟩
  | .ua, .qc => ⟨10,0⟩
  | .ua, .qx => ⟨10,0⟩
  | .ut, .ua => ⟨11,0⟩
  | .ut, .qs => ⟨11,0⟩
  | .ut, .qx => ⟨11,0⟩
  | .qa, .qb => ⟨8,0⟩
  | .qa, .qc => ⟨10,0⟩
  | .qa, .qt => ⟨9,0⟩
  | .qb, .qc => ⟨8,0⟩
  | .qb, .qr => ⟨7,0⟩
  | .qc, .qr => ⟨7,0⟩
  | .qc, .qt => ⟨9,0⟩
  | .qr, .qs => ⟨7,0⟩
  | .qs, .qa => ⟨10,0⟩
  | .qs, .qb => ⟨8,0⟩
  | .qt, .qb => ⟨8,0⟩
  | .qt, .qr => ⟨7,0⟩
  | .qt, .qs => ⟨9,0⟩
  | .qx, .qa => ⟨10,0⟩
  | .qx, .qs => ⟨11,0⟩
  | .qx, .qt => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBT : valid .mc .ut rowBT = true := by decide
def rowBa : Q → Q → Cap
  | .ua, .qb => ⟨10,0⟩
  | .ut, .qt => ⟨11,0⟩
  | .qa, .qs => ⟨9,0⟩
  | .qb, .qs => ⟨7,0⟩
  | .qr, .qc => ⟨6,0⟩
  | .qt, .qc => ⟨8,0⟩
  | .qx, .qc => ⟨10,0⟩
  | .qx, .qr => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBa : valid .mc .qa rowBa = true := by decide
def rowBb : Q → Q → Cap
  | .ut, .qr => ⟨11,0⟩
  | _, _ => ⟨0,0⟩
theorem validBb : valid .mc .qb rowBb = true := by decide
def rowBc : Q → Q → Cap
  | .ua, .qc => ⟨10,0⟩
  | .ut, .qs => ⟨11,0⟩
  | .qa, .qc => ⟨8,0⟩
  | .qb, .qc => ⟨6,0⟩
  | .qr, .qs => ⟨5,0⟩
  | .qt, .qs => ⟨7,0⟩
  | .qx, .qs => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBc : valid .mc .qc rowBc = true := by decide
def rowBr : Q → Q → Cap
  | _, _ => ⟨0,0⟩
theorem validBr : valid .mc .qr rowBr = true := by decide
def rowBs : Q → Q → Cap
  | .ua, .qs => ⟨10,0⟩
  | .ut, .qc => ⟨11,0⟩
  | .qa, .qs => ⟨8,0⟩
  | .qb, .qs => ⟨6,0⟩
  | .qr, .qc => ⟨5,0⟩
  | .qt, .qc => ⟨7,0⟩
  | .qx, .qc => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBs : valid .mc .qs rowBs = true := by decide
def rowBt : Q → Q → Cap
  | .ua, .qr => ⟨10,0⟩
  | .ua, .qs => ⟨10,0⟩
  | .ut, .qb => ⟨11,0⟩
  | .ut, .qc => ⟨11,0⟩
  | .qa, .qs => ⟨8,0⟩
  | .qb, .qs => ⟨6,0⟩
  | .qr, .qc => ⟨5,0⟩
  | .qt, .qc => ⟨7,0⟩
  | .qx, .qc => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBt : valid .mc .qt rowBt = true := by decide
def rowBx : Q → Q → Cap
  | .ua, .qt => ⟨10,0⟩
  | .ut, .qa => ⟨11,0⟩
  | .qa, .qr => ⟨8,0⟩
  | .qc, .qs => ⟨8,0⟩
  | .qs, .qc => ⟨9,0⟩
  | .qx, .qb => ⟨9,0⟩
  | _, _ => ⟨0,0⟩
theorem validBx : valid .mc .qx rowBx = true := by decide
def tab : M → Q → Q → Q → Cap
  | .ma, .ua => rowAA
  | .ma, .ub => rowAB
  | .ma, .uc => rowAC
  | .ma, .ur => rowAR
  | .ma, .us => rowAS
  | .ma, .ut => rowAT
  | .ma, .qa => rowAa
  | .ma, .qb => rowAb
  | .ma, .qc => rowAc
  | .ma, .qr => rowAr
  | .ma, .qs => rowAs
  | .ma, .qt => rowAt
  | .ma, .qx => rowAx
  | .mb, .ua => rowCA
  | .mb, .ub => rowCB
  | .mb, .uc => rowCC
  | .mb, .ur => rowCR
  | .mb, .us => rowCS
  | .mb, .ut => rowCT
  | .mb, .qa => rowCa
  | .mb, .qb => rowCb
  | .mb, .qc => rowCc
  | .mb, .qr => rowCr
  | .mb, .qs => rowCs
  | .mb, .qt => rowCt
  | .mb, .qx => rowCx
  | .mc, .ua => rowBA
  | .mc, .ub => rowBB
  | .mc, .uc => rowBC
  | .mc, .ur => rowBR
  | .mc, .us => rowBS
  | .mc, .ut => rowBT
  | .mc, .qa => rowBa
  | .mc, .qb => rowBb
  | .mc, .qc => rowBc
  | .mc, .qr => rowBr
  | .mc, .qs => rowBs
  | .mc, .qt => rowBt
  | .mc, .qx => rowBx
theorem tab_ok (m : M) (p : Q) : valid m p (tab m p) = true := by
  cases m <;> cases p
  · exact validAA
  · exact validAB
  · exact validAC
  · exact validAR
  · exact validAS
  · exact validAT
  · exact validAa
  · exact validAb
  · exact validAc
  · exact validAr
  · exact validAs
  · exact validAt
  · exact validAx
  · exact validCA
  · exact validCB
  · exact validCC
  · exact validCR
  · exact validCS
  · exact validCT
  · exact validCa
  · exact validCb
  · exact validCc
  · exact validCr
  · exact validCs
  · exact validCt
  · exact validCx
  · exact validBA
  · exact validBB
  · exact validBC
  · exact validBR
  · exact validBS
  · exact validBT
  · exact validBa
  · exact validBb
  · exact validBc
  · exact validBr
  · exact validBs
  · exact validBt
  · exact validBx

def fitsTogether (m n : M) (p q : Q) : Bool :=
  joinOK (tab m p q (pre n)) (tab n q p (pre m))

theorem compatible (m n : M) (p q : Q) : fitsTogether m n p q = true := by
  apply every_ok (f := fitsTogether m n p) _ q
  apply every_ok (f := fun u => every (fitsTogether m n u)) _ p
  cases m <;> cases n <;> decide


def walk (f g : ℕ → Bool) : ℕ → ℕ → Q → Q → Prop
  | _, 0, a, b => a = b
  | k, n+1, a, b => ∃ c, E (g k) (f k) a c ∧ walk f g (k+1) n c b

theorem splitW (f g : ℕ → Bool) (k m n : ℕ) (a b : Q) :
    walk f g k (m+n) a b ↔ ∃ c, walk f g k m a c ∧ walk f g (k+m) n c b := by
  induction m generalizing k a with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.succ_add, show k + m.succ = k+1+m by omega]
    simp only [walk, ih]
    constructor
    · rintro ⟨u,r,c,s,t⟩
      exact ⟨c,⟨u,r,s⟩,t⟩
    · rintro ⟨c,⟨u,r,s⟩,t⟩
      exact ⟨u,r,c,s,t⟩

theorem sameW {f g u v : ℕ → Bool} {k l n : ℕ} {a b : Q}
    (h : ∀ t < n, f (k+t) = u (l+t) ∧ g (k+t) = v (l+t))
    (p : walk f g k n a b) : walk u v l n a b := by
  induction n generalizing k l a with
  | zero => exact p
  | succ n ih =>
    rw [walk] at p ⊢
    obtain ⟨c,r,s⟩ := p
    refine ⟨c, ?_, ih (fun t ht => ?_) s⟩
    · have z := h 0 (by omega)
      simp only [Nat.add_zero] at z
      rw [← z.1, ← z.2]
      exact r
    · simpa only [Nat.add_assoc, Nat.add_comm 1 t] using h (t+1) (by omega)

def score (f : ℕ → Bool) (k n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, wt (f (k+t))

theorem splitS (f : ℕ → Bool) (k m n : ℕ) :
    score f k (m+n) = score f k m + score f (k+m) n := by
  simp only [score, Finset.sum_range_add, Nat.add_assoc]

theorem consS (f : ℕ → Bool) (k n : ℕ) :
    score f k (n+1) = wt (f k) + score f (k+1) n := by
  rw [Nat.add_comm, splitS]
  simp [score]

theorem nextFit {a b u v : Q} {i : Bool} {t : Q → Q → Cap} {c : Cap}
    {w : ℤ} {n : ℕ} (h : check t a b c false && check t a b c true)
    (p : E false i a u) (q : E false i b v) (r : Fits c w n) :
    Fits (t u v) (w + wt i) (n+1) := by
  have e : check t a b c i = true := by
    cases i
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2
  unfold check at e
  rw [goE p, goE q] at e
  exact step_ok e r

theorem extend {f g h : ℕ → Bool} {k n : ℕ} {a b u v : Q} {w : ℤ} {l : ℕ}
    {m : M} {p : Q} (r : Fits (tab m p a b) w l)
    (x : walk f g k n a u) (y : walk f h k n b v)
    (z : ∀ t < n, g (k+t) = false ∧ h (k+t) = false) :
    Fits (tab m p u v) (w + score f k n) (l+n) := by
  induction n generalizing k a b w l with
  | zero =>
    simp only [walk] at x y
    subst u v
    simpa [score] using r
  | succ n ih =>
    rw [walk] at x y
    obtain ⟨a',ea,x'⟩ := x
    obtain ⟨b',eb,y'⟩ := y
    have e := z 0 (by omega)
    simp only [Nat.add_zero] at e
    rw [e.1] at ea
    rw [e.2] at eb
    have ok := (Bool.and_eq_true _ _ |>.mp (tab_ok m p)).2
    have s := nextFit (every_ok (every_ok ok a) b) ea eb r
    rw [consS, ← Int.add_assoc, show l + (n+1) = l+1+n by omega]
    apply ih s x' y'
    intro t ht
    simpa only [Nat.add_assoc, Nat.add_comm 1 t] using z (t+1) (by omega)

theorem arc {f g h : ℕ → Bool} {k n : ℕ} {a b u v : Q}
    (x : walk f g k n a u) (y : walk f h k n b v) (hn : 0 < n)
    (z : ∀ t < n, g (k+t) = decide (t=0) ∧ h (k+t) = false) :
    ∃ m : M, a = pre m ∧ Fits (tab m b u v) (score f k n) n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk] at x y
    obtain ⟨a',ea,x'⟩ := x
    obtain ⟨b',eb,y'⟩ := y
    have e := z 0 hn
    simp only [Nat.add_zero] at e
    rw [e.1] at ea
    rw [e.2] at eb
    obtain ⟨m,rfl,em⟩ := marked ea
    have ok := (Bool.and_eq_true _ _ |>.mp (tab_ok m b)).1
    have s := nextFit ok em eb (w := 0) (n := 0) (by simp [Fits])
    have t := extend s x' y' (by
      intro t ht
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using z (t+1) (by omega))
    refine ⟨m,rfl,?_⟩
    rw [consS]
    simpa only [Int.zero_add, Nat.add_comm 1 n] using t

def board (d : ℕ) (A : Finset ℕ) (k : ℕ) : Bool := decide (k % d ∈ A)
def flag (d i k : ℕ) : Bool := decide (k % d = i)

def Good (d : ℕ) (A : Finset ℕ) (i : ℕ) :=
  ∃ a, walk (board d A) (flag d i) 0 d a a

theorem rotateW {d i k : ℕ} {A : Finset ℕ} (hk : k < d) :
    Good d A i ↔ ∃ a, walk (board d A) (flag d i) k d a a := by
  have per (a b : Q) :
      walk (board d A) (flag d i) d k a b ↔ walk (board d A) (flag d i) 0 k a b := by
    constructor <;> apply sameW <;> intro t ht <;> simp [board, flag, Nat.add_mod_left]
  have u := splitW (board d A) (flag d i) 0 k (d-k)
  have v := splitW (board d A) (flag d i) k (d-k) k
  simp only [Nat.zero_add, Nat.add_sub_of_le hk.le, Nat.sub_add_cancel hk.le, per] at u v
  unfold Good
  simp only [u, v]
  exact ⟨fun ⟨a,b,p,q⟩ => ⟨b,a,q,p⟩, fun ⟨a,b,p,q⟩ => ⟨b,a,q,p⟩⟩

theorem rotateS {d k : ℕ} {A : Finset ℕ} (hk : k < d) :
    score (board d A) k d = score (board d A) 0 d := by
  have per : score (board d A) d k = score (board d A) 0 k := by
    simp [score,board,Nat.add_mod_left]
  have u := splitS (board d A) 0 k (d-k)
  have v := splitS (board d A) k (d-k) k
  simp only [Nat.zero_add, Nat.add_sub_of_le hk.le, Nat.sub_add_cancel hk.le, per] at u v
  rw [u,v,Int.add_comm]

-- Two different markers split the ring into two nonempty arcs.
-- The two bounds force a strictly negative total weight for rings of size at least nine.
theorem distinct {d i j : ℕ} {A : Finset ℕ} (hd : 9 ≤ d) (hij : i < j) (hj : j < d)
    (pi : Good d A i) (pj : Good d A j) : score (board d A) 0 d < 0 := by
  have hi : i < d := by omega
  let n := j-i
  let l := d-n
  have hn : i+n=j := by omega
  have hl : n+l=d := by omega
  obtain ⟨a,x⟩ := (rotateW hi).mp pi
  obtain ⟨b,y⟩ := (rotateW hi).mp pj
  have sp (u : ℕ) (q : Q) : walk (board d A) (flag d u) i d q q ↔
      ∃ r, walk (board d A) (flag d u) i n q r ∧ walk (board d A) (flag d u) j l r q := by
    simpa only [hn,hl] using splitW (board d A) (flag d u) i n l q q
  obtain ⟨c,x₁,x₂⟩ := (sp i a).mp x
  obtain ⟨e,y₁,y₂⟩ := (sp j b).mp y
  obtain ⟨m,rfl,h₁⟩ := arc x₁ y₁ (by omega) (by
    intro t ht
    simp [flag,Nat.mod_eq_of_lt (show i+t<d by omega),show i+t≠j by omega])
  obtain ⟨r,rfl,h₂⟩ := arc y₂ x₂ (by omega) (by
    intro t ht
    by_cases h : j+t < d
    · simp [flag,Nat.mod_eq_of_lt h,show j+t≠i by omega]
    · rw [show j+t = d+(j+t-d) by omega]
      simp [flag,Nat.add_mod_left,Nat.mod_eq_of_lt (show j+t-d<d by omega),
        show j+t-d≠i by omega,show j+t-d≠j by omega,show t≠0 by omega])
  have s := splitS (board d A) i n l
  rw [hl,hn,rotateS hi] at s
  rw [s]
  exact join_ok (compatible m r b c) h₁ h₂ (by omega)


-- Inverse jumps preserve the marked walk, including jumps across the marker.
theorem left3 {a b c d : Q} {i j k : Bool}
    (e : E i false a b) (f : E j false b c) (g : E k true c d) :
    ∃ u, E i true a u ∧ ∃ v, E j true u v ∧ E k false v d := by
  cases e <;> cases f <;> cases g
  · exact ⟨_,.e1,_,.e2,.e3⟩
  · exact ⟨_,.e4,_,.e7,.e8⟩
  · exact ⟨_,.e4,_,.e21,.e14⟩
  · exact ⟨_,.e18,_,.e15,.e14⟩

theorem right3 {a b c d : Q} {i j k : Bool}
    (e : E i true a b) (f : E j false b c) (g : E k false c d) :
    ∃ u, E i false a u ∧ ∃ v, E j true u v ∧ E k true v d := by
  cases e <;> cases f <;> cases g
  · exact ⟨_,.e5,_,.e6,.e9⟩
  · exact ⟨_,.e5,_,.e6,.e23⟩
  · exact ⟨_,.e12,_,.e11,.e10⟩
  · exact ⟨_,.e17,_,.e16,.e13⟩
  · exact ⟨_,.e20,_,.e11,.e10⟩
  · exact ⟨_,.e22,_,.e16,.e13⟩

theorem triple {f g h : ℕ → Bool} {k : ℕ} {a b : Q}
    (p : walk f h k 3 a b) (mid : f (k+1) = false) (gm : g (k+1) = true)
    (ends : (f k = false ∧ f (k+2) = true ∧ g k = true ∧ g (k+2) = false) ∨
         (f k = true ∧ f (k+2) = false ∧ g k = false ∧ g (k+2) = true)) :
    walk g h k 3 a b := by
  simp only [walk, Nat.add_assoc, Nat.reduceAdd] at p ⊢
  obtain ⟨u,r,v,s,w,t,rfl⟩ := p
  rw [mid] at s
  rw [gm]
  rcases ends with ⟨j,l,m,n⟩|⟨j,l,m,n⟩
  · rw [j] at r
    rw [l] at t
    rw [m,n]
    obtain ⟨a,e,b,f,g⟩ := left3 r s t
    exact ⟨a,e,b,f,_,g,rfl⟩
  · rw [j] at r
    rw [l] at t
    rw [m,n]
    obtain ⟨a,e,b,f,g⟩ := right3 r s t
    exact ⟨a,e,b,f,_,g,rfl⟩

theorem emptyW {f g : ℕ → Bool} {k n : ℕ}
    (h : ∀ t < n, f (k+t) = false ∧ g (k+t) = false) : walk f g k n .qx .qx := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [walk]
    refine ⟨.qx, ?_, ih ?_⟩
    · have z := h 0 (by omega)
      simp only [Nat.add_zero] at z
      rw [z.1,z.2]
      exact .e0
    · intro t ht
      rw [Nat.add_assoc]
      exact h _ (by omega)

theorem seed {d k : ℕ} {A : Finset ℕ} (hd : 9 ≤ d) (hk : k < d)
    (a : k % d ∈ A) (b : (k+1) % d ∈ A)
    (out : ∀ t < d-2, (k+2+t) % d ∉ A) : Good d A ((k+1) % d) := by
  have ne : k % d ≠ (k+1) % d := by
    intro h
    have r : 0 % d = 1 % d := Nat.ModEq.add_left_cancel' k h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at r
    omega
  apply (rotateW hk).mpr
  refine ⟨.qx, ?_⟩
  have sp := splitW (board d A) (flag d ((k+1) % d)) k 2 (d-2) .qx .qx
  rw [Nat.add_sub_of_le (show 2 ≤ d by omega)] at sp
  apply sp.mpr
  refine ⟨.qx, ?_, emptyW ?_⟩
  · simp only [walk, board, flag, a, b, ne, decide_true, decide_false]
    exact ⟨.qa,.e1,.qx,.e19,rfl⟩
  · intro t ht
    have u := out t ht
    have v : (k+2+t) % d ≠ (k+1) % d := fun e => u (e.symm ▸ b)
    simp [board,flag,u,v]

def Jump (d : ℕ) (A B : Finset ℕ) := ∃ i ∈ Finset.range d, ∃ s ∈ ({1,d-1} : Finset ℕ),
  let j := (i+s) % d
  let z := (j+s) % d
  i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)

def dest (d k : ℕ) : Finset ℕ := {(k+1) % d, (k+(d-2)) % d}

def Result (d : ℕ) (A : Finset ℕ) (z : ℕ) :=
  ∃ k < d, Good d A k ∧ z ∈ dest d k

theorem advance {d i j z y : ℕ} {A : Finset ℕ}
    (hd : 9 ≤ d) (hi : i < d) (hz : z < d)
    (dir : (j = (i+1) % d ∧ z = (i+2) % d) ∨
           (j = (z+1) % d ∧ i = (z+2) % d))
    (ai : i ∈ A) (aj : j ∈ A) (az : z ∉ A) :
    let B := insert z ((A.erase i).erase j)
    B = {y} ∨ Result d B y → Result d A y := by
  intro B start
  obtain ⟨k,hk,hj,ends⟩ : ∃ k < d, j = (k+1) % d ∧
      ((i = k % d ∧ z = (k+2) % d) ∨ (z = k % d ∧ i = (k+2) % d)) := by
    rcases dir with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨i,hi,u,Or.inl ⟨(Nat.mod_eq_of_lt hi).symm,v⟩⟩
    · exact ⟨z,hz,u,Or.inr ⟨(Nat.mod_eq_of_lt hz).symm,v⟩⟩
  have out (t : ℕ) (ht : t < d-3) :
      (k+3+t) % d ≠ i ∧ (k+3+t) % d ≠ j ∧ (k+3+t) % d ≠ z := by
    have aux (u : ℕ) (hu : u < 3) : (k+3+t) % d ≠ (k+u) % d := by
      rw [Nat.add_assoc]
      intro eq
      have e : (3+t) % d = u % d := Nat.ModEq.add_left_cancel' k eq
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
    have a : (k+3+t) % d ≠ k % d := aux 0 (by omega)
    have b := aux 1 (by omega)
    have c := aux 2 (by omega)
    grind
  have tail : ∀ t < d-3, board d B (k+3+t) = board d A (k+3+t) := by
    intro t ht
    obtain ⟨a,b,c⟩ := out t ht
    simp [board,B,a,b,c]
  rcases start with one | ⟨u,hu,p,q⟩
  · have zy : z = y := Finset.mem_singleton.mp (one ▸ (show z ∈ B from Finset.mem_insert_self _ _))
    subst y
    have rest (t : ℕ) (ht : t < d-3) : (k+3+t) % d ∉ A := by
      have r := tail t ht
      rw [one] at r
      simpa [board,(out t ht).2.2] using r
    rw [hj] at aj
    rcases ends with ⟨u,v⟩|⟨u,v⟩
    · refine ⟨(k+1) % d,Nat.mod_lt _ (by omega),seed hd hk (u ▸ ai) aj ?_,?_⟩
      · intro t ht
        cases t with
        | zero => exact v ▸ az
        | succ t =>
          rw [show k+2+t.succ=k+3+t by omega]
          exact rest t (by omega)
      · apply Finset.mem_insert.mpr
        left
        rw [Nat.mod_add_mod, Nat.add_assoc]
        exact v
    · let l := (k+1) % d
      have eq (t : ℕ) : (l+t) % d = (k+1+t) % d := Nat.mod_add_mod _ _ _
      have eq2 : (l+1) % d = (k+2) % d := by rw [eq, Nat.add_assoc]
      refine ⟨(l+1) % d,Nat.mod_lt _ (by omega),seed hd (Nat.mod_lt (k+1) (by omega))
        ?_ ?_ ?_,?_⟩
      · rw [Nat.mod_mod]
        exact aj
      · rw [eq2]
        exact v ▸ ai
      · intro t ht
        rw [Nat.add_assoc,eq,← Nat.add_assoc,show k+1+2=k+3 by omega]
        by_cases small : t < d-3
        · exact rest t small
        · rw [show k+3+t=k+d by omega,Nat.add_mod_right]
          exact u ▸ az
      · apply Finset.mem_insert.mpr
        right
        rw [Finset.mem_singleton,eq2,Nat.mod_add_mod,show k+2+(d-2)=k+d by omega,
          Nat.add_mod_right]
        exact u
  · refine ⟨u,hu,?_,q⟩
    obtain ⟨a,w⟩ := (rotateW hk).mp p
    apply (rotateW hk).mpr
    refine ⟨a,?_⟩
    have sp (C : Finset ℕ) := splitW (board d C) (flag d u) k 3 (d-3) a a
    simp only [Nat.add_sub_of_le (show 3 ≤ d by omega)] at sp
    obtain ⟨b,r,s⟩ := (sp B).mp w
    refine (sp A).mpr ⟨b,triple r ?_ ?_ ?_,sameW (fun t ht => ⟨tail t ht,rfl⟩) s⟩
    · simp [board,B,← hj, show j ≠ z by grind]
    · simp [board,← hj,aj]
    · simp only [board,B,decide_eq_true_eq,decide_eq_false_iff_not,Finset.mem_insert,
        Finset.mem_erase]
      grind


theorem pathResult {d y : ℕ} {A : Finset ℕ} (hd : 9 ≤ d)
    (path : Relation.ReflTransGen (Jump d) A {y}) :
    A = {y} ∨ Result d A y := by
  have back (a : ℕ) (ha : a < d) : ((a + (d-1)) % d + 1) % d = a := by
    rw [Nat.mod_add_mod, show a + (d-1) + 1 = a + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head step _ ih =>
    obtain ⟨i,hi,s,hs,ai,aj,az,rfl⟩ := step
    have il := Finset.mem_range.mp hi
    right
    refine advance hd il (Nat.mod_lt _ (by omega)) ?_ ai aj az ih
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · left
      exact ⟨rfl, by rw [Nat.mod_add_mod, Nat.add_assoc]⟩
    · right
      have e := back ((i+(d-1)) % d) (Nat.mod_lt _ (by omega))
      refine ⟨e.symm, ?_⟩
      rw [show (2 : ℕ) = 1+1 by rfl, ← Nat.add_assoc, ← Nat.mod_add_mod _ d 1, e, back i il]

theorem few {d : ℕ} (hd : 9 ≤ d) (A S : Finset ℕ)
    (paths : ∀ y ∈ S, Relation.ReflTransGen (Jump d) A {y})
    (sc : 0 ≤ score (board d A) 0 d) : S.card < 3 := by
  by_cases single : ∃ z : ℕ, A = {z}
  · obtain ⟨z,rfl⟩ := single
    have sub : S ⊆ {z} := by
      intro y hy
      rcases (paths y hy).cases_head with eq|⟨B,step,_⟩
      · rw [eq]
        exact Finset.mem_singleton_self _
      · obtain ⟨i,_,s,_,ai,aj,az,_⟩ := step
        have eq : (i+s) % d = i :=
          (Finset.mem_singleton.mp aj).trans (Finset.mem_singleton.mp ai).symm
        apply False.elim
        apply az
        rw [eq]
        exact aj
    have h := Finset.card_le_card sub
    rw [Finset.card_singleton] at h
    omega
  have reach (y : ℕ) (hy : y ∈ S) : Result d A y :=
    (pathResult hd (paths y hy)).resolve_left (fun e => single ⟨y,e⟩)
  by_cases h : S.Nonempty
  · obtain ⟨y,hy⟩ := h
    obtain ⟨i,hi,pi,_⟩ := reach y hy
    have sub : S ⊆ dest d i := by
      intro z hz
      obtain ⟨j,hj,pj,q⟩ := reach z hz
      rcases Nat.lt_trichotomy i j with lt|eq|gt
      · exact False.elim ((not_lt.mpr sc) (distinct hd lt hj pi pj))
      · exact eq.symm ▸ q
      · exact False.elim ((not_lt.mpr sc) (distinct hd gt hi pj pi))
    have bound : (dest d i).card ≤ 2 := by
      unfold dest
      have h := Finset.card_insert_le ((i+1) % d) ({(i+(d-2)) % d} : Finset ℕ)
      simpa using h
    exact Nat.lt_succ_of_le ((Finset.card_le_card sub).trans bound)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem opposite (d : ℕ) (X : Finset ℕ) :
    score (board d X) 0 d + score (board d (Finset.range d \ X)) 0 d = 0 := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have h := Finset.mem_range.mp ht
  by_cases m : t ∈ X <;> simp [wt,board,Nat.mod_eq_of_lt h,ht,m]

end GsEx

open GsEx

theorem Conjectures.Goldbach.Gs03ComplementaryExclusion : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d →
      let I := Finset.range d
      let J := fun A B : Finset ℕ => ∃ i ∈ I, ∃ s ∈ ({1,d-1} : Finset ℕ),
        let j := (i+s) % d
        let z := (j+s) % d
        i ∈ A ∧ j ∈ A ∧ z ∉ A ∧ B = insert z ((A.erase i).erase j)
      let F := fun A : Finset ℕ => I.filter (fun i => Relation.ReflTransGen J A ({i} : Finset ℕ))
      9 ≤ d → ∀ X : Finset ℕ, X ⊆ I → 3 ≤ (F X).card → (F (I \ X)).card < 3) := by
  classical
  intro d _ I J F hd X _ hx
  have paths (A : Finset ℕ) (y : ℕ) (hy : y ∈ F A) :
      Relation.ReflTransGen (Jump d) A {y} := (Finset.mem_filter.mp hy).2
  have neg : score (board d X) 0 d < 0 :=
    lt_of_not_ge (fun h => (not_lt.mpr hx) (few hd X (F X) (paths X) h))
  apply few hd (I \ X) (F (I \ X)) (paths _)
  have h := opposite d X
  unfold I
  omega
