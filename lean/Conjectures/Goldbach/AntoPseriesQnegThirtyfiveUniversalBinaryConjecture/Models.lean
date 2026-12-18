import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.CellsCover
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Prices
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Integrals

/-! Continuous model in coordinates translated by the lower endpoints.
The density is with respect to the sum of the coordinates. For a nonempty
list the last coordinate is determined, all others are Lebesgue integrated.
A divisor strip integrates the density once more. -/
open MeasureTheory Set
open scoped ENNReal
namespace Disc35.Model
open Grid

def rate (up : Bool) (i : ℕ) :=
  bif up then Nat.add 10000000000 (Prices.slimHi i)
  else Nat.sub 10000000000 (Prices.slimLo i)

def cut (i : ℕ) := Nat.sub 289936 (Nat.mul 300 i)
def tick (p : List ℕ) (i : ℕ) := Nat.sub (cut i) (Nat.mul 10000 (bottom p))

def listSum {α β : Type} [Zero β] [Add β] (f : α → β) (l : List α) : β :=
  l.foldr (fun a s => f a + s) 0

@[simp] theorem listSum_nil {α β : Type} [Zero β] [Add β] (f : α → β) :
    listSum f [] = 0 := rfl
@[simp] theorem listSum_cons {α β : Type} [Zero β] [Add β] (f : α → β) (a : α) (l : List α) :
    listSum f (a::l) = f a + listSum f l := rfl

noncomputable section

def band (i : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 2 * (width i : ℝ) then 1 / ((left i : ℝ) + x) else 0

def posInt (s : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫⁻ x in s, ENNReal.ofReal (f x)).toReal

def conv (f g : ℝ → ℝ) (t : ℝ) :=
  posInt univ (fun x => f x * g (t-x))

def dens : List ℕ → ℝ → ℝ
  | [] => fun _ => 0
  | [i] => band i
  | i::j::p => conv (band i) (dens (j::p))

def slice (p : List ℕ) := dens p (↑(64-bottom p : ℕ))

def strip (p : List ℕ) (i : ℕ) :=
  posInt (Ioc ((tick p (i+1):ℝ)/10000) ((tick p i:ℝ)/10000)) (dens p)

def rawPrice (up : Bool) (p : List ℕ) : ℝ :=
  if p = [] then rate up 966
  else ∑ i ∈ Finset.range 967, (rate up i:ℝ) * strip p i

def quote (up : Bool) (a : List ℕ) : ℝ :=
  rawPrice up (a.map forget) / (10000000000 * (denom a : ℝ))

def signedTerm (up : Bool) (r : Cert.Term) :=
  if r.pos then r.weight * quote up (decode r.code)
  else -((r.weight:ℝ) * quote (!up) (decode r.code))

def price (up : Bool) := listSum (signedTerm up) Cert.terms / Cert.unit

def auxTerm (r : (ℕ × ℕ) × ℕ) : ℝ :=
  (r.1.1:ℝ) * quote true (decode r.2)
def auxPrice := listSum auxTerm Cert.auxiliary.zipIdx / Cert.unit

/-- W and V are in integer units. A label average is already conditional
on principal total class, before dividing by the stabilizer of a bin word. -/
def cell (avg : List ℕ → ℝ) (p : List ℕ) :=
  64 * slice p * avg p / ((stab p:ℝ) * Cert.unit)

def mass (atom : ℝ) (avg : List ℕ → ℝ) (cells : List (List ℕ)) :=
  atom + listSum (cell avg) cells

theorem mass_and_price_model (p : List ℕ) (u : Bool) (h : p ≠ []) :
    rawPrice u p = ∑ i ∈ Finset.range 967, (rate u i:ℝ) * strip p i := by
  rw [rawPrice, ite_eq_right h]

end
end Disc35.Model

namespace Disc35.Label
open Grid Model
/-! Conditional class averages. Bits 5j..5j+4 store the multiplicity
of label j. Each count is at most the number of factors (at most 21).
In a marked group of size r choose k nonprincipal places in binom(r,k)
ways. With no unmarked factor only the even assignments survive.
Otherwise a final unmarked class can fulfill either parity. -/

structure Mark where
  bits : ℕ
  odd : ℕ
  ways : ℕ
  cost : ℕ

def aux (i : ℕ) := (Cert.auxiliary[i]?.getD (0,0)).1

def put (i r k : ℕ) (w : Mark) : Mark :=
  let a := Nat.sub r k
  let shift := Nat.mul 10 i
  ⟨Nat.add w.bits (Nat.shiftLeft (Nat.add a (Nat.mul k 32)) shift),
    Nat.add k w.odd,Nat.mul (bc r k) w.ways,
    Nat.add w.cost (Nat.add (Nat.mul a (aux (2*i+1))) (Nat.mul k (aux (2*i+2))))⟩

def groups : List ℕ → Power :=
  List.foldr (fun i l => match l with
    | [] => [(i,1)]
    | (j,k)::p => bif Nat.beq i j then (i,k+1)::p else (i,1)::(j,k)::p) []

def vectors (l : Power) : List Mark :=
  l.foldr (fun a v =>
    (List.range (a.2+1)).flatMap (fun k => v.map (put a.1 a.2 k))) [⟨0,0,1,0⟩]

def lowerMarks (p : List ℕ) :=
  vectors (groups (p.filter (fun i => Nat.blt i 2)))
def higherMarks (p : List ℕ) :=
  vectors (groups (p.filter (fun i => Nat.ble 2 i && Nat.blt i 11)))

def marked (p : List ℕ) := (p.filter fun i => Nat.blt i 11).length
def parityDen (p : List ℕ) :=
  let m := marked p
  Nat.mul 2 (Nat.pow 2 (bif Nat.blt m p.length then m else Nat.sub m 1))

/-- Half-units. For two unmarked factors exactly one of the two
admissible class assignments is good. For one marked factor its class
determines both classes. -/
def goodShare (n m o : ℕ) :=
  bif Nat.beq n 2 then
    bif Nat.beq m 0 then 1 else bif Nat.beq m o then 2 else 0
  else 0

def ways (p : List ℕ) (good : Bool) (a b : Mark) :=
  let m := marked p
  let o := Nat.add a.odd b.odd
  let g := goodShare p.length m o
  bif Nat.blt m p.length || Nat.beq (Nat.mod o 2) 0 then
    Nat.mul (bif good then g else Nat.sub 2 g) (Nat.mul a.ways b.ways)
  else 0

def v (a b : Mark) := Nat.add 1199 (Nat.add a.cost b.cost)

theorem v_eq (a b : Mark) : v a b = aux 0 + (a.cost+b.cost) := rfl

def accum {α : Type} (f : α → ℕ) (l : List α) := l.foldr (fun a s => Nat.add (f a) s) 0

def pairs (p : List ℕ) (f : Mark → Mark → ℕ) :=
  accum (fun a => accum (f a) (higherMarks p)) (lowerMarks p)

def weightedScore (wp wn : Mark → Mark → ℕ) (p : List ℕ) (good : Bool) :=
  pairs p fun a b =>
    let w := ways p good a b
    bif Nat.beq w 0 then 0 else
      Nat.mul w (bif good then wp a b else Nat.add (wp a b) (wn a b))

noncomputable def exactTaxWith (wn : Mark → Mark → ℕ) (p : List ℕ) (a b : Mark) : ℝ :=
  (ways p false a b:ℝ) * (wn a b:ℝ)^2 / v a b
noncomputable def totalWith (wn : Mark → Mark → ℕ) (p : List ℕ) :=
  listSum (fun a => listSum (exactTaxWith wn p a) (higherMarks p)) (lowerMarks p)

end Disc35.Label

namespace Disc35.Model
open Grid Cover Label

/-- The two disjoint alphabets are evaluated at the low and high label
vectors. For each digit use the binomial coefficient of its multiplicity. -/
def exponents (code : ℕ) := groups ((decode code).map fun j => j-1)
def firstPowers (code : ℕ) := (exponents code).filter fun j => j.1 < 4
def lastPowers (code : ℕ) := (exponents code).filter fun j => 4 ≤ j.1

def termList := Cert.terms.map fun r => (r.code,r.pos,r.weight)
def monomial (u v : ℕ) (f : ℕ × Bool × ℕ → ℕ) (e : ℕ × Bool × ℕ) :=
  mon u (firstPowers e.1) * (f e * mon v (lastPowers e.1))
def channel (pos : Bool) (a b : Mark) :=
  listSum (monomial a.bits b.bits (fun e => if e.2.1 = pos then e.2.2 else 0)) termList

def plus (a b : Mark) := channel true a b - channel false a b
def minus (a b : Mark) := channel false a b - channel true a b

noncomputable section
def goodAvg (p : Word) : ℝ :=
  (↑(if p.length = 2 then weightedScore plus minus p true else 0 : ℕ):ℝ) / parityDen p
def badAvg (p : Word) : ℝ :=
  (weightedScore plus minus p false:ℝ) / parityDen p
def squareAvg (p : Word) : ℝ := totalWith minus p / parityDen p

/-- Exact source masses. The atom has weight one in the good channel. -/
def goodMass := mass 1 goodAvg cells
def badMass := mass 0 badAvg cells
def squareMass := mass 0 squareAvg cells
end
end Disc35.Model
