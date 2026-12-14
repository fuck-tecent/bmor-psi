import Conjectures.NoThreeInLine.Density1505AllLargeN.IntegerScores

namespace Radial1505.Wavefront.Quick
open IntegerRay CornerScore

/- Sign-free evaluation of the four spatial bounds. Every pair denotes
the difference of its two components, with no fixed machine word size. -/
structure Delta where
  pos : ℕ
  neg : ℕ

namespace Delta
def val (p : Delta) : ℤ := (p.pos:ℤ) - p.neg
def nat (a : ℕ) : Delta := ⟨a,0⟩
def plus (x y : Delta) : Delta := ⟨Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩
def minus (x y : Delta) : Delta := ⟨Nat.add x.pos y.neg, Nat.add x.neg y.pos⟩
def flip (x : Delta) : Delta := ⟨x.neg,x.pos⟩
def byNat (n : ℕ) (x : Delta) : Delta := ⟨Nat.mul n x.pos, Nat.mul n x.neg⟩
def divide (x : Delta) (d : ℕ) : Delta :=
  ⟨Nat.div (Nat.add x.pos (Nat.mul x.neg (Nat.sub d 1))) d, x.neg⟩
def upperDiv (x : Delta) (d : ℕ) : Delta := ((x.flip).divide d).flip
def le (x y : Delta) : Bool := Nat.ble (Nat.add x.pos y.neg) (Nat.add y.pos x.neg)
def lower (x y : Delta) : Delta := cond (x.le y) x y
def higher (x y : Delta) : Delta := cond (x.le y) y x
def trim (x : Delta) : ℕ := Nat.sub x.pos x.neg
def mag (x : Delta) : ℕ := Nat.add (Nat.sub x.pos x.neg) (Nat.sub x.neg x.pos)
end Delta

open Delta

def plus4 (a b : Four Delta) := Four.zip plus a b
def sum4 (v : Four Delta) := plus (plus v.ll v.lr) (plus v.ul v.ur)
def low (v : Four Delta) := lower (lower v.ll v.lr) (lower v.ul v.ur)
def high (v : Four Delta) := higher (higher v.ll v.lr) (higher v.ul v.ur)
def best (a b : Four ℕ) := cond (Nat.ble a.sum b.sum) a b
def useLow (x : Four Delta) :=
  let t := sum4 x
  cond (Nat.ble t.pos t.neg) (Four.fill (nat 0)) x

structure Data where
  X : Four Delta
  Y : Four Delta
  L : Four Delta
  U : Four Delta
  J : ℕ

def make (b : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Data :=
  let t := transpose b axis
  let d := b.width
  let X := (if axis.val = 0 then Four.mk 0 d 0 d else Four.mk 0 0 d d).map
    (fun z => cond r ⟨M,Nat.add t.x z⟩ (nat (Nat.add t.x z)))
  let Y := (if axis.val = 0 then Four.mk 0 0 d d else Four.mk 0 d 0 d).map
    (fun z => cond s ⟨M,Nat.add t.y z⟩ (nat (Nat.add t.y z)))
  let A := Nat.add a 1
  let f := Four.zip (fun x y => byNat (Nat.mul 2 N)
    (plus (byNat N (minus (nat (corner r)) x))
      (byNat (cond s A a) (minus (nat (corner s)) y)))) X Y
  let D := Nat.add (Nat.mul N N) (Nat.mul A A)
  ⟨X,Y,Four.zip (fun x v => plus x (divide v D)) X f,
    Four.zip (fun x v => plus x (upperDiv v D)) X f, (reflect s t.y d) / Q⟩

def cross (p : Data) (N a j : ℕ) (up : Bool) : Four Delta :=
  let V := p.Y.map (fun y => byNat N (minus (nat (Nat.mul j Q)) y))
  cond up (Four.zip (fun x v => plus x (divide v (Nat.add a 1))) p.X V)
    (cond (Nat.beq a 0) (Four.fill (nat M)) (Four.zip (fun x v => plus x (upperDiv v a)) p.X V))

def rem4 (R : ℕ) (q : Four Delta) := q.map (fun v => minus (nat R) v)
def clip (R : ℕ) (q : Four Delta) := (rem4 R q).map trim

def jump (p : Data) (N a i j : ℕ) (r s : Bool) : Four Delta :=
  let same := Nat.beq j p.J
  let old := cond same 0 (cellHeight r s i (Nat.sub j 1))
  let h := cellHeight r s i j
  let R := Nat.mul (Nat.add i 1) Q
  cond (Nat.beq h old) (Four.fill (nat 0))
    (cond (Nat.ble h old)
      (let q := Four.zip lower (Four.zip lower (Four.fill (nat Q)) (rem4 R p.X)) (rem4 R p.U)
       let t := useLow (cond same q (Four.zip lower q (rem4 R (cross p N a j false))))
       t.map (fun z => flip (byNat (Nat.sub old h) z)))
      (let q := best (best (Four.fill Q) (clip R p.X)) (clip R p.L)
       let t := cond same q (best q (clip R (cross p N a j true)))
       t.map (fun z => nat (Nat.mul (Nat.sub h old) z))))

def skip (p : Data) (N a i j : ℕ) : Bool :=
  let R := Nat.mul (Nat.add i 1) Q
  let d := minus (nat R) (low p.X)
  Nat.ble R M && Nat.ble d.neg d.pos &&
    le (byNat (Nat.add a 1) d) (byNat N (minus (nat (Nat.mul j Q)) (high p.Y)))

def sumD (f : ℕ → Four Delta) (lo : ℕ) : ℕ → Four Delta
  | 0 => Four.fill (nat 0)
  | n+1 => plus4 (sumD f lo n) (f (Nat.add lo n))

def ray (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four Delta :=
  let p := make B N a axis r s
  let stop := higher (low p.X) (lower (low p.L) (low p.U))
  sumD (fun i =>
    cond (le (nat (Nat.mul (Nat.add i 1) Q)) stop) (Four.fill (nat 0))
    (sumD (fun j => cond (!(Nat.beq j p.J) && skip p N a i j)
      (Four.fill (nat 0)) (jump p N a i j r s)) p.J (Nat.sub 7 p.J))) 0 6

def sq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let v := plus4 (ray B N a axis false neg) (ray B N a axis true (!neg))
  let z := v.map (fun x => Nat.mul (mag x) (mag x))
  let cap := (31 * M)^2
  cond (Nat.ble z.sum (4*cap)) z (Four.fill cap)

def fast (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => sq B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem fast_add (B : IntegerRay.Box) (N lo n m : ℕ) :
    fast B N lo (n+m) = (fast B N lo n).add (fast B N (lo+n) m) := by
  apply Four.eq_of_get
  intro v
  simp only [fast,Four.add,Four.get_zip,fourSum_get,Finset.sum_range_add,Nat.add_assoc]
  omega

theorem merge {B : IntegerRay.Box} {N lo : ℕ} {u w : Four ℕ} (n m : ℕ)
    (hl : fast B N lo n = u) (hr : fast B N (lo+n) m = w) :
    fast B N lo (n+m) = u.add w := by
  rw [fast_add,hl,hr]

theorem result {B : IntegerRay.Box} {N lo n : ℕ} (u : Four ℕ)
    (h : fast B N lo n = u) : fast B N lo n = u := h

open BoxCover

def tested (b : BoxCover.Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    (fast (integerBox b) n.val 0 n.val).maxEntry ≤ RegionalWideScores.peak * n.val)

theorem tile (b : BoxCover.Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769) {u : Four ℕ}
    (h : fast (integerBox b) n 0 n = u) (hu : u.maxEntry ≤ RegionalWideScores.peak*n) :
    check tested depth b = true := by
  apply check_of_leaf
  apply decide_eq_true
  refine ⟨hl,⟨n,hmax⟩,hn,?_⟩
  change (fast (integerBox b) n 0 n).maxEntry ≤ RegionalWideScores.peak*n
  rw [h]
  exact hu

theorem split_box (b : BoxCover.Box) (d : ℕ)
    (h00 : check tested d (child b 0 0) = true) (h01 : check tested d (child b 0 1) = true)
    (h10 : check tested d (child b 1 0) = true) (h11 : check tested d (child b 1 1) = true) :
    check tested (d+1) b = true := by
  apply check_of_children
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Radial1505.Wavefront.Quick
