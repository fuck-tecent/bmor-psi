import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

namespace KTen

abbrev Ax := Fin 3
abbrev Mark := Fin 4
abbrev Lab := Fin 10
abbrev Un := Fin 6
abbrev Place := Fin 12
abbrev Edge := Un × Un
abbrev FMap := Ax → Place → Un
abbrev TMap := Ax → Mark → Edge
abbrev MMap := Ax → Mark → Fin 2 → Edge
abbrev ColMap := Ax → Edge → Nat
abbrev Triple := Ax → Lab
abbrev Packed := Nat × Nat × Nat
def row : Place → Mark := ![0,0,0,0,1,1,1,1,2,2,3,3]
def column : Place → Mark := ![0,1,2,3,0,1,2,3,0,1,0,1]
def spin : Place → Place := ![4,0,10,8,5,1,11,9,6,2,7,3]
def coord (w : Packed) (a : Ax) : Nat := if a = 0 then w.1 else if a = 1 then w.2.1 else w.2.2
def decode (w : Packed) (a : Ax) (p : Place) : Un :=
  Fin.ofNat 6 (Nat.land (Nat.shiftRight (coord w a) (3*p.val)) 7)
def Legal (f : FMap) : Prop :=
  (∀ a u, ((Finset.univ : Finset Place).filter (fun p => f a p = u)).card = 2) ∧
  (∀ a p q, p ≠ q → f a p = f a q → row p ≠ row q ∧ column p ≠ column q) ∧
  (∀ a b, a ≠ b → Function.Injective (fun p => (f a p, f b p)))
def Equivalent (f g : FMap) : Prop :=
  ∃ (j : Mark) (π : Equiv.Perm Ax) (σ : Ax → Equiv.Perm Un),
    ∀ a p, g a p = σ a (f (π a) (Nat.repeat spin j.val p))

def onLine (h : Mark) (mid : Bool) (p : Place) : Prop :=
  (if h.val % 2 = 0 then (row p).val else (column p).val) =
    h.val / 2 + if mid then 2 else 0
def Fresh (f : FMap) (a : Ax) (h : Mark) (mid : Bool) (u : Un) : Prop :=
  ∀ p, onLine h mid p → u ≠ f a p
def shade (h : Mark) (d : Fin 2) : Mark := if d = 0 then h else h + 3
def big (u : Un) : Lab := ⟨4+u.val, by omega⟩
def small (m : Mark) : Lab := ⟨m.val, by omega⟩
def arm (a : Ax) (m : Mark) (e : Edge) : Triple :=
  fun i => if i = a then small m else if i = a+1 then big e.1 else big e.2
def Used (t : TMap) (m : MMap) (a : Ax) (e : Edge) : Prop :=
  (∃ h, t a h = e) ∨ (∃ h d, m a h d = e)

structure Paint (f : FMap) (t : TMap) (c : ColMap) : Prop where
  bound : ∀ a e, c a e ≤ 4
  missing : ∀ a e, c a e = 4 ↔ ∃ p, e = (f (a+1) p, f (a+2) p)
  proper : ∀ a e g, c a e < 4 → c a e = c a g → e.1 = g.1 ∨ e.2 = g.2 → e = g
  tint : ∀ a h, c a (t a h) = h.val
  left : ∀ a h, Fresh f (a+1) h false (t a h).1
  right : ∀ a h, Fresh f (a+2) h false (t a h).2
  apart : ∀ a h, (t a h).2 ≠ (t (a+1) h).1

structure Middle (f : FMap) (t : TMap) (c : ColMap) (m : MMap) : Prop where
  tint : ∀ a h d, c a (m a h d) = (shade h d).val
  left : ∀ a h d, Fresh f (a+1) h true (m a h d).1
  right : ∀ a h d, Fresh f (a+2) h true (m a h d).2
  leftNe : ∀ a h, (m a h 0).1 ≠ (m a h 1).1
  rightNe : ∀ a h, (m a h 0).2 ≠ (m a h 1).2
  apart : ∀ a h d j, (m a h d).2 ≠ (m (a+1) h j).1
  inject : ∀ a, Function.Injective (fun hd : Mark × Fin 2 => m a hd.1 hd.2)
  disj : ∀ a h d k, m a h d ≠ t a k

def partner (h : Mark) : Mark := if h.val % 2 = 0 then 0 else 1
def topArm (t : TMap) (h : Mark) (q : Ax) : Triple := arm q h (t q h)
def midArm (m : MMap) (h : Mark) (q : Ax × Fin 2) : Triple :=
  arm q.1 (shade h q.2) (m q.1 h q.2)

def Core (t : TMap) (c : ColMap) (m : MMap) (v : Triple) : Prop :=
  ∃ (a : Ax) (s : Mark) (e : Edge), c a e = s.val ∧ ¬ Used t m a e ∧ v = arm a s e

def Low (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∀ h s : Mark, s ≠ h →
    ∃ (v : Ax → Mark) (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      v 0 = s ∧ Function.Injective v ∧ (∀ a, v a ≠ h) ∧
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (v a) ∨ l = topArm t (h+2) u a ∨
        l = midArm m (partner h) p a ∨ l = midArm m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Works (f : FMap) : Prop :=
  ∃ t c m, Paint f t c ∧ Middle f t c m ∧ Low t c m

def edgeAt (n : Nat) (e : Edge) := Nat.land (Nat.shiftRight n (3*(6*e.1.val+e.2.val))) 7
def readC (w : Packed) (a : Ax) : Edge → Nat := edgeAt (coord w a)
def readT (w : Packed) (a : Ax) (m : Mark) : Edge :=
  let code := Nat.land (Nat.shiftRight (coord w a) (6*m.val)) 63
  (Fin.ofNat 6 (code/6), Fin.ofNat 6 code)
end KTen
