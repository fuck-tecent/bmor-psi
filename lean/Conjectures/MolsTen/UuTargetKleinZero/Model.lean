import Conjectures.MolsTen.UuTargetKleinFour.Strong

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero
open KTen

def cap (a : Ax) (h : Mark) : Mark :=
  if a = 0 then ![0,1,0,1] h else h

def shade0 (a : Ax) (h : Mark) (d : Fin 2) : Mark :=
  if a = 0 then (if d = 0 then 2 else 3)
  else if a = 1 then (if d = 0 then ![1,0,3,2] h else ![2,1,0,3] h)
  else (if d = 0 then ![3,2,1,0] h else ![0,3,2,1] h)

def pin (b : Bool) (h : Mark) (z : Fin 3) (a : Ax) : Mark :=
  if z = 2 then (if a = 0 then ![1,0,1,0] h else h+3)
  else if a = 0 then (if (decide (z = 0)) == !b then 2 else 3)
  else if a = 1 then (if z = 0 then h+2 else h+1)
  else (if z = 0 then h+1 else h+2)

structure Paint0 (f : FMap) (t : TMap) (c : ColMap) : Prop where
  bound : ∀ a e, c a e ≤ 4
  missing : ∀ a e, c a e = 4 ↔ ∃ p, e = (f (a+1) p, f (a+2) p)
  proper : ∀ a e g, c a e < 4 → c a e = c a g → e.1 = g.1 ∨ e.2 = g.2 → e = g
  tint : ∀ a h, c a (t a h) = (cap a h).val
  left : ∀ a h, Fresh f (a+1) h false (t a h).1
  right : ∀ a h, Fresh f (a+2) h false (t a h).2
  apart : ∀ a h, (t a h).2 ≠ (t (a+1) h).1
  inject : ∀ a, Function.Injective (t a)

def topArm0 (t : TMap) (h : Mark) (q : Ax) : Triple := arm q (cap q h) (t q h)

structure Middle0 (f : FMap) (t : TMap) (c : ColMap) (m : MMap) : Prop where
  tint : ∀ a h d, c a (m a h d) = (shade0 a h d).val
  left : ∀ a h d, Fresh f (a+1) h true (m a h d).1
  right : ∀ a h d, Fresh f (a+2) h true (m a h d).2
  leftNe : ∀ a h, (m a h 0).1 ≠ (m a h 1).1
  rightNe : ∀ a h, (m a h 0).2 ≠ (m a h 1).2
  apart : ∀ a h d j, (m a h d).2 ≠ (m (a+1) h j).1
  inject : ∀ a, Function.Injective (fun hd : Mark × Fin 2 => m a hd.1 hd.2)
  disj : ∀ a h d k, m a h d ≠ t a k

def midArm0 (m : MMap) (h : Mark) (q : Ax × Fin 2) : Triple :=
  arm q.1 (shade0 q.1 h q.2) (m q.1 h q.2)

def Low0 (t : TMap) (c : ColMap) (m : MMap) : Prop :=
  ∃ b : Bool, ∀ (h : Mark) (z : Fin 3),
    ∃ (u : Ax) (p q : Ax × Fin 2) (r : Un → Triple),
      (∀ z, Core t c m (r z)) ∧
      (∀ a : Ax, ∀ l : Lab, l = small (pin b h z a) ∨ l = topArm0 t (h+2) u a ∨
        l = midArm0 m (partner h) p a ∨ l = midArm0 m (partner h+2) q a ∨
        ∃ z, l = r z a)

def Works0 (f : FMap) : Prop :=
  ∃ t c m, Paint0 f t c ∧ Middle0 f t c m ∧ Low0 t c m

def klein0 : Fin 16 → Lab × Lab :=
  ![(4,0),(5,1),(1,4),(0,5),(1,6),(0,7),(6,1),(7,0),(0,8),(1,9),(2,3),(3,2),(2,2),(3,3),(8,0),(9,1)]

def Fixed0 (L : Ax → Lab × Lab → Lab) : Prop :=
  ∀ x : Fin 16, ∀ a : Ax, L a (klein0 x) = kleinVal x a

end KZero
