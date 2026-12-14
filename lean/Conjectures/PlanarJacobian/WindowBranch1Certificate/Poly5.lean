import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace B1Poly5

structure Q5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq

structure Q9 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  deriving DecidableEq

def Hw {R : Type*} [CommRing R] (w : R) : R :=
  165888 * w ^ 5 + 27648 * w ^ 4 + 11520 * w ^ 3 + 1680 * w ^ 2 + 264 * w + 17

def eval5 {R : Type*} [CommRing R] (a : Q5) (w : R) : R :=
  (a.c0 : R) + (a.c1 : R) * w + (a.c2 : R) * w ^ 2 + (a.c3 : R) * w ^ 3 + (a.c4 : R) * w ^ 4

def eval9 {R : Type*} [CommRing R] (a : Q9) (w : R) : R :=
  (a.c0 : R) + (a.c1 : R) * w + (a.c2 : R) * w ^ 2 + (a.c3 : R) * w ^ 3 + (a.c4 : R) * w ^ 4 +
  (a.c5 : R) * w ^ 5 + (a.c6 : R) * w ^ 6 + (a.c7 : R) * w ^ 7 + (a.c8 : R) * w ^ 8

theorem map_eval5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Q5) (w : R) :
    f (eval5 a w) = eval5 a (f w) := by
  simp [eval5]

def zero5 : Q5 := ⟨0, 0, 0, 0, 0⟩

theorem eval5_zero5 {R : Type*} [CommRing R] (w : R) : eval5 zero5 w = 0 := by
  simp [eval5, zero5]

def sc5 (c : ℤ) (a : Q5) : Q5 :=
  ⟨c * a.c0, c * a.c1, c * a.c2, c * a.c3, c * a.c4⟩

theorem eval5_sc5 {R : Type*} [CommRing R] (c : ℤ) (a : Q5) (w : R) :
    eval5 (sc5 c a) w = (c : R) * eval5 a w := by
  simp only [eval5, sc5, Int.cast_mul]
  ring

def mul5 (a b : Q5) : Q9 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0,
   a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1,
   a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2,
   a.c3 * b.c4 + a.c4 * b.c3,
   a.c4 * b.c4⟩

theorem eval9_mul5 {R : Type*} [CommRing R] (a b : Q5) (w : R) :
    eval9 (mul5 a b) w = eval5 a w * eval5 b w := by
  simp only [eval9, eval5, mul5, Int.cast_add, Int.cast_mul]
  ring

def zero9 : Q9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def add9 (x y : Q9) : Q9 :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4,
   x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8⟩

theorem eval9_zero9 {R : Type*} [CommRing R] (w : R) : eval9 zero9 w = 0 := by
  simp [eval9, zero9]

theorem eval9_add9 {R : Type*} [CommRing R] (x y : Q9) (w : R) :
    eval9 (add9 x y) w = eval9 x w + eval9 y w := by
  simp only [eval9, add9, Int.cast_add]
  ring

def sub5 (p : Q9) (a : Q5) : Q9 :=
  ⟨p.c0 - a.c0, p.c1 - a.c1, p.c2 - a.c2, p.c3 - a.c3, p.c4 - a.c4, p.c5, p.c6, p.c7, p.c8⟩

theorem eval9_sub5 {R : Type*} [CommRing R] (p : Q9) (a : Q5) (w : R) :
    eval9 (sub5 p a) w = eval9 p w - eval5 a w := by
  simp only [eval9, eval5, sub5, Int.cast_sub]
  ring

def dotList : List (Q5 × Q5) → Q9
  | [] => zero9
  | (a, b) :: rest => add9 (mul5 a b) (dotList rest)

theorem eval9_dotList {R : Type*} [CommRing R] (l : List (Q5 × Q5)) (w : R) :
    eval9 (dotList l) w = (l.map fun ab => eval5 ab.1 w * eval5 ab.2 w).sum := by
  induction l with
  | nil => simp [dotList, eval9_zero9]
  | cons ab rest ih =>
    simp only [dotList, eval9_add9, eval9_mul5, ih, List.map_cons, List.sum_cons]

def checkDivHw (p : Q9) (target : ℤ) : Bool :=
  let c8 := p.c8
  let q3 := c8 / 165888
  let c7 := p.c7 - 27648 * q3
  let q2 := c7 / 165888
  let c6 := p.c6 - 11520 * q3 - 27648 * q2
  let q1 := c6 / 165888
  let c5 := p.c5 - 1680 * q3 - 11520 * q2 - 27648 * q1
  let q0 := c5 / 165888
  let r4 := p.c4 - 264 * q3 - 1680 * q2 - 11520 * q1 - 27648 * q0
  let r3 := p.c3 - 17 * q3 - 264 * q2 - 1680 * q1 - 11520 * q0
  let r2 := p.c2 - 17 * q2 - 264 * q1 - 1680 * q0
  let r1 := p.c1 - 17 * q1 - 264 * q0
  let r0 := p.c0 - target - 17 * q0
  (165888 * q3 == c8) && (165888 * q2 == c7) && (165888 * q1 == c6) && (165888 * q0 == c5) &&
  (r4 == 0) && (r3 == 0) && (r2 == 0) && (r1 == 0) && (r0 == 0)

theorem eval9_eq_of_checkDivHw {R : Type*} [CommRing R] (p : Q9) (target : ℤ) (w : R)
    (hHw : Hw w = 0) (hc : checkDivHw p target = true) :
    eval9 p w = (target : R) := by
  dsimp only [checkDivHw] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨h8, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩, h0⟩
  set q3 : ℤ := p.c8 / 165888
  set q2 : ℤ := (p.c7 - 27648 * q3) / 165888
  set q1 : ℤ := (p.c6 - 11520 * q3 - 27648 * q2) / 165888
  set q0 : ℤ := (p.c5 - 1680 * q3 - 11520 * q2 - 27648 * q1) / 165888
  have e8 : (p.c8 : R) = 165888 * (q3 : R) := by simpa using congrArg (Int.cast : ℤ → R) h8.symm
  have e7 : (p.c7 : R) - 27648 * (q3 : R) = 165888 * (q2 : R) := by
    simpa using congrArg (Int.cast : ℤ → R) h7.symm
  have e6 : (p.c6 : R) - 11520 * (q3 : R) - 27648 * (q2 : R) = 165888 * (q1 : R) := by
    simpa using congrArg (Int.cast : ℤ → R) h6.symm
  have e5 : (p.c5 : R) - 1680 * (q3 : R) - 11520 * (q2 : R) - 27648 * (q1 : R) = 165888 * (q0 : R) := by
    simpa using congrArg (Int.cast : ℤ → R) h5.symm
  have e4 : (p.c4 : R) - 264 * (q3 : R) - 1680 * (q2 : R) - 11520 * (q1 : R) - 27648 * (q0 : R) = 0 := by
    simpa using congrArg (Int.cast : ℤ → R) h4
  have e3 : (p.c3 : R) - 17 * (q3 : R) - 264 * (q2 : R) - 1680 * (q1 : R) - 11520 * (q0 : R) = 0 := by
    simpa using congrArg (Int.cast : ℤ → R) h3
  have e2 : (p.c2 : R) - 17 * (q2 : R) - 264 * (q1 : R) - 1680 * (q0 : R) = 0 := by
    simpa using congrArg (Int.cast : ℤ → R) h2
  have e1 : (p.c1 : R) - 17 * (q1 : R) - 264 * (q0 : R) = 0 := by
    simpa using congrArg (Int.cast : ℤ → R) h1
  have e0 : (p.c0 : R) - (target : R) - 17 * (q0 : R) = 0 := by
    simpa using congrArg (Int.cast : ℤ → R) h0
  unfold eval9
  unfold Hw at hHw
  linear_combination
    e0 + w * e1 + w ^ 2 * e2 + w ^ 3 * e3 + w ^ 4 * e4 +
    w ^ 5 * e5 + w ^ 6 * e6 + w ^ 7 * e7 + w ^ 8 * e8 +
    ((q0 : R) + (q1 : R) * w + (q2 : R) * w ^ 2 + (q3 : R) * w ^ 3) * hHw

end B1Poly5
