import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B1Poly4

structure G1 (R : Type*) where
  c0 : R
  c1 : R
  deriving DecidableEq

def G1.zero {R : Type*} [Zero R] : G1 R := ⟨0, 0⟩
def G1.add {R : Type*} [Add R] (x y : G1 R) : G1 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1⟩
def G1.sub {R : Type*} [Sub R] (x y : G1 R) : G1 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1⟩
def G1.sc {R : Type*} [Mul R] (s : R) (x : G1 R) : G1 R :=
  ⟨s * x.c0, s * x.c1⟩
def G1.map {R S : Type*} (f : R → S) (x : G1 R) : G1 S :=
  ⟨f x.c0, f x.c1⟩
def G1.eval {R : Type*} [CommRing R] (x : G1 R) (r _h _a1 _a0 : R) : R :=
  x.c0 + x.c1 * (r)

@[simp] theorem G1.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G1.zero : G1 R).eval r h a1 a0 = 0 := by simp [G1.eval, G1.zero]
theorem G1.eval_add {R : Type*} [CommRing R] (x y : G1 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G1.eval, G1.add]; ring
theorem G1.eval_sub {R : Type*} [CommRing R] (x y : G1 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G1.eval, G1.sub]; ring
theorem G1.eval_sc {R : Type*} [CommRing R] (s : R) (x : G1 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G1.eval, G1.sc]; ring
theorem G1.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G1.zero : G1 R).map f = G1.zero := by simp [G1.map, G1.zero]
theorem G1.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G1 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G1.map, G1.add]
theorem G1.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G1 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G1.map, G1.sub]
theorem G1.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G1 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G1.map, G1.sc]

structure G2 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq

def G2.zero {R : Type*} [Zero R] : G2 R := ⟨0, 0, 0, 0⟩
def G2.add {R : Type*} [Add R] (x y : G2 R) : G2 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
def G2.sub {R : Type*} [Sub R] (x y : G2 R) : G2 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩
def G2.sc {R : Type*} [Mul R] (s : R) (x : G2 R) : G2 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3⟩
def G2.map {R S : Type*} (f : R → S) (x : G2 R) : G2 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3⟩
def G2.eval {R : Type*} [CommRing R] (x : G2 R) (r h _a1 _a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h)

@[simp] theorem G2.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G2.zero : G2 R).eval r h a1 a0 = 0 := by simp [G2.eval, G2.zero]
theorem G2.eval_add {R : Type*} [CommRing R] (x y : G2 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G2.eval, G2.add]; ring
theorem G2.eval_sub {R : Type*} [CommRing R] (x y : G2 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G2.eval, G2.sub]; ring
theorem G2.eval_sc {R : Type*} [CommRing R] (s : R) (x : G2 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G2.eval, G2.sc]; ring
theorem G2.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G2.zero : G2 R).map f = G2.zero := by simp [G2.map, G2.zero]
theorem G2.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G2 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G2.map, G2.add]
theorem G2.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G2 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G2.map, G2.sub]
theorem G2.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G2 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G2.map, G2.sc]

structure G3 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  deriving DecidableEq

def G3.zero {R : Type*} [Zero R] : G3 R := ⟨0, 0, 0, 0, 0, 0, 0⟩
def G3.add {R : Type*} [Add R] (x y : G3 R) : G3 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6⟩
def G3.sub {R : Type*} [Sub R] (x y : G3 R) : G3 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6⟩
def G3.sc {R : Type*} [Mul R] (s : R) (x : G3 R) : G3 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3, s * x.c4, s * x.c5, s * x.c6⟩
def G3.map {R S : Type*} (f : R → S) (x : G3 R) : G3 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6⟩
def G3.eval {R : Type*} [CommRing R] (x : G3 R) (r h a1 _a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h) + x.c4 * (r ^ 3) + x.c5 * (r * h) + x.c6 * (a1)

@[simp] theorem G3.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G3.zero : G3 R).eval r h a1 a0 = 0 := by simp [G3.eval, G3.zero]
theorem G3.eval_add {R : Type*} [CommRing R] (x y : G3 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G3.eval, G3.add]; ring
theorem G3.eval_sub {R : Type*} [CommRing R] (x y : G3 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G3.eval, G3.sub]; ring
theorem G3.eval_sc {R : Type*} [CommRing R] (s : R) (x : G3 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G3.eval, G3.sc]; ring
theorem G3.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G3.zero : G3 R).map f = G3.zero := by simp [G3.map, G3.zero]
theorem G3.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G3 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G3.map, G3.add]
theorem G3.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G3 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G3.map, G3.sub]
theorem G3.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G3 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G3.map, G3.sc]

structure G4 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R
  deriving DecidableEq

def G4.zero {R : Type*} [Zero R] : G4 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def G4.add {R : Type*} [Add R] (x y : G4 R) : G4 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10, x.c11 + y.c11⟩
def G4.sub {R : Type*} [Sub R] (x y : G4 R) : G4 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7, x.c8 - y.c8, x.c9 - y.c9, x.c10 - y.c10, x.c11 - y.c11⟩
def G4.sc {R : Type*} [Mul R] (s : R) (x : G4 R) : G4 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3, s * x.c4, s * x.c5, s * x.c6, s * x.c7, s * x.c8, s * x.c9, s * x.c10, s * x.c11⟩
def G4.map {R S : Type*} (f : R → S) (x : G4 R) : G4 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6, f x.c7, f x.c8, f x.c9, f x.c10, f x.c11⟩
def G4.eval {R : Type*} [CommRing R] (x : G4 R) (r h a1 a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h) + x.c4 * (r ^ 3) + x.c5 * (r * h) + x.c6 * (a1) + x.c7 * (r ^ 4) + x.c8 * (r ^ 2 * h) + x.c9 * (h ^ 2) + x.c10 * (r * a1) + x.c11 * (a0)

@[simp] theorem G4.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G4.zero : G4 R).eval r h a1 a0 = 0 := by simp [G4.eval, G4.zero]
theorem G4.eval_add {R : Type*} [CommRing R] (x y : G4 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G4.eval, G4.add]; ring
theorem G4.eval_sub {R : Type*} [CommRing R] (x y : G4 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G4.eval, G4.sub]; ring
theorem G4.eval_sc {R : Type*} [CommRing R] (s : R) (x : G4 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G4.eval, G4.sc]; ring
theorem G4.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G4.zero : G4 R).map f = G4.zero := by simp [G4.map, G4.zero]
theorem G4.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G4 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G4.map, G4.add]
theorem G4.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G4 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G4.map, G4.sub]
theorem G4.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G4 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G4.map, G4.sc]

structure G5 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R
  c12 : R
  c13 : R
  c14 : R
  c15 : R
  c16 : R
  c17 : R
  deriving DecidableEq

def G5.zero {R : Type*} [Zero R] : G5 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def G5.add {R : Type*} [Add R] (x y : G5 R) : G5 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10, x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13, x.c14 + y.c14, x.c15 + y.c15, x.c16 + y.c16, x.c17 + y.c17⟩
def G5.sub {R : Type*} [Sub R] (x y : G5 R) : G5 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7, x.c8 - y.c8, x.c9 - y.c9, x.c10 - y.c10, x.c11 - y.c11, x.c12 - y.c12, x.c13 - y.c13, x.c14 - y.c14, x.c15 - y.c15, x.c16 - y.c16, x.c17 - y.c17⟩
def G5.sc {R : Type*} [Mul R] (s : R) (x : G5 R) : G5 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3, s * x.c4, s * x.c5, s * x.c6, s * x.c7, s * x.c8, s * x.c9, s * x.c10, s * x.c11, s * x.c12, s * x.c13, s * x.c14, s * x.c15, s * x.c16, s * x.c17⟩
def G5.map {R S : Type*} (f : R → S) (x : G5 R) : G5 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6, f x.c7, f x.c8, f x.c9, f x.c10, f x.c11, f x.c12, f x.c13, f x.c14, f x.c15, f x.c16, f x.c17⟩
def G5.eval {R : Type*} [CommRing R] (x : G5 R) (r h a1 a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h) + x.c4 * (r ^ 3) + x.c5 * (r * h) + x.c6 * (a1) + x.c7 * (r ^ 4) + x.c8 * (r ^ 2 * h) + x.c9 * (h ^ 2) + x.c10 * (r * a1) + x.c11 * (a0) + x.c12 * (r ^ 5) + x.c13 * (r ^ 3 * h) + x.c14 * (r * h ^ 2) + x.c15 * (r ^ 2 * a1) + x.c16 * (h * a1) + x.c17 * (r * a0)

@[simp] theorem G5.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G5.zero : G5 R).eval r h a1 a0 = 0 := by simp [G5.eval, G5.zero]
theorem G5.eval_add {R : Type*} [CommRing R] (x y : G5 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G5.eval, G5.add]; ring
theorem G5.eval_sub {R : Type*} [CommRing R] (x y : G5 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G5.eval, G5.sub]; ring
theorem G5.eval_sc {R : Type*} [CommRing R] (s : R) (x : G5 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G5.eval, G5.sc]; ring
theorem G5.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G5.zero : G5 R).map f = G5.zero := by simp [G5.map, G5.zero]
theorem G5.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G5 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G5.map, G5.add]
theorem G5.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G5 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G5.map, G5.sub]
theorem G5.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G5 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G5.map, G5.sc]

structure G6 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R
  c12 : R
  c13 : R
  c14 : R
  c15 : R
  c16 : R
  c17 : R
  c18 : R
  c19 : R
  c20 : R
  c21 : R
  c22 : R
  c23 : R
  c24 : R
  c25 : R
  c26 : R
  deriving DecidableEq

def G6.zero {R : Type*} [Zero R] : G6 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def G6.add {R : Type*} [Add R] (x y : G6 R) : G6 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10, x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13, x.c14 + y.c14, x.c15 + y.c15, x.c16 + y.c16, x.c17 + y.c17, x.c18 + y.c18, x.c19 + y.c19, x.c20 + y.c20, x.c21 + y.c21, x.c22 + y.c22, x.c23 + y.c23, x.c24 + y.c24, x.c25 + y.c25, x.c26 + y.c26⟩
def G6.sub {R : Type*} [Sub R] (x y : G6 R) : G6 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7, x.c8 - y.c8, x.c9 - y.c9, x.c10 - y.c10, x.c11 - y.c11, x.c12 - y.c12, x.c13 - y.c13, x.c14 - y.c14, x.c15 - y.c15, x.c16 - y.c16, x.c17 - y.c17, x.c18 - y.c18, x.c19 - y.c19, x.c20 - y.c20, x.c21 - y.c21, x.c22 - y.c22, x.c23 - y.c23, x.c24 - y.c24, x.c25 - y.c25, x.c26 - y.c26⟩
def G6.sc {R : Type*} [Mul R] (s : R) (x : G6 R) : G6 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3, s * x.c4, s * x.c5, s * x.c6, s * x.c7, s * x.c8, s * x.c9, s * x.c10, s * x.c11, s * x.c12, s * x.c13, s * x.c14, s * x.c15, s * x.c16, s * x.c17, s * x.c18, s * x.c19, s * x.c20, s * x.c21, s * x.c22, s * x.c23, s * x.c24, s * x.c25, s * x.c26⟩
def G6.map {R S : Type*} (f : R → S) (x : G6 R) : G6 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6, f x.c7, f x.c8, f x.c9, f x.c10, f x.c11, f x.c12, f x.c13, f x.c14, f x.c15, f x.c16, f x.c17, f x.c18, f x.c19, f x.c20, f x.c21, f x.c22, f x.c23, f x.c24, f x.c25, f x.c26⟩
def G6.eval {R : Type*} [CommRing R] (x : G6 R) (r h a1 a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h) + x.c4 * (r ^ 3) + x.c5 * (r * h) + x.c6 * (a1) + x.c7 * (r ^ 4) + x.c8 * (r ^ 2 * h) + x.c9 * (h ^ 2) + x.c10 * (r * a1) + x.c11 * (a0) + x.c12 * (r ^ 5) + x.c13 * (r ^ 3 * h) + x.c14 * (r * h ^ 2) + x.c15 * (r ^ 2 * a1) + x.c16 * (h * a1) + x.c17 * (r * a0) + x.c18 * (r ^ 6) + x.c19 * (r ^ 4 * h) + x.c20 * (r ^ 2 * h ^ 2) + x.c21 * (h ^ 3) + x.c22 * (r ^ 3 * a1) + x.c23 * (r * h * a1) + x.c24 * (a1 ^ 2) + x.c25 * (r ^ 2 * a0) + x.c26 * (h * a0)

@[simp] theorem G6.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G6.zero : G6 R).eval r h a1 a0 = 0 := by simp [G6.eval, G6.zero]
theorem G6.eval_add {R : Type*} [CommRing R] (x y : G6 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G6.eval, G6.add]; ring
theorem G6.eval_sub {R : Type*} [CommRing R] (x y : G6 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G6.eval, G6.sub]; ring
theorem G6.eval_sc {R : Type*} [CommRing R] (s : R) (x : G6 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G6.eval, G6.sc]; ring
theorem G6.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G6.zero : G6 R).map f = G6.zero := by simp [G6.map, G6.zero]
theorem G6.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G6 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G6.map, G6.add]
theorem G6.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G6 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G6.map, G6.sub]
theorem G6.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G6 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G6.map, G6.sc]

structure G7 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R
  c12 : R
  c13 : R
  c14 : R
  c15 : R
  c16 : R
  c17 : R
  c18 : R
  c19 : R
  c20 : R
  c21 : R
  c22 : R
  c23 : R
  c24 : R
  c25 : R
  c26 : R
  c27 : R
  c28 : R
  c29 : R
  c30 : R
  c31 : R
  c32 : R
  c33 : R
  c34 : R
  c35 : R
  c36 : R
  c37 : R
  deriving DecidableEq

def G7.zero {R : Type*} [Zero R] : G7 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def G7.add {R : Type*} [Add R] (x y : G7 R) : G7 R :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7, x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10, x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13, x.c14 + y.c14, x.c15 + y.c15, x.c16 + y.c16, x.c17 + y.c17, x.c18 + y.c18, x.c19 + y.c19, x.c20 + y.c20, x.c21 + y.c21, x.c22 + y.c22, x.c23 + y.c23, x.c24 + y.c24, x.c25 + y.c25, x.c26 + y.c26, x.c27 + y.c27, x.c28 + y.c28, x.c29 + y.c29, x.c30 + y.c30, x.c31 + y.c31, x.c32 + y.c32, x.c33 + y.c33, x.c34 + y.c34, x.c35 + y.c35, x.c36 + y.c36, x.c37 + y.c37⟩
def G7.sub {R : Type*} [Sub R] (x y : G7 R) : G7 R :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7, x.c8 - y.c8, x.c9 - y.c9, x.c10 - y.c10, x.c11 - y.c11, x.c12 - y.c12, x.c13 - y.c13, x.c14 - y.c14, x.c15 - y.c15, x.c16 - y.c16, x.c17 - y.c17, x.c18 - y.c18, x.c19 - y.c19, x.c20 - y.c20, x.c21 - y.c21, x.c22 - y.c22, x.c23 - y.c23, x.c24 - y.c24, x.c25 - y.c25, x.c26 - y.c26, x.c27 - y.c27, x.c28 - y.c28, x.c29 - y.c29, x.c30 - y.c30, x.c31 - y.c31, x.c32 - y.c32, x.c33 - y.c33, x.c34 - y.c34, x.c35 - y.c35, x.c36 - y.c36, x.c37 - y.c37⟩
def G7.sc {R : Type*} [Mul R] (s : R) (x : G7 R) : G7 R :=
  ⟨s * x.c0, s * x.c1, s * x.c2, s * x.c3, s * x.c4, s * x.c5, s * x.c6, s * x.c7, s * x.c8, s * x.c9, s * x.c10, s * x.c11, s * x.c12, s * x.c13, s * x.c14, s * x.c15, s * x.c16, s * x.c17, s * x.c18, s * x.c19, s * x.c20, s * x.c21, s * x.c22, s * x.c23, s * x.c24, s * x.c25, s * x.c26, s * x.c27, s * x.c28, s * x.c29, s * x.c30, s * x.c31, s * x.c32, s * x.c33, s * x.c34, s * x.c35, s * x.c36, s * x.c37⟩
def G7.map {R S : Type*} (f : R → S) (x : G7 R) : G7 S :=
  ⟨f x.c0, f x.c1, f x.c2, f x.c3, f x.c4, f x.c5, f x.c6, f x.c7, f x.c8, f x.c9, f x.c10, f x.c11, f x.c12, f x.c13, f x.c14, f x.c15, f x.c16, f x.c17, f x.c18, f x.c19, f x.c20, f x.c21, f x.c22, f x.c23, f x.c24, f x.c25, f x.c26, f x.c27, f x.c28, f x.c29, f x.c30, f x.c31, f x.c32, f x.c33, f x.c34, f x.c35, f x.c36, f x.c37⟩
def G7.eval {R : Type*} [CommRing R] (x : G7 R) (r h a1 a0 : R) : R :=
  x.c0 + x.c1 * (r) + x.c2 * (r ^ 2) + x.c3 * (h) + x.c4 * (r ^ 3) + x.c5 * (r * h) + x.c6 * (a1) + x.c7 * (r ^ 4) + x.c8 * (r ^ 2 * h) + x.c9 * (h ^ 2) + x.c10 * (r * a1) + x.c11 * (a0) + x.c12 * (r ^ 5) + x.c13 * (r ^ 3 * h) + x.c14 * (r * h ^ 2) + x.c15 * (r ^ 2 * a1) + x.c16 * (h * a1) + x.c17 * (r * a0) + x.c18 * (r ^ 6) + x.c19 * (r ^ 4 * h) + x.c20 * (r ^ 2 * h ^ 2) + x.c21 * (h ^ 3) + x.c22 * (r ^ 3 * a1) + x.c23 * (r * h * a1) + x.c24 * (a1 ^ 2) + x.c25 * (r ^ 2 * a0) + x.c26 * (h * a0) + x.c27 * (r ^ 7) + x.c28 * (r ^ 5 * h) + x.c29 * (r ^ 3 * h ^ 2) + x.c30 * (r * h ^ 3) + x.c31 * (r ^ 4 * a1) + x.c32 * (r ^ 2 * h * a1) + x.c33 * (h ^ 2 * a1) + x.c34 * (r * a1 ^ 2) + x.c35 * (r ^ 3 * a0) + x.c36 * (r * h * a0) + x.c37 * (a1 * a0)

@[simp] theorem G7.eval_zero {R : Type*} [CommRing R] (r h a1 a0 : R) :
    (G7.zero : G7 R).eval r h a1 a0 = 0 := by simp [G7.eval, G7.zero]
theorem G7.eval_add {R : Type*} [CommRing R] (x y : G7 R) (r h a1 a0 : R) :
    (x.add y).eval r h a1 a0 = x.eval r h a1 a0 + y.eval r h a1 a0 := by simp only [G7.eval, G7.add]; ring
theorem G7.eval_sub {R : Type*} [CommRing R] (x y : G7 R) (r h a1 a0 : R) :
    (x.sub y).eval r h a1 a0 = x.eval r h a1 a0 - y.eval r h a1 a0 := by simp only [G7.eval, G7.sub]; ring
theorem G7.eval_sc {R : Type*} [CommRing R] (s : R) (x : G7 R) (r h a1 a0 : R) :
    (x.sc s).eval r h a1 a0 = s * x.eval r h a1 a0 := by simp only [G7.eval, G7.sc]; ring
theorem G7.map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (G7.zero : G7 R).map f = G7.zero := by simp [G7.map, G7.zero]
theorem G7.map_add {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G7 R) :
    (x.add y).map f = (x.map f).add (y.map f) := by simp [G7.map, G7.add]
theorem G7.map_sub {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : G7 R) :
    (x.sub y).map f = (x.map f).sub (y.map f) := by simp [G7.map, G7.sub]
theorem G7.map_sc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) (x : G7 R) :
    (x.sc s).map f = (x.map f).sc (f s) := by simp [G7.map, G7.sc]

def G1.const {R : Type*} [Zero R] (c : R) : G1 R := ⟨c, 0⟩
def G2.const {R : Type*} [Zero R] (c : R) : G2 R := ⟨c, 0, 0, 0⟩
def G3.const {R : Type*} [Zero R] (c : R) : G3 R := ⟨c, 0, 0, 0, 0, 0, 0⟩
def G4.const {R : Type*} [Zero R] (c : R) : G4 R := ⟨c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def G1.varR {R : Type*} [Zero R] (c : R) : G1 R := ⟨0, c⟩
def G2.varH {R : Type*} [Zero R] (c : R) : G2 R := ⟨0, 0, 0, c⟩
def G3.varA1 {R : Type*} [Zero R] (c : R) : G3 R := ⟨0, 0, 0, 0, 0, 0, c⟩
def G3.varB1 {R : Type*} [CommRing R] (s4d11 sR sH : R) : G3 R := ⟨s4d11, sR, 0, sH, 0, 0, 0⟩
def G4.varA0 {R : Type*} [Zero R] (c : R) : G4 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, c⟩

def mul11 {R : Type*} [CommRing R] (x : G1 R) (y : G1 R) : G2 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c1 * y.c1,
   0⟩
theorem eval_mul11 {R : Type*} [CommRing R] (x : G1 R) (y : G1 R) (r h a1 a0 : R) :
    (mul11 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G2.eval, G1.eval, G1.eval, mul11]; ring
theorem map_mul11 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G1 R) :
    (mul11 x y).map f = mul11 (x.map f) (y.map f) := by
  simp [G2.map, G1.map, G1.map, mul11]

def mul12 {R : Type*} [CommRing R] (x : G1 R) (y : G2 R) : G3 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1,
   x.c0 * y.c3,
   x.c1 * y.c2,
   x.c1 * y.c3,
   0⟩
theorem eval_mul12 {R : Type*} [CommRing R] (x : G1 R) (y : G2 R) (r h a1 a0 : R) :
    (mul12 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G3.eval, G1.eval, G2.eval, mul12]; ring
theorem map_mul12 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G2 R) :
    (mul12 x y).map f = mul12 (x.map f) (y.map f) := by
  simp [G3.map, G1.map, G2.map, mul12]

def mul13 {R : Type*} [CommRing R] (x : G1 R) (y : G3 R) : G4 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1,
   x.c0 * y.c3,
   x.c0 * y.c4 + x.c1 * y.c2,
   x.c0 * y.c5 + x.c1 * y.c3,
   x.c0 * y.c6,
   x.c1 * y.c4,
   x.c1 * y.c5,
   0,
   x.c1 * y.c6,
   0⟩
theorem eval_mul13 {R : Type*} [CommRing R] (x : G1 R) (y : G3 R) (r h a1 a0 : R) :
    (mul13 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G4.eval, G1.eval, G3.eval, mul13]; ring
theorem map_mul13 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G3 R) :
    (mul13 x y).map f = mul13 (x.map f) (y.map f) := by
  simp [G4.map, G1.map, G3.map, mul13]

def mul14 {R : Type*} [CommRing R] (x : G1 R) (y : G4 R) : G5 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1,
   x.c0 * y.c3,
   x.c0 * y.c4 + x.c1 * y.c2,
   x.c0 * y.c5 + x.c1 * y.c3,
   x.c0 * y.c6,
   x.c0 * y.c7 + x.c1 * y.c4,
   x.c0 * y.c8 + x.c1 * y.c5,
   x.c0 * y.c9,
   x.c0 * y.c10 + x.c1 * y.c6,
   x.c0 * y.c11,
   x.c1 * y.c7,
   x.c1 * y.c8,
   x.c1 * y.c9,
   x.c1 * y.c10,
   0,
   x.c1 * y.c11⟩
theorem eval_mul14 {R : Type*} [CommRing R] (x : G1 R) (y : G4 R) (r h a1 a0 : R) :
    (mul14 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G5.eval, G1.eval, G4.eval, mul14]; ring
theorem map_mul14 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G4 R) :
    (mul14 x y).map f = mul14 (x.map f) (y.map f) := by
  simp [G5.map, G1.map, G4.map, mul14]

def mul15 {R : Type*} [CommRing R] (x : G1 R) (y : G5 R) : G6 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1,
   x.c0 * y.c3,
   x.c0 * y.c4 + x.c1 * y.c2,
   x.c0 * y.c5 + x.c1 * y.c3,
   x.c0 * y.c6,
   x.c0 * y.c7 + x.c1 * y.c4,
   x.c0 * y.c8 + x.c1 * y.c5,
   x.c0 * y.c9,
   x.c0 * y.c10 + x.c1 * y.c6,
   x.c0 * y.c11,
   x.c0 * y.c12 + x.c1 * y.c7,
   x.c0 * y.c13 + x.c1 * y.c8,
   x.c0 * y.c14 + x.c1 * y.c9,
   x.c0 * y.c15 + x.c1 * y.c10,
   x.c0 * y.c16,
   x.c0 * y.c17 + x.c1 * y.c11,
   x.c1 * y.c12,
   x.c1 * y.c13,
   x.c1 * y.c14,
   0,
   x.c1 * y.c15,
   x.c1 * y.c16,
   0,
   x.c1 * y.c17,
   0⟩
theorem eval_mul15 {R : Type*} [CommRing R] (x : G1 R) (y : G5 R) (r h a1 a0 : R) :
    (mul15 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G6.eval, G1.eval, G5.eval, mul15]; ring
theorem map_mul15 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G5 R) :
    (mul15 x y).map f = mul15 (x.map f) (y.map f) := by
  simp [G6.map, G1.map, G5.map, mul15]

def mul16 {R : Type*} [CommRing R] (x : G1 R) (y : G6 R) : G7 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1,
   x.c0 * y.c3,
   x.c0 * y.c4 + x.c1 * y.c2,
   x.c0 * y.c5 + x.c1 * y.c3,
   x.c0 * y.c6,
   x.c0 * y.c7 + x.c1 * y.c4,
   x.c0 * y.c8 + x.c1 * y.c5,
   x.c0 * y.c9,
   x.c0 * y.c10 + x.c1 * y.c6,
   x.c0 * y.c11,
   x.c0 * y.c12 + x.c1 * y.c7,
   x.c0 * y.c13 + x.c1 * y.c8,
   x.c0 * y.c14 + x.c1 * y.c9,
   x.c0 * y.c15 + x.c1 * y.c10,
   x.c0 * y.c16,
   x.c0 * y.c17 + x.c1 * y.c11,
   x.c0 * y.c18 + x.c1 * y.c12,
   x.c0 * y.c19 + x.c1 * y.c13,
   x.c0 * y.c20 + x.c1 * y.c14,
   x.c0 * y.c21,
   x.c0 * y.c22 + x.c1 * y.c15,
   x.c0 * y.c23 + x.c1 * y.c16,
   x.c0 * y.c24,
   x.c0 * y.c25 + x.c1 * y.c17,
   x.c0 * y.c26,
   x.c1 * y.c18,
   x.c1 * y.c19,
   x.c1 * y.c20,
   x.c1 * y.c21,
   x.c1 * y.c22,
   x.c1 * y.c23,
   0,
   x.c1 * y.c24,
   x.c1 * y.c25,
   x.c1 * y.c26,
   0⟩
theorem eval_mul16 {R : Type*} [CommRing R] (x : G1 R) (y : G6 R) (r h a1 a0 : R) :
    (mul16 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G7.eval, G1.eval, G6.eval, mul16]; ring
theorem map_mul16 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G1 R) (y : G6 R) :
    (mul16 x y).map f = mul16 (x.map f) (y.map f) := by
  simp [G7.map, G1.map, G6.map, mul16]

def mul22 {R : Type*} [CommRing R] (x : G2 R) (y : G2 R) : G4 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c1 * y.c2 + x.c2 * y.c1,
   x.c1 * y.c3 + x.c3 * y.c1,
   0,
   x.c2 * y.c2,
   x.c2 * y.c3 + x.c3 * y.c2,
   x.c3 * y.c3,
   0,
   0⟩
theorem eval_mul22 {R : Type*} [CommRing R] (x : G2 R) (y : G2 R) (r h a1 a0 : R) :
    (mul22 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G4.eval, G2.eval, G2.eval, mul22]; ring
theorem map_mul22 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G2 R) (y : G2 R) :
    (mul22 x y).map f = mul22 (x.map f) (y.map f) := by
  simp [G4.map, G2.map, G2.map, mul22]

def mul23 {R : Type*} [CommRing R] (x : G2 R) (y : G3 R) : G5 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c2 + x.c2 * y.c1,
   x.c0 * y.c5 + x.c1 * y.c3 + x.c3 * y.c1,
   x.c0 * y.c6,
   x.c1 * y.c4 + x.c2 * y.c2,
   x.c1 * y.c5 + x.c2 * y.c3 + x.c3 * y.c2,
   x.c3 * y.c3,
   x.c1 * y.c6,
   0,
   x.c2 * y.c4,
   x.c2 * y.c5 + x.c3 * y.c4,
   x.c3 * y.c5,
   x.c2 * y.c6,
   x.c3 * y.c6,
   0⟩
theorem eval_mul23 {R : Type*} [CommRing R] (x : G2 R) (y : G3 R) (r h a1 a0 : R) :
    (mul23 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G5.eval, G2.eval, G3.eval, mul23]; ring
theorem map_mul23 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G2 R) (y : G3 R) :
    (mul23 x y).map f = mul23 (x.map f) (y.map f) := by
  simp [G5.map, G2.map, G3.map, mul23]

def mul24 {R : Type*} [CommRing R] (x : G2 R) (y : G4 R) : G6 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c2 + x.c2 * y.c1,
   x.c0 * y.c5 + x.c1 * y.c3 + x.c3 * y.c1,
   x.c0 * y.c6,
   x.c0 * y.c7 + x.c1 * y.c4 + x.c2 * y.c2,
   x.c0 * y.c8 + x.c1 * y.c5 + x.c2 * y.c3 + x.c3 * y.c2,
   x.c0 * y.c9 + x.c3 * y.c3,
   x.c0 * y.c10 + x.c1 * y.c6,
   x.c0 * y.c11,
   x.c1 * y.c7 + x.c2 * y.c4,
   x.c1 * y.c8 + x.c2 * y.c5 + x.c3 * y.c4,
   x.c1 * y.c9 + x.c3 * y.c5,
   x.c1 * y.c10 + x.c2 * y.c6,
   x.c3 * y.c6,
   x.c1 * y.c11,
   x.c2 * y.c7,
   x.c2 * y.c8 + x.c3 * y.c7,
   x.c2 * y.c9 + x.c3 * y.c8,
   x.c3 * y.c9,
   x.c2 * y.c10,
   x.c3 * y.c10,
   0,
   x.c2 * y.c11,
   x.c3 * y.c11⟩
theorem eval_mul24 {R : Type*} [CommRing R] (x : G2 R) (y : G4 R) (r h a1 a0 : R) :
    (mul24 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G6.eval, G2.eval, G4.eval, mul24]; ring
theorem map_mul24 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G2 R) (y : G4 R) :
    (mul24 x y).map f = mul24 (x.map f) (y.map f) := by
  simp [G6.map, G2.map, G4.map, mul24]

def mul25 {R : Type*} [CommRing R] (x : G2 R) (y : G5 R) : G7 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c2 + x.c2 * y.c1,
   x.c0 * y.c5 + x.c1 * y.c3 + x.c3 * y.c1,
   x.c0 * y.c6,
   x.c0 * y.c7 + x.c1 * y.c4 + x.c2 * y.c2,
   x.c0 * y.c8 + x.c1 * y.c5 + x.c2 * y.c3 + x.c3 * y.c2,
   x.c0 * y.c9 + x.c3 * y.c3,
   x.c0 * y.c10 + x.c1 * y.c6,
   x.c0 * y.c11,
   x.c0 * y.c12 + x.c1 * y.c7 + x.c2 * y.c4,
   x.c0 * y.c13 + x.c1 * y.c8 + x.c2 * y.c5 + x.c3 * y.c4,
   x.c0 * y.c14 + x.c1 * y.c9 + x.c3 * y.c5,
   x.c0 * y.c15 + x.c1 * y.c10 + x.c2 * y.c6,
   x.c0 * y.c16 + x.c3 * y.c6,
   x.c0 * y.c17 + x.c1 * y.c11,
   x.c1 * y.c12 + x.c2 * y.c7,
   x.c1 * y.c13 + x.c2 * y.c8 + x.c3 * y.c7,
   x.c1 * y.c14 + x.c2 * y.c9 + x.c3 * y.c8,
   x.c3 * y.c9,
   x.c1 * y.c15 + x.c2 * y.c10,
   x.c1 * y.c16 + x.c3 * y.c10,
   0,
   x.c1 * y.c17 + x.c2 * y.c11,
   x.c3 * y.c11,
   x.c2 * y.c12,
   x.c2 * y.c13 + x.c3 * y.c12,
   x.c2 * y.c14 + x.c3 * y.c13,
   x.c3 * y.c14,
   x.c2 * y.c15,
   x.c2 * y.c16 + x.c3 * y.c15,
   x.c3 * y.c16,
   0,
   x.c2 * y.c17,
   x.c3 * y.c17,
   0⟩
theorem eval_mul25 {R : Type*} [CommRing R] (x : G2 R) (y : G5 R) (r h a1 a0 : R) :
    (mul25 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G7.eval, G2.eval, G5.eval, mul25]; ring
theorem map_mul25 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G2 R) (y : G5 R) :
    (mul25 x y).map f = mul25 (x.map f) (y.map f) := by
  simp [G7.map, G2.map, G5.map, mul25]

def mul33 {R : Type*} [CommRing R] (x : G3 R) (y : G3 R) : G6 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c2 + x.c2 * y.c1 + x.c4 * y.c0,
   x.c0 * y.c5 + x.c1 * y.c3 + x.c3 * y.c1 + x.c5 * y.c0,
   x.c0 * y.c6 + x.c6 * y.c0,
   x.c1 * y.c4 + x.c2 * y.c2 + x.c4 * y.c1,
   x.c1 * y.c5 + x.c2 * y.c3 + x.c3 * y.c2 + x.c5 * y.c1,
   x.c3 * y.c3,
   x.c1 * y.c6 + x.c6 * y.c1,
   0,
   x.c2 * y.c4 + x.c4 * y.c2,
   x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2,
   x.c3 * y.c5 + x.c5 * y.c3,
   x.c2 * y.c6 + x.c6 * y.c2,
   x.c3 * y.c6 + x.c6 * y.c3,
   0,
   x.c4 * y.c4,
   x.c4 * y.c5 + x.c5 * y.c4,
   x.c5 * y.c5,
   0,
   x.c4 * y.c6 + x.c6 * y.c4,
   x.c5 * y.c6 + x.c6 * y.c5,
   x.c6 * y.c6,
   0,
   0⟩
theorem eval_mul33 {R : Type*} [CommRing R] (x : G3 R) (y : G3 R) (r h a1 a0 : R) :
    (mul33 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G6.eval, G3.eval, G3.eval, mul33]; ring
theorem map_mul33 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G3 R) (y : G3 R) :
    (mul33 x y).map f = mul33 (x.map f) (y.map f) := by
  simp [G6.map, G3.map, G3.map, mul33]

def mul34 {R : Type*} [CommRing R] (x : G3 R) (y : G4 R) : G7 R :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
   x.c0 * y.c3 + x.c3 * y.c0,
   x.c0 * y.c4 + x.c1 * y.c2 + x.c2 * y.c1 + x.c4 * y.c0,
   x.c0 * y.c5 + x.c1 * y.c3 + x.c3 * y.c1 + x.c5 * y.c0,
   x.c0 * y.c6 + x.c6 * y.c0,
   x.c0 * y.c7 + x.c1 * y.c4 + x.c2 * y.c2 + x.c4 * y.c1,
   x.c0 * y.c8 + x.c1 * y.c5 + x.c2 * y.c3 + x.c3 * y.c2 + x.c5 * y.c1,
   x.c0 * y.c9 + x.c3 * y.c3,
   x.c0 * y.c10 + x.c1 * y.c6 + x.c6 * y.c1,
   x.c0 * y.c11,
   x.c1 * y.c7 + x.c2 * y.c4 + x.c4 * y.c2,
   x.c1 * y.c8 + x.c2 * y.c5 + x.c3 * y.c4 + x.c4 * y.c3 + x.c5 * y.c2,
   x.c1 * y.c9 + x.c3 * y.c5 + x.c5 * y.c3,
   x.c1 * y.c10 + x.c2 * y.c6 + x.c6 * y.c2,
   x.c3 * y.c6 + x.c6 * y.c3,
   x.c1 * y.c11,
   x.c2 * y.c7 + x.c4 * y.c4,
   x.c2 * y.c8 + x.c3 * y.c7 + x.c4 * y.c5 + x.c5 * y.c4,
   x.c2 * y.c9 + x.c3 * y.c8 + x.c5 * y.c5,
   x.c3 * y.c9,
   x.c2 * y.c10 + x.c4 * y.c6 + x.c6 * y.c4,
   x.c3 * y.c10 + x.c5 * y.c6 + x.c6 * y.c5,
   x.c6 * y.c6,
   x.c2 * y.c11,
   x.c3 * y.c11,
   x.c4 * y.c7,
   x.c4 * y.c8 + x.c5 * y.c7,
   x.c4 * y.c9 + x.c5 * y.c8,
   x.c5 * y.c9,
   x.c4 * y.c10 + x.c6 * y.c7,
   x.c5 * y.c10 + x.c6 * y.c8,
   x.c6 * y.c9,
   x.c6 * y.c10,
   x.c4 * y.c11,
   x.c5 * y.c11,
   x.c6 * y.c11⟩
theorem eval_mul34 {R : Type*} [CommRing R] (x : G3 R) (y : G4 R) (r h a1 a0 : R) :
    (mul34 x y).eval r h a1 a0 = x.eval r h a1 a0 * y.eval r h a1 a0 := by
  simp only [G7.eval, G3.eval, G4.eval, mul34]; ring
theorem map_mul34 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : G3 R) (y : G4 R) :
    (mul34 x y).map f = mul34 (x.map f) (y.map f) := by
  simp [G7.map, G3.map, G4.map, mul34]

end B1Poly4
