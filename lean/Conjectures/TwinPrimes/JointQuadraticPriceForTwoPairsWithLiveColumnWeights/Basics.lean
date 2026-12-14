import Mathlib

namespace Joint
open Finset
noncomputable section
open scoped Classical

def m : ℝ := 25/64
def unit := Set.Icc (0:ℝ) 1
def x (a b : ℝ) := ![a,1-a,b,1-b]
def y (u v : ℝ) := ![u,v,1-u,1-v]
def ok (a b u v : ℝ) (q : Fin 4 → ℝ) :=
  a ∈ unit ∧ b ∈ unit ∧ u ∈ unit ∧ v ∈ unit ∧ ∀ i, q i ∈ Set.Icc 0 (x a b i*y u v i)
def loss (R h C u v : ℝ) (q : Fin 4 → ℝ) :=
  (∑ i, q i^2)+h*2*(q 0*q 1+q 2*q 3)-R*(∑ i, y u v i*q i)-C*(∑ i, q i)-m*(1-R)*(1+h)+5*C/4
def good (R h C : ℝ) :=
  R ∈ unit ∧ h ∈ Set.Icc (-1:ℝ) 1 ∧ ∀ a b u v q, ok a b u v q → 0 ≤ loss R h C u v q

def row (R h C u v z : ℝ) :=
  ((1-z)*u)^2 + (z*v)^2 + 2*h*((1-z)*u)*(z*v)
    - R*(u*((1-z)*u)+v*(z*v))-C*((1-z)*u+z*v)

def basic (R h C u v z w : ℝ) :=
  row R h C u v z + row R h C (1-v) (1-u) w - m*(1-R)*(1+h)+5*C/4

structure Params (s b R h C : ℝ) : Prop where
  sb : s ∈ Set.Ioo (0.495338848675:ℝ) 0.495338848677
  bb : 0.50470 ≤ b ∧ b ≤ 0.50471
  rb : 0.35409 ≤ R ∧ R ≤ 0.35410
  hb : 0.13616 ≤ h ∧ h ≤ 0.13617
  cb : 0.99309 ≤ C ∧ C ≤ 0.99310
  mult : 4*s*b = 1
  eqR : R = 1 - 2*((1-s)*(1-b))*b/m
  equal : basic R h C s 0 0 (1-b) = 0
  stat1 : 2*(1-R)*s-2*(1-s)*(1-b)^2+2*R*(1-s)*(1-b) - 2*h*(1-b)*b = C*b
  stat2 : 2*b-2*((1-s)*(1-b))*(1-s)-R*(1-(1-s)^2) + h*(2*(1-s)*(1-2*b)) = C*s

def con (R h C : ℝ) := -m*(1-R)*(1+h)+5*C/4
def lhs (h u v : ℝ) := u^2+v^2-2*h*u*v
def lin (R h C u v : ℝ) := (2-R)*u^2-C*u+v*(C-2*h*u+R*v)
def base (R h C u v : ℝ) := (1-R)*(u^2+(1-v)^2)-C*(u+1-v)+con R h C
def tilt (s R C : ℝ) := (2-R-C)*s/(1-s)
def adj (s R h C u v : ℝ) :=
  (2-R-C)*u^2 - tilt s R C*u*(1-u) + v*(C-2*h*u+R*v)
def det (s R h C u v : ℝ) :=
  4*lhs h u v*lhs h (1-v) (1-u)*base R h C u v -
  lhs h (1-v) (1-u)*(adj s R h C u v)^2 - lhs h u v*(lin R h C (1-v) (1-u))^2

def D0 (h X Y : ℝ) := (2-2*h)*X^2+(2-2*h)*X*Y+Y^2
def E0 (R h C X Y : ℝ) := (2-2*h)*X^2+(4-2*R-2*h-C)*X*Y+(2-R-C)*Y^2
def F0 (R h C X Y : ℝ) := (1-R-C+con R h C)*X^2 +
  (2-2*R-3*C+2*con R h C)*X*Y + (2-2*R-2*C+con R h C)*Y^2
def core (s R h C X Y : ℝ) :=
  4*D0 h X Y*F0 R h C X Y - D0 h X Y*((2-R-C)*Y-tilt s R C*X)^2 - (E0 R h C X Y)^2

end
end Joint
