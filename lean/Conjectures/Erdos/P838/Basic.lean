import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

abbrev Pt := EuclideanSpace ℝ (Fin 2)
abbrev x (v : Pt) : ℝ := v 0
abbrev y (v : Pt) : ℝ := v 1
def slope (a b : Pt) : ℝ := (y b - y a) / (x b - x a)

def ConvexPos (S : Finset Pt) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ ((S : Set Pt) \ {a})

def numConvex (P : Finset Pt) : ℕ := (P.powerset.filter ConvexPos).card

def NonTrilinear (P : Finset Pt) : Prop :=
  ∀ T : Finset Pt, T ⊆ P → T.card = 3 → ¬ Collinear ℝ (T : Set Pt)

def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ NonTrilinear P ∧ numConvex P = m}

structure Regular (S : Finset Pt) : Prop where
  inj : Set.InjOn x (S : Set Pt)
  neq : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a < x b → x b < x c → slope a b ≠ slope b c

def time (cap : Bool) (a b : Pt) : ℝ := if cap then -slope a b else slope a b

def Chain (cap : Bool) (S : Finset Pt) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x a < x b → x b < x c → time cap a b < time cap b c

def chains (cap : Bool) (P : Finset Pt) : Finset (Finset Pt) :=
  P.powerset.filter (fun S => S.Nonempty ∧ Chain cap S)

def prodCount (P : Finset Pt) : ℕ := (chains true P).card * (chains false P).card

def g (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset Pt, P.card = n ∧ Regular P ∧ prodCount P = m}

end Erdos838
