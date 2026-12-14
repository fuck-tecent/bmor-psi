import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTriples
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauFourier

/-!
The residual prime-modulus range after the elementary, completion and
reciprocal-energy estimates. We use pairwise differences of unit classes.
The interval weights live on the finite cyclic group, so shifts crossing
zero require no conventions about truncation at a negative lower endpoint.
-/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM

structure HardRange (X q U V W : ℕ) : Prop where
  x : 2 ≤ X
  prime : q.Prime
  qlo : (X : ℝ) ^ (51 / 100 : ℝ) ≤ q
  qhi : (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ)
  upos : 1 ≤ U
  uv : U ≤ V
  vw : V ≤ W
  vollo : (X : ℝ) ^ (999 / 1000 : ℝ) ≤ (U : ℝ) * V * W
  vol : U * V * W ≤ X
  ulo : (X : ℝ) ^ (216 / 1000 : ℝ) ≤ U
  wlo : (X : ℝ) ^ (433 / 1000 : ℝ) ≤ W
  whi : (W : ℝ) ≤ (X : ℝ) ^ (48 / 100 : ℝ)

def HardBox : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ q u U v V w W : ℕ,
    HardRange X q U V W → u < U → v < V → w < W →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))

def PrimeBox : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q u U v V w W : ℕ, 2 ≤ X → q.Prime →
    (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ) → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))

def PrimeSaving : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X q a : ℕ, 2 ≤ X → q.Prime → a.Coprime q →
    (q : ℝ) ≤ (X : ℝ) ^ (522 / 1000 : ℝ) →
      |APCount X q a - (1 / (q.totient : ℝ)) *
        (∑ n ∈ (Icc 1 X).filter (fun n : ℕ => n.Coprime q), (tau3 n : ℝ))| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 1600000 : ℝ))

variable {q : ℕ} [NeZero q]

def arc (t : ZMod q) (L : ℕ) (x : ZMod q) : ℝ :=
  if (x - t).val < L then 1 else 0

def shiftAvg (B : ℕ) (f : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  (∑ j ∈ range B, f (x - j)) / (B : ℝ)

def smoothArc (t : ZMod q) (L J B : ℕ) : ZMod q → ℝ :=
  (shiftAvg B)^[J] (arc t L)

def smoothCoef (f : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, (f x : ℂ) * phase (-x * r)

def smoothN (a : ℕ) (f g h : ZMod q → ℝ) : ℝ :=
  ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
    if x * y * z = (a : ZMod q) then f x * g y * h z else 0

def width (X U : ℕ) : ℕ := ⌊(U : ℝ) * (X : ℝ) ^ (-(1 / 10000 : ℝ))⌋₊

def IsWindow (X U : ℕ) (f : ZMod q → ℝ) : Prop :=
  ∃ (i : ℤ) (L : ℕ), |i| ≤ (2 : ℤ) * U ∧ L ≤ 2 * U ∧
    f = smoothArc (i : ZMod q) L 1000 (width X U)

def SmoothBox : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (q U V W : ℕ) [NeZero q],
    HardRange X q U V W →
    ∀ f g h : ZMod q → ℝ, IsWindow X U f → IsWindow X V g → IsWindow X W h →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |smoothN a f g h - smoothN b f g h| ≤
        C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))

end Dwork.FKM
