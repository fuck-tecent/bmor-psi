import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LocalDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Scales
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Wheel
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-! Parameters, progression intervals and the two weights in a short window. -/
noncomputable section
namespace ShortAP
open Finset Filter

def L (X : ℕ) : ℕ := Nat.log 2 X
def H (X : ℕ) : ℕ := (L X)^6
def D (X : ℕ) : ℕ := FixedCluster.cut (L X)
def W (X : ℕ) : ℕ := primorial (D X)
def cW (X : ℕ) : ℝ := (W X : ℝ) / (W X).totient
def c0 : ℝ := 1 / 2^200
def Z (X : ℕ) : ℝ := (X : ℝ) / W X

def ok (X N : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ 6 ∣ d ∧ d ≤ H X ∧
    N ≤ 9*a ∧ 2*(a+2*d) < N ∧
    ∀ i : ℕ, i < 3 → (a+i*d).Prime ∧ (N-(a+i*d)).Prime

def bad (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc X (2*X)).filter fun N => Even N ∧ ¬ ok X N

def f (X : ℕ) (x : ℤ) : ℝ := c0 * PrimeMid.w x.toNat / cW X

def I (X b : ℕ) := FixedCluster.starts X (W X) b

def windows (X b : ℕ) (E : Finset ℕ) := E ×ˢ I X b

def Sieve (X : ℕ) (ν : ℤ → ℝ) : Prop :=
  FixedCluster.Poly (D X) ⌊(X:ℝ)^(1/100000 : ℝ)⌋₊ {0} 2000000 0 ν ∧
  ∀ x : ℤ, (X : ℤ) ≤ 5*x → x ≤ 2*(X : ℤ) →
    0 ≤ f X x ∧ f X x ≤ ν x ∧ ν x ≤ 40 * (L X : ℝ)

/-- No primality or progression information about points of E is used here. -/
structure Sample (X A q a b N₀ : ℕ) (E : Finset ℕ) : Prop where
  prime : q.Prime
  lower : L X ^ 59 ≤ q ^ 10
  upper : 20 * q * W X ≤ H X
  many : (X:ℝ) ≤ (E.card : ℝ) * (L X : ℝ)^(A+2)
  ne : E.Nonempty
  base : X ≤ N₀
  last : N₀ ≤ 2*X
  sub : E ⊆ Icc X (2*X)
  narrow : E ⊆ Icc N₀ (N₀ + X/100)
  res : ∀ N ∈ E, N % W X = a
  ev : Even a
  wheel : b ∈ FixedCluster.wheelShifts 1 (D X) a

variable {q : ℕ} [NeZero q]

def coord (X : ℕ) (ω : ℕ × ℕ) (z : ZMod q) : ℤ :=
  (ω.2 : ℤ) + (W X : ℤ) * z.val

def wt (X : ℕ) (ν : ℤ → ℝ) (ω : ℕ × ℕ) (z : ZMod q) : ℝ :=
  ν (coord X ω z) * ν ((ω.1:ℤ) - coord X ω z)

def F (X : ℕ) (ω : ℕ × ℕ) (z : ZMod q) : ℝ :=
  if z.val < q / 4 then f X (coord X ω z) * f X ((ω.1:ℤ) - coord X ω z) else 0

end ShortAP
