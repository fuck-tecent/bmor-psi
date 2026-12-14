import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs

/-! Short-window centers and the two reflected interval pairs. -/

noncomputable section
namespace ShortAP
open Finset

def intE (E : Finset ℕ) : Finset ℤ := E.image (Nat.cast : ℕ → ℤ)

def Jp {q : ℕ} [NeZero q] (X b : ℕ) (z : ZMod q) : Finset ℤ :=
  (I X b).image fun n : ℕ => (n:ℤ) + (W X:ℤ) * z.val

def Jm (X a b N₀ : ℕ) : Finset ℤ :=
  (Ioc ((N₀:ℤ) - (X/2 : ℕ)) ((N₀:ℤ) - (3*X/10 : ℕ))).filter fun n =>
    n % (W X:ℤ) = ((a:ℤ) - b) % (W X:ℤ)

def Ym (X b : ℕ) : Finset ℤ :=
  (Ioc ((7*X/25 : ℕ) : ℤ) ((13*X/25 : ℕ) : ℤ)).filter fun n =>
    n % (W X:ℤ) = b

structure Zone (X : ℕ) (E J Y : Finset ℤ) : Prop where
  longJ : Long X J
  longY : Long X Y
  boundsJ : ∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)
  boundsY : ∀ y ∈ Y, (X:ℤ) ≤ 4*y ∧ 10*y ≤ 19*(X:ℤ)
  boundsNY : ∀ n ∈ E, ∀ y ∈ Y, (X:ℤ) ≤ 4*(n-y) ∧ 10*(n-y) ≤ 19*(X:ℤ)
  cover : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y

end ShortAP
