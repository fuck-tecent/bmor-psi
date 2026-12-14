import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Cell
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier
/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkFourier.
Both marked primes use full dyadic labels. -/
open BB.Mark (tags large)
open Finset WangSieve Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace PM.Mark

def raw (k p : ℕ) : ℝ := ((Nat.log 2 p + 1 : ℕ) : ℝ) / (k:ℝ)
def up (k p : ℕ) : ℝ := raw k p + 1 / (k:ℝ)

def sift (c : Cell) (u : Bool) (k D : ℕ) (s t : ℝ) (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if large k s t d ↔ u = true then
    Wang2.Sort.outer c.pass false k D P d else 0, by simp⟩

def whole (c : Cell) (k D : ℕ) (A B P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  seed * ((tags A * tags B) * Wang2.Sort.outer c.pass false k D P)

def line (c : Cell) (u : Bool) (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  seed * ((tags A * tags B) * sift c u k D s t P)

structure Data (c : Cell) (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ) : Prop where
  valid : c.Valid
  f : Wang2.Sort.Frame c.R k D P
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k:ℝ)^(0.09:ℝ)
  rough : ∀ p ∈ A ∪ B ∪ P, p ∉ r3Primes (2^k)
  lo : c.s ≤ s
  shi : s ≤ c.S + 0.000001
  tlo : c.t ≤ t
  hi : t ≤ c.T + 0.000001
  st : s ≤ t
  left : ∀ p ∈ A, p.Prime ∧ up k p = s
  right : ∀ p ∈ B, p.Prime ∧ up k p = t
  ab : Disjoint A B
  ap : Disjoint A P
  bp : Disjoint B P

end PM.Mark
end
