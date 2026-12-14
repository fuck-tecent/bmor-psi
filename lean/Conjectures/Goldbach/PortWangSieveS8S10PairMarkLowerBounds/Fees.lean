import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Scalar
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum

/-! Four subintervals for the lower of the two sieve labels. -/
open Finset Filter WangSieve Wang2 Wang2.Cut
open scoped Classical
noncomputable section
namespace PM

def Cell.feeOK (c : Cell) : Prop :=
  c.t < c.h → 5*(c.h-c.s) ≤ 2*(0.246895-c.S)
def Cell.low (c : Cell) : ℝ := 2*(0.246895-c.S)/3
def Cell.high (c : Cell) : ℝ := min 0.09 (c.d/4)
def Cell.dy (c : Cell) : ℝ := (c.high-c.low)/4
def Cell.y (c : Cell) (i : ℕ) : ℝ := c.low + i*c.dy
def Cell.F (c : Cell) (i : ℕ) : ℝ := min (c.h-c.s) (c.d-4*c.y i) + 1/10^10
def Cell.part (c : Cell) (i : ℕ) : ℝ :=
  (c.dy + 1/10^10) * c.F i * (2005*c.F i + 9*c.y i) / (2000*(c.y i)^4)
def Cell.fee (c : Cell) : ℝ :=
  if c.t < c.h ∧ c.low ≤ c.high then ∑ i ∈ range 4, c.part i else 0

namespace Fee

def stops (c : Cell) (k N : ℕ) (η : ℝ) : Finset (Finset ℕ) :=
  (band η (9/100) N).powerset.filter
    (First (Sort.allow k c.pass) (c.level N))

def Bad (c : Cell) (P : Finset ℕ) (X w : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (u : Finset ℕ) : Prop :=
  u ⊆ P ∧ c.t < c.h ∧ ∃ p q, u = {p,q} ∧ q < p ∧
    c.low ≤ X q ∧ X q ≤ c.high ∧ X q ≤ X p ∧
    0 ≤ c.d-X p-3*X q ∧ c.d-X p-3*X q ≤ c.h-c.s ∧
    f u ≤ w p * w q * BB.Fee.price (X q) (c.d-X p-3*X q)

end Fee
end PM
end
