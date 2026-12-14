import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.CountSaving
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkPriceFactors

/-! Sieve weights and counts in one fixed rectangle. Adapted from
PortWangSieveSbbSameBandPairLowerPremise.CountSaving and MarkFixPrice. -/
open Finset WangSieve WangS4 Dyadic2k.RI
open Wang2.Pack (Weight)
open scoped Classical
noncomputable section
namespace PM.Count

def paired (c : Cell) (η : ℝ) (k N : ℕ) (seed : Weight) (p q : ℕ) : Weight :=
  seed * ((mark p * mark q) *
    Wang2.Sort.outer c.pass false k (c.level N) (band η (9/100) N))

def full (c : Cell) (η : ℝ) (k N : ℕ) (seed : Weight) : Weight :=
  ∑ p ∈ c.left N, ∑ q ∈ c.right N with p < q, paired c η k N seed p q

def repair (η : ℝ) (N : ℕ) : Weight :=
  rosserArithmeticWeight (band η 0.025 N) ⌊(N:ℝ)^(0.085:ℝ)⌋₊ true

def fixPair (η : ℝ) (N : ℕ) (seed : Weight) (p q : ℕ) : Weight :=
  seed * ((mark p * mark q) * repair η N)

def fixFull (c : Cell) (η : ℝ) (N : ℕ) (seed : Weight) : Weight :=
  ∑ p ∈ c.left N, ∑ q ∈ c.right N with p < q, fixPair η N seed p q

def pairMass (c : Cell) (N : ℕ) : ℝ :=
  ∑ p ∈ c.left N, ∑ q ∈ c.right N with p < q, phiWeight p * phiWeight q

def pairs (c : Cell) (N m : ℕ) : Finset (ℕ × ℕ) :=
  ((c.left N) ×ˢ (c.right N)).filter (fun z => z.1 < z.2 ∧ z.1 ∣ m ∧ z.2 ∣ m)

def tally (c : Cell) (N p : ℕ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then ((pairs c N (N-p)).card:ℝ) else 0

def normal (c : Cell) (N : ℕ) : ℝ := (∑ p ∈ range N, tally c N p) / H N

end PM.Count
end
