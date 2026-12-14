import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrick

/- BrickAuxBrickSieve -/
section

/-! A pointwise upper sieve and its normalized cost. -/
open Finset WangSieve
open Wang2.Pack (Weight Small Unit Capped save)
open scoped Classical
noncomputable section
namespace EXBrick

def brPrice (L : ℕ) := sing L / Real.log L
def testSum (k L m : ℕ) (w : Weight) :=
  ∑ d ∈ Icc 1 (2^k), w d * (if m % d = L % d then (1:ℝ) else 0)
structure Cert (k L : ℕ) (w : Weight) (C : ℝ) : Prop where
  unit : Unit L w
  tiny : Small 1 w
  point : ∀ m : ℕ, m ≠ L → 0 ≤ testSum k L m w
  hit : ∀ m : ℕ, m < L → (L-m).Prime → (L:ℝ)^ (0.7:ℝ) ≤ (L-m:ℕ) →
    1 ≤ testSum k L m w
  price : BB.Count.Price k w ≤ C * brPrice L

def defectSum (H m : ℕ) (w : Weight) :=
  ∑ d ∈ Icc 1 H with ¬m.Coprime d, |w d| / (d.totient : ℝ)

end EXBrick
end

end
