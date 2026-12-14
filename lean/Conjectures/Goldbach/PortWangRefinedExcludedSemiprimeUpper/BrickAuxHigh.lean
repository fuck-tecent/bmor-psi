import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortPackDefs
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperMass
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBill

/- BrickAuxHigh -/
section

/-! Cost and distribution requirements for the central part of the sieve. -/
open Finset Filter WangSieve Dyadic2k.RI
open Wang2.Pack (Weight)
open scoped Classical
noncomputable section
namespace EXBrick

def centralReady : Prop :=
  ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ ν : ℝ, 0.08 ≤ ν → ν ≤ 0.33334 →
    ∃ h l : Weight, Cert k L (h+l) 6.777 ∧
      Wang2.Pack.Unit L h ∧ BB.Pack.Expansion k J ν h ((1+(k:ℝ))^J) ∧
      Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49501 l

def brickReady : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ r : ℕ, 3 ≤ r → r ≤ 11 → Tile.PerBrick k L r

namespace High
def θ : ℝ := 0.59485
def z : ℝ := 0.19828
def level (L : ℕ) := ⌊(L:ℝ)^θ⌋₊
def ps (η : ℝ) (L : ℕ) := WangSieve.band η z L
def stops (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) :=
  (ps η L).powerset.filter (Cut.First (Sort.allow k test) (level L))
def FeeOK (k L : ℕ) (η : ℝ) (test : Multiset ℝ → Prop) : Prop :=
  (∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F) * densityLimit z ≤
    rosserDensityProduct (ps η L) * 0.052
def Feasible : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/10^10 → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, BB.Blocks.Site k L → ∀ ν : ℝ, 0.08 ≤ ν → ν ≤ 0.33334 →
    ∃ test : Multiset ℝ → Prop, Sort.CanPack test 0.5949 ν ∧ FeeOK k L η test

end High
end EXBrick
end

end
