import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveBoxes

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore Dyadic2k.RI
open scoped Classical

def z : ℝ := 21 / 200
def b : ℝ := 3328 / 10000
def dLower : ℝ := 57695 / 100000
def dMark : ℝ := 58118 / 100000
def eps : ℝ := 256 / 10000
def epsCost : ℝ := 2559 / 100000

def size (X p : ℕ) : ℝ := log p / log X
def tag (X j : ℕ) : ℝ := ((j : ℝ) + 1) * log 2 / log X
def dyad (X p : ℕ) : ℝ := tag X (Nat.log 2 p)

def large (X : ℕ) (u : ℝ) : Finset ℕ :=
  TwinSwitch.Sieve.largePrimes X u ((X : ℝ)^z)

def marks (X : ℕ) : Finset ℕ :=
  TwinSwitch.Sieve.largePrimes X z ((X : ℝ)^b)

def markBin (X j : ℕ) : Finset ℕ := primeBin (marks X) j

def lowerLevel (X : ℕ) : ℕ := ⌊(X : ℝ)^dLower⌋₊
def markLevel (X j : ℕ) : ℕ := ⌊(X : ℝ)^(dMark - tag X j)⌋₊

def stripe (w v δ : ℝ) : Prop := δ ≤ v ∨ |δ - w| ≤ v

def gate (k : ℕ) (v δ w : ℝ) : Prop :=
  Even k ∧ 2 ≤ k ∧ 0 < v ∧ (k = 2 → stripe w v δ)

def stop (X j : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  let w := dyad X p
  let h := dMark - tag X j - (∑ a ∈ S, dyad X a) - 3*w
  let δ := dyad X ((descPrimes S).getD 0 0) - dyad X ((descPrimes S).getD 1 0)
  gate S.card ((w - eps)/3 - h) δ w

def survives (X j : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ¬ stop X j (S.filter fun q => p < q) p

def support (X j D : ℕ) (S : Finset ℕ) : Prop :=
  DPlus D S ∧ survives X j S

def trimmed (X j D : ℕ) (P : Finset ℕ) : ArithmeticFunction ℝ where
  toFun n := if survives X j n.primeFactors then mainRosser P D true n else 0
  map_zero' := by simp [mainRosser, upperRosserWeight]

def markedWeight (X j : ℕ) (u : ℝ) : ArithmeticFunction ℝ :=
  trimmed X j (markLevel X j) (large X u)

def baseWeight (X : ℕ) (u : ℝ) : ArithmeticFunction ℝ :=
  rosserArithmeticWeight (large X u) (lowerLevel X) false

def density (X j D : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (support X j D), (-1 : ℝ)^S.card * ∏ p ∈ S, chenG p

 
def costGate (X r : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  let w := size X p
  let h := dMark - size X r - (∑ a ∈ S, size X a) - 3*w
  let δ := size X ((descPrimes S).getD 0 0) - size X ((descPrimes S).getD 1 0)
  0 ≤ h ∧ gate S.card ((w - epsCost)/3 - h) δ w

def residual (X r : ℕ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  (markLevel X (Nat.log 2 r) : ℝ) / ((∏ a ∈ S, (a : ℝ)) * p)

def branchCost (X r : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, chenG p * ∑ S ∈ (P.filter fun q => p < q).powerset,
    if costGate X r S p ∧ 2 ≤ log (residual X r S p) / log p then
      (∏ q ∈ S, chenG q) *
        max 0 (WMinus chenG (residual X r S p) (P.filter fun q => q < p))
    else 0

def totalCost (X : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ marks X, chenG r * branchCost X r (large X u)

end Chen1715.Base
end
