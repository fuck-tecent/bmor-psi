import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortLabels
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PackExpansion

/- BrickAuxSortPackDefs -/
section

/-! The dyadic subdivision and three-way packing convention are adapted
from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/MarkDefs.lean and PackDefs.lean.
The test and the packing condition are both local to one frequency. -/

open Finset WangSieve
open scoped Classical
noncomputable section
namespace EXBrick.Sort

def CanPack (test : Multiset ℝ → Prop) (θ ν : ℝ) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ), Wang2.Sort.Profile v θ true →
    (∀ i : Fin r, Odd (i.val+1) → test ((Iic i).val.map v)) →
    0.495 ≤ WangS1.Split.mass v (List.finRange r) →
    ∃ l b d : List (Fin r), (List.finRange r).Perm (l ++ b ++ d) ∧
      BB.Pack.Limits ν (WangS1.Split.mass v l) (WangS1.Split.mass v b) (WangS1.Split.mass v d)

def large (k n : ℕ) : Prop :=
  0.495 ≤ (n.primeFactors.val.map (Wang2.Sort.bin k)).sum

def sift (u : Bool) (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if large k n ↔ u = true then outer test k D P n else 0, by simp⟩

def line (u : Bool) (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  seed * sift u test k D P

theorem line_eq (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) :
    line true test k D P seed + line false test k D P seed = seed * outer test k D P := by
  rw [line,line,← mul_add]
  congr 1
  ext n
  rw [add_apply]
  by_cases h : large k n <;> simp [sift,h]

end EXBrick.Sort
end

end
