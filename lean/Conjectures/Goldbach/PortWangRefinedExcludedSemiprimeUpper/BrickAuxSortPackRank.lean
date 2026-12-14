import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortPackDefs
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortBoxes

/- BrickAuxSortPackRank -/
section

/-! Dyadic expansion restricted to the large upper weight. Adapted from
Goldbach-Proofs contributors, Apache-2.0, PortWangSieveSbbSameBandPairLowerPremise
/MarkCombineRank.lean, using WeakChenLi2026S2SieveLower/CutBoxes.lean at
af9cab63c3166acd61386b8627e2019becb05e4d. -/

open Finset WangSieve Dyadic2k.RI
open Wang2.Sort (tagWeight)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

def highBoxes (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) :=
  (boxes test k D r P).filter fun j => 0.495 ≤ ∑ i, tagWeight k (j i)

def bundle (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ j ∈ highBoxes test k D r P, rosserBoxCount P j D true n

variable {test : Multiset ℝ → Prop} {θ : ℝ} {k D r R : ℕ} {η : ℝ} {P : Finset ℕ}

private theorem large_iff (f : EXBrick.Sort.Frame θ k D P) {j : Fin r → ℕ} {n : ℕ}
    (hn : rosserBoxCount P j D true n ≠ 0) :
    large k n ↔ 0.495 ≤ ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D true x ∧ (∏ i, x i) = n := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  rw [large,← hh.2,he,tuplePrimes,image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.495 ≤ ∑ i, JointTenth.Sort.bin k (x i)) ↔ _
  rw [hw]

private theorem high_selected (f : EXBrick.Sort.Frame θ k D P) (r n : ℕ) :
    (if large k n then selected test k D r P n else 0) =
      ∑ j ∈ highBoxes test k D r P, rosserBoxCount P j D true n := by
  rw [selected,highBoxes,sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D true n = 0
  · simp [hn]
  simp only [large_iff f hn]

theorem rank_sift (f : EXBrick.Sort.Frame θ k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    sift true test k D P n = ∑ r : Fin (R+1), (-1:ℝ)^r.val *
      (∑ j ∈ highBoxes test k D r.val P, rosserBoxCount P j D true n).re := by
  change (if large k n ↔ true = true then outer test k D P n else 0) = _
  simp only [iff_true,rank_expansion f hη hR hp,← high_selected f]
  by_cases h : large k n <;> simp [h]

end EXBrick.Sort
end

end
