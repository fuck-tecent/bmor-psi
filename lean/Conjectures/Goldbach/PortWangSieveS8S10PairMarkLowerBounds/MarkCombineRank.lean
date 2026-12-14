import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkDefs
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkCombine

/-!
Rank expansion of a marked weight on the upper part of the modulus range

Adapted from our PortWangSieveSbbSameBandPairLowerPremise.MarkCombine
for the cell-specific stopping criterion. The argument follows
WeakChenLi2026S2SieveLower/CutBoxes.lean, goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0. The box argument
uses RoughSemiprimeJointTenth/RosserAllocation.lean and
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean from
535756d182695a46dcc52db63def774131db933d (Apache-2.0) and logtrusoul's
Rosser construction in Dyadic2kLitRiNarrowStripSieve.
-/

open Finset Dyadic2k.RI
open Wang2.Sort (boxes selected tagWeight outer rank_expansion)
open scoped Classical
noncomputable section
open BB.Mark (large tags tags_pair)
namespace PM.Mark

def highBoxes (c : Cell) (k D r : ℕ) (s t : ℝ) (P : Finset ℕ) : Finset (Fin r → ℕ) :=
  (boxes c.pass false k D r P).filter (fun j =>
    0.495 ≤ s + t + ∑ i, tagWeight k (j i))

def bundle (c : Cell) (k D r : ℕ) (s t : ℝ) (A B P : Finset ℕ) (n : ℕ) : ℂ :=
  ∑ j ∈ highBoxes c k D r s t P, BB.Mark.count A B P j D n

variable {c : Cell} {k D r R : ℕ} {s t η : ℝ} {A B P : Finset ℕ}

private theorem large_iff (f : Data c k D s t A B P) {j : Fin r → ℕ} {n : ℕ}
    (hn : rosserBoxCount P j D false n ≠ 0) :
    large k s t n ↔ 0.495 ≤ s + t + ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D false x ∧ (∏ i, x i) = n := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  rw [large,← hh.2,he,tuplePrimes,image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.495 ≤ s + t + ∑ i, JointTenth.Sort.bin k (x i)) ↔ _
  rw [hw]

private theorem high_selected (f : Data c k D s t A B P) (r n : ℕ) :
    (if large k s t n then selected c.pass false k D r P n else 0) =
      ∑ j ∈ highBoxes c k D r s t P, rosserBoxCount P j D false n := by
  rw [selected,highBoxes,sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D false n = 0
  · simp [hn]
  simp only [large_iff f hn]

private theorem rank_sift (f : Data c k D s t A B P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    sift c true k D s t P n = ∑ r : Fin (R+1), (-1:ℝ)^r.val *
      (∑ j ∈ highBoxes c k D r.val s t P, rosserBoxCount P j D false n).re := by
  change (if large k s t n ↔ true = true then outer c.pass false k D P n else 0) = _
  simp only [iff_true,rank_expansion f.f hη hR hp,← high_selected f]
  by_cases h : large k s t n <;> simp [h]

private theorem bundle_eq (c : Cell) (k D r : ℕ) (s t : ℝ) (A B P : Finset ℕ) (n : ℕ) :
    bundle c k D r s t A B P n = ∑ p ∈ A, ∑ q ∈ B, if p*q ∣ n then
      ∑ j ∈ highBoxes c k D r s t P, rosserBoxCount P j D false (n/(p*q)) else 0 := by
  unfold bundle BB.Mark.count
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp_rw [ite_sum_zero]

theorem rank_line (f : Data c k D s t A B P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (n : ℕ) :
    ((tags A * tags B) * sift c true k D s t P) n =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (bundle c k D r.val s t A B P n).re := by
  rw [tags_pair]
  simp only [bundle_eq,Complex.re_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases h : p*q ∣ n
  · simp only [ite_eq_left h]
    exact rank_sift f hη hR hp _
  simp [h]

end PM.Mark
end
