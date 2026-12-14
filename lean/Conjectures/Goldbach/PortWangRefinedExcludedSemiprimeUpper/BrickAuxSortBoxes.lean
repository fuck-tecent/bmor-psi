import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortLabels

/- BrickAuxSortBoxes -/
section

/-!
# Recovering the pruned Rosser weight from prime boxes

Adapted from Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower.CutBoxes
(Apache-2.0), using the odd initial segment condition for the upper sieve.
Earlier sources include RoughSemiprimeJointTenth/RosserAllocation.lean and
PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean at goldbach-proofs
535756d182695a46dcc52db63def774131db933d (Apache-2.0). The latter uses the
Rosser construction from logtrusoul, Dyadic2kLitRiNarrowStripSieve.
The bin labels retain multiplicity when two different primes share a bin.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace EXBrick.Sort
open Wang2.Sort (tagWeight)

variable {test : Multiset ℝ → Prop} {θ η : ℝ}
  {k D R r : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ}

theorem pass_iff (f : Frame θ k D P)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D true x) :
    Cut.Pass (allow k test) (∏ i, x i).primeFactors ↔ passed test k j := by
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  obtain ⟨he,_,hf⟩ := tuple_primes_facts ht.1 hp
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  have hcard (i : Fin r) : ((tuplePrimes x).filter (x i ≤ ·)).card = i.val + 1 := by
    rw [hf, card_image_of_injective _ ht.1.injective]
    simp
  have htest (i : Fin r) :
      allow k test ((tuplePrimes x).filter (x i ≤ ·)) ↔
        test ((Iic i).val.map (fun m => tagWeight k (j m))) := by
    rw [allow, hf, image_val_of_injOn ht.1.injective.injOn, Multiset.map_map]
    change test ((Iic i).val.map (fun m => JointTenth.Sort.bin k (x m))) ↔ _
    rw [hw]
  rw [he]
  constructor
  · intro h i hi
    exact (htest i).mp (h _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩) (by rwa [hcard]))
  · intro h p hp' he'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp'
    rw [hcard] at he'
    exact (htest i).mpr (h i he')

theorem selected_eq (f : Frame θ k D P) (r d : ℕ) :
    selected test k D r P d =
      if Cut.Pass (allow k test) d.primeFactors then
        rosserDegreeCount P r D true d else 0 := by
  have hiff (j : Fin r → ℕ) (hn : rosserBoxCount P j D true d ≠ 0) :
      Cut.Pass (allow k test) d.primeFactors ↔ passed test k j := by
    obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hh : tupleRosserCut D true x ∧ (∏ i, x i) = d := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [← hh.2]
    exact pass_iff f hx hh.1
  rw [selected,boxes,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d true f.cap',
    sum_filter, ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D true d = 0
  · simp [hn]
  rw [← hiff j hn]

theorem rank_expansion (f : Frame θ k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    outer test k D P d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (selected test k D r.val P d).re := by
  have ho : outer test k D P d =
      if Cut.Pass (allow k test) d.primeFactors then
        rosserArithmeticWeight P D true d else 0 := by
    exact Cut.weight_apply _ _ _ _
  rw [ho]
  simp_rw [fun r => selected_eq (test:=test) f r d]
  by_cases hc : Cut.Pass (allow k test) d.primeFactors
  swap
  · simp only [ite_eq_right hc, Complex.zero_re, mul_zero, sum_const_zero]
  simp only [ite_eq_left hc]
  simp_rw [← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end EXBrick.Sort
end

end
