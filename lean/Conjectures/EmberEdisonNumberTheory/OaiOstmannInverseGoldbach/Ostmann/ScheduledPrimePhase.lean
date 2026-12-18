import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TopPrimeSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordRangeBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareRatioCoefficient
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAveragedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TransferLocalPhases
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedUnitCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical SchwartzMap FourierTransform ComplexConjugate

noncomputable def groupedUnitRangedFourierWeight {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ) : ℂ :=
  (if scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n
      (fun i => ((words i).map x).prod) t then 1 else 0) *
    groupedRangedFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x


theorem groupedUnitRangedFourierWeight_coefficient {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    groupedUnitRangedFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).unitRangedCoefficient
        (expandedRootRanges role n words (totalAtomUnitRanges role))
        (expandedRootRanges role n words ranges) (expandedRootTemplate role n words childBound pivotBound)
        t ht (expandedPrimeValues n (fun i => (x i : ℤ))) := by
  let p := WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
  have he := p.unitRangedCoefficient_nat_all
    (expandedRootRanges role n words (totalAtomUnitRanges role)) (expandedRootRanges role n words ranges)
    (expandedRootTemplate role n words childBound pivotBound) t ht (expandedPrimeNatValues n x)
  rw [expandedPrimeNatValues_cast] at he
  have hunit := expandedScheduleUnits_valid_iff role childBound pivotBound (totalAtomUnitRanges role)
    n n le_rfl [] (fun i => (words i).map Sum.inl) (expandedRootCoordinates_after role n words)
    (expandedPrimeNatValues n x) t
  have hx : expandedAtomValues role n (fun i => (words i).map Sum.inl) (expandedPrimeNatValues n x) =
      fun i => ((words i).map x).prod := by
    funext i
    unfold expandedAtomValues
    rw [List.map_map]
    rfl
  rw [hx] at hunit
  have hbase := groupedRangedFourierWeight_coefficient role n words childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi t ht x
  rw [he, ← hbase]
  unfold groupedUnitRangedFourierWeight
  congr 1
  simp only [expandedRootRanges, expandedRootTemplate, hunit]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedCoprimeCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical SchwartzMap FourierTransform ComplexConjugate

noncomputable def groupedCoprimeFourierWeight {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ) : ℂ :=
  (if scheduleAtomCoprimalitiesValid role childBound pivotBound n
      (fun i => ((words i).map x).prod) t then 1 else 0) *
    groupedUnitRangedFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x

theorem groupedCoprimeFourierWeight_coefficient {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ) :
    groupedCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x =
      (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).primeUnitRangedCoefficient
        (expandedSchedulePrimes role n n [] (fun i => (words i).map Sum.inl))
        (expandedRootRanges role n words (totalAtomUnitRanges role))
        (expandedRootRanges role n words ranges) (expandedRootTemplate role n words childBound pivotBound)
        t ht x := by
  let p := WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi
  rw [p.primeUnitRangedCoefficient_nat]
  have he := expandedSchedulePrimes_valid_iff role childBound pivotBound n n le_rfl []
    (fun i => (words i).map Sum.inl) (expandedRootCoordinates_after role n words)
    (expandedRoot_actual_coordinates role n words) (expandedPrimeNatValues n x) x (fun _ => rfl) t
  have hx : expandedAtomValues role n (fun i => (words i).map Sum.inl) (expandedPrimeNatValues n x) =
      fun i => ((words i).map x).prod := by
    funext i
    unfold expandedAtomValues
    rw [List.map_map]
    rfl
  rw [hx] at he
  unfold groupedCoprimeFourierWeight
  rw [groupedUnitRangedFourierWeight_coefficient role n words childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi t ht x]
  congr 1
  simp only [expandedRootTemplate, he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SchedulePairwiseReplay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem scheduleAtomUnitsValid_root {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hu : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n x t) :
    ∀ i, (x i).Coprime (frequencyRoot n t).natAbs := by
  cases n with
  | zero => exact (totalAtomUnitRanges_iff role 0 x t).mp hu
  | succ n => exact (totalAtomUnitRanges_iff role (n + 1) x t.1).mp hu.1

noncomputable def scheduleAtomPairwiseValid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ) :
    (n : ℕ) → (CopyScheduleAtoms role n → ℕ) → FrequencyTree ℤ n → Prop
  | 0, x, _ => Pairwise (fun i j => (x i).Coprime (x j))
  | n + 1, x, t =>
      let P := historyPivot (scheduleAtomSystem role childBound pivotBound) ⟨n + 1, x⟩
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      Pairwise (fun i j => (x i).Coprime (x j)) ∧
        scheduleAtomPairwiseValid role childBound pivotBound n
          (reverseCopyLabelMap role n true P x) t.2.1 ∧
        scheduleAtomPairwiseValid role childBound pivotBound n
          (reverseCopyLabelMap role n false P x) t.2.2


theorem schedule_pairwise_of_reduced_support {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)
    (hv : ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n ⟨n, x⟩ t)
    (hunits : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n x t)
    (hY : scheduleAtomCoprimalitiesValid role childBound pivotBound n x t)
    (hpair : Pairwise (fun i j => (x i).Coprime (x j))) :
    scheduleAtomPairwiseValid role childBound pivotBound n x t := by
  induction n with
  | zero => exact hpair
  | succ n ih =>
    obtain ⟨P, hp, hvL, hvR⟩ := hv
    simp only [scheduleAtomUnitsValid, hp.historyPivot_eq] at hunits
    simp only [scheduleAtomCoprimalitiesValid, hp.historyPivot_eq] at hY
    simp only [scheduleAtomPairwiseValid, hp.historyPivot_eq]
    have hL := scheduleAtomUnitsValid_root role childBound pivotBound n
      (reverseCopyLabelMap role n true P x) t.2.1 hunits.2.1
    have hR := scheduleAtomUnitsValid_root role childBound pivotBound n
      (reverseCopyLabelMap role n false P x) t.2.2 hunits.2.2
    have hleft : (∏ i : CopyScheduleH role n, x ⟨.inl (true, i.val), i.property⟩).Coprime
        (frequencyRoot n t.2.1).natAbs := by
      apply Nat.coprime_fintype_prod_left_iff.mpr
      intro i
      have hh := hL ⟨i.val, i.property.1⟩
      rw [reverseCopyLabelMap_copied] at hh
      exact hh
    have hright : (∏ i : CopyScheduleH role n, x ⟨.inl (false, i.val), i.property⟩).Coprime
        (frequencyRoot n t.2.2).natAbs := by
      apply Nat.coprime_fintype_prod_left_iff.mpr
      intro i
      have hh := hR ⟨i.val, i.property.1⟩
      rw [reverseCopyLabelMap_copied] at hh
      exact hh
    have hP := schedule_pivot_coprime_all role n x P t.1
      (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hpair hleft hright
      (by simpa only [scheduleAtomSystem, scheduleAtomLeft, scheduleAtomRight, Nat.cast_prod] using hp.relation)
      (fun i => (hY.1 i).symm)
    have hu' : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b :=
      fun j hj => hu j (by omega)
    refine ⟨hpair, ?_, ?_⟩
    · exact ih _ t.2.1 hu' hvL hunits.2.1 hY.2.1
        (reverseCopyLabelMap_pairwise_coprime role n true P x (hu n (by omega)) hpair hP)
    · exact ih _ t.2.2 hu' hvR hunits.2.2 hY.2.2
        (reverseCopyLabelMap_pairwise_coprime role n false P x (hu n (by omega)) hpair hP)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleFullCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


noncomputable def scheduleAtomFullCoprimeValid {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ) :
    (n : ℕ) → (CopyScheduleAtoms role n → ℕ) → FrequencyTree ℤ n → Prop
  | 0, x, _ => Pairwise (fun i j => (x i).Coprime (x j))
  | n + 1, x, t =>
      let P := historyPivot (scheduleAtomSystem role childBound pivotBound) ⟨n + 1, x⟩
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      Pairwise (fun i j => (x i).Coprime (x j)) ∧ (∀ i, P.Coprime (x i)) ∧
        scheduleAtomFullCoprimeValid role childBound pivotBound n
          (reverseCopyLabelMap role n true P x) t.2.1 ∧
        scheduleAtomFullCoprimeValid role childBound pivotBound n
          (reverseCopyLabelMap role n false P x) t.2.2

theorem schedule_full_coprime_reduced {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (h : scheduleAtomFullCoprimeValid role childBound pivotBound n x t) :
    Pairwise (fun i j => (x i).Coprime (x j)) ∧
      scheduleAtomCoprimalitiesValid role childBound pivotBound n x t := by
  induction n with
  | zero => exact ⟨h, trivial⟩
  | succ n ih =>
    exact ⟨h.1, (fun i => (h.2.1 _).symm), (ih _ _ h.2.2.1).2,
      (ih _ _ h.2.2.2).2⟩


theorem schedule_full_coprime_iff_reduced {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (x : CopyScheduleAtoms role n → ℕ) (t : FrequencyTree ℤ n)
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)
    (hv : ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n ⟨n, x⟩ t)
    (hunits : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n x t) :
    scheduleAtomFullCoprimeValid role childBound pivotBound n x t ↔
      Pairwise (fun i j => (x i).Coprime (x j)) ∧
        scheduleAtomCoprimalitiesValid role childBound pivotBound n x t := by
  constructor
  · exact schedule_full_coprime_reduced role childBound pivotBound n x t
  · rintro ⟨hpair, hY⟩
    have hall := schedule_pairwise_of_reduced_support role childBound pivotBound n x t
      hu hv hunits hY hpair
    clear hpair
    induction n with
    | zero => exact hall
    | succ n ih =>
      obtain ⟨P, hp, hvL, hvR⟩ := hv
      simp only [scheduleAtomUnitsValid, hp.historyPivot_eq] at hunits
      simp only [scheduleAtomCoprimalitiesValid, hp.historyPivot_eq] at hY
      simp only [scheduleAtomPairwiseValid, hp.historyPivot_eq] at hall
      simp only [scheduleAtomFullCoprimeValid, hp.historyPivot_eq]
      have hL := scheduleAtomUnitsValid_root role childBound pivotBound n
        (reverseCopyLabelMap role n true P x) t.2.1 hunits.2.1
      have hR := scheduleAtomUnitsValid_root role childBound pivotBound n
        (reverseCopyLabelMap role n false P x) t.2.2 hunits.2.2
      have hleft : (∏ i : CopyScheduleH role n, x ⟨.inl (true, i.val), i.property⟩).Coprime
          (frequencyRoot n t.2.1).natAbs := by
        apply Nat.coprime_fintype_prod_left_iff.mpr
        intro i
        simpa only [reverseCopyLabelMap_copied] using hL ⟨i.val, i.property.1⟩
      have hright : (∏ i : CopyScheduleH role n, x ⟨.inl (false, i.val), i.property⟩).Coprime
          (frequencyRoot n t.2.2).natAbs := by
        apply Nat.coprime_fintype_prod_left_iff.mpr
        intro i
        simpa only [reverseCopyLabelMap_copied] using hR ⟨i.val, i.property.1⟩
      have hP := schedule_pivot_coprime_all role n x P t.1
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) hall.1 hleft hright
        (by simpa only [scheduleAtomSystem, scheduleAtomLeft, scheduleAtomRight, Nat.cast_prod]
            using hp.relation)
        (fun i => (hY.1 i).symm)
      have hu' : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b :=
        fun j hj => hu j (by omega)
      exact ⟨hall.1, hP, ih _ _ hu' hvL hunits.2.1 hY.2.1 hall.2.1,
        ih _ _ hu' hvR hunits.2.2 hY.2.2 hall.2.2⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AtomTopSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


noncomputable def atomPairChecks {I V : Type*} [Fintype I]
    (words : I → List V) : List (TopPrimeCondition V) :=
  Finset.univ.toList.flatMap fun i => Finset.univ.toList.flatMap fun j =>
    if i = j then [] else
      (words i).flatMap fun v => (words j).map (TopPrimeCondition.distinct v)

theorem atomPairChecks_iff {I V : Type*} [Fintype I]
    (words : I → List V) (x : V → ℕ) :
    (∀ c ∈ atomPairChecks words, c.Holds x) ↔
      Pairwise (fun i j => ((words i).map x).prod.Coprime ((words j).map x).prod) := by
  constructor
  · intro h i j hij
    rw [Nat.coprime_list_prod_left_iff]
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    rw [Nat.coprime_list_prod_right_iff]
    intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    apply h (.distinct v w)
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j, by simp, ?_⟩
    rw [ite_eq_right hij]
    exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
  · intro h c hc
    obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
    by_cases hij : i = j
    · simp only [hij, ite_true, List.not_mem_nil] at hc
    · rw [ite_eq_right hij] at hc
      obtain ⟨v, hv, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have hh : ((words i).map x).prod.Coprime ((words j).map x).prod := h hij
      rw [Nat.coprime_list_prod_left_iff] at hh
      have hh' := hh _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
      rw [Nat.coprime_list_prod_right_iff] at hh'
      exact hh' _ (List.mem_map.mpr ⟨w, hw, rfl⟩)

theorem atomPairChecks_bounded {I V : Type*} [Fintype I]
    (words : I → List V) (R : ℝ) :
    ∀ c ∈ atomPairChecks words, c.Bounded R := by
  intro c hc
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
  by_cases hij : i = j
  · simp only [hij, ite_true, List.not_mem_nil] at hc
  · simp only [hij, ite_false] at hc
    obtain ⟨v, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    trivial

theorem atomPairChecks_length {I V : Type*} [Fintype I]
    (words : I → List V) (M : ℕ) (hw : ∀ i, (words i).length ≤ M) :
    (atomPairChecks words).length ≤ (Fintype.card I * M) ^ 2 := by
  have hp (i j : I) :
      (if i = j then [] else (words i).flatMap fun v =>
        (words j).map (TopPrimeCondition.distinct v)).length ≤ M * M := by
    split_ifs
    · simp only [List.length_nil]; omega
    · apply (list_flatMap_length_bound (words i) _ M
        (fun _ _ => by simpa only [List.length_map] using hw j)).trans
      exact Nat.mul_le_mul_right M (hw i)
  have hi (i : I) :
      (Finset.univ.toList.flatMap fun j => if i = j then [] else
        (words i).flatMap fun v => (words j).map (TopPrimeCondition.distinct v)).length ≤
          Fintype.card I * (M * M) := by
    simpa only [Finset.length_toList, Finset.card_univ] using
      list_flatMap_length_bound Finset.univ.toList _ (M * M) (fun j _ => hp i j)
  calc
    _ ≤ Fintype.card I * (Fintype.card I * (M * M)) := by
      simpa only [atomPairChecks, Finset.length_toList, Finset.card_univ] using
        list_flatMap_length_bound Finset.univ.toList _ (Fintype.card I * (M * M)) (fun i _ => hi i)
    _ = _ := by ring

noncomputable def atomExternalChecks {I V : Type*} [Fintype I]
    (words : I → List V) (N : ℤ) : List (TopPrimeCondition V) :=
  Finset.univ.toList.flatMap fun i => (words i).map (fun v => .external v N)

theorem atomExternalChecks_iff {I V : Type*} [Fintype I]
    (words : I → List V) (N : ℤ) (x : V → ℕ) :
    (∀ c ∈ atomExternalChecks words N, c.Holds x) ↔
      ∀ i, ((words i).map x).prod.Coprime N.natAbs := by
  constructor
  · intro h i
    rw [Nat.coprime_list_prod_left_iff]
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact h (.external v N) (List.mem_flatMap.mpr
      ⟨i, by simp, List.mem_map.mpr ⟨v, hv, rfl⟩⟩)
  · intro h c hc
    obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    exact Nat.coprime_list_prod_left_iff.mp (h i) _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

theorem atomExternalChecks_bounded {I V : Type*} [Fintype I]
    (words : I → List V) (N : ℤ) (R : ℝ) (hN : |(N : ℝ)| ≤ R) :
    ∀ c ∈ atomExternalChecks words N, c.Bounded R := by
  intro c hc
  obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
  exact hN

theorem atomExternalChecks_length {I V : Type*} [Fintype I]
    (words : I → List V) (N : ℤ) (M : ℕ) (hw : ∀ i, (words i).length ≤ M) :
    (atomExternalChecks words N).length ≤ Fintype.card I * M := by
  simpa only [atomExternalChecks, Finset.length_toList, Finset.card_univ] using
    list_flatMap_length_bound Finset.univ.toList _ M
      (fun i _ => by simpa only [List.length_map] using hw i)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedFullCoprime.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical SchwartzMap FourierTransform ComplexConjugate

theorem groupedUnitRangedFourierWeight_support {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ)
    (hn : groupedUnitRangedFourierWeight role n words childBound pivotBound ranges
      ψ X lo hi t x ≠ 0) :
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, fun i => ((words i).map x).prod⟩ t ∧
    scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n
      (fun i => ((words i).map x).prod) t := by
  unfold groupedUnitRangedFourierWeight at hn
  obtain ⟨hu, hr⟩ := mul_ne_zero_iff.mp hn
  have hu' : scheduleAtomUnitsValid role childBound pivotBound (totalAtomUnitRanges role) n
      (fun i => ((words i).map x).prod) t := by
    by_contra h
    simp only [h, ite_false, ne_eq, not_true_eq_false] at hu
  unfold groupedRangedFourierWeight at hr
  have hb := (mul_ne_zero_iff.mp hr).2
  exact ⟨recursiveTransferWeight_nonzero_valid _ _ _ _ _ _ hb, hu'⟩

noncomputable def groupedFullCoprimeFourierWeight {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ) : ℂ :=
  (if scheduleAtomFullCoprimeValid role childBound pivotBound n
      (fun i => ((words i).map x).prod) t then 1 else 0) *
    groupedUnitRangedFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x

theorem groupedFullCoprimeFourierWeight_reduced {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (t : FrequencyTree ℤ n) (x : V → ℕ)
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b) :
    groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x =
      if Pairwise (fun i j => ((words i).map x).prod.Coprime ((words j).map x).prod) then
        groupedCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x
      else 0 := by
  by_cases hn : groupedUnitRangedFourierWeight role n words childBound pivotBound ranges
      ψ X lo hi t x = 0
  · simp only [groupedFullCoprimeFourierWeight, groupedCoprimeFourierWeight, hn, mul_zero, ite_self]
  · obtain ⟨hv, hunit⟩ := groupedUnitRangedFourierWeight_support role n words childBound
      pivotBound ranges ψ X lo hi t x hn
    have he := schedule_full_coprime_iff_reduced role childBound pivotBound n
      (fun i => ((words i).map x).prod) t hu hv hunit
    simp only [groupedFullCoprimeFourierWeight, groupedCoprimeFourierWeight, he]
    split_ifs <;> simp_all


theorem groupedFullCoprimeFourierWeight_coefficient {I V : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (words : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (x : V → ℕ)
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b) :
    groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges ψ X lo hi t x =
      if ∀ c ∈ atomPairChecks words, c.Holds x then
        (WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).primeUnitRangedCoefficient
          (expandedSchedulePrimes role n n [] (fun i => (words i).map Sum.inl))
          (expandedRootRanges role n words (totalAtomUnitRanges role))
          (expandedRootRanges role n words ranges) (expandedRootTemplate role n words childBound pivotBound)
          t ht x
      else 0 := by
  rw [groupedFullCoprimeFourierWeight_reduced role n words childBound pivotBound ranges
    ψ X lo hi t x hu, groupedCoprimeFourierWeight_coefficient role n words childBound
    pivotBound ranges ψ hreal X lo hi hlo hhi t ht x]
  simp only [atomPairChecks_iff]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GroupedFullPair.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical SchwartzMap FourierTransform ComplexConjugate


theorem grouped_full_pair_mean {I V A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n : ℕ)
    (words words' : CopyScheduleAtoms role n → List V)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y)
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (t t' : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (ht' : NonzeroInternalFrequencies n t')
    (hu : ∀ j < n, ∀ a b, role a = .pivot j → role b = .pivot j → a = b)
    (extra : List (TopPrimeCondition V)) (x : A → V → ℕ) (weight phase : A → ℂ) :
    (∑ a, weight a * (if ∀ c ∈ extra, c.Holds (x a) then
      phase a * (groupedFullCoprimeFourierWeight role n words childBound pivotBound ranges
        ψ X lo hi t (x a) *
        conj (groupedFullCoprimeFourierWeight role n words' childBound pivotBound ranges
          ψ X lo hi t' (x a))) else 0)) =
    ∑ a, weight a *
      (if ∀ c ∈ extra ++ atomPairChecks words ++ atomPairChecks words', c.Holds (x a) then
        phase a *
          ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).primeUnitRangedCoefficient
            (expandedSchedulePrimes role n n [] (fun i => (words i).map Sum.inl))
            (expandedRootRanges role n words (totalAtomUnitRanges role))
            (expandedRootRanges role n words ranges) (expandedRootTemplate role n words childBound pivotBound)
            t ht (x a) *
          conj ((WordFourierParameters.uniform n (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).primeUnitRangedCoefficient
            (expandedSchedulePrimes role n n [] (fun i => (words' i).map Sum.inl))
            (expandedRootRanges role n words' (totalAtomUnitRanges role))
            (expandedRootRanges role n words' ranges) (expandedRootTemplate role n words' childBound pivotBound)
            t' ht' (x a))) else 0) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [groupedFullCoprimeFourierWeight_coefficient role n words childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi t ht (x a) hu,
    groupedFullCoprimeFourierWeight_coefficient role n words' childBound pivotBound ranges
    ψ hreal X lo hi hlo hhi t' ht' (x a) hu]
  simp only [List.mem_append, or_imp, forall_and]
  split_ifs <;> simp_all

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FinalGraphIdentification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

abbrev FinalGraphVertex (n m : ℕ) (J : Type*) :=
  (ParityPathSum n × Fin m) ⊕ ((Fin (n + 1) × Bool) ⊕ J)

def finalVertexPerm {n m : ℕ} {J : Type*} (e : FinalParityReassignments n m) :
    Equiv.Perm (FinalGraphVertex n m J) :=
  Equiv.sumCongr (paritySlotPerm e) (Equiv.refl _)

def finalReassignedGraph {n m : ℕ} {J : Type*}
    (graph : FinalGraphVertex n m J → FinalGraphVertex n m J → ℤ)
    (e : FinalParityReassignments n m) (x y : FinalGraphVertex n m J) : ℤ :=
  graph (finalVertexPerm e x) (finalVertexPerm e y)

theorem finalReassignedGraph_diagonal {n m : ℕ} {J : Type*}
    (graph : FinalGraphVertex n m J → FinalGraphVertex n m J → ℤ)
    (hdiag : ∀ x, graph x x = 0) (e f : FinalParityReassignments n m)
    (x : FinalGraphVertex n m J) :
    graphDifference (finalReassignedGraph graph e) (finalReassignedGraph graph f) x x = 0 := by
  simp only [graphDifference, finalReassignedGraph, hdiag, sub_self]


theorem final_reassignment_graph_interaction {n m : ℕ} {J : Type*}
    (graph : FinalGraphVertex n m J → FinalGraphVertex n m J → ℤ)
    (α : Fin (n + 1) → ℤ) (hα : ∀ j, α j = 1 ∨ α j = -1)
    (hincoming : ∀ x j b, graph (.inr (.inl (j, b))) (.inl x) =
      anchorIncoming α (parityPathValue x.1) j b)
    (hregular : ∀ x j b, graph (.inl x) (.inr (.inl (j, b))) =
      finalCopyParity (parityPathValue x.1))
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (x : ParityPathSum n × Fin m) (j : Fin (n + 1)) (b : Bool),
      let G := graphDifference (finalReassignedGraph graph e) (finalReassignedGraph graph f)
      (G (.inr (.inl (j, b))) (.inl x) = 2 ∨ G (.inr (.inl (j, b))) (.inl x) = -2) ∧
        G (.inl x) (.inr (.inl (j, b))) = 0 := by
  obtain ⟨x, j, b, h⟩ := final_reassignment_interaction α hα e f hef
  refine ⟨x, j, b, ?_⟩
  simpa only [graphDifference, finalReassignedGraph, finalVertexPerm,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, hincoming, hregular, anchorIncoming] using h

theorem final_reassignment_graph_character {n m : ℕ} {J : Type*}
    (graph : FinalGraphVertex n m J → FinalGraphVertex n m J → ℤ)
    (α : Fin (n + 1) → ℤ) (hα : ∀ j, α j = 1 ∨ α j = -1)
    (hincoming : ∀ x j b, graph (.inr (.inl (j, b))) (.inl x) =
      anchorIncoming α (parityPathValue x.1) j b)
    (hregular : ∀ x j b, graph (.inl x) (.inr (.inl (j, b))) =
      finalCopyParity (parityPathValue x.1))
    (χ : Fin (n + 1) → Bool → ∀ q : ℕ, DirichletCharacter ℂ q)
    (Q : Fin (n + 1) → Bool → Finset ℕ)
    (hχ : ∀ j b q, q ∈ Q j b → χ j b q ^ 2 ≠ 1)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (x : ParityPathSum n × Fin m) (j : Fin (n + 1)) (b : Bool),
      let G := graphDifference (finalReassignedGraph graph e) (finalReassignedGraph graph f)
      (∀ q ∈ Q j b, χ j b q ^ G (.inr (.inl (j, b))) (.inl x) ≠ 1) ∧
        G (.inl x) (.inr (.inl (j, b))) = 0 := by
  obtain ⟨x, j, b, hforward, hreverse⟩ :=
    final_reassignment_graph_interaction graph α hα hincoming hregular e f hef
  exact ⟨x, j, b, (fun q hq => signed_square_nonprincipal (χ j b q) (hχ j b q hq) _ hforward), hreverse⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledAnchorGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem copyScheduleGraph_path_to_anchor {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (i a : I)
    (hp : ∀ k < n, g i (pivot k) = 1) (ha : g i a = 1)
    (t : Fin n → Bool) (j : ℕ) (hj : j < n) (b : Bool) :
    copyScheduleGraph g pivot n (copySchedulePath n t i) (copyScheduleAnchor n j b a) =
      finalCopyParity t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hprev : ∀ k < n, g i (pivot k) = 1 := fun k hk => hp k (by omega)
    have ht : Fin.snoc (fun k => t k.castSucc) (t (Fin.last n)) = t :=
      Fin.snoc_init_self t
    by_cases hjn : j = n
    · subst j
      have hanc : copyScheduleAnchor (n + 1) n b a =
          Sum.inl (b, copyScheduleOutside n a) := copyScheduleAnchor_new n b a
      rw [hanc]
      change (if t (Fin.last n) = b then
        transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
          (copySchedulePath n (fun k => t k.castSucc) i) (copyScheduleOutside n a)
        else transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
          (copySchedulePath n (fun k => t k.castSucc) i) (copySchedulePositive n (pivot n))) = _
      rw [copyScheduleGraph_path_to_fresh g pivot n i a ha,
        copyScheduleGraph_path_to_positive g pivot n i (pivot n) hprev (hp n (by omega))]
      rw [← ht, finalCopyParity_snoc]
      simp
    · have hj' : j < n := by omega
      have hanc : copyScheduleAnchor (n + 1) j b a =
          Sum.inr (copyScheduleAnchor n j b a) := copyScheduleAnchor_old n _ b a hjn
      rw [hanc]
      change transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
        (copySchedulePath n (fun k => t k.castSucc) i) (copyScheduleAnchor n j b a) = _
      rw [ih hprev (fun k => t k.castSucc) hj']
      rw [← ht, finalCopyParity_snoc]
      simp


theorem copyScheduleGraph_anchor_to_path {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (i a : I)
    (hp : ∀ k < n, g a (pivot k) = 1) (ha : g a i = 1)
    (t : Fin n → Bool) (j : Fin n) (b : Bool) :
    copyScheduleGraph g pivot n (copyScheduleAnchor n j b a) (copySchedulePath n t i) =
      anchorIncoming (fun _ => 1) t j b := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    have ht : Fin.snoc (fun k => t k.castSucc) (t (Fin.last n)) = t :=
      Fin.snoc_init_self t
    have hprev : ∀ k < n, g a (pivot k) = 1 := fun k hk => hp k (by omega)
    by_cases hjn : j.val = n
    · have hjlast : j = Fin.last n := Fin.ext hjn
      subst j
      let G := fun x y => copyScheduleGraph g pivot n
        (copySchedulePredecessor (copySchedulePositive n (pivot n)) x)
        (copySchedulePredecessor (copySchedulePositive n (pivot n)) y)
      have hinc : G (some (.inl (copyScheduleOutside n a)))
          (some (.inl (copySchedulePath n (fun k => t k.castSucc) i))) =
            finalCopyParity (fun k => t k.castSucc) := by
        change copyScheduleGraph g pivot n (copyScheduleOutside n a)
          (copySchedulePath n (fun k => t k.castSucc) i) = _
        rw [copyScheduleGraph_fresh_to_path, ha, mul_one]
      have hpiv : G (some (.inl (copyScheduleOutside n a))) none = 1 := by
        change copyScheduleGraph g pivot n (copyScheduleOutside n a)
          (copySchedulePositive n (pivot n)) = _
        rw [copyScheduleGraph_fresh_to_positive, hp n (by omega)]
      have hc := anchorIncoming_created_by_transfer G (copyScheduleOutside n a)
        (copySchedulePath n (fun k => t k.castSucc) i)
        (α := fun _ => 1) (fun k => t k.castSucc) (t (Fin.last n)) b hinc hpiv
      have he : copyScheduleGraph g pivot (n + 1)
          (Sum.inl (b, copyScheduleOutside n a))
          (Sum.inl (t (Fin.last n), copySchedulePath n (fun k => t k.castSucc) i)) =
            anchorIncoming (fun _ => 1) (Fin.snoc (fun k => t k.castSucc) (t (Fin.last n)))
              (Fin.last n) b := hc.symm
      rw [ht] at he
      have hanc : copyScheduleAnchor (n + 1) n b a =
          Sum.inl (b, copyScheduleOutside n a) := copyScheduleAnchor_new n b a
      rw [show (Fin.last n).val = n from rfl, hanc]
      exact he
    · let j' : Fin n := ⟨j.val, by omega⟩
      have hjcast : j'.castSucc = j := Fin.ext rfl
      have hanc : copyScheduleAnchor (n + 1) j b a =
          Sum.inr (copyScheduleAnchor n j b a) := copyScheduleAnchor_old n _ b a hjn
      rw [hanc]
      change transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
        (copyScheduleAnchor n j b a) (copySchedulePath n (fun k => t k.castSucc) i) = _
      rw [ih hprev (fun k => t k.castSucc) j']
      rw [← ht, ← hjcast, anchorIncoming_snoc_old]
      simp

noncomputable def initialCompleteGraph {I : Type*} (i j : I) : ℤ :=
  if i = j then 0 else 1

@[simp] theorem initialCompleteGraph_self {I : Type*} (i : I) :
    initialCompleteGraph i i = 0 := by simp [initialCompleteGraph]

theorem initialCompleteGraph_of_ne {I : Type*} {i j : I} (h : i ≠ j) :
    initialCompleteGraph i j = 1 := by simp [initialCompleteGraph, h]


noncomputable def scheduledFinalGraph {I J : Type*} {n m : ℕ}
    (pivot : ℕ → I) (word : Fin m → I) (anchor : Fin (n + 1) → I)
    (other : J → CopyScheduleVertex I (n + 1)) :
    FinalGraphVertex n m J → FinalGraphVertex n m J → ℤ :=
  let vertex : FinalGraphVertex n m J → CopyScheduleVertex I (n + 1) := fun x =>
    match x with
    | .inl (t, i) => copySchedulePath (n + 1) (parityPathValue t) (word i)
    | .inr (.inl (j, b)) => copyScheduleAnchor (n + 1) j b (anchor j)
    | .inr (.inr j) => other j
  fun x y => copyScheduleGraph initialCompleteGraph pivot (n + 1) (vertex x) (vertex y)

theorem scheduledFinalGraph_diagonal {I J : Type*} {n m : ℕ}
    (pivot : ℕ → I) (word : Fin m → I) (anchor : Fin (n + 1) → I)
    (other : J → CopyScheduleVertex I (n + 1)) (x : FinalGraphVertex n m J) :
    scheduledFinalGraph pivot word anchor other x x = 0 :=
  copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self _ _


theorem scheduledFinalGraph_reassignment {I J : Type*} {n m : ℕ}
    (pivot : ℕ → I) (word : Fin m → I) (anchor : Fin (n + 1) → I)
    (other : J → CopyScheduleVertex I (n + 1))
    (hwp : ∀ i k, k < n + 1 → word i ≠ pivot k)
    (hpa : ∀ j k, k < n + 1 → anchor j ≠ pivot k)
    (hwa : ∀ i j, word i ≠ anchor j)
    (e f : FinalParityReassignments n m) (hef : e ≠ f) :
    ∃ (x : ParityPathSum n × Fin m) (j : Fin (n + 1)) (b : Bool),
      let G := graphDifference
        (finalReassignedGraph (scheduledFinalGraph pivot word anchor other) e)
        (finalReassignedGraph (scheduledFinalGraph pivot word anchor other) f)
      (G (.inr (.inl (j, b))) (.inl x) = 2 ∨
        G (.inr (.inl (j, b))) (.inl x) = -2) ∧
      G (.inl x) (.inr (.inl (j, b))) = 0 := by
  apply final_reassignment_graph_interaction _ (fun _ => 1)
    (fun _ => Or.inl rfl) ?_ ?_ e f hef
  · intro x j b
    apply copyScheduleGraph_anchor_to_path
    · intro k hk
      exact initialCompleteGraph_of_ne (hpa j k hk)
    · exact initialCompleteGraph_of_ne (hwa x.2 j).symm
  · intro x j b
    apply copyScheduleGraph_path_to_anchor
    · intro k hk
      exact initialCompleteGraph_of_ne (hwp x.2 k hk)
    · exact initialCompleteGraph_of_ne (hwa x.2 j)
    · exact j.isLt

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleGraphInvariants.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


def ScheduledRegularRow {I : Type*} (role : I → CopyScheduleRole)
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ)
    (i : CopyScheduleVertex I n) (ε : ℤ) : Prop :=
  ∀ j, CopyScheduleSurvives role n j → j ≠ i → copyScheduleGraph g pivot n i j = ε

theorem scheduledRegularRow_copy {I : Type*} (role : I → CopyScheduleRole)
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (i : CopyScheduleVertex I n)
    (ε : ℤ) (hr : ScheduledRegularRow role g pivot n i ε)
    (hc : (copyScheduleRole role n i).copiedAt n = true)
    (hp : CopyScheduleSurvives role n (copySchedulePositive n (pivot n)))
    (hne : copySchedulePositive n (pivot n) ≠ i) (b : Bool) :
    ScheduledRegularRow role g pivot (n + 1) (.inl (b, i)) (transferCopySign b * ε) := by
  intro j hj hji
  cases j with
  | inl q =>
    rcases q with ⟨c, k⟩
    change CopyScheduleSurvives role n k ∧ _ at hj
    rw [copyScheduleGraph_copy_copy]
    by_cases hbc : b = c
    · subst c
      rw [ite_eq_left rfl, hr k hj.1]
      intro he
      subst k
      exact hji rfl
    · rw [ite_eq_right hbc, hr _ hp hne]
  | inr k =>
    change CopyScheduleSurvives role n k ∧ _ ∧ _ at hj
    rw [copyScheduleGraph_copy_outside, hr k hj.1]
    intro he
    subst k
    have : (true : Bool) = false := hc.symm.trans hj.2.1
    cases this

theorem scheduledRegularRow_word {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (i : I) (hi : role i = .word) (n : ℕ) (t : Fin n → Bool) :
    ScheduledRegularRow role initialCompleteGraph pivot n (copySchedulePath n t i)
      (finalCopyParity t) := by
  induction n with
  | zero =>
    intro j _ hji
    exact initialCompleteGraph_of_ne hji.symm
  | succ n ih =>
    have hc : (copyScheduleRole role n (copySchedulePath n (fun k => t k.castSucc) i)).copiedAt n = true := by
      rw [copyScheduleRole_path role i hi]; rfl
    have hp := copyScheduleSurvives_positive role (pivot n) n (hpivot n) n le_rfl
    have hne : copySchedulePositive n (pivot n) ≠ copySchedulePath n (fun k => t k.castSucc) i := by
      intro he
      have h := congrArg (copyScheduleRole role n) he
      rw [copyScheduleRole_positive role (pivot n) n (hpivot n), copyScheduleRole_path role i hi] at h
      cases h
    have hr := scheduledRegularRow_copy role initialCompleteGraph pivot n _ _
      (ih (fun k => t k.castSucc)) hc hp hne (t (Fin.last n))
    have ht : Fin.snoc (fun k => t k.castSucc) (t (Fin.last n)) = t := Fin.snoc_init_self t
    rw [← ht, finalCopyParity_snoc, copySchedulePath_snoc]
    exact hr

theorem scheduledRegularRow_pivot {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (i : I) (k : ℕ) (hi : role i = .pivot k) (n : ℕ) (hn : n ≤ k) :
    ScheduledRegularRow role initialCompleteGraph pivot n (copySchedulePositive n i) 1 := by
  induction n with
  | zero =>
    intro j _ hji
    exact initialCompleteGraph_of_ne hji.symm
  | succ n ih =>
    have hnk : n < k := by omega
    have hc : (copyScheduleRole role n (copySchedulePositive n i)).copiedAt n = true := by
      rw [copyScheduleRole_positive role i k hi]
      simpa [CopyScheduleRole.copiedAt] using hnk
    have hp := copyScheduleSurvives_positive role (pivot n) n (hpivot n) n le_rfl
    have hne : copySchedulePositive n (pivot n) ≠ copySchedulePositive n i := by
      intro he
      have h := congrArg (copyScheduleRole role n) he
      rw [copyScheduleRole_positive role (pivot n) n (hpivot n), copyScheduleRole_positive role i k hi] at h
      have : n = k := CopyScheduleRole.pivot.inj h
      omega
    have hr := scheduledRegularRow_copy role initialCompleteGraph pivot n _ _
      (ih (by omega)) hc hp hne true
    exact hr


theorem copyScheduleGraph_pivot_common_column {I : Type*}
    (role : I → CopyScheduleRole) (pivot : ℕ → I)
    (k : ℕ) (a b : I) (ha : role a = .pivot k) (hb : role b = .pivot k)
    (n : ℕ) (hn : n ≤ k) (i : CopyScheduleVertex I n)
    (hi : CopyScheduleSurvives role n i) (hne : copyScheduleRole role n i ≠ .pivot k) :
    copyScheduleGraph initialCompleteGraph pivot n i (copySchedulePositive n a) =
      copyScheduleGraph initialCompleteGraph pivot n i (copySchedulePositive n b) := by
  induction n with
  | zero =>
    have hia : i ≠ a := fun he => hne (he ▸ ha)
    have hib : i ≠ b := fun he => hne (he ▸ hb)
    exact (initialCompleteGraph_of_ne hia).trans (initialCompleteGraph_of_ne hib).symm
  | succ n ih =>
    cases i with
    | inl p =>
      rcases p with ⟨c, i⟩
      change CopyScheduleSurvives role n i ∧ _ at hi
      cases c
      · rfl
      · change transferCopySign true * copyScheduleGraph initialCompleteGraph pivot n i
            (copySchedulePositive n a) =
          transferCopySign true * copyScheduleGraph initialCompleteGraph pivot n i
            (copySchedulePositive n b)
        apply congrArg (fun z => transferCopySign true * z)
        apply ih (by omega) i hi.1
        intro he
        apply hne
        change (copyScheduleRole role n i).afterCopy true = _
        rw [he]
        rfl
    | inr i =>
      change CopyScheduleSurvives role n i ∧ _ ∧ _ at hi
      change transferCopySign true * copyScheduleGraph initialCompleteGraph pivot n i
          (copySchedulePositive n a) =
        transferCopySign true * copyScheduleGraph initialCompleteGraph pivot n i
          (copySchedulePositive n b)
      exact congrArg (fun z => transferCopySign true * z) (ih (by omega) i hi.1 hne)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledTransferGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def scheduledRetainedGraph {I : Type*} (role : I → CopyScheduleRole)
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) :
    Option (CopyScheduleH role n ⊕ CopyScheduleY role n) →
      Option (CopyScheduleH role n ⊕ CopyScheduleY role n) → ℤ :=
  let old : Option (CopyScheduleH role n ⊕ CopyScheduleY role n) → CopyScheduleVertex I n := fun i =>
    match i with
    | none => copySchedulePositive n (pivot n)
    | some (.inl h) => h.val
    | some (.inr y) => y.val
  fun i j => copyScheduleGraph g pivot n (old i) (old j)

def scheduledOutputVertex {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n →
      {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} :=
  (copyScheduleSurvivorEquiv role n).symm


theorem scheduledRetainedGraph_update {I : Type*} (role : I → CopyScheduleRole)
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ)
    (i j : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n) :
    transferredGraph (scheduledRetainedGraph role g pivot n) i j =
      copyScheduleGraph g pivot (n + 1)
        (scheduledOutputVertex role n i).val (scheduledOutputVertex role n j).val := by
  cases i with
  | inl i =>
    rcases i with ⟨b, i⟩
    cases j with
    | inl j => rcases j with ⟨c, j⟩; rfl
    | inr j => rfl
  | inr i =>
    cases j with
    | inl j => rcases j with ⟨c, j⟩; rfl
    | inr j => rfl

theorem scheduledRetainedGraph_diagonal {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (n : ℕ) (i : Option (CopyScheduleH role n ⊕ CopyScheduleY role n)) :
    scheduledRetainedGraph role initialCompleteGraph pivot n i i = 0 :=
  copyScheduleGraph_diagonal initialCompleteGraph pivot initialCompleteGraph_self n _


theorem scheduledRetainedGraph_pivot_column {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n : ℕ) (p : I) (hp : role p = .pivot n)
    (i : CopyScheduleH role n ⊕ CopyScheduleY role n) :
    scheduledRetainedGraph role initialCompleteGraph pivot n (some i) none =
      copyScheduleGraph initialCompleteGraph pivot n
        (Sum.elim Subtype.val Subtype.val i) (copySchedulePositive n p) := by
  cases i with
  | inl i =>
    apply copyScheduleGraph_pivot_common_column role pivot n (pivot n) p (hpivot n) hp n le_rfl i.val i.property.1
    intro he
    have hc := i.property.2
    rw [he] at hc
    simp [CopyScheduleRole.copiedAt] at hc
  | inr i =>
    apply copyScheduleGraph_pivot_common_column role pivot n (pivot n) p (hpivot n) hp n le_rfl i.val i.property.1
    intro he
    have hc := i.property.2.2
    rw [he] at hc
    simp [CopyScheduleRole.erasedAt] at hc


theorem scheduledRetainedGraph_word_pivot {I : Type*} (role : I → CopyScheduleRole)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (n : ℕ) (i : I) (hi : role i = .word) (t : Fin n → Bool)
    (h : CopyScheduleH role n) (hh : h.val = copySchedulePath n t i) :
    scheduledRetainedGraph role initialCompleteGraph pivot n (some (.inl h)) none =
      finalCopyParity t := by
  change copyScheduleGraph initialCompleteGraph pivot n h.val (copySchedulePositive n (pivot n)) = _
  rw [hh]
  apply scheduledRegularRow_word role pivot hpivot i hi n t
  · exact copyScheduleSurvives_positive role (pivot n) n (hpivot n) n le_rfl
  · intro he
    have hr := congrArg (copyScheduleRole role n) he
    rw [copyScheduleRole_positive role (pivot n) n (hpivot n), copyScheduleRole_path role i hi] at hr
    cases hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledRegularUnary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate

def copyScheduleOrigin {I : Type*} : (n : ℕ) → CopyScheduleVertex I n → I
  | 0, i => i
  | n + 1, .inl (_, i) => copyScheduleOrigin n i
  | n + 1, .inr i => copyScheduleOrigin n i

@[simp] theorem copyScheduleOrigin_path {I : Type*} (n : ℕ) (t : Fin n → Bool) (i : I) :
    copyScheduleOrigin n (copySchedulePath n t i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

noncomputable def regularUnary {p : ℕ} (χ : DirichletCharacter ℂ p)
    (κ : ℂ) (ε : ℤ) (v : ZMod p) : ℂ := κ * χ v ^ (-ε)

noncomputable def regularCopiedMultiplier {p : ℕ} (χ : DirichletCharacter ℂ p)
    (κ : ℂ) (ε : ℤ) (b : Bool) : ℂ :=
  if b then κ else conj κ * χ (-1) ^ (-ε)

theorem regularUnary_left {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (κ : ℂ) (ε : ℤ) (v s : ZMod p) (hv : v ≠ 0) :
    regularUnary χ κ ε v * χ (v / s) ^ ε =
      regularUnary χ (regularCopiedMultiplier χ κ ε true) (transferCopySign true * ε) s := by
  simp only [regularUnary, regularCopiedMultiplier, ite_true, transferCopySign, one_mul]
  rw [mul_assoc, transfer_regular_unary χ v s hv ε]

theorem regularUnary_right {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (κ : ℂ) (ε : ℤ) (w s : ZMod p) (hw : w ≠ 0) :
    conj (regularUnary χ κ ε w) * χ (-w / s) ^ (-ε) =
      regularUnary χ (regularCopiedMultiplier χ κ ε false) (transferCopySign false * ε) s := by
  have he : χ (-w / s) = χ (-1) * χ (w / s) := by
    rw [show -w / s = (-1 : ZMod p) * (w / s) by ring, map_mul]
  simp only [regularUnary, regularCopiedMultiplier, Bool.false_eq_true, ite_false,
    transferCopySign, neg_one_mul, neg_neg, map_mul (starRingEnd ℂ),
    conjugate_character_power, he, mul_zpow]
  calc
    _ = (conj κ * χ (-1) ^ (-ε)) * (χ w ^ ε * χ (w / s) ^ (-ε)) := by ring
    _ = _ := by
      have hu := transfer_regular_unary χ w s hw (-ε)
      simp only [neg_neg] at hu
      rw [hu]


noncomputable def scheduledWordMultiplier {p : ℕ} (χ : DirichletCharacter ℂ p) (κ : ℂ) :
    (n : ℕ) → (Fin n → Bool) → ℂ
  | 0, _ => κ
  | n + 1, t => regularCopiedMultiplier χ
      (scheduledWordMultiplier χ κ n (fun j => t j.castSucc))
      (finalCopyParity (fun j => t j.castSucc)) (t (Fin.last n))

theorem scheduledWordMultiplier_snoc {p : ℕ} (χ : DirichletCharacter ℂ p) (κ : ℂ)
    (n : ℕ) (t : Fin n → Bool) (b : Bool) :
    scheduledWordMultiplier χ κ (n + 1) (Fin.snoc t b) =
      regularCopiedMultiplier χ (scheduledWordMultiplier χ κ n t) (finalCopyParity t) b := by
  simp only [scheduledWordMultiplier, Fin.snoc_castSucc, Fin.snoc_last]

theorem regularCopiedMultiplier_norm {p : ℕ} (χ : DirichletCharacter ℂ p)
    (κ : ℂ) (hκ : ‖κ‖ = 1) (ε : ℤ) (b : Bool) :
    ‖regularCopiedMultiplier χ κ ε b‖ = 1 := by
  cases b
  · simp only [regularCopiedMultiplier, Bool.false_eq_true, ite_false, norm_mul, norm_zpow]
    have hunit : IsUnit (-1 : ZMod p) := isUnit_one.neg
    obtain ⟨u, hu⟩ := hunit
    rw [← hu, χ.unit_norm_eq_one, one_zpow]
    change ‖conj κ‖ * 1 = 1
    rw [Complex.norm_conj, hκ, one_mul]
  · exact hκ

theorem scheduledWordMultiplier_norm {p : ℕ} (χ : DirichletCharacter ℂ p)
    (κ : ℂ) (hκ : ‖κ‖ = 1) (n : ℕ) (t : Fin n → Bool) :
    ‖scheduledWordMultiplier χ κ n t‖ = 1 := by
  induction n with
  | zero => exact hκ
  | succ n ih => exact regularCopiedMultiplier_norm χ _ (ih _) _ _

theorem scheduledWordUnary_step {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (κ : ℂ) (n : ℕ) (t : Fin n → Bool)
    (b : Bool) (v w s : ZMod p) (hv : v ≠ 0) (hw : w ≠ 0) :
    (if b then
        regularUnary χ (scheduledWordMultiplier χ κ n t) (finalCopyParity t) v *
          χ (v / s) ^ finalCopyParity t
      else
        conj (regularUnary χ (scheduledWordMultiplier χ κ n t) (finalCopyParity t) w) *
          χ (-w / s) ^ (-finalCopyParity t)) =
      regularUnary χ (scheduledWordMultiplier χ κ (n + 1) (Fin.snoc t b))
        (finalCopyParity (Fin.snoc t b)) s := by
  rw [scheduledWordMultiplier_snoc, finalCopyParity_snoc]
  cases b
  · exact regularUnary_right χ _ _ w s hw
  · exact regularUnary_left χ _ _ v s hv

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CopyScheduleUnary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def copyScheduleUnary {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ) :
    (n : ℕ) → FrequencyTree ℤ n → CopyScheduleVertex I n → ℕ → ℂ
  | 0, t, i, p => initial i t p
  | n + 1, t, .inl (true, i), p =>
    copyScheduleUnary χ g pivot initial n t.2.1 i p *
      χ (copyScheduleOrigin n i) p (((frequencyRoot n t.2.1 : ℤ) : ZMod p) * (t.1 : ZMod p)⁻¹) ^
        copyScheduleGraph g pivot n i (copySchedulePositive n (pivot n))
  | n + 1, t, .inl (false, i), p =>
    conj (copyScheduleUnary χ g pivot initial n t.2.2 i p) *
      χ (copyScheduleOrigin n i) p (((-frequencyRoot n t.2.2 : ℤ) : ZMod p) * (t.1 : ZMod p)⁻¹) ^
        (-copyScheduleGraph g pivot n i (copySchedulePositive n (pivot n)))
  | n + 1, t, .inr i, p =>
    copyScheduleUnary χ g pivot initial n t.2.1 i p *
      conj (copyScheduleUnary χ g pivot initial n t.2.2 i p)

theorem copyScheduleUnary_norm_le_one {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (hinit : ∀ i v p, ‖initial i v p‖ ≤ 1)
    (n : ℕ) (t : FrequencyTree ℤ n) (i : CopyScheduleVertex I n) (p : ℕ) :
    ‖copyScheduleUnary χ g pivot initial n t i p‖ ≤ 1 := by
  induction n with
  | zero => exact hinit i t p
  | succ n ih =>
    rcases i with ⟨c, i⟩ | i
    · cases c
      · rw [copyScheduleUnary, norm_mul, Complex.norm_conj]
        exact (mul_le_mul (ih t.2.2 i) (character_zpow_norm_le_one _ _ _)
          (norm_nonneg _) (by norm_num)).trans (by norm_num)
      · rw [copyScheduleUnary, norm_mul]
        exact (mul_le_mul (ih t.2.1 i) (character_zpow_norm_le_one _ _ _)
          (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · rw [copyScheduleUnary, norm_mul, Complex.norm_conj]
      exact (mul_le_mul (ih t.2.1 i) (ih t.2.2 i) (norm_nonneg _) (by norm_num)).trans (by norm_num)


theorem copyScheduleUnary_update {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (q : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n → ℕ)
    [∀ i, Fact (q i).Prime]
    (i : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n) :
    copiedSlotUnary q (fun h => χ (copyScheduleOrigin n h.val))
      (scheduledRetainedGraph role g pivot n)
      (fun h => copyScheduleUnary χ g pivot initial n t.2.1 h.val (q (.inl (true, h))))
      (fun h => copyScheduleUnary χ g pivot initial n t.2.2 h.val (q (.inl (false, h))))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.1 y.val (q (.inr y)))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.2 y.val (q (.inr y)))
      (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) t.1 i =
    copyScheduleUnary χ g pivot initial (n + 1) t
      (scheduledOutputVertex role n i).val (q i) := by
  rcases i with ⟨c, h⟩ | y
  · have he : (scheduledOutputVertex role n (.inl (c, h))).val = .inl (c, h.val) := rfl
    rw [he]
    cases c <;> simp [copiedSlotUnary, copyScheduleUnary, scheduledRetainedGraph, div_eq_mul_inv]
  · rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleWordUnary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped ComplexConjugate Classical

noncomputable def initialRegularUnary {I : Type*}
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ)
    (i : I) (v : ℤ) (p : ℕ) : ℂ := regularUnary (χ i p) (κ i p) 1 (v : ZMod p)


theorem copyScheduleUnary_word {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (i : I) (hi : role i = .word) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (t : FrequencyTree ℤ n) (path : Fin n → Bool)
    (hfreq : ∀ s ∈ allFrequencyList n t, (s : ZMod p) ≠ 0) :
    copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t
        (copySchedulePath n path i) p =
      regularUnary (χ i p) (scheduledWordMultiplier (χ i p) (κ i p) n path)
        (finalCopyParity path) ((frequencyRoot n t : ℤ) : ZMod p) := by
  induction n with
  | zero =>
    simp only [copyScheduleUnary, copySchedulePath, initialRegularUnary, scheduledWordMultiplier,
      finalCopyParity, copyPathParity, frequencyRoot]
  | succ n ih =>
    let path0 : Fin n → Bool := fun j => path j.castSucc
    have hfreqL : ∀ s ∈ allFrequencyList n t.2.1, (s : ZMod p) ≠ 0 := by
      intro s hs
      exact hfreq s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
    have hfreqR : ∀ s ∈ allFrequencyList n t.2.2, (s : ZMod p) ≠ 0 := by
      intro s hs
      exact hfreq s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))
    have hleft := ih t.2.1 path0 hfreqL
    have hright := ih t.2.2 path0 hfreqR
    have hg : copyScheduleGraph initialCompleteGraph pivot n (copySchedulePath n path0 i)
        (copySchedulePositive n (pivot n)) = finalCopyParity path0 := by
      apply scheduledRegularRow_word role pivot hpivot i hi n path0
      · exact copyScheduleSurvives_positive role (pivot n) n (hpivot n) n le_rfl
      · intro he
        have hr := congrArg (copyScheduleRole role n) he
        rw [copyScheduleRole_positive role (pivot n) n (hpivot n),
          copyScheduleRole_path role i hi] at hr
        cases hr
    have hstep := scheduledWordUnary_step (χ i p) (κ i p) n path0 (path (Fin.last n))
      ((frequencyRoot n t.2.1 : ℤ) : ZMod p) ((frequencyRoot n t.2.2 : ℤ) : ZMod p) (t.1 : ZMod p)
      (hfreqL _ (frequencyRoot_mem_allFrequencyList n t.2.1))
      (hfreqR _ (frequencyRoot_mem_allFrequencyList n t.2.2))
    have hpath : Fin.snoc path0 (path (Fin.last n)) = path := Fin.snoc_init_self path
    rw [hpath] at hstep
    rw [← hpath, copySchedulePath_snoc]
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) (n + 1) t
      (.inl (path (Fin.last n), copySchedulePath n path0 i)) p = _
    cases hb : path (Fin.last n)
    · rw [show Fin.snoc path0 false = path from by simpa only [hb] using hpath]
      simpa only [copyScheduleUnary, copyScheduleOrigin_path, hg, hright, hb, Bool.false_eq_true,
        ite_false, div_eq_mul_inv, Int.cast_neg, frequencyRoot] using hstep
    · rw [show Fin.snoc path0 true = path from by simpa only [hb] using hpath]
      simpa only [copyScheduleUnary, copyScheduleOrigin_path, hg, hleft, hb, ite_true,
        div_eq_mul_inv, frequencyRoot] using hstep

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SchedulePivotUnary.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

@[simp] theorem copyScheduleOrigin_positive {I : Type*} (n : ℕ) (i : I) :
    copyScheduleOrigin n (copySchedulePositive n i) = i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem copyScheduleUnary_pivot {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (κ : I → ℕ → ℂ)
    (pivot : ℕ → I) (hpivot : ∀ k, role (pivot k) = .pivot k)
    (i : I) (k : ℕ) (hi : role i = .pivot k) (p : ℕ) [Fact p.Prime]
    (n : ℕ) (hn : n ≤ k) (t : FrequencyTree ℤ n)
    (hfreq : ∀ s ∈ allFrequencyList n t, (s : ZMod p) ≠ 0) :
    copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t
        (copySchedulePositive n i) p =
      regularUnary (χ i p) (κ i p) 1 ((frequencyRoot n t : ℤ) : ZMod p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hfreqL : ∀ s ∈ allFrequencyList n t.2.1, (s : ZMod p) ≠ 0 := by
      intro s hs
      exact hfreq s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
    have hg : copyScheduleGraph initialCompleteGraph pivot n (copySchedulePositive n i)
        (copySchedulePositive n (pivot n)) = 1 := by
      apply scheduledRegularRow_pivot role pivot hpivot i k hi n (by omega)
      · exact copyScheduleSurvives_positive role (pivot n) n (hpivot n) n le_rfl
      · intro he
        have hr := congrArg (copyScheduleRole role n) he
        rw [copyScheduleRole_positive role (pivot n) n (hpivot n),
          copyScheduleRole_positive role i k hi] at hr
        have := CopyScheduleRole.pivot.inj hr
        omega
    change copyScheduleUnary χ initialCompleteGraph pivot (initialRegularUnary χ κ) n t.2.1
        (copySchedulePositive n i) p *
      χ (copyScheduleOrigin n (copySchedulePositive n i)) p
        (((frequencyRoot n t.2.1 : ℤ) : ZMod p) * (t.1 : ZMod p)⁻¹) ^
        copyScheduleGraph initialCompleteGraph pivot n (copySchedulePositive n i)
          (copySchedulePositive n (pivot n)) = _
    rw [ih (by omega) t.2.1 hfreqL, copyScheduleOrigin_positive, hg]
    simpa only [regularCopiedMultiplier, ite_true, transferCopySign, one_mul,
      div_eq_mul_inv, frequencyRoot] using
      regularUnary_left (χ i p) (κ i p) 1
        ((frequencyRoot n t.2.1 : ℤ) : ZMod p) (t.1 : ZMod p)
        (hfreqL _ (frequencyRoot_mem_allFrequencyList n t.2.1))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledPrimePhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledPrimePhase {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ n)
    (p : {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i} → ℕ)
    [∀ i, Fact (p i).Prime] (center : ∀ p : ℕ, ZMod p) : ℂ :=
  directedPrimePhase p (fun i => χ (copyScheduleOrigin n i.val) (p i))
    (fun i => center (p i)) (fun i => copyScheduleUnary χ g pivot initial n t i.val (p i))
    (fun i j => copyScheduleGraph g pivot n i.val j.val) (frequencyRoot n t)

theorem copiedSlotCharacter_schedule {I : Type*} (role : I → CopyScheduleRole)
    (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p) (n : ℕ)
    (i : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n) :
    copiedSlotCharacter (fun h => χ (copyScheduleOrigin n h.val))
        (fun y => χ (copyScheduleOrigin n y.val)) i =
      χ (copyScheduleOrigin (n + 1) (scheduledOutputVertex role n i).val) := by
  rcases i with ⟨b, h⟩ | y <;> rfl


theorem scheduledPrimePhase_step {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (q : (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n → ℕ)
    [∀ i, Fact (q i).Prime] (center : ∀ p : ℕ, ZMod p) :
    directedPrimePhase q
      (fun i => copiedSlotCharacter (fun h => χ (copyScheduleOrigin n h.val))
        (fun y => χ (copyScheduleOrigin n y.val)) i (q i))
      (fun i => center (q i))
      (copiedSlotUnary q (fun h => χ (copyScheduleOrigin n h.val))
        (scheduledRetainedGraph role g pivot n)
        (fun h => copyScheduleUnary χ g pivot initial n t.2.1 h.val (q (.inl (true, h))))
        (fun h => copyScheduleUnary χ g pivot initial n t.2.2 h.val (q (.inl (false, h))))
        (fun y => copyScheduleUnary χ g pivot initial n t.2.1 y.val (q (.inr y)))
        (fun y => copyScheduleUnary χ g pivot initial n t.2.2 y.val (q (.inr y)))
        (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) t.1)
      (transferredGraph (scheduledRetainedGraph role g pivot n)) t.1 =
    scheduledPrimePhase role χ g pivot initial (n + 1) t
      (fun j => q (copyScheduleSurvivorEquiv role n j)) center := by
  let e := copyScheduleSurvivorEquiv role n
  rw [← directedPrimePhase_equiv e]
  unfold scheduledPrimePhase
  have hout (j : {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i}) :
      (scheduledOutputVertex role n (e j)).val = j.val := by
    exact congrArg Subtype.val (e.symm_apply_apply j)
  have hc : (fun j => copiedSlotCharacter (fun h => χ (copyScheduleOrigin n h.val))
      (fun y => χ (copyScheduleOrigin n y.val)) (e j) (q (e j))) =
      (fun j => χ (copyScheduleOrigin (n + 1) j.val) (q (e j))) := by
    funext j
    rw [copiedSlotCharacter_schedule, hout]
  have hν : (fun j => copiedSlotUnary q (fun h => χ (copyScheduleOrigin n h.val))
      (scheduledRetainedGraph role g pivot n)
      (fun h => copyScheduleUnary χ g pivot initial n t.2.1 h.val (q (.inl (true, h))))
      (fun h => copyScheduleUnary χ g pivot initial n t.2.2 h.val (q (.inl (false, h))))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.1 y.val (q (.inr y)))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.2 y.val (q (.inr y)))
      (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) t.1 (e j)) =
      (fun j => copyScheduleUnary χ g pivot initial (n + 1) t j.val (q (e j))) := by
    funext j
    rw [copyScheduleUnary_update, hout]
  have hg : (fun i j => transferredGraph (scheduledRetainedGraph role g pivot n) (e i) (e j)) =
      (fun i j => copyScheduleGraph g pivot (n + 1) i.val j.val) := by
    funext i j
    rw [scheduledRetainedGraph_update, hout, hout]
  rw [hc, hν, hg]


theorem copiedDirectedPhase_scheduled {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (χ : I → ∀ p : ℕ, DirichletCharacter ℂ p)
    (g : I → I → ℤ) (pivot : ℕ → I) (initial : I → ℤ → ℕ → ℂ)
    (n : ℕ) (t : FrequencyTree ℤ (n + 1))
    (L R : CopyScheduleH role n → ℕ) (U : CopyScheduleY role n → ℕ)
    [∀ h, Fact (L h).Prime] [∀ h, Fact (R h).Prime] [∀ y, Fact (U y).Prime]
    (center : ∀ p : ℕ, ZMod p) :
    letI := transferredPrimeFact L R U
    copiedDirectedPhase L R U center
      (fun h => χ (copyScheduleOrigin n h.val))
      (fun y => χ (copyScheduleOrigin n y.val)) (scheduledRetainedGraph role g pivot n)
      (fun h => copyScheduleUnary χ g pivot initial n t.2.1 h.val (L h))
      (fun h => copyScheduleUnary χ g pivot initial n t.2.2 h.val (R h))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.1 y.val (U y))
      (fun y => copyScheduleUnary χ g pivot initial n t.2.2 y.val (U y))
      (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) t.1 =
    scheduledPrimePhase role χ g pivot initial (n + 1) t
      (fun j => transferredLabels L R U (copyScheduleSurvivorEquiv role n j)) center := by
  let := transferredPrimeFact L R U
  exact scheduledPrimePhase_step role χ g pivot initial n t (transferredLabels L R U) center

end Ostmann

end OAI

end
