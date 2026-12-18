import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EarIntersectingTriangulations

open Finset

def CrossIntersecting {dim : ℕ} (famA famB : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ famA, ∀ setB ∈ famB, (setA ∩ setB).Nonempty

def SetIntersecting {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ fam, ∀ setB ∈ fam, (setA ∩ setB).Nonempty

def IsHereditary {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ setA ∈ fam, ∀ sub ⊆ setA, sub ∈ fam

def shiftSet {dim : ℕ} (lo hi : Fin dim) (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  if hi ∈ setA ∧ lo ∉ setA then insert lo (setA.erase hi) else setA

def shiftMember {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  if shiftSet lo hi setA ∈ fam then setA else shiftSet lo hi setA

def leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    Finset (Finset (Fin dim)) :=
  fam.image (shiftMember lo hi fam)

def IsLeftShifted {dim : ℕ} (fam : Finset (Finset (Fin dim))) : Prop :=
  ∀ lo hi : Fin dim, lo < hi → leftShift lo hi fam = fam

def weightedSum {dim : ℕ} (weight : ℕ → ℕ) (fam : Finset (Finset (Fin dim))) : ℕ :=
  ∑ setA ∈ fam, weight setA.card

def weightedDeg {dim : ℕ} (weight : ℕ → ℕ) (fam : Finset (Finset (Fin dim)))
    (coord : Fin dim) : ℕ :=
  weightedSum weight (fam.filter (coord ∈ ·))

def totalCoordSum {dim : ℕ} (fam : Finset (Finset (Fin dim))) : ℕ :=
  ∑ setA ∈ fam, ∑ coord ∈ setA, coord.val

theorem crossIntersecting_symm {dim : ℕ} {famA famB : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famA famB) : CrossIntersecting famB famA := by
  intro setB hB setA hA
  simpa [Finset.inter_comm] using hCross setA hA setB hB

theorem crossIntersecting_mono {dim : ℕ} {famA famB supA supB : Finset (Finset (Fin dim))}
    (hSubA : famA ⊆ supA) (hSubB : famB ⊆ supB) (hCross : CrossIntersecting supA supB) :
    CrossIntersecting famA famB :=
  fun setA hA setB hB => hCross setA (hSubA hA) setB (hSubB hB)

theorem not_empty_mem_of_crossIntersecting {dim : ℕ} {famA famB : Finset (Finset (Fin dim))}
    (hCross : CrossIntersecting famA famB) (hNonemptyB : famB.Nonempty) :
    ∅ ∉ famA := by
  intro hEmpty
  obtain ⟨setB, hB⟩ := hNonemptyB
  have hMeet := hCross ∅ hEmpty setB hB
  simp at hMeet

theorem not_empty_mem_of_setIntersecting {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    (hInter : SetIntersecting fam) : ∅ ∉ fam := by
  intro hEmpty
  have hMeet := hInter ∅ hEmpty ∅ hEmpty
  simp at hMeet

theorem shiftSet_card {dim : ℕ} (lo hi : Fin dim) (setA : Finset (Fin dim)) :
    (shiftSet lo hi setA).card = setA.card := by
  unfold shiftSet
  split_ifs with hCond
  · rcases hCond with ⟨hHi, hLo⟩
    have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
    rw [Finset.card_insert_of_notMem hLoNotErase, Finset.card_erase_add_one hHi]
  · rfl

theorem shiftMember_card {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (setA : Finset (Fin dim)) :
    (shiftMember lo hi fam setA).card = setA.card := by
  unfold shiftMember
  split_ifs
  · rfl
  · exact shiftSet_card lo hi setA

theorem shiftSet_recover {dim : ℕ} {lo hi : Fin dim} {setA : Finset (Fin dim)}
    (hHi : hi ∈ setA) (hLo : lo ∉ setA) :
    insert hi ((shiftSet lo hi setA).erase lo) = setA := by
  have hNe : lo ≠ hi := fun hEq => hLo (hEq ▸ hHi)
  unfold shiftSet
  rw [if_pos ⟨hHi, hLo⟩]
  have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
  rw [Finset.erase_insert hLoNotErase, Finset.insert_erase hHi]

theorem shiftMember_injOn {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    Set.InjOn (shiftMember lo hi fam) (fam : Set (Finset (Fin dim))) := by
  intro setA hA setB hB hEq
  have hAMem : setA ∈ fam := Finset.mem_coe.mp hA
  have hBMem : setB ∈ fam := Finset.mem_coe.mp hB
  unfold shiftMember at hEq
  split_ifs at hEq with hInA hInB hInB
  · exact hEq
  · exact absurd (hEq ▸ hAMem) hInB
  · exact absurd (hEq.symm ▸ hBMem) hInA
  · have hCondA : hi ∈ setA ∧ lo ∉ setA := by
      by_contra hNot
      have hFix : shiftSet lo hi setA = setA := by unfold shiftSet; rw [if_neg hNot]
      exact hInA (hFix.symm ▸ hAMem)
    have hCondB : hi ∈ setB ∧ lo ∉ setB := by
      by_contra hNot
      have hFix : shiftSet lo hi setB = setB := by unfold shiftSet; rw [if_neg hNot]
      exact hInB (hFix.symm ▸ hBMem)
    have hRecA := shiftSet_recover hCondA.1 hCondA.2
    have hRecB := shiftSet_recover hCondB.1 hCondB.2
    rw [← hRecA, ← hRecB, hEq]

theorem card_leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim))) :
    (leftShift lo hi fam).card = fam.card :=
  Finset.card_image_of_injOn (shiftMember_injOn lo hi fam)

theorem card_filter_card_leftShift {dim : ℕ} (lo hi : Fin dim) (fam : Finset (Finset (Fin dim)))
    (level : ℕ) :
    ((leftShift lo hi fam).filter (fun setA => setA.card = level)).card =
      (fam.filter (fun setA => setA.card = level)).card := by
  have hImg :
      (leftShift lo hi fam).filter (fun setA => setA.card = level) =
        (fam.filter (fun setA => setA.card = level)).image (shiftMember lo hi fam) := by
    ext setB
    simp only [Finset.mem_filter, leftShift, Finset.mem_image]
    constructor
    · rintro ⟨⟨setA, hA, rfl⟩, hCard⟩
      exact ⟨setA, ⟨hA, by simpa [shiftMember_card] using hCard⟩, rfl⟩
    · rintro ⟨setA, ⟨hA, hCard⟩, rfl⟩
      exact ⟨⟨setA, hA, rfl⟩, by simpa [shiftMember_card] using hCard⟩
  rw [hImg]
  refine Finset.card_image_of_injOn ?_
  intro setA hA setB hB hEq
  exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
    (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq

theorem weightedSum_leftShift {dim : ℕ} (weight : ℕ → ℕ) (lo hi : Fin dim)
    (fam : Finset (Finset (Fin dim))) :
    weightedSum weight (leftShift lo hi fam) = weightedSum weight fam := by
  unfold weightedSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_congr rfl fun setA _ => ?_
  rw [shiftMember_card]

theorem isLeftShifted_iff {dim : ℕ} (fam : Finset (Finset (Fin dim))) :
    IsLeftShifted fam ↔ ∀ lo hi : Fin dim, lo < hi → ∀ setA ∈ fam, shiftSet lo hi setA ∈ fam := by
  constructor
  · intro hShift lo hi hLt setA hA
    by_contra hNotMem
    have hMoved : shiftMember lo hi fam setA = shiftSet lo hi setA := by
      unfold shiftMember
      rw [if_neg hNotMem]
    have hInShift : shiftSet lo hi setA ∈ leftShift lo hi fam :=
      Finset.mem_image.mpr ⟨setA, hA, hMoved⟩
    rw [hShift lo hi hLt] at hInShift
    exact hNotMem hInShift
  · intro hClosed lo hi hLt
    unfold leftShift
    have hId : ∀ setA ∈ fam, shiftMember lo hi fam setA = setA := by
      intro setA hA
      unfold shiftMember
      rw [if_pos (hClosed lo hi hLt setA hA)]
    ext setB
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨setA, hA, rfl⟩
      rwa [hId setA hA]
    · intro hB
      exact ⟨setB, hB, hId setB hB⟩

theorem leftShift_subset_of_isLeftShifted {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {fam ambient : Finset (Finset (Fin dim))} (hSub : fam ⊆ ambient)
    (hAmb : IsLeftShifted ambient) :
    leftShift lo hi fam ⊆ ambient := by
  intro setB hB
  rcases Finset.mem_image.mp hB with ⟨setA, hA, rfl⟩
  unfold shiftMember
  split_ifs
  · exact hSub hA
  · exact (isLeftShifted_iff ambient).mp hAmb lo hi hLt setA (hSub hA)

theorem mem_leftShift_iff_original_and_shifted {dim : ℕ} {lo hi : Fin dim}
    {fam : Finset (Finset (Fin dim))} {setB : Finset (Fin dim)}
    (hMemB : setB ∈ fam) (hShiftMem : setB ∈ leftShift lo hi fam) :
    shiftSet lo hi setB ∈ fam := by
  by_contra hNot
  rcases Finset.mem_image.mp hShiftMem with ⟨setA, hA, hEq⟩
  unfold shiftMember at hEq
  split_ifs at hEq with hInA
  · subst hEq
    exact hNot hInA
  · have hCondA : hi ∈ setA ∧ lo ∉ setA := by
      by_contra hNo
      have hFix : shiftSet lo hi setA = setA := by unfold shiftSet; rw [if_neg hNo]
      exact hInA (hFix.symm ▸ hA)
    have hLoInB : lo ∈ setB := by
      rw [← hEq]
      unfold shiftSet
      rw [if_pos hCondA]
      exact Finset.mem_insert_self lo _
    have hFixB : shiftSet lo hi setB = setB := by
      unfold shiftSet
      rw [if_neg (fun hC => hC.2 hLoInB)]
    exact hNot (hFixB.symm ▸ hMemB)

theorem crossIntersecting_leftShift {dim : ℕ} (lo hi : Fin dim)
    {famA famB : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famA famB) :
    CrossIntersecting (leftShift lo hi famA) (leftShift lo hi famB) := by
  have hHalf :
      ∀ (sideA sideB : Finset (Finset (Fin dim))),
        CrossIntersecting sideA sideB →
        ∀ setA ∈ leftShift lo hi sideA, ∀ setB ∈ leftShift lo hi sideB,
          setA ∉ sideA → (setA ∩ setB).Nonempty := by
    intro sideA sideB hCr setA hAShift setB hBShift hANot
    rcases Finset.mem_image.mp hAShift with ⟨origA, hOrigA, hEqA⟩
    have hMovedA : shiftSet lo hi origA ∉ sideA ∧ setA = shiftSet lo hi origA := by
      unfold shiftMember at hEqA
      split_ifs at hEqA with hIn
      · exact absurd (hEqA ▸ hOrigA) hANot
      · exact ⟨hIn, hEqA.symm⟩
    have hCondA : hi ∈ origA ∧ lo ∉ origA := by
      by_contra hNo
      have hFix : shiftSet lo hi origA = origA := by unfold shiftSet; rw [if_neg hNo]
      exact hMovedA.1 (hFix.symm ▸ hOrigA)
    have hNe : lo ≠ hi := fun hEq => hCondA.2 (hEq ▸ hCondA.1)
    have hSetAEq : setA = insert lo (origA.erase hi) := by
      rw [hMovedA.2]
      unfold shiftSet
      rw [if_pos hCondA]
    by_contra hDisj
    rw [Finset.not_nonempty_iff_eq_empty] at hDisj
    have hLoNotB : lo ∉ setB := by
      intro hLoB
      have hLoA : lo ∈ setA := hSetAEq ▸ Finset.mem_insert_self lo _
      have hInInter : lo ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hLoA, hLoB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty lo hInInter
    have hBInSide : setB ∈ sideB := by
      rcases Finset.mem_image.mp hBShift with ⟨origB, hOrigB, hEqB⟩
      unfold shiftMember at hEqB
      split_ifs at hEqB with hInB
      · exact hEqB ▸ hOrigB
      · have hCondB : hi ∈ origB ∧ lo ∉ origB := by
          by_contra hNo
          have hFix : shiftSet lo hi origB = origB := by unfold shiftSet; rw [if_neg hNo]
          exact hInB (hFix.symm ▸ hOrigB)
        have hLoInB : lo ∈ setB := by
          rw [← hEqB]
          unfold shiftSet
          rw [if_pos hCondB]
          exact Finset.mem_insert_self lo _
        exact absurd hLoInB hLoNotB
    have hShiftBIn : shiftSet lo hi setB ∈ sideB :=
      mem_leftShift_iff_original_and_shifted hBInSide hBShift
    obtain ⟨witness, hWit⟩ := hCr origA hOrigA setB hBInSide
    rcases Finset.mem_inter.mp hWit with ⟨hWitA, hWitB⟩
    have hWitEqHi : witness = hi := by
      by_contra hNeHi
      have hWitInSetA : witness ∈ setA := by
        rw [hSetAEq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hNeHi, hWitA⟩)
      have hInInter : witness ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hWitInSetA, hWitB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty witness hInInter
    have hHiInB : hi ∈ setB := hWitEqHi ▸ hWitB
    have hShiftBEq : shiftSet lo hi setB = insert lo (setB.erase hi) := by
      unfold shiftSet
      rw [if_pos ⟨hHiInB, hLoNotB⟩]
    obtain ⟨clash, hClash⟩ := hCr origA hOrigA (shiftSet lo hi setB) hShiftBIn
    rcases Finset.mem_inter.mp hClash with ⟨hClashA, hClashB⟩
    rw [hShiftBEq] at hClashB
    rcases Finset.mem_insert.mp hClashB with rfl | hClashErase
    · exact hCondA.2 hClashA
    · rcases Finset.mem_erase.mp hClashErase with ⟨hClashNeHi, hClashInB⟩
      have hClashInSetA : clash ∈ setA := by
        rw [hSetAEq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hClashNeHi, hClashA⟩)
      have hInInter : clash ∈ setA ∩ setB := Finset.mem_inter.mpr ⟨hClashInSetA, hClashInB⟩
      rw [hDisj] at hInInter
      exact Finset.notMem_empty clash hInInter
  intro setA hA setB hB
  by_cases hAIn : setA ∈ famA
  · by_cases hBIn : setB ∈ famB
    · exact hCross setA hAIn setB hBIn
    · simpa [Finset.inter_comm] using
        hHalf famB famA (crossIntersecting_symm hCross) setB hB setA hA hBIn
  · exact hHalf famA famB hCross setA hA setB hB hAIn

theorem setIntersecting_leftShift {dim : ℕ} (lo hi : Fin dim) {fam : Finset (Finset (Fin dim))}
    (hInter : SetIntersecting fam) : SetIntersecting (leftShift lo hi fam) :=
  crossIntersecting_leftShift lo hi hInter

theorem coordSum_shiftSet_le {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    (setA : Finset (Fin dim)) :
    (∑ coord ∈ shiftSet lo hi setA, coord.val) ≤ ∑ coord ∈ setA, coord.val := by
  unfold shiftSet
  split_ifs with hCond
  · rcases hCond with ⟨hHi, hLo⟩
    have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
    rw [Finset.sum_insert hLoNotErase]
    have hErase : ∑ coord ∈ setA, coord.val = hi.val + ∑ coord ∈ setA.erase hi, coord.val :=
      (Finset.add_sum_erase setA (fun coord : Fin dim => coord.val) hHi).symm
    have hValLt : lo.val < hi.val := hLt
    omega
  · exact le_rfl

theorem coordSum_shiftSet_lt {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {setA : Finset (Fin dim)} (hHi : hi ∈ setA) (hLo : lo ∉ setA) :
    (∑ coord ∈ shiftSet lo hi setA, coord.val) < ∑ coord ∈ setA, coord.val := by
  unfold shiftSet
  rw [if_pos ⟨hHi, hLo⟩]
  have hLoNotErase : lo ∉ setA.erase hi := fun hMem => hLo (Finset.mem_of_mem_erase hMem)
  rw [Finset.sum_insert hLoNotErase]
  have hErase : ∑ coord ∈ setA, coord.val = hi.val + ∑ coord ∈ setA.erase hi, coord.val :=
    (Finset.add_sum_erase setA (fun coord : Fin dim => coord.val) hHi).symm
  have hValLt : lo.val < hi.val := hLt
  omega

theorem totalCoordSum_leftShift_le {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    (fam : Finset (Finset (Fin dim))) :
    totalCoordSum (leftShift lo hi fam) ≤ totalCoordSum fam := by
  unfold totalCoordSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_le_sum fun setA _ => ?_
  unfold shiftMember
  split_ifs
  · exact le_rfl
  · exact coordSum_shiftSet_le hLt setA

theorem totalCoordSum_leftShift_lt {dim : ℕ} {lo hi : Fin dim} (hLt : lo < hi)
    {fam : Finset (Finset (Fin dim))} (hNe : leftShift lo hi fam ≠ fam) :
    totalCoordSum (leftShift lo hi fam) < totalCoordSum fam := by
  have hExists : ∃ setA ∈ fam, shiftSet lo hi setA ∉ fam := by
    by_contra hAll
    push Not at hAll
    apply hNe
    unfold leftShift
    have hId : ∀ setA ∈ fam, shiftMember lo hi fam setA = setA := fun setA hA => by
      unfold shiftMember
      rw [if_pos (hAll setA hA)]
    ext setB
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨setA, hA, rfl⟩; rwa [hId setA hA]
    · intro hB; exact ⟨setB, hB, hId setB hB⟩
  obtain ⟨mover, hMover, hNotIn⟩ := hExists
  have hCond : hi ∈ mover ∧ lo ∉ mover := by
    by_contra hNo
    have hFix : shiftSet lo hi mover = mover := by unfold shiftSet; rw [if_neg hNo]
    exact hNotIn (hFix.symm ▸ hMover)
  unfold totalCoordSum leftShift
  rw [Finset.sum_image (shiftMember_injOn lo hi fam)]
  refine Finset.sum_lt_sum ?_ ⟨mover, hMover, ?_⟩
  · intro setA _
    unfold shiftMember
    split_ifs
    · exact le_rfl
    · exact coordSum_shiftSet_le hLt setA
  · unfold shiftMember
    rw [if_neg hNotIn]
    exact coordSum_shiftSet_lt hLt hCond.1 hCond.2

theorem exists_isLeftShifted_pair_of_crossIntersecting {dim : ℕ}
    {famA famB ambientA ambientB : Finset (Finset (Fin dim))}
    (hSubA : famA ⊆ ambientA) (hSubB : famB ⊆ ambientB)
    (hAmbA : IsLeftShifted ambientA) (hAmbB : IsLeftShifted ambientB)
    (hCross : CrossIntersecting famA famB) :
    ∃ shiftedA shiftedB : Finset (Finset (Fin dim)),
      shiftedA ⊆ ambientA ∧ shiftedB ⊆ ambientB ∧
      IsLeftShifted shiftedA ∧ IsLeftShifted shiftedB ∧
      CrossIntersecting shiftedA shiftedB ∧
      shiftedA.card = famA.card ∧ shiftedB.card = famB.card := by
  have hInd :
      ∀ potential : ℕ,
        ∀ workA workB : Finset (Finset (Fin dim)),
          totalCoordSum workA + totalCoordSum workB = potential →
          workA ⊆ ambientA → workB ⊆ ambientB → CrossIntersecting workA workB →
          ∃ shiftedA shiftedB : Finset (Finset (Fin dim)),
            shiftedA ⊆ ambientA ∧ shiftedB ⊆ ambientB ∧
            IsLeftShifted shiftedA ∧ IsLeftShifted shiftedB ∧
            CrossIntersecting shiftedA shiftedB ∧
            shiftedA.card = workA.card ∧ shiftedB.card = workB.card := by
    intro potential
    induction potential using Nat.strong_induction_on with
    | ind potential ih =>
        intro sideA sideB hPot hSA hSB hCr
        by_cases hDone : IsLeftShifted sideA ∧ IsLeftShifted sideB
        · exact ⟨sideA, sideB, hSA, hSB, hDone.1, hDone.2, hCr, rfl, rfl⟩
        · have hExPair :
              ∃ lo hi : Fin dim, lo < hi ∧
                (leftShift lo hi sideA ≠ sideA ∨ leftShift lo hi sideB ≠ sideB) := by
            by_contra hNone
            push Not at hNone
            exact hDone ⟨fun lo hi hLt => (hNone lo hi hLt).1,
              fun lo hi hLt => (hNone lo hi hLt).2⟩
          obtain ⟨lo, hi, hLt, hMoved⟩ := hExPair
          have hDec :
              totalCoordSum (leftShift lo hi sideA) + totalCoordSum (leftShift lo hi sideB) <
                potential := by
            rw [← hPot]
            rcases hMoved with hNeA | hNeB
            · exact Nat.add_lt_add_of_lt_of_le (totalCoordSum_leftShift_lt hLt hNeA)
                (totalCoordSum_leftShift_le hLt sideB)
            · exact Nat.add_lt_add_of_le_of_lt (totalCoordSum_leftShift_le hLt sideA)
                (totalCoordSum_leftShift_lt hLt hNeB)
          obtain ⟨shA, shB, hSubShA, hSubShB, hLsA, hLsB, hCrSh, hCardA, hCardB⟩ :=
            ih _ hDec (leftShift lo hi sideA) (leftShift lo hi sideB) rfl
              (leftShift_subset_of_isLeftShifted hLt hSA hAmbA)
              (leftShift_subset_of_isLeftShifted hLt hSB hAmbB)
              (crossIntersecting_leftShift lo hi hCr)
          rw [card_leftShift] at hCardA hCardB
          exact ⟨shA, shB, hSubShA, hSubShB, hLsA, hLsB, hCrSh, hCardA, hCardB⟩
  exact hInd (totalCoordSum famA + totalCoordSum famB) famA famB rfl hSubA hSubB hCross

theorem weightedDeg_leftShift_other {dim : ℕ} (weight : ℕ → ℕ) {lo hi coord : Fin dim}
    (hNeLo : coord ≠ lo) (hNeHi : coord ≠ hi) (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) coord = weightedDeg weight fam coord := by
  have hMemEquiv : ∀ setA : Finset (Fin dim), coord ∈ shiftMember lo hi fam setA ↔ coord ∈ setA := by
    intro setA
    unfold shiftMember
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rw [if_pos hIn]
    · rw [if_neg hIn]
      unfold shiftSet
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · rw [if_pos hCond]
        simp [Finset.mem_insert, Finset.mem_erase, hNeLo, hNeHi]
      · rw [if_neg hCond]
  have hFilterEq :
      (leftShift lo hi fam).filter (coord ∈ ·) =
        (fam.filter (coord ∈ ·)).image (shiftMember lo hi fam) := by
    ext setB
    simp only [Finset.mem_filter, leftShift, Finset.mem_image]
    constructor
    · rintro ⟨⟨setA, hA, rfl⟩, hCoord⟩
      exact ⟨setA, ⟨hA, (hMemEquiv setA).mp hCoord⟩, rfl⟩
    · rintro ⟨setA, ⟨hA, hCoord⟩, rfl⟩
      exact ⟨⟨setA, hA, rfl⟩, (hMemEquiv setA).mpr hCoord⟩
  unfold weightedDeg weightedSum
  rw [hFilterEq, Finset.sum_image]
  · refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]
  · intro setA hA setB hB hEq
    exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq

theorem weightedDeg_leftShift_hi_le {dim : ℕ} (weight : ℕ → ℕ) {lo hi : Fin dim} (hLt : lo < hi)
    (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) hi ≤ weightedDeg weight fam hi := by
  have hNe : hi ≠ lo := ne_of_gt hLt
  have hImp : ∀ setA : Finset (Fin dim), hi ∈ shiftMember lo hi fam setA → hi ∈ setA := by
    intro setA hHi
    unfold shiftMember at hHi
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rwa [if_pos hIn] at hHi
    · rw [if_neg hIn] at hHi
      unfold shiftSet at hHi
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · rw [if_pos hCond] at hHi
        rcases Finset.mem_insert.mp hHi with hEq | hErase
        · exact absurd hEq hNe
        · exact (Finset.mem_erase.mp hErase).1 rfl |>.elim
      · rwa [if_neg hCond] at hHi
  have hSub :
      (leftShift lo hi fam).filter (hi ∈ ·) ⊆
        (fam.filter (hi ∈ ·)).image (shiftMember lo hi fam) := by
    intro setB hB
    rcases Finset.mem_filter.mp hB with ⟨hShift, hHiB⟩
    rcases Finset.mem_image.mp hShift with ⟨setA, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨setA, Finset.mem_filter.mpr ⟨hA, hImp setA hHiB⟩, rfl⟩
  unfold weightedDeg weightedSum
  calc
    ∑ setB ∈ (leftShift lo hi fam).filter (hi ∈ ·), weight setB.card
        ≤ ∑ setB ∈ (fam.filter (hi ∈ ·)).image (shiftMember lo hi fam), weight setB.card :=
          Finset.sum_le_sum_of_subset hSub
    _ = ∑ setA ∈ fam.filter (hi ∈ ·), weight (shiftMember lo hi fam setA).card := by
          refine Finset.sum_image ?_
          intro setA hA setB hB hEq
          exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq
    _ = ∑ setA ∈ fam.filter (hi ∈ ·), weight setA.card := by
          refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]

theorem weightedDeg_leftShift_lo_le {dim : ℕ} (weight : ℕ → ℕ) (lo hi : Fin dim)
    (fam : Finset (Finset (Fin dim))) :
    weightedDeg weight (leftShift lo hi fam) lo ≤
      weightedDeg weight fam lo + weightedDeg weight fam hi := by
  have hImp : ∀ setA : Finset (Fin dim),
      lo ∈ shiftMember lo hi fam setA → lo ∈ setA ∨ hi ∈ setA := by
    intro setA hLo
    unfold shiftMember at hLo
    by_cases hIn : shiftSet lo hi setA ∈ fam
    · rw [if_pos hIn] at hLo
      exact Or.inl hLo
    · rw [if_neg hIn] at hLo
      unfold shiftSet at hLo
      by_cases hCond : hi ∈ setA ∧ lo ∉ setA
      · exact Or.inr hCond.1
      · rw [if_neg hCond] at hLo
        exact Or.inl hLo
  have hSub :
      (leftShift lo hi fam).filter (lo ∈ ·) ⊆
        (fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA)).image (shiftMember lo hi fam) := by
    intro setB hB
    rcases Finset.mem_filter.mp hB with ⟨hShift, hLoB⟩
    rcases Finset.mem_image.mp hShift with ⟨setA, hA, rfl⟩
    exact Finset.mem_image.mpr ⟨setA, Finset.mem_filter.mpr ⟨hA, hImp setA hLoB⟩, rfl⟩
  have hUnion :
      fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA) =
        fam.filter (lo ∈ ·) ∪ fam.filter (hi ∈ ·) := by
    ext setA
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  unfold weightedDeg weightedSum
  calc
    ∑ setB ∈ (leftShift lo hi fam).filter (lo ∈ ·), weight setB.card
        ≤ ∑ setB ∈ (fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA)).image (shiftMember lo hi fam),
            weight setB.card :=
          Finset.sum_le_sum_of_subset hSub
    _ = ∑ setA ∈ fam.filter (fun setA => lo ∈ setA ∨ hi ∈ setA),
          weight (shiftMember lo hi fam setA).card := by
          refine Finset.sum_image ?_
          intro setA hA setB hB hEq
          exact shiftMember_injOn lo hi fam (Finset.mem_coe.mpr (Finset.mem_filter.mp hA).1)
            (Finset.mem_coe.mpr (Finset.mem_filter.mp hB).1) hEq
    _ = ∑ setA ∈ fam.filter (lo ∈ ·) ∪ fam.filter (hi ∈ ·), weight setA.card := by
          rw [hUnion]
          refine Finset.sum_congr rfl fun setA _ => by rw [shiftMember_card]
    _ ≤ ∑ setA ∈ fam.filter (lo ∈ ·), weight setA.card +
          ∑ setA ∈ fam.filter (hi ∈ ·), weight setA.card := by
          have hUI := Finset.sum_union_inter (s₁ := fam.filter (lo ∈ ·)) (s₂ := fam.filter (hi ∈ ·))
            (f := fun setA => weight setA.card)
          omega

noncomputable def dropTop {subDim : ℕ} (setA : Finset (Fin (subDim + 1))) :
    Finset (Fin subDim) :=
  setA.preimage Fin.castSucc (Fin.castSucc_injective subDim).injOn

def liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) : Finset (Fin (subDim + 1)) :=
  setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩

noncomputable def sliceWithout {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1)))) :
    Finset (Finset (Fin subDim)) :=
  (fam.filter (fun setA => Fin.last subDim ∉ setA)).image dropTop

noncomputable def sliceWith {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1)))) :
    Finset (Finset (Fin subDim)) :=
  (fam.filter (fun setA => Fin.last subDim ∈ setA)).image dropTop

theorem top_notMem_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    Fin.last subDim ∉ liftSet setA := by
  simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨coord, _, hEq⟩
  exact Fin.castSucc_ne_last coord hEq

theorem dropTop_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    dropTop (liftSet setA) = setA := by
  ext coord
  simp [dropTop, liftSet]

theorem dropTop_insert_top_liftSet {subDim : ℕ} (setA : Finset (Fin subDim)) :
    dropTop (insert (Fin.last subDim) (liftSet setA)) = setA := by
  ext coord
  simp [dropTop, liftSet, Fin.castSucc_ne_last]

theorem liftSet_dropTop_of_notMem {subDim : ℕ} {setA : Finset (Fin (subDim + 1))}
    (hNot : Fin.last subDim ∉ setA) :
    liftSet (dropTop setA) = setA := by
  ext coord
  simp only [liftSet, dropTop, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨sub, hSub, rfl⟩; exact hSub
  · refine Fin.lastCases (fun hMem => absurd hMem hNot) (fun sub hMem => ⟨sub, hMem, rfl⟩) coord

theorem insert_top_liftSet_dropTop_of_mem {subDim : ℕ} {setA : Finset (Fin (subDim + 1))}
    (hMemTop : Fin.last subDim ∈ setA) :
    insert (Fin.last subDim) (liftSet (dropTop setA)) = setA := by
  ext coord
  simp only [Finset.mem_insert, liftSet, dropTop, Finset.mem_map, Finset.mem_preimage,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨sub, hSub, rfl⟩)
    · exact hMemTop
    · exact hSub
  · refine Fin.lastCases (fun _ => Or.inl rfl) (fun sub hMem => Or.inr ⟨sub, hMem, rfl⟩) coord

theorem mem_sliceWithout {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1))))
    (setA : Finset (Fin subDim)) :
    setA ∈ sliceWithout fam ↔ liftSet setA ∈ fam := by
  simp only [sliceWithout, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨full, ⟨hFull, hNot⟩, rfl⟩
    rwa [liftSet_dropTop_of_notMem hNot]
  · intro hMem
    exact ⟨liftSet setA, ⟨hMem, top_notMem_liftSet setA⟩, dropTop_liftSet setA⟩

theorem mem_sliceWith {subDim : ℕ} (fam : Finset (Finset (Fin (subDim + 1))))
    (setA : Finset (Fin subDim)) :
    setA ∈ sliceWith fam ↔ insert (Fin.last subDim) (liftSet setA) ∈ fam := by
  simp only [sliceWith, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨full, ⟨hFull, hTop⟩, rfl⟩
    rwa [insert_top_liftSet_dropTop_of_mem hTop]
  · intro hMem
    exact ⟨insert (Fin.last subDim) (liftSet setA),
      ⟨hMem, Finset.mem_insert_self _ _⟩, dropTop_insert_top_liftSet setA⟩

theorem card_eq_sliceWithout_add_sliceWith {subDim : ℕ}
    (fam : Finset (Finset (Fin (subDim + 1)))) :
    fam.card = (sliceWithout fam).card + (sliceWith fam).card := by
  have hDisj :
      Disjoint (fam.filter (fun setA => Fin.last subDim ∉ setA))
        (fam.filter (fun setA => Fin.last subDim ∈ setA)) := by
    refine Finset.disjoint_left.mpr fun setA hL hR =>
      (Finset.mem_filter.mp hL).2 (Finset.mem_filter.mp hR).2
  have hUnion :
      fam.filter (fun setA => Fin.last subDim ∉ setA) ∪
        fam.filter (fun setA => Fin.last subDim ∈ setA) = fam := by
    ext setA
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hPart :
      fam.card =
        (fam.filter (fun setA => Fin.last subDim ∉ setA)).card +
          (fam.filter (fun setA => Fin.last subDim ∈ setA)).card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hCardWithout :
      (sliceWithout fam).card = (fam.filter (fun setA => Fin.last subDim ∉ setA)).card := by
    unfold sliceWithout
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    have hNotA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hNotB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    rw [← liftSet_dropTop_of_notMem hNotA, ← liftSet_dropTop_of_notMem hNotB, hEq]
  have hCardWith :
      (sliceWith fam).card = (fam.filter (fun setA => Fin.last subDim ∈ setA)).card := by
    unfold sliceWith
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    have hTopA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hTopB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    rw [← insert_top_liftSet_dropTop_of_mem hTopA, ← insert_top_liftSet_dropTop_of_mem hTopB, hEq]
  rw [hPart, hCardWithout, hCardWith]

theorem card_star_eq_sliceWithout_add_sliceWith {subDim : ℕ} (hPos : 0 < subDim)
    (fam : Finset (Finset (Fin (subDim + 1)))) :
    (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)).card =
      ((sliceWithout fam).filter (⟨0, hPos⟩ ∈ ·)).card +
        ((sliceWith fam).filter (⟨0, hPos⟩ ∈ ·)).card := by
  have hOriginLift :
      ∀ setA : Finset (Fin subDim),
        (⟨0, Nat.lt_succ_of_lt hPos⟩ : Fin (subDim + 1)) ∈ liftSet setA ↔
          (⟨0, hPos⟩ : Fin subDim) ∈ setA := by
    intro setA
    simp only [liftSet, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨coord, hCoord, hEq⟩
      have hVal : coord.val = 0 := congrArg Fin.val hEq
      have hCEq : coord = ⟨0, hPos⟩ := Fin.ext hVal
      exact hCEq ▸ hCoord
    · intro hMem
      exact ⟨⟨0, hPos⟩, hMem, rfl⟩
  have hOriginNeTop :
      (⟨0, Nat.lt_succ_of_lt hPos⟩ : Fin (subDim + 1)) ≠ Fin.last subDim := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [Fin.val_last] at hVal
    omega
  have hStarWithout :
      sliceWithout (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)) =
        (sliceWithout fam).filter (⟨0, hPos⟩ ∈ ·) := by
    ext setA
    simp only [mem_sliceWithout, Finset.mem_filter, hOriginLift]
  have hStarWith :
      sliceWith (fam.filter (⟨0, Nat.lt_succ_of_lt hPos⟩ ∈ ·)) =
        (sliceWith fam).filter (⟨0, hPos⟩ ∈ ·) := by
    ext setA
    simp only [mem_sliceWith, Finset.mem_filter, Finset.mem_insert, hOriginNeTop, false_or,
      hOriginLift]
  rw [card_eq_sliceWithout_add_sliceWith, hStarWithout, hStarWith]

theorem isHereditary_sliceWithout {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary fam) : IsHereditary (sliceWithout fam) := by
  intro setA hA sub hSub
  rw [mem_sliceWithout] at hA ⊢
  refine hHer (liftSet setA) hA (liftSet sub) ?_
  intro coord hMem
  rcases Finset.mem_map.mp hMem with ⟨idx, hIdx, rfl⟩
  exact Finset.mem_map.mpr ⟨idx, hSub hIdx, rfl⟩

theorem isHereditary_sliceWith {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary fam) : IsHereditary (sliceWith fam) := by
  intro setA hA sub hSub
  rw [mem_sliceWith] at hA ⊢
  refine hHer (insert (Fin.last subDim) (liftSet setA)) hA
    (insert (Fin.last subDim) (liftSet sub)) ?_
  intro coord hMem
  rcases Finset.mem_insert.mp hMem with rfl | hLift
  · exact Finset.mem_insert_self _ _
  · rcases Finset.mem_map.mp hLift with ⟨idx, hIdx, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨idx, hSub hIdx, rfl⟩)

theorem isLeftShifted_sliceWithout {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hShift : IsLeftShifted fam) : IsLeftShifted (sliceWithout fam) := by
  rw [isLeftShifted_iff] at hShift ⊢
  intro lo hi hLt setA hA
  rw [mem_sliceWithout] at hA ⊢
  have hClosed := hShift (Fin.castSucc lo) (Fin.castSucc hi) (Fin.castSucc_lt_castSucc_iff.mpr hLt)
    (liftSet setA) hA
  have hEq : shiftSet (Fin.castSucc lo) (Fin.castSucc hi) (liftSet setA) =
      liftSet (shiftSet lo hi setA) := by
    unfold shiftSet liftSet
    have hMemHi : Fin.castSucc hi ∈ setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩ ↔
        hi ∈ setA := by simp
    have hMemLo : Fin.castSucc lo ∈ setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩ ↔
        lo ∈ setA := by simp
    by_cases hCond : hi ∈ setA ∧ lo ∉ setA
    · rw [if_pos ⟨hMemHi.mpr hCond.1, fun h => hCond.2 (hMemLo.mp h)⟩, if_pos hCond]
      ext coord
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨hNe, idx, hIdx, rfl⟩)
        · exact ⟨lo, Or.inl rfl, rfl⟩
        · exact ⟨idx, Or.inr ⟨fun hE => hNe (congrArg Fin.castSucc hE), hIdx⟩, rfl⟩
      · rintro ⟨idx, rfl | ⟨hNe, hIdx⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hE => hNe (Fin.castSucc_injective subDim hE), idx, hIdx, rfl⟩
    · rw [if_neg (fun h => hCond ⟨hMemHi.mp h.1, fun hL => h.2 (hMemLo.mpr hL)⟩), if_neg hCond]
  rwa [← hEq]

theorem isLeftShifted_sliceWith {subDim : ℕ} {fam : Finset (Finset (Fin (subDim + 1)))}
    (hShift : IsLeftShifted fam) : IsLeftShifted (sliceWith fam) := by
  rw [isLeftShifted_iff] at hShift ⊢
  intro lo hi hLt setA hA
  rw [mem_sliceWith] at hA ⊢
  have hClosed := hShift (Fin.castSucc lo) (Fin.castSucc hi) (Fin.castSucc_lt_castSucc_iff.mpr hLt)
    (insert (Fin.last subDim) (liftSet setA)) hA
  have hEq : shiftSet (Fin.castSucc lo) (Fin.castSucc hi)
      (insert (Fin.last subDim) (liftSet setA)) =
      insert (Fin.last subDim) (liftSet (shiftSet lo hi setA)) := by
    unfold shiftSet liftSet
    have hMemHi : Fin.castSucc hi ∈
        insert (Fin.last subDim) (setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩) ↔
        hi ∈ setA := by simp [Fin.castSucc_ne_last]
    have hMemLo : Fin.castSucc lo ∈
        insert (Fin.last subDim) (setA.map ⟨Fin.castSucc, Fin.castSucc_injective subDim⟩) ↔
        lo ∈ setA := by simp [Fin.castSucc_ne_last]
    by_cases hCond : hi ∈ setA ∧ lo ∉ setA
    · rw [if_pos ⟨hMemHi.mpr hCond.1, fun h => hCond.2 (hMemLo.mp h)⟩, if_pos hCond]
      ext coord
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨hNe, rfl | ⟨idx, hIdx, rfl⟩⟩)
        · exact Or.inr ⟨lo, Or.inl rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨idx, Or.inr ⟨fun hE => hNe (congrArg Fin.castSucc hE), hIdx⟩, rfl⟩
      · rintro (rfl | ⟨idx, rfl | ⟨hNe, hIdx⟩, rfl⟩)
        · exact Or.inr ⟨(Fin.castSucc_ne_last hi).symm, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hE => hNe (Fin.castSucc_injective subDim hE), Or.inr ⟨idx, hIdx, rfl⟩⟩
    · rw [if_neg (fun h => hCond ⟨hMemHi.mp h.1, fun hL => h.2 (hMemLo.mpr hL)⟩), if_neg hCond]
  rwa [← hEq]

theorem sliceWithout_subset {subDim : ℕ} {fam ambient : Finset (Finset (Fin (subDim + 1)))}
    (hSub : fam ⊆ ambient) : sliceWithout fam ⊆ sliceWithout ambient := by
  intro setA hA
  rw [mem_sliceWithout] at hA ⊢
  exact hSub hA

theorem sliceWith_subset {subDim : ℕ} {fam ambient : Finset (Finset (Fin (subDim + 1)))}
    (hSub : fam ⊆ ambient) : sliceWith fam ⊆ sliceWith ambient := by
  intro setA hA
  rw [mem_sliceWith] at hA ⊢
  exact hSub hA

theorem double_star_lt_card_of_maximal_missing {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    {baseSet : Finset (Fin dim)} {coord : Fin dim}
    (hHer : IsHereditary fam) (hBase : baseSet ∈ fam) (hMiss : coord ∉ baseSet)
    (hMax : ∀ sup ∈ fam, baseSet ⊆ sup → sup = baseSet) :
    2 * (fam.filter (coord ∈ ·)).card < fam.card := by
  set star := fam.filter (coord ∈ ·)
  set avoid := fam.filter (coord ∉ ·)
  have hDisj : Disjoint star avoid :=
    Finset.disjoint_left.mpr fun setA hS hA => (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hS).2
  have hUnion : star ∪ avoid = fam := by
    ext setA
    simp only [star, avoid, Finset.mem_union, Finset.mem_filter]
    tauto
  have hPart : fam.card = star.card + avoid.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hImgSub : star.image (fun setA => setA.erase coord) ⊆ avoid := by
    intro setB hB
    rcases Finset.mem_image.mp hB with ⟨setA, hA, rfl⟩
    rcases Finset.mem_filter.mp hA with ⟨hAFam, _⟩
    exact Finset.mem_filter.mpr ⟨hHer setA hAFam _ (Finset.erase_subset coord setA),
      Finset.notMem_erase coord setA⟩
  have hNotInImg : baseSet ∉ star.image (fun setA => setA.erase coord) := by
    intro hIn
    rcases Finset.mem_image.mp hIn with ⟨setA, hA, hEq⟩
    rcases Finset.mem_filter.mp hA with ⟨hAFam, hCoordA⟩
    have hSub : baseSet ⊆ setA := hEq ▸ Finset.erase_subset coord setA
    have hEqBase : setA = baseSet := hMax setA hAFam hSub
    exact hMiss (hEqBase ▸ hCoordA)
  have hStrictSub : star.image (fun setA => setA.erase coord) ⊂ avoid :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hImgSub, fun hEq =>
      hNotInImg (hEq ▸ Finset.mem_filter.mpr ⟨hBase, hMiss⟩)⟩
  have hCardImg : (star.image (fun setA => setA.erase coord)).card = star.card := by
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hCoordA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hCoordB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hIns : insert coord (setA.erase coord) = insert coord (setB.erase coord) := by rw [hEq]
    rwa [Finset.insert_erase hCoordA, Finset.insert_erase hCoordB] at hIns
  have hLt : star.card < avoid.card := by
    rw [← hCardImg]
    exact Finset.card_lt_card hStrictSub
  omega

theorem univ_mem_of_star_slices_eq {subDim : ℕ} (hPos : 0 < subDim)
    {ambient : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary ambient) (hShift : IsLeftShifted ambient)
    (hStarPos : 0 < ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card)
    (hStarEq :
      ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card =
        ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card) :
    Finset.univ ∈ ambient := by
  by_contra hNotUniv
  set origin : Fin (subDim + 1) := ⟨0, Nat.lt_succ_of_lt hPos⟩
  set topCoord : Fin (subDim + 1) := Fin.last subDim
  have hOriginNeTop : origin ≠ topCoord := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [origin, topCoord, Fin.val_last] at hVal
    omega
  set topStar := ambient.filter (fun setA => origin ∈ setA ∧ topCoord ∈ setA)
  have hTopStarCard : topStar.card = ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card := by
    have hImg : (sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·) = topStar.image dropTop := by
      ext setA
      simp only [Finset.mem_filter, mem_sliceWith, Finset.mem_image, topStar]
      constructor
      · rintro ⟨hMem, hOrigSub⟩
        refine ⟨insert topCoord (liftSet setA), ⟨hMem, ?_, Finset.mem_insert_self _ _⟩,
          dropTop_insert_top_liftSet setA⟩
        refine Finset.mem_insert_of_mem ?_
        exact Finset.mem_map.mpr ⟨⟨0, hPos⟩, hOrigSub, rfl⟩
      · rintro ⟨full, ⟨hFull, hOrigFull, hTopFull⟩, rfl⟩
        refine ⟨by rwa [insert_top_liftSet_dropTop_of_mem hTopFull], ?_⟩
        exact Finset.mem_preimage.mpr hOrigFull
    rw [hImg]
    refine (Finset.card_image_of_injOn ?_).symm
    intro setA hA setB hB hEq
    have hTopA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.2
    have hTopB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.2
    rw [← insert_top_liftSet_dropTop_of_mem hTopA, ← insert_top_liftSet_dropTop_of_mem hTopB, hEq]
  have hTopStarNonempty : topStar.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨maxTop, hMaxTopMem, hMaxTopCard⟩ := Finset.exists_max_image topStar Finset.card hTopStarNonempty
  have hMaxTopAmb : maxTop ∈ ambient := (Finset.mem_filter.mp hMaxTopMem).1
  have hMaxTopOrig : origin ∈ maxTop := (Finset.mem_filter.mp hMaxTopMem).2.1
  have hMaxTopHasTop : topCoord ∈ maxTop := (Finset.mem_filter.mp hMaxTopMem).2.2
  have hMissExists : ∃ miss : Fin (subDim + 1), miss ∉ maxTop := by
    by_contra hAll
    push Not at hAll
    have hEqUniv : maxTop = Finset.univ := Finset.eq_univ_iff_forall.mpr hAll
    exact hNotUniv (hEqUniv ▸ hMaxTopAmb)
  obtain ⟨miss, hMissNot⟩ := hMissExists
  have hMissLtTop : miss < topCoord := by
    have hNe : miss ≠ topCoord := fun hEq => hMissNot (hEq ▸ hMaxTopHasTop)
    exact lt_of_le_of_ne (Fin.le_last miss) hNe
  set shiftedTop := shiftSet miss topCoord maxTop
  have hShiftedEq : shiftedTop = insert miss (maxTop.erase topCoord) := by
    unfold shiftedTop shiftSet
    rw [if_pos ⟨hMaxTopHasTop, hMissNot⟩]
  have hShiftedAmb : shiftedTop ∈ ambient :=
    (isLeftShifted_iff ambient).mp hShift miss topCoord hMissLtTop maxTop hMaxTopAmb
  have hShiftedOrig : origin ∈ shiftedTop := by
    rw [hShiftedEq]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hOriginNeTop, hMaxTopOrig⟩)
  set supCands := ambient.filter (shiftedTop ⊆ ·)
  have hSupNonempty : supCands.Nonempty := ⟨shiftedTop, Finset.mem_filter.mpr ⟨hShiftedAmb, le_rfl⟩⟩
  obtain ⟨maxOut, hMaxOutMem, hMaxOutCard⟩ := Finset.exists_max_image supCands Finset.card hSupNonempty
  have hMaxOutAmb : maxOut ∈ ambient := (Finset.mem_filter.mp hMaxOutMem).1
  have hMaxOutSup : shiftedTop ⊆ maxOut := (Finset.mem_filter.mp hMaxOutMem).2
  have hTopNotOut : topCoord ∉ maxOut := by
    intro hTopInOut
    have hSubMaxTop : maxTop ⊆ maxOut := by
      intro coord hCoord
      by_cases hIsTop : coord = topCoord
      · exact hIsTop ▸ hTopInOut
      · exact hMaxOutSup (hShiftedEq ▸ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hIsTop, hCoord⟩))
    have hMissInOut : miss ∈ maxOut := hMaxOutSup (hShiftedEq ▸ Finset.mem_insert_self _ _)
    have hOutInTopStar : maxOut ∈ topStar :=
      Finset.mem_filter.mpr ⟨hMaxOutAmb, hMaxOutSup hShiftedOrig, hTopInOut⟩
    have hCardLe : maxOut.card ≤ maxTop.card := hMaxTopCard maxOut hOutInTopStar
    have hStrictCard : maxTop.card < maxOut.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSubMaxTop, fun hEq =>
        hMissNot (hEq ▸ hMissInOut)⟩)
    omega
  set starAmb := ambient.filter (origin ∈ ·)
  set linkAmb := starAmb.image (fun setA => setA.erase origin)
  have hLinkHer : IsHereditary linkAmb := by
    intro setA hA sub hSub
    rcases Finset.mem_image.mp hA with ⟨full, hFull, rfl⟩
    rcases Finset.mem_filter.mp hFull with ⟨hFullAmb, hOrigFull⟩
    have hInsSub : insert origin sub ⊆ full := by
      intro coord hCoord
      rcases Finset.mem_insert.mp hCoord with rfl | hSubMem
      · exact hOrigFull
      · exact Finset.mem_of_mem_erase (hSub hSubMem)
    have hOrigNotSub : origin ∉ sub := fun hIn =>
      Finset.notMem_erase origin full (hSub hIn)
    exact Finset.mem_image.mpr ⟨insert origin sub,
      Finset.mem_filter.mpr ⟨hHer full hFullAmb _ hInsSub, Finset.mem_insert_self _ _⟩,
      Finset.erase_insert hOrigNotSub⟩
  have hBaseLink : maxOut.erase origin ∈ linkAmb :=
    Finset.mem_image.mpr ⟨maxOut, Finset.mem_filter.mpr ⟨hMaxOutAmb, hMaxOutSup hShiftedOrig⟩, rfl⟩
  have hTopNotBase : topCoord ∉ maxOut.erase origin := fun hIn =>
    hTopNotOut (Finset.mem_of_mem_erase hIn)
  have hBaseMax : ∀ sup ∈ linkAmb, maxOut.erase origin ⊆ sup → sup = maxOut.erase origin := by
    intro sup hSup hSub
    rcases Finset.mem_image.mp hSup with ⟨full, hFull, rfl⟩
    rcases Finset.mem_filter.mp hFull with ⟨hFullAmb, hOrigFull⟩
    have hMaxOutSubFull : maxOut ⊆ full := by
      intro coord hCoord
      by_cases hIsOrig : coord = origin
      · exact hIsOrig ▸ hOrigFull
      · exact Finset.mem_of_mem_erase (hSub (Finset.mem_erase.mpr ⟨hIsOrig, hCoord⟩))
    have hFullInCands : full ∈ supCands :=
      Finset.mem_filter.mpr ⟨hFullAmb, hMaxOutSup.trans hMaxOutSubFull⟩
    have hCardLe : full.card ≤ maxOut.card := hMaxOutCard full hFullInCands
    have hEqFull : full = maxOut := (Finset.eq_of_subset_of_card_le hMaxOutSubFull hCardLe).symm
    rw [hEqFull]
  have hStrictHalf :=
    double_star_lt_card_of_maximal_missing hLinkHer hBaseLink hTopNotBase hBaseMax
  have hLinkCard : linkAmb.card = starAmb.card := by
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hOrigA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
    have hOrigB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
    have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
    rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
  have hLinkTopCard : (linkAmb.filter (topCoord ∈ ·)).card = topStar.card := by
    have hEqImg : linkAmb.filter (topCoord ∈ ·) = topStar.image (fun setA => setA.erase origin) := by
      ext setB
      simp only [Finset.mem_filter, linkAmb, starAmb, topStar, Finset.mem_image]
      constructor
      · rintro ⟨⟨full, ⟨hFull, hOrig⟩, rfl⟩, hTopErase⟩
        exact ⟨full, ⟨hFull, hOrig, Finset.mem_of_mem_erase hTopErase⟩, rfl⟩
      · rintro ⟨full, ⟨hFull, hOrig, hTop⟩, rfl⟩
        exact ⟨⟨full, ⟨hFull, hOrig⟩, rfl⟩, Finset.mem_erase.mpr ⟨hOriginNeTop.symm, hTop⟩⟩
    rw [hEqImg]
    refine Finset.card_image_of_injOn ?_
    intro setA hA setB hB hEq
    dsimp only at hEq
    have hOrigA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2.1
    have hOrigB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2.1
    have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
    rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
  have hStarCard : starAmb.card =
      ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card +
        ((sliceWith ambient).filter (⟨0, hPos⟩ ∈ ·)).card :=
    card_star_eq_sliceWithout_add_sliceWith hPos ambient
  omega

theorem sliceWithout_star_pos_of_nonempty_member {subDim : ℕ} (hPos : 0 < subDim)
    {ambient : Finset (Finset (Fin (subDim + 1)))}
    (hHer : IsHereditary ambient) (hShift : IsLeftShifted ambient)
    (hExNonempty : ∃ setA ∈ ambient, setA.Nonempty) :
    0 < ((sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·)).card := by
  obtain ⟨setA, hA, coord, hCoord⟩ := hExNonempty
  set origin : Fin (subDim + 1) := ⟨0, Nat.lt_succ_of_lt hPos⟩
  have hSingle : ({coord} : Finset (Fin (subDim + 1))) ∈ ambient :=
    hHer setA hA {coord} (Finset.singleton_subset_iff.mpr hCoord)
  have hOriginSingle : ({origin} : Finset (Fin (subDim + 1))) ∈ ambient := by
    by_cases hEq : coord = origin
    · exact hEq ▸ hSingle
    · have hLt : origin < coord := lt_of_le_of_ne (Fin.zero_le coord) (Ne.symm hEq)
      have hSh := (isLeftShifted_iff ambient).mp hShift origin coord hLt {coord} hSingle
      have hShEq : shiftSet origin coord ({coord} : Finset (Fin (subDim + 1))) = {origin} := by
        unfold shiftSet
        rw [if_pos ⟨Finset.mem_singleton_self coord, fun h => hEq (Finset.mem_singleton.mp h).symm⟩]
        simp
      rwa [hShEq] at hSh
  have hInWithout : ({⟨0, hPos⟩} : Finset (Fin subDim)) ∈
      (sliceWithout ambient).filter (⟨0, hPos⟩ ∈ ·) := by
    refine Finset.mem_filter.mpr ⟨?_, Finset.mem_singleton_self _⟩
    rw [mem_sliceWithout]
    simpa [liftSet, origin] using hOriginSingle
  exact Finset.card_pos.mpr ⟨{⟨0, hPos⟩}, hInWithout⟩

theorem borg_odd_algebra
    {cardA cardB aOut aIn bOut bIn gOut gIn hOut hIn : ℕ}
    (hBOutPos : 1 ≤ bOut) (hBInPos : 1 ≤ bIn)
    (hSumA : cardA = aOut + aIn + 1) (hSumB : cardB + 1 = bOut + bIn)
    (hP_OO : aOut * bOut ≤ gOut * hOut)
    (hP_OI : aOut * bIn ≤ gOut * hIn)
    (hP_IO : aIn * bOut ≤ gIn * hOut)
    (hP_II : aIn * bIn ≤ gIn * hIn)
    (hQ_OO : (aOut + 1) * (bOut - 1) ≤ gOut * hOut)
    (hQ_OI : (aOut + 1) * (bIn - 1) ≤ gOut * hIn)
    (hQ_IO : (aIn + 1) * (bOut - 1) ≤ gIn * hOut)
    (hQ_II : (aIn + 1) * (bIn - 1) ≤ gIn * hIn) :
    cardA * cardB ≤ (gOut + gIn) * (hOut + hIn) ∨
      (aOut = aIn ∧ bOut = bIn ∧
        aOut * bOut = gOut * hOut ∧ aOut * bIn = gOut * hIn ∧
        aIn * bOut = gIn * hOut ∧ aIn * bIn = gIn * hIn) := by
  have hP_OOz : (aOut : ℤ) * bOut ≤ (gOut : ℤ) * hOut := by exact_mod_cast hP_OO
  have hP_OIz : (aOut : ℤ) * bIn ≤ (gOut : ℤ) * hIn := by exact_mod_cast hP_OI
  have hP_IOz : (aIn : ℤ) * bOut ≤ (gIn : ℤ) * hOut := by exact_mod_cast hP_IO
  have hP_IIz : (aIn : ℤ) * bIn ≤ (gIn : ℤ) * hIn := by exact_mod_cast hP_II
  have hQ_OOz : ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) ≤ (gOut : ℤ) * hOut := by
    have hC : (((aOut + 1) * (bOut - 1) : ℕ) : ℤ) ≤ ((gOut * hOut : ℕ) : ℤ) := by
      exact_mod_cast hQ_OO
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBOutPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_OIz : ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) ≤ (gOut : ℤ) * hIn := by
    have hC : (((aOut + 1) * (bIn - 1) : ℕ) : ℤ) ≤ ((gOut * hIn : ℕ) : ℤ) := by
      exact_mod_cast hQ_OI
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBInPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_IOz : ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) ≤ (gIn : ℤ) * hOut := by
    have hC : (((aIn + 1) * (bOut - 1) : ℕ) : ℤ) ≤ ((gIn * hOut : ℕ) : ℤ) := by
      exact_mod_cast hQ_IO
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBOutPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hQ_IIz : ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) ≤ (gIn : ℤ) * hIn := by
    have hC : (((aIn + 1) * (bIn - 1) : ℕ) : ℤ) ≤ ((gIn * hIn : ℕ) : ℤ) := by
      exact_mod_cast hQ_II
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hBInPos, Nat.cast_one,
      Nat.cast_mul] at hC
    exact hC
  have hSumAz : (cardA : ℤ) = (aOut : ℤ) + aIn + 1 := by exact_mod_cast hSumA
  have hSumBz : (cardB : ℤ) = (bOut : ℤ) + bIn - 1 := by
    have hC : (cardB : ℤ) + 1 = (bOut : ℤ) + bIn := by exact_mod_cast hSumB
    linarith
  have hTarget :
      ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) =
        (gOut : ℤ) * hOut + gOut * hIn + gIn * hOut + gIn * hIn := by ring
  by_cases hGt : cardB < cardA
  · left
    have hGtz : (cardB : ℤ) + 1 ≤ cardA := by exact_mod_cast hGt
    have hId :
        (cardA : ℤ) * cardB =
          (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn +
            ((cardB : ℤ) + 1 - cardA) := by
      rw [hSumAz, hSumBz]; ring
    have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
      rw [hTarget]; linarith
    exact_mod_cast hZ
  · by_cases hLt : cardA < cardB
    · left
      have hLtz : (cardA : ℤ) + 1 ≤ cardB := by exact_mod_cast hLt
      have hId :
          (cardA : ℤ) * cardB =
            ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
              ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) +
              ((cardA : ℤ) + 1 - cardB) := by
        rw [hSumAz, hSumBz]; ring
      have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
        rw [hTarget]; linarith
      exact_mod_cast hZ
    · have hEqCard : cardA = cardB := by omega
      have hEqCardz : (cardA : ℤ) = cardB := by exact_mod_cast hEqCard
      have hDiffAB : (bOut : ℤ) + bIn - 2 = (aOut : ℤ) + aIn := by linarith
      have hProdP :
          (cardA : ℤ) * cardB - 1 =
            (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn := by
        calc
          (cardA : ℤ) * cardB - 1 = ((cardA : ℤ) - 1) * ((cardB : ℤ) + 1) := by
            rw [hEqCardz]; ring
          _ = ((aOut : ℤ) + aIn) * ((bOut : ℤ) + bIn) := by
            rw [hSumAz, hSumBz]; ring
          _ = (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn := by ring
      by_cases hANe : aOut ≠ aIn
      · left
        rcases lt_or_gt_of_ne hANe with hALt | hAGt
        · have hALtz : (aOut : ℤ) + 1 ≤ aIn := by exact_mod_cast hALt
          have hId :
              ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
                (aIn : ℤ) * bOut + (aIn : ℤ) * bIn =
              ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                ((bOut : ℤ) + bIn - 2) - 2 * aOut := by ring
          have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
            rw [hTarget]; linarith
          exact_mod_cast hZ
        · have hAGtz : (aIn : ℤ) + 1 ≤ aOut := by exact_mod_cast hAGt
          have hId :
              (aOut : ℤ) * bOut + (aOut : ℤ) * bIn +
                ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) =
              ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                ((bOut : ℤ) + bIn - 2) - 2 * aIn := by ring
          have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
            rw [hTarget]; linarith
          exact_mod_cast hZ
      · by_cases hBNe : bOut ≠ bIn
        · left
          rcases lt_or_gt_of_ne hBNe with hBLt | hBGt
          · have hBLtz : (bOut : ℤ) + 1 ≤ bIn := by exact_mod_cast hBLt
            have hId :
                (aOut : ℤ) * bOut + ((aOut : ℤ) + 1) * ((bIn : ℤ) - 1) +
                  (aIn : ℤ) * bOut + ((aIn : ℤ) + 1) * ((bIn : ℤ) - 1) =
                ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                  (2 * bIn - ((aOut : ℤ) + aIn) - 2) := by ring
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
          · have hBGtz : (bIn : ℤ) + 1 ≤ bOut := by exact_mod_cast hBGt
            have hId :
                ((aOut : ℤ) + 1) * ((bOut : ℤ) - 1) + (aOut : ℤ) * bIn +
                  ((aIn : ℤ) + 1) * ((bOut : ℤ) - 1) + (aIn : ℤ) * bIn =
                ((aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn) +
                  (2 * bOut - ((aOut : ℤ) + aIn) - 2) := by ring
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
        · have hAEq : aOut = aIn := by omega
          have hBEq : bOut = bIn := by omega
          by_cases hStrict :
              aOut * bOut + aOut * bIn + aIn * bOut + aIn * bIn <
                gOut * hOut + gOut * hIn + gIn * hOut + gIn * hIn
          · left
            have hSz :
                (aOut : ℤ) * bOut + aOut * bIn + aIn * bOut + aIn * bIn + 1 ≤
                  gOut * hOut + gOut * hIn + gIn * hOut + gIn * hIn := by
              exact_mod_cast hStrict
            have hZ : (cardA : ℤ) * cardB ≤ ((gOut : ℤ) + gIn) * ((hOut : ℤ) + hIn) := by
              rw [hTarget]; linarith
            exact_mod_cast hZ
          · right
            refine ⟨hAEq, hBEq, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_le_sq_of_add_le_double {left right half : ℕ}
    (hAdd : left + right ≤ 2 * half) : left * right ≤ half * half := by
  have hFour : 4 * (left * right) ≤ (left + right) * (left + right) := by
    have hZ : (4 : ℤ) * (left * right) ≤ ((left : ℤ) + right) * ((left : ℤ) + right) := by
      have hSq : (0 : ℤ) ≤ ((left : ℤ) - right) * ((left : ℤ) - right) := mul_self_nonneg _
      linarith
    exact_mod_cast hZ
  have hSqLe : (left + right) * (left + right) ≤ (2 * half) * (2 * half) :=
    Nat.mul_le_mul hAdd hAdd
  have hScaled : 4 * (left * right) ≤ 4 * (half * half) := by
    calc
      4 * (left * right) ≤ (left + right) * (left + right) := hFour
      _ ≤ (2 * half) * (2 * half) := hSqLe
      _ = 4 * (half * half) := by ring
  exact Nat.le_of_mul_le_mul_left hScaled (by omega)

theorem borg_hereditary_compressed :
    ∀ {dim : ℕ} (hDim : 1 ≤ dim)
      {ambientA ambientB famA famB : Finset (Finset (Fin dim))},
      IsHereditary ambientA → IsLeftShifted ambientA →
      IsHereditary ambientB → IsLeftShifted ambientB →
      famA ⊆ ambientA → famB ⊆ ambientB →
      CrossIntersecting famA famB →
      famA.card * famB.card ≤
        (ambientA.filter (⟨0, hDim⟩ ∈ ·)).card * (ambientB.filter (⟨0, hDim⟩ ∈ ·)).card := by
  intro dim
  induction dim with
  | zero =>
      intro hDim
      omega
  | succ subDim ih =>
      intro hDim ambientA ambientB famA famB hHerA hShiftA hHerB hShiftB hSubA hSubB hCross
      by_cases hSubEmpty : subDim = 0
      · subst hSubEmpty
        by_cases hEmptyA : famA = ∅
        · simp [hEmptyA]
        · by_cases hEmptyB : famB = ∅
          · simp [hEmptyB]
          · have hNoEmptyA : ∅ ∉ famA :=
              not_empty_mem_of_crossIntersecting hCross (Finset.nonempty_iff_ne_empty.mpr hEmptyB)
            have hNoEmptyB : ∅ ∉ famB :=
              not_empty_mem_of_crossIntersecting (crossIntersecting_symm hCross)
                (Finset.nonempty_iff_ne_empty.mpr hEmptyA)
            have hSubStarA : famA ⊆ ambientA.filter (⟨0, hDim⟩ ∈ ·) := by
              intro setA hA
              refine Finset.mem_filter.mpr ⟨hSubA hA, ?_⟩
              obtain ⟨coord, hCoord⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmptyA (hE ▸ hA))
              have hEq : coord = ⟨0, hDim⟩ := Fin.eq_zero coord
              exact hEq ▸ hCoord
            have hSubStarB : famB ⊆ ambientB.filter (⟨0, hDim⟩ ∈ ·) := by
              intro setB hB
              refine Finset.mem_filter.mpr ⟨hSubB hB, ?_⟩
              obtain ⟨coord, hCoord⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmptyB (hE ▸ hB))
              have hEq : coord = ⟨0, hDim⟩ := Fin.eq_zero coord
              exact hEq ▸ hCoord
            exact Nat.mul_le_mul (Finset.card_le_card hSubStarA) (Finset.card_le_card hSubStarB)
      · have hSubPos : 0 < subDim := Nat.pos_of_ne_zero hSubEmpty
        have hSubGe : 1 ≤ subDim := hSubPos
        
        obtain ⟨shA, shB, hShSubA, hShSubB, hLsA, hLsB, hShCross, hCardShA, hCardShB⟩ :=
          exists_isLeftShifted_pair_of_crossIntersecting hSubA hSubB hShiftA hShiftB hCross
        rw [← hCardShA, ← hCardShB]
        clear hSubA hSubB hCross hCardShA hCardShB famA famB
        
        by_cases hDegen : shA = ∅ ∨ shB = ∅
        · rcases hDegen with rfl | rfl <;> simp
        push Not at hDegen
        have hNonemptyA : shA.Nonempty := hDegen.1
        have hNonemptyB : shB.Nonempty := hDegen.2
        have hAmbANonemptySet : ∃ setA ∈ ambientA, setA.Nonempty := by
          obtain ⟨setA, hA⟩ := hNonemptyA
          have hNotE : setA ≠ ∅ := fun hE =>
            not_empty_mem_of_crossIntersecting hShCross hNonemptyB (hE ▸ hA)
          exact ⟨setA, hShSubA hA, Finset.nonempty_iff_ne_empty.mpr hNotE⟩
        have hAmbBNonemptySet : ∃ setB ∈ ambientB, setB.Nonempty := by
          obtain ⟨setB, hB⟩ := hNonemptyB
          have hNotE : setB ≠ ∅ := fun hE =>
            not_empty_mem_of_crossIntersecting (crossIntersecting_symm hShCross) hNonemptyA (hE ▸ hB)
          exact ⟨setB, hShSubB hB, Finset.nonempty_iff_ne_empty.mpr hNotE⟩
        
        set ambAOut := sliceWithout ambientA
        set ambAIn := sliceWith ambientA
        set ambBOut := sliceWithout ambientB
        set ambBIn := sliceWith ambientB
        set famAOut := sliceWithout shA
        set famAIn := sliceWith shA
        set famBOut := sliceWithout shB
        set famBIn := sliceWith shB
        have hHerAOut := isHereditary_sliceWithout hHerA
        have hHerAIn := isHereditary_sliceWith hHerA
        have hHerBOut := isHereditary_sliceWithout hHerB
        have hHerBIn := isHereditary_sliceWith hHerB
        have hLsAmbAOut := isLeftShifted_sliceWithout hShiftA
        have hLsAmbAIn := isLeftShifted_sliceWith hShiftA
        have hLsAmbBOut := isLeftShifted_sliceWithout hShiftB
        have hLsAmbBIn := isLeftShifted_sliceWith hShiftB
        have hSubAOut : famAOut ⊆ ambAOut := sliceWithout_subset hShSubA
        have hSubAIn : famAIn ⊆ ambAIn := sliceWith_subset hShSubA
        have hSubBOut : famBOut ⊆ ambBOut := sliceWithout_subset hShSubB
        have hSubBIn : famBIn ⊆ ambBIn := sliceWith_subset hShSubB
        have hCardA : shA.card = famAOut.card + famAIn.card :=
          card_eq_sliceWithout_add_sliceWith shA
        have hCardB : shB.card = famBOut.card + famBIn.card :=
          card_eq_sliceWithout_add_sliceWith shB
        set gOut := (ambAOut.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set gIn := (ambAIn.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set hOut := (ambBOut.filter (⟨0, hSubPos⟩ ∈ ·)).card
        set hIn := (ambBIn.filter (⟨0, hSubPos⟩ ∈ ·)).card
        have hStarA : (ambientA.filter (⟨0, hDim⟩ ∈ ·)).card = gOut + gIn :=
          card_star_eq_sliceWithout_add_sliceWith hSubPos ambientA
        have hStarB : (ambientB.filter (⟨0, hDim⟩ ∈ ·)).card = hOut + hIn :=
          card_star_eq_sliceWithout_add_sliceWith hSubPos ambientB
        
        have hCrossOutOut : CrossIntersecting famAOut famBOut := by
          intro setA hA setB hB
          rw [mem_sliceWithout] at hA hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCA with ⟨idx, hIdxA, rfl⟩
          have hIdxB : idx ∈ setB := by
            rcases Finset.mem_map.mp hCB with ⟨idxB, hIdxB, hEq⟩
            exact (Fin.castSucc_injective subDim hEq) ▸ hIdxB
          exact ⟨idx, Finset.mem_inter.mpr ⟨hIdxA, hIdxB⟩⟩
        have hCrossOutIn : CrossIntersecting famAOut famBIn := by
          intro setA hA setB hB
          rw [mem_sliceWithout] at hA
          rw [mem_sliceWith] at hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCA with ⟨idx, hIdxA, rfl⟩
          rcases Finset.mem_insert.mp hCB with hEqTop | hLiftB
          · exact absurd hEqTop (Fin.castSucc_ne_last idx)
          · rcases Finset.mem_map.mp hLiftB with ⟨idxB, hIdxB, hEq⟩
            exact ⟨idx, Finset.mem_inter.mpr ⟨hIdxA, (Fin.castSucc_injective subDim hEq) ▸ hIdxB⟩⟩
        have hCrossInOut : CrossIntersecting famAIn famBOut := by
          intro setA hA setB hB
          rw [mem_sliceWith] at hA
          rw [mem_sliceWithout] at hB
          obtain ⟨coord, hCoord⟩ := hShCross _ hA _ hB
          rcases Finset.mem_inter.mp hCoord with ⟨hCA, hCB⟩
          rcases Finset.mem_map.mp hCB with ⟨idx, hIdxB, rfl⟩
          rcases Finset.mem_insert.mp hCA with hEqTop | hLiftA
          · exact absurd hEqTop (Fin.castSucc_ne_last idx)
          · rcases Finset.mem_map.mp hLiftA with ⟨idxA, hIdxA, hEq⟩
            exact ⟨idx, Finset.mem_inter.mpr ⟨(Fin.castSucc_injective subDim hEq) ▸ hIdxA, hIdxB⟩⟩
        
        by_cases hCrossInIn : CrossIntersecting famAIn famBIn
        · have hBndOO := ih hSubGe hHerAOut hLsAmbAOut hHerBOut hLsAmbBOut hSubAOut hSubBOut hCrossOutOut
          have hBndOI := ih hSubGe hHerAOut hLsAmbAOut hHerBIn hLsAmbBIn hSubAOut hSubBIn hCrossOutIn
          have hBndIO := ih hSubGe hHerAIn hLsAmbAIn hHerBOut hLsAmbBOut hSubAIn hSubBOut hCrossInOut
          have hBndII := ih hSubGe hHerAIn hLsAmbAIn hHerBIn hLsAmbBIn hSubAIn hSubBIn hCrossInIn
          rw [hCardA, hCardB, hStarA, hStarB]
          nlinarith
        
        · set badA := famAIn.filter (fun setA => ∃ setB ∈ famBIn, Disjoint setA setB)
          have hDisjUnique :
              ∀ setA ∈ famAIn, ∀ setB ∈ famBIn, Disjoint setA setB → setB = setAᶜ := by
            intro setA hA setB hB hDisj
            by_contra hNeCompl
            have hSubCompl : setB ⊆ setAᶜ := fun coord hInB =>
              Finset.mem_compl.mpr fun hInA => Finset.disjoint_left.mp hDisj hInA hInB
            have hExMiss : ∃ miss : Fin subDim, miss ∈ setAᶜ ∧ miss ∉ setB := by
              by_contra hAll
              push Not at hAll
              exact hNeCompl (Finset.Subset.antisymm hSubCompl hAll)
            obtain ⟨miss, hMissCompl, hMissNotB⟩ := hExMiss
            have hMissNotA : miss ∉ setA := Finset.mem_compl.mp hMissCompl
            rw [mem_sliceWith] at hA hB
            have hShiftB :
                shiftSet (Fin.castSucc miss) (Fin.last subDim)
                  (insert (Fin.last subDim) (liftSet setB)) ∈ shB :=
              (isLeftShifted_iff shB).mp hLsB (Fin.castSucc miss) (Fin.last subDim)
                (Fin.castSucc_lt_last miss) _ hB
            have hNotCastB : Fin.castSucc miss ∉ insert (Fin.last subDim) (liftSet setB) := by
              simp [liftSet, Fin.castSucc_ne_last, hMissNotB]
            have hShiftBEq :
                shiftSet (Fin.castSucc miss) (Fin.last subDim)
                  (insert (Fin.last subDim) (liftSet setB)) =
                insert (Fin.castSucc miss) (liftSet setB) := by
              unfold shiftSet
              rw [if_pos ⟨Finset.mem_insert_self _ _, hNotCastB⟩,
                Finset.erase_insert (top_notMem_liftSet setB)]
            rw [hShiftBEq] at hShiftB
            obtain ⟨clash, hClash⟩ := hShCross _ hA _ hShiftB
            rcases Finset.mem_inter.mp hClash with ⟨hClashA, hClashB⟩
            rcases Finset.mem_insert.mp hClashB with rfl | hClashLiftB
            · rcases Finset.mem_insert.mp hClashA with hEqTop | hClashLiftA
              · exact Fin.castSucc_ne_last miss hEqTop
              · rcases Finset.mem_map.mp hClashLiftA with ⟨idx, hIdxA, hEq⟩
                exact hMissNotA ((Fin.castSucc_injective subDim hEq) ▸ hIdxA)
            · rcases Finset.mem_map.mp hClashLiftB with ⟨idx, hIdxB, rfl⟩
              rcases Finset.mem_insert.mp hClashA with hEqTop | hClashLiftA
              · exact Fin.castSucc_ne_last idx hEqTop
              · rcases Finset.mem_map.mp hClashLiftA with ⟨idxA, hIdxA, hEq⟩
                have hIdxA' : idx ∈ setA := (Fin.castSucc_injective subDim hEq) ▸ hIdxA
                exact Finset.disjoint_left.mp hDisj hIdxA' hIdxB
          have hComplInBIn : ∀ setA ∈ badA, setAᶜ ∈ famBIn := by
            intro setA hA
            rcases Finset.mem_filter.mp hA with ⟨hAIn, setB, hBIn, hDisj⟩
            rwa [← hDisjUnique setA hAIn setB hBIn hDisj]
          have hBadANotOut : ∀ setA ∈ badA, setA ∉ famAOut := by
            intro setA hA hInOut
            have hComplB : setAᶜ ∈ famBIn := hComplInBIn setA hA
            obtain ⟨idx, hIdx⟩ := hCrossOutIn setA hInOut setAᶜ hComplB
            rcases Finset.mem_inter.mp hIdx with ⟨hInA, hInC⟩
            exact Finset.mem_compl.mp hInC hInA
          have hBadBNotOut : ∀ setA ∈ badA, setAᶜ ∉ famBOut := by
            intro setA hA hInOut
            have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp hA).1
            obtain ⟨idx, hIdx⟩ := hCrossInOut setA hAIn setAᶜ hInOut
            rcases Finset.mem_inter.mp hIdx with ⟨hInA, hInC⟩
            exact Finset.mem_compl.mp hInC hInA
          have hBadAInAmbOut : ∀ setA ∈ badA, setA ∈ ambAOut := by
            intro setA hA
            have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp hA).1
            rw [mem_sliceWithout]
            have hAmbIn : insert (Fin.last subDim) (liftSet setA) ∈ ambientA :=
              hShSubA ((mem_sliceWith shA setA).mp hAIn)
            exact hHerA _ hAmbIn (liftSet setA) (Finset.subset_insert _ _)
          have hBadBInAmbOut : ∀ setA ∈ badA, setAᶜ ∈ ambBOut := by
            intro setA hA
            have hBIn : setAᶜ ∈ famBIn := hComplInBIn setA hA
            rw [mem_sliceWithout]
            have hAmbIn : insert (Fin.last subDim) (liftSet setAᶜ) ∈ ambientB :=
              hShSubB ((mem_sliceWith shB setAᶜ).mp hBIn)
            exact hHerB _ hAmbIn (liftSet setAᶜ) (Finset.subset_insert _ _)

          have hAlterBound :
              ∀ leftHalf : Finset (Finset (Fin subDim)), leftHalf ⊆ badA →
                let rightHalf := badA \ leftHalf
                let altAOut := famAOut ∪ leftHalf
                let altAIn := famAIn \ rightHalf
                let altBOut := famBOut ∪ rightHalf.image compl
                let altBIn := famBIn \ leftHalf.image compl
                altAOut.card = famAOut.card + leftHalf.card ∧
                altAIn.card = famAIn.card - rightHalf.card ∧
                altBOut.card = famBOut.card + rightHalf.card ∧
                altBIn.card = famBIn.card - leftHalf.card ∧
                altAOut.card * altBOut.card ≤ gOut * hOut ∧
                altAOut.card * altBIn.card ≤ gOut * hIn ∧
                altAIn.card * altBOut.card ≤ gIn * hOut ∧
                altAIn.card * altBIn.card ≤ gIn * hIn := by
            intro leftHalf hLeftSub
            set rightHalf := badA \ leftHalf
            set altAOut := famAOut ∪ leftHalf
            set altAIn := famAIn \ rightHalf
            set altBOut := famBOut ∪ rightHalf.image compl
            set altBIn := famBIn \ leftHalf.image compl
            have hDisjAOutLeft : Disjoint famAOut leftHalf :=
              Finset.disjoint_right.mpr fun setA hL => hBadANotOut setA (hLeftSub hL)
            have hRightSubBad : rightHalf ⊆ badA := Finset.sdiff_subset
            have hRightSubAIn : rightHalf ⊆ famAIn :=
              hRightSubBad.trans (Finset.filter_subset _ _)
            have hDisjBOutRight : Disjoint famBOut (rightHalf.image compl) := by
              refine Finset.disjoint_right.mpr ?_
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hARight, rfl⟩
              exact hBadBNotOut setA (hRightSubBad hARight)
            have hLeftImgSubBIn : leftHalf.image compl ⊆ famBIn := by
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hALeft, rfl⟩
              exact hComplInBIn setA (hLeftSub hALeft)
            have hComplInj : Function.Injective (compl : Finset (Fin subDim) → Finset (Fin subDim)) :=
              compl_injective
            have hCardRightImg : (rightHalf.image compl).card = rightHalf.card :=
              Finset.card_image_of_injective rightHalf hComplInj
            have hCardLeftImg : (leftHalf.image compl).card = leftHalf.card :=
              Finset.card_image_of_injective leftHalf hComplInj
            have hCAltAOut : altAOut.card = famAOut.card + leftHalf.card :=
              Finset.card_union_of_disjoint hDisjAOutLeft
            have hCAltAIn : altAIn.card = famAIn.card - rightHalf.card :=
              Finset.card_sdiff_of_subset hRightSubAIn
            have hCAltBOut : altBOut.card = famBOut.card + rightHalf.card := by
              rw [Finset.card_union_of_disjoint hDisjBOutRight, hCardRightImg]
            have hCAltBIn : altBIn.card = famBIn.card - leftHalf.card := by
              rw [Finset.card_sdiff_of_subset hLeftImgSubBIn, hCardLeftImg]
            have hSubAltAOut : altAOut ⊆ ambAOut :=
              Finset.union_subset hSubAOut (fun setA hL => hBadAInAmbOut setA (hLeftSub hL))
            have hSubAltAIn : altAIn ⊆ ambAIn := Finset.sdiff_subset.trans hSubAIn
            have hSubAltBOut : altBOut ⊆ ambBOut := by
              refine Finset.union_subset hSubBOut ?_
              intro setB hImg
              rcases Finset.mem_image.mp hImg with ⟨setA, hR, rfl⟩
              exact hBadBInAmbOut setA (hRightSubBad hR)
            have hSubAltBIn : altBIn ⊆ ambBIn := Finset.sdiff_subset.trans hSubBIn
            have hPairMeet :
                ∀ setA ∈ famAIn, ∀ setB ∈ famBIn,
                  (setA ∈ leftHalf → setB ∉ leftHalf.image compl) →
                  (setA ∉ rightHalf → setB ∈ rightHalf.image compl → False) →
                  True := fun _ _ _ _ _ _ => trivial
            have hMeetInIn :
                ∀ setA ∈ famAIn, ∀ setB ∈ famBIn, setB ≠ setAᶜ → (setA ∩ setB).Nonempty := by
              intro setA hA setB hB hNe
              by_contra hEmpty
              have hDisj : Disjoint setA setB :=
                Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
              exact hNe (hDisjUnique setA hA setB hB hDisj)
            have hCrOO : CrossIntersecting altAOut altBOut := by
              intro setA hA setB hB
              rcases Finset.mem_union.mp hA with hAO | hAL
              · rcases Finset.mem_union.mp hB with hBO | hBR
                · exact hCrossOutOut setA hAO setB hBO
                · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                  exact hCrossOutIn setA hAO setRᶜ (hComplInBIn setR (hRightSubBad hR))
              · have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp (hLeftSub hAL)).1
                rcases Finset.mem_union.mp hB with hBO | hBR
                · exact hCrossInOut setA hAIn setB hBO
                · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                  have hNe : setRᶜ ≠ setAᶜ := by
                    intro hEq
                    have hEqSet : setR = setA := compl_injective hEq
                    exact (Finset.mem_sdiff.mp hR).2 (hEqSet ▸ hAL)
                  exact hMeetInIn setA hAIn setRᶜ (hComplInBIn setR (hRightSubBad hR)) hNe
            have hCrOI : CrossIntersecting altAOut altBIn := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hB with ⟨hBIn, hBNotLeft⟩
              rcases Finset.mem_union.mp hA with hAO | hAL
              · exact hCrossOutIn setA hAO setB hBIn
              · have hAIn : setA ∈ famAIn := (Finset.mem_filter.mp (hLeftSub hAL)).1
                have hNe : setB ≠ setAᶜ := fun hEq =>
                  hBNotLeft (Finset.mem_image.mpr ⟨setA, hAL, hEq.symm⟩)
                exact hMeetInIn setA hAIn setB hBIn hNe
            have hCrIO : CrossIntersecting altAIn altBOut := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hA with ⟨hAIn, hANotRight⟩
              rcases Finset.mem_union.mp hB with hBO | hBR
              · exact hCrossInOut setA hAIn setB hBO
              · rcases Finset.mem_image.mp hBR with ⟨setR, hR, rfl⟩
                have hNe : setRᶜ ≠ setAᶜ := by
                  intro hEq
                  have hEqSet : setR = setA := compl_injective hEq
                  exact hANotRight (hEqSet ▸ hR)
                exact hMeetInIn setA hAIn setRᶜ (hComplInBIn setR (hRightSubBad hR)) hNe
            have hCrII : CrossIntersecting altAIn altBIn := by
              intro setA hA setB hB
              rcases Finset.mem_sdiff.mp hA with ⟨hAIn, hANotRight⟩
              rcases Finset.mem_sdiff.mp hB with ⟨hBIn, hBNotLeft⟩
              have hNe : setB ≠ setAᶜ := by
                intro hEq
                have hBad : setA ∈ badA :=
                  Finset.mem_filter.mpr ⟨hAIn, setB, hBIn, hEq ▸ disjoint_compl_right⟩
                by_cases hInL : setA ∈ leftHalf
                · exact hBNotLeft (Finset.mem_image.mpr ⟨setA, hInL, hEq.symm⟩)
                · exact hANotRight (Finset.mem_sdiff.mpr ⟨hBad, hInL⟩)
              exact hMeetInIn setA hAIn setB hBIn hNe
            exact ⟨hCAltAOut, hCAltAIn, hCAltBOut, hCAltBIn,
              ih hSubGe hHerAOut hLsAmbAOut hHerBOut hLsAmbBOut hSubAltAOut hSubAltBOut hCrOO,
              ih hSubGe hHerAOut hLsAmbAOut hHerBIn hLsAmbBIn hSubAltAOut hSubAltBIn hCrOI,
              ih hSubGe hHerAIn hLsAmbAIn hHerBOut hLsAmbBOut hSubAltAIn hSubAltBOut hCrIO,
              ih hSubGe hHerAIn hLsAmbAIn hHerBIn hLsAmbBIn hSubAltAIn hSubAltBIn hCrII⟩
          have hBadSubAIn : badA ⊆ famAIn := Finset.filter_subset _ _
          have hBadImgSubBIn : badA.image compl ⊆ famBIn := by
            intro setB hImg
            rcases Finset.mem_image.mp hImg with ⟨setA, hA, rfl⟩
            exact hComplInBIn setA hA
          have hBadLeAIn : badA.card ≤ famAIn.card := Finset.card_le_card hBadSubAIn
          have hBadLeBIn : badA.card ≤ famBIn.card := by
            have hImgCard : (badA.image compl).card = badA.card :=
              Finset.card_image_of_injective badA compl_injective
            rw [← hImgCard]
            exact Finset.card_le_card hBadImgSubBIn
          set halfSize := badA.card / 2
          obtain ⟨leftHalf, hLeftSub, hLeftCard⟩ :=
            Finset.exists_subset_card_eq (Nat.div_le_self badA.card 2)
          have hRightCard : (badA \ leftHalf).card = badA.card - halfSize := by
            rw [Finset.card_sdiff_of_subset hLeftSub, hLeftCard]
          obtain ⟨hCAOut, hCAIn, hCBOut, hCBIn, hP_OO, hP_OI, hP_IO, hP_II⟩ :=
            hAlterBound leftHalf hLeftSub
          set aOut := (famAOut ∪ leftHalf).card
          set aIn := (famAIn \ (badA \ leftHalf)).card
          set bOut := (famBOut ∪ (badA \ leftHalf).image compl).card
          set bIn := (famBIn \ leftHalf.image compl).card
          by_cases hEven : 2 * halfSize = badA.card
          · have hSumA : shA.card = aOut + aIn := by omega
            have hSumB : shB.card = bOut + bIn := by omega
            rw [hSumA, hSumB, hStarA, hStarB]
            nlinarith
          · have hOdd : badA.card = 2 * halfSize + 1 := by omega
            have hRightNonempty : (badA \ leftHalf).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨pivot, hPivotMem⟩ := hRightNonempty
            set leftPlus := insert pivot leftHalf
            have hPivotNotLeft : pivot ∉ leftHalf := (Finset.mem_sdiff.mp hPivotMem).2
            have hLeftPlusSub : leftPlus ⊆ badA :=
              Finset.insert_subset (Finset.mem_sdiff.mp hPivotMem).1 hLeftSub
            have hLeftPlusCard : leftPlus.card = halfSize + 1 := by
              rw [Finset.card_insert_of_notMem hPivotNotLeft, hLeftCard]
            have hRightMinusCard : (badA \ leftPlus).card = halfSize := by
              rw [Finset.card_sdiff_of_subset hLeftPlusSub, hLeftPlusCard]
              omega
            obtain ⟨hCAOutP, hCAInP, hCBOutP, hCBInP, hQ_OO, hQ_OI, hQ_IO, hQ_II⟩ :=
              hAlterBound leftPlus hLeftPlusSub
            have hRelAOut : (famAOut ∪ leftPlus).card = aOut + 1 := by omega
            have hRelAIn : (famAIn \ (badA \ leftPlus)).card = aIn + 1 := by omega
            have hBOutPos : 1 ≤ bOut := by omega
            have hBInPos : 1 ≤ bIn := by omega
            have hRelBOut : (famBOut ∪ (badA \ leftPlus).image compl).card = bOut - 1 := by omega
            have hRelBIn : (famBIn \ leftPlus.image compl).card = bIn - 1 := by omega
            rw [hRelAOut, hRelBOut] at hQ_OO
            rw [hRelAOut, hRelBIn] at hQ_OI
            rw [hRelAIn, hRelBOut] at hQ_IO
            rw [hRelAIn, hRelBIn] at hQ_II
            have hSumA : shA.card = aOut + aIn + 1 := by omega
            have hSumB : shB.card + 1 = bOut + bIn := by omega
            rw [hStarA, hStarB]
            rcases borg_odd_algebra hBOutPos hBInPos hSumA hSumB
                hP_OO hP_OI hP_IO hP_II hQ_OO hQ_OI hQ_IO hQ_II with hBound | hTight
            · exact hBound
            · rcases hTight with ⟨hAEq, hBEq, hTightOO, hTightOI, hTightIO, _⟩
              have hGOutPos : 0 < gOut :=
                sliceWithout_star_pos_of_nonempty_member hSubPos hHerA hShiftA hAmbANonemptySet
              have hHOutPos : 0 < hOut :=
                sliceWithout_star_pos_of_nonempty_member hSubPos hHerB hShiftB hAmbBNonemptySet
              have hGEq : gOut = gIn := by
                have hProd : gOut * hOut = gIn * hOut := by
                  rw [← hTightOO, ← hTightIO, hAEq]
                exact Nat.eq_of_mul_eq_mul_right hHOutPos hProd
              have hHEq : hOut = hIn := by
                have hProd : gOut * hOut = gOut * hIn := by
                  rw [← hTightOO, ← hTightOI, hBEq]
                exact Nat.eq_of_mul_eq_mul_left hGOutPos hProd
              have hGInPos : 0 < gIn := hGEq ▸ hGOutPos
              have hHInPos : 0 < hIn := hHEq ▸ hHOutPos
              have hUnivA : Finset.univ ∈ ambientA :=
                univ_mem_of_star_slices_eq hSubPos hHerA hShiftA hGInPos hGEq
              have hUnivB : Finset.univ ∈ ambientB :=
                univ_mem_of_star_slices_eq hSubPos hHerB hShiftB hHInPos hHEq
              have hAmbAUniv : ambientA = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun setA =>
                  hHerA Finset.univ hUnivA setA (Finset.subset_univ setA)
              have hAmbBUniv : ambientB = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr fun setB =>
                  hHerB Finset.univ hUnivB setB (Finset.subset_univ setB)
              have hDisjCompl : Disjoint shA (shB.image compl) := by
                refine Finset.disjoint_right.mpr ?_
                intro setA hImg hA
                rcases Finset.mem_image.mp hImg with ⟨setB, hB, rfl⟩
                obtain ⟨coord, hCoord⟩ := hShCross setBᶜ hA setB hB
                rcases Finset.mem_inter.mp hCoord with ⟨hC, hInB⟩
                exact Finset.mem_compl.mp hC hInB
              have hSumLePow : shA.card + shB.card ≤ 2 ^ (subDim + 1) := by
                have hImgCard : (shB.image compl).card = shB.card :=
                  Finset.card_image_of_injective shB compl_injective
                calc
                  shA.card + shB.card = (shA ∪ shB.image compl).card := by
                    rw [Finset.card_union_of_disjoint hDisjCompl, hImgCard]
                  _ ≤ (Finset.univ : Finset (Finset (Fin (subDim + 1)))).card :=
                    Finset.card_le_univ _
                  _ = 2 ^ (subDim + 1) := by
                    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
              have hStarUniv :
                  ((Finset.univ : Finset (Finset (Fin (subDim + 1)))).filter
                    (⟨0, hDim⟩ ∈ ·)).card = 2 ^ subDim := by
                have hBi :
                    ((Finset.univ : Finset (Finset (Fin (subDim + 1)))).filter
                      (⟨0, hDim⟩ ∈ ·)).card =
                    (Finset.univ.erase (⟨0, hDim⟩ : Fin (subDim + 1))).powerset.card := by
                  refine Finset.card_bij (fun setA _ => setA.erase ⟨0, hDim⟩) ?_ ?_ ?_
                  · intro setA _
                    rw [Finset.mem_powerset]
                    exact Finset.erase_subset_erase ⟨0, hDim⟩ (Finset.subset_univ setA)
                  · intro setA hA setB hB hEq
                    have hInA := (Finset.mem_filter.mp hA).2
                    have hInB := (Finset.mem_filter.mp hB).2
                    have hIns : insert (⟨0, hDim⟩ : Fin (subDim + 1)) (setA.erase ⟨0, hDim⟩) =
                        insert (⟨0, hDim⟩ : Fin (subDim + 1)) (setB.erase ⟨0, hDim⟩) := by
                      rw [hEq]
                    rwa [Finset.insert_erase hInA, Finset.insert_erase hInB] at hIns
                  · intro sub hSub
                    refine ⟨insert ⟨0, hDim⟩ sub,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩,
                      ?_⟩
                    have hNot : (⟨0, hDim⟩ : Fin (subDim + 1)) ∉ sub := by
                      intro hIn
                      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hSub hIn)).1 rfl
                    exact Finset.erase_insert hNot
                rw [hBi, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin]
                simp
              have hGStarVal : gOut + gIn = 2 ^ subDim := by
                rw [← hStarA, hAmbAUniv, hStarUniv]
              have hHStarVal : hOut + hIn = 2 ^ subDim := by
                rw [← hStarB, hAmbBUniv, hStarUniv]
              have hPowSucc : 2 ^ (subDim + 1) = 2 * 2 ^ subDim := by ring
              rw [hPowSucc] at hSumLePow
              rw [hGStarVal, hHStarVal]
              exact mul_le_sq_of_add_le_double hSumLePow


end EarIntersectingTriangulations
