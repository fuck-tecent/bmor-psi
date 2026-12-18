import Conjectures.ArxivProblems.KalaiTriangulations.EarIntersectingTriangulations.CrossIntersectionPart01

noncomputable section
namespace EarIntersectingTriangulations
open Finset

def boundedFamily (dim bound : ℕ) : Finset (Finset (Fin dim)) :=
  Finset.univ.filter (fun setA => setA.card ≤ bound)

theorem isHereditary_boundedFamily (dim bound : ℕ) : IsHereditary (boundedFamily dim bound) := by
  intro setA hA sub hSub
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.card_le_card hSub).trans (Finset.mem_filter.mp hA).2⟩

theorem isLeftShifted_boundedFamily (dim bound : ℕ) : IsLeftShifted (boundedFamily dim bound) := by
  rw [isLeftShifted_iff]
  intro lo hi _ setA hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [shiftSet_card]
    exact (Finset.mem_filter.mp hA).2⟩

theorem card_star_level {dim : ℕ} (hDim : 1 ≤ dim) {level : ℕ} (hLevel : 1 ≤ level) :
    ((Finset.univ : Finset (Finset (Fin dim))).filter
      (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)).card =
    Nat.choose (dim - 1) (level - 1) := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hBij :
      ((Finset.univ : Finset (Finset (Fin dim))).filter
        (fun setA => origin ∈ setA ∧ setA.card = level)).card =
      ((Finset.univ.erase origin).powersetCard (level - 1)).card := by
    refine Finset.card_bij (fun setA _ => setA.erase origin) ?_ ?_ ?_
    · intro setA hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hOrig, hCard⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase origin (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem hOrig, hCard]
    · intro setA hA setB hB hEq
      have hOrigA := (Finset.mem_filter.mp hA).2.1
      have hOrigB := (Finset.mem_filter.mp hB).2.1
      have hIns : insert origin (setA.erase origin) = insert origin (setB.erase origin) := by rw [hEq]
      rwa [Finset.insert_erase hOrigA, Finset.insert_erase hOrigB] at hIns
    · intro sub hSub
      rcases Finset.mem_powersetCard.mp hSub with ⟨hSubErase, hCardSub⟩
      have hOrigNot : origin ∉ sub := fun hIn => (Finset.mem_erase.mp (hSubErase hIn)).1 rfl
      refine ⟨insert origin sub, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self _ _, ?_⟩, Finset.erase_insert hOrigNot⟩
      rw [Finset.card_insert_of_notMem hOrigNot, hCardSub]
      omega
  rw [hBij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ origin),
    Finset.card_univ, Fintype.card_fin]

theorem card_star_boundedFamily {dim bound : ℕ} (hDim : 1 ≤ dim) :
    ((boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·)).card =
      ∑ level ∈ Finset.Icc 1 bound, Nat.choose (dim - 1) (level - 1) := by
  have hPartition :
      (boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·) =
        (Finset.Icc 1 bound).biUnion (fun level =>
          (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)) := by
    ext setA
    simp only [Finset.mem_filter, boundedFamily, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hLe, hOrig⟩
      have hPos : 1 ≤ setA.card := Finset.card_pos.mpr ⟨⟨0, hDim⟩, hOrig⟩
      exact ⟨setA.card, ⟨hPos, hLe⟩, hOrig, rfl⟩
    · rintro ⟨level, ⟨_, hLe⟩, hOrig, rfl⟩
      exact ⟨hLe, hOrig⟩
  rw [hPartition, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun level hMem => ?_
    exact card_star_level hDim (Finset.mem_Icc.mp hMem).1
  · intro levelA _ levelB _ hNe
    refine Finset.disjoint_left.mpr ?_
    intro setA hA hB
    exact hNe ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)

theorem borg_bounded_card {dim boundA boundB : ℕ} (hDim : 1 ≤ dim)
    {famA famB : Finset (Finset (Fin dim))}
    (hBoundA : ∀ setA ∈ famA, setA.card ≤ boundA)
    (hBoundB : ∀ setB ∈ famB, setB.card ≤ boundB)
    (hCross : CrossIntersecting famA famB) :
    famA.card * famB.card ≤
      (∑ level ∈ Finset.Icc 1 boundA, Nat.choose (dim - 1) (level - 1)) *
        (∑ level ∈ Finset.Icc 1 boundB, Nat.choose (dim - 1) (level - 1)) := by
  have hSubA : famA ⊆ boundedFamily dim boundA := fun setA hA =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBoundA setA hA⟩
  have hSubB : famB ⊆ boundedFamily dim boundB := fun setB hB =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBoundB setB hB⟩
  have hBound := borg_hereditary_compressed hDim
    (isHereditary_boundedFamily dim boundA) (isLeftShifted_boundedFamily dim boundA)
    (isHereditary_boundedFamily dim boundB) (isLeftShifted_boundedFamily dim boundB)
    hSubA hSubB hCross
  rwa [card_star_boundedFamily hDim, card_star_boundedFamily hDim] at hBound

def weightDiff (weight : ℕ → ℕ) (dim bound : ℕ) : ℕ :=
  if bound = dim then weight dim else weight bound - weight (bound + 1)

theorem sum_Icc_weightDiff {weight : ℕ → ℕ} {dim level : ℕ}
    (hAnti : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weight hi ≤ weight lo)
    (hPos : 1 ≤ level) (hLe : level ≤ dim) :
    ∑ bound ∈ Finset.Icc level dim, weightDiff weight dim bound = weight level := by
  have hInd :
      ∀ gap : ℕ, level + gap = dim →
        ∑ bound ∈ Finset.Icc level dim, weightDiff weight dim bound = weight level := by
    intro gap
    induction gap generalizing level with
    | zero =>
        intro hEq
        have hEqDim : level = dim := by omega
        subst hEqDim
        simp [weightDiff]
    | succ gap ih =>
        intro hEq
        have hLt : level < dim := by omega
        have hSplit :
            Finset.Icc level dim = insert level (Finset.Icc (level + 1) dim) := by
          ext idx
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hNotMem : level ∉ Finset.Icc (level + 1) dim := by
          simp only [Finset.mem_Icc]
          omega
        rw [hSplit, Finset.sum_insert hNotMem,
          ih (by omega) (by omega) (by omega)]
        unfold weightDiff
        rw [if_neg (ne_of_lt hLt)]
        exact Nat.sub_add_cancel (hAnti level (level + 1) hPos (Nat.le_succ level) (by omega))
  exact hInd (dim - level) (by omega)

theorem weightedSum_eq_abel_sum {dim : ℕ} {weight : ℕ → ℕ}
    (hAnti : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weight hi ≤ weight lo)
    {fam : Finset (Finset (Fin dim))} (hNoEmpty : ∅ ∉ fam) :
    weightedSum weight fam =
      ∑ bound ∈ Finset.Icc 1 dim,
        weightDiff weight dim bound * (fam.filter (fun setA => setA.card ≤ bound)).card := by
  unfold weightedSum
  calc
    ∑ setA ∈ fam, weight setA.card
        = ∑ setA ∈ fam, ∑ bound ∈ Finset.Icc setA.card dim, weightDiff weight dim bound := by
          refine Finset.sum_congr rfl fun setA hA => ?_
          have hPos : 1 ≤ setA.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmpty (hE ▸ hA)))
          have hLe : setA.card ≤ dim := by
            simpa [Fintype.card_fin] using Finset.card_le_univ setA
          exact (sum_Icc_weightDiff hAnti hPos hLe).symm
    _ = ∑ setA ∈ fam, ∑ bound ∈ Finset.Icc 1 dim,
          if setA.card ≤ bound then weightDiff weight dim bound else 0 := by
          refine Finset.sum_congr rfl fun setA hA => ?_
          have hPos : 1 ≤ setA.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun hE => hNoEmpty (hE ▸ hA)))
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext bound
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
    _ = ∑ bound ∈ Finset.Icc 1 dim, ∑ setA ∈ fam,
          if setA.card ≤ bound then weightDiff weight dim bound else 0 :=
          Finset.sum_comm
    _ = ∑ bound ∈ Finset.Icc 1 dim,
          weightDiff weight dim bound * (fam.filter (fun setA => setA.card ≤ bound)).card := by
          refine Finset.sum_congr rfl fun bound _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]

theorem weightedSum_star_eq_sum_choose {dim : ℕ} (hDim : 1 ≤ dim) (weight : ℕ → ℕ) :
    weightedSum weight ((Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)) =
      ∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weight level := by
  set star := (Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)
  have hPart :
      star = (Finset.Icc 1 dim).biUnion (fun level =>
        (Finset.univ : Finset (Finset (Fin dim))).filter
          (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level)) := by
    ext setA
    simp only [star, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro hOrig
      have hPos : 1 ≤ setA.card := Finset.card_pos.mpr ⟨⟨0, hDim⟩, hOrig⟩
      have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
      exact ⟨setA.card, ⟨hPos, hLe⟩, hOrig, rfl⟩
    · rintro ⟨_, _, hOrig, _⟩
      exact hOrig
  unfold weightedSum
  rw [hPart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun level hMem => ?_
    have hConst :
        ∑ setA ∈ (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level), weight setA.card =
        ∑ _setA ∈ (Finset.univ : Finset (Finset (Fin dim))).filter
            (fun setA => ⟨0, hDim⟩ ∈ setA ∧ setA.card = level), weight level :=
      Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2.2]
    rw [hConst, Finset.sum_const_nat (fun _ _ => rfl), card_star_level hDim (Finset.mem_Icc.mp hMem).1]
  · intro levelA _ levelB _ hNe
    refine Finset.disjoint_left.mpr ?_
    intro setA hA hB
    exact hNe ((Finset.mem_filter.mp hA).2.2.symm.trans (Finset.mem_filter.mp hB).2.2)

theorem weighted_borg_product_bound {dim : ℕ} (hDim : 1 ≤ dim) {weightA weightB : ℕ → ℕ}
    (hAntiA : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weightA hi ≤ weightA lo)
    (hAntiB : ∀ lo hi, 1 ≤ lo → lo ≤ hi → hi ≤ dim → weightB hi ≤ weightB lo)
    {famA famB : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famA famB) :
    weightedSum weightA famA * weightedSum weightB famB ≤
      (∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weightA level) *
        (∑ level ∈ Finset.Icc 1 dim, Nat.choose (dim - 1) (level - 1) * weightB level) := by
  by_cases hEmptyA : famA = ∅
  · simp [hEmptyA, weightedSum]
  by_cases hEmptyB : famB = ∅
  · simp [hEmptyB, weightedSum]
  have hNoEmptyA : ∅ ∉ famA :=
    not_empty_mem_of_crossIntersecting hCross (Finset.nonempty_iff_ne_empty.mpr hEmptyB)
  have hNoEmptyB : ∅ ∉ famB :=
    not_empty_mem_of_crossIntersecting (crossIntersecting_symm hCross)
      (Finset.nonempty_iff_ne_empty.mpr hEmptyA)
  set star := (Finset.univ : Finset (Finset (Fin dim))).filter (⟨0, hDim⟩ ∈ ·)
  have hNoEmptyStar : ∅ ∉ star := by simp [star]
  have hStarFilter : ∀ bound : ℕ,
      star.filter (fun setA => setA.card ≤ bound) =
        (boundedFamily dim bound).filter (⟨0, hDim⟩ ∈ ·) := by
    intro bound
    ext setA
    simp only [star, boundedFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [weightedSum_eq_abel_sum hAntiA hNoEmptyA, weightedSum_eq_abel_sum hAntiB hNoEmptyB,
    ← weightedSum_star_eq_sum_choose hDim weightA, ← weightedSum_star_eq_sum_choose hDim weightB,
    weightedSum_eq_abel_sum hAntiA hNoEmptyStar, weightedSum_eq_abel_sum hAntiB hNoEmptyStar]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun boundA _ => Finset.sum_le_sum fun boundB _ => ?_
  have hBorg := borg_bounded_card hDim
    (famA := famA.filter (fun setA => setA.card ≤ boundA))
    (famB := famB.filter (fun setB => setB.card ≤ boundB))
    (fun setA hA => (Finset.mem_filter.mp hA).2)
    (fun setB hB => (Finset.mem_filter.mp hB).2)
    (crossIntersecting_mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hCross)
  rw [← card_star_boundedFamily hDim, ← card_star_boundedFamily hDim,
    ← hStarFilter boundA, ← hStarFilter boundB] at hBorg
  calc
    weightDiff weightA dim boundA * (famA.filter (fun setA => setA.card ≤ boundA)).card *
        (weightDiff weightB dim boundB * (famB.filter (fun setB => setB.card ≤ boundB)).card)
        = (weightDiff weightA dim boundA * weightDiff weightB dim boundB) *
            ((famA.filter (fun setA => setA.card ≤ boundA)).card *
              (famB.filter (fun setB => setB.card ≤ boundB)).card) := by ring
    _ ≤ (weightDiff weightA dim boundA * weightDiff weightB dim boundB) *
          ((star.filter (fun setA => setA.card ≤ boundA)).card *
            (star.filter (fun setB => setB.card ≤ boundB)).card) :=
          Nat.mul_le_mul_left _ hBorg
    _ = weightDiff weightA dim boundA * (star.filter (fun setA => setA.card ≤ boundA)).card *
          (weightDiff weightB dim boundB * (star.filter (fun setB => setB.card ≤ boundB)).card) := by
          ring

def prefixCount {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) : ℕ :=
  (setA.filter (fun coord => coord.val < len)).card

theorem prefixCount_succ {dim : ℕ} (setA : Finset (Fin dim)) {len : ℕ} (hLt : len < dim) :
    prefixCount setA (len + 1) =
      prefixCount setA len + if (⟨len, hLt⟩ : Fin dim) ∈ setA then 1 else 0 := by
  unfold prefixCount
  by_cases hMem : (⟨len, hLt⟩ : Fin dim) ∈ setA
  · rw [if_pos hMem]
    have hEq :
        setA.filter (fun coord => coord.val < len + 1) =
          insert ⟨len, hLt⟩ (setA.filter (fun coord => coord.val < len)) := by
      ext coord
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hC, hCLt⟩
        by_cases hCEq : coord.val = len
        · exact Or.inl (Fin.ext hCEq)
        · exact Or.inr ⟨hC, by omega⟩
      · rintro (rfl | ⟨hC, hCLt⟩)
        · exact ⟨hMem, Nat.lt_succ_self len⟩
        · exact ⟨hC, Nat.lt_succ_of_lt hCLt⟩
    have hNot : (⟨len, hLt⟩ : Fin dim) ∉ setA.filter (fun coord => coord.val < len) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hNot, add_comm]
  · rw [if_neg hMem, add_zero]
    congr 1
    ext coord
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, hCLt⟩
      refine ⟨hC, ?_⟩
      by_contra hGe
      have hEq : coord = ⟨len, hLt⟩ := Fin.ext (by show coord.val = len; omega)
      exact hMem (hEq ▸ hC)
    · rintro ⟨hC, hCLt⟩
      exact ⟨hC, Nat.lt_succ_of_lt hCLt⟩

theorem mem_of_isLeftShifted_of_prefixCount_le {dim : ℕ} {fam : Finset (Finset (Fin dim))}
    (hShift : IsLeftShifted fam) {setA setB : Finset (Fin dim)}
    (hA : setA ∈ fam) (hCard : setB.card = setA.card)
    (hDom : ∀ len ≤ dim, prefixCount setA len ≤ prefixCount setB len) :
    setB ∈ fam := by
  have hInd :
      ∀ diffCard : ℕ,
        ∀ workSet : Finset (Fin dim),
          (workSet \ setB).card = diffCard →
          workSet ∈ fam → setB.card = workSet.card →
          (∀ len ≤ dim, prefixCount workSet len ≤ prefixCount setB len) →
          setB ∈ fam := by
    intro diffCard
    induction diffCard with
    | zero =>
        intro workSet hDiffEmpty hWork hC _
        have hSub : workSet ⊆ setB :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hDiffEmpty)
        have hEq : workSet = setB := Finset.eq_of_subset_of_card_le hSub hC.le
        exact hEq ▸ hWork
    | succ diffCard ih =>
        intro workSet hDiffSucc hWork hC hD
        have hDiffNonempty : (workSet \ setB).Nonempty := Finset.card_pos.mp (by omega)
        set hi := (workSet \ setB).min' hDiffNonempty
        have hHiMem : hi ∈ workSet \ setB := Finset.min'_mem _ hDiffNonempty
        have hHiInWork : hi ∈ workSet := (Finset.mem_sdiff.mp hHiMem).1
        have hHiNotB : hi ∉ setB := (Finset.mem_sdiff.mp hHiMem).2
        have hHiMin : ∀ coord ∈ workSet \ setB, hi ≤ coord := fun coord hM => Finset.min'_le _ coord hM
        
        set leftCands := (setB \ workSet).filter (· < hi)
        have hLeftNonempty : leftCands.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          have hPrefixSub :
              setB.filter (fun coord => coord.val < hi.val + 1) ⊆
                workSet.filter (fun coord => coord.val < hi.val + 1) := by
            intro coord hCoord
            rcases Finset.mem_filter.mp hCoord with ⟨hCB, hCLt⟩
            refine Finset.mem_filter.mpr ⟨?_, hCLt⟩
            by_contra hNotWork
            have hNeHi : coord ≠ hi := fun hEq => hHiNotB (hEq ▸ hCB)
            have hLtHi : coord < hi := lt_of_le_of_ne (by show coord.val ≤ hi.val; omega) hNeHi
            have hInLeft : coord ∈ leftCands :=
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hCB, hNotWork⟩, hLtHi⟩
            rw [hEmpty] at hInLeft
            exact Finset.notMem_empty coord hInLeft
          have hHiNotBPref : hi ∉ setB.filter (fun coord => coord.val < hi.val + 1) :=
            fun hIn => hHiNotB (Finset.mem_filter.mp hIn).1
          have hHiInWorkPref : hi ∈ workSet.filter (fun coord => coord.val < hi.val + 1) :=
            Finset.mem_filter.mpr ⟨hHiInWork, Nat.lt_succ_self _⟩
          have hStrict :
              prefixCount setB (hi.val + 1) < prefixCount workSet (hi.val + 1) :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPrefixSub, fun hEq =>
              hHiNotBPref (hEq ▸ hHiInWorkPref)⟩)
          have hLe := hD (hi.val + 1) hi.isLt
          omega
        set lo := leftCands.max' hLeftNonempty
        have hLoMem : lo ∈ leftCands := Finset.max'_mem _ hLeftNonempty
        have hLoInB : lo ∈ setB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hLoMem).1).1
        have hLoNotWork : lo ∉ workSet := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hLoMem).1).2
        have hLoLtHi : lo < hi := (Finset.mem_filter.mp hLoMem).2
        have hLoMax : ∀ coord ∈ leftCands, coord ≤ lo := fun coord hM => Finset.le_max' _ coord hM
        set shiftedSet := shiftSet lo hi workSet
        have hShiftedEq : shiftedSet = insert lo (workSet.erase hi) := by
          unfold shiftedSet shiftSet
          rw [if_pos ⟨hHiInWork, hLoNotWork⟩]
        have hShiftedInFam : shiftedSet ∈ fam :=
          (isLeftShifted_iff fam).mp hShift lo hi hLoLtHi workSet hWork
        have hShiftedCard : setB.card = shiftedSet.card := by
          rw [hC, shiftSet_card]
        have hShiftedDiffEq : shiftedSet \ setB = (workSet \ setB).erase hi := by
          ext coord
          simp only [hShiftedEq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hNeHi, hInWork⟩, hNotB⟩
            · exact absurd hLoInB hNotB
            · exact ⟨hNeHi, hInWork, hNotB⟩
          · rintro ⟨hNeHi, hInWork, hNotB⟩
            exact ⟨Or.inr ⟨hNeHi, hInWork⟩, hNotB⟩
        have hShiftedDiffCard : (shiftedSet \ setB).card = diffCard := by
          rw [hShiftedDiffEq, Finset.card_erase_of_mem hHiMem, hDiffSucc]
          omega
        
        have hShiftedDom : ∀ len ≤ dim, prefixCount shiftedSet len ≤ prefixCount setB len := by
          intro len hLen
          by_cases hLenLo : len ≤ lo.val
          · have hEqPref :
                shiftedSet.filter (fun coord => coord.val < len) =
                  workSet.filter (fun coord => coord.val < len) := by
              ext coord
              simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
              have hLoVal : lo.val < hi.val := hLoLtHi
              constructor
              · rintro ⟨rfl | ⟨_, hInWork⟩, hCLt⟩
                · omega
                · exact ⟨hInWork, hCLt⟩
              · rintro ⟨hInWork, hCLt⟩
                exact ⟨Or.inr ⟨fun hEq => by omega, hInWork⟩, hCLt⟩
            have hP : prefixCount shiftedSet len = prefixCount workSet len := by
              unfold prefixCount; rw [hEqPref]
            rw [hP]
            exact hD len hLen
          · by_cases hLenHi : hi.val < len
            · have hEqCard : prefixCount shiftedSet len = prefixCount workSet len := by
                have hHiPref : hi ∈ workSet.filter (fun coord => coord.val < len) :=
                  Finset.mem_filter.mpr ⟨hHiInWork, hLenHi⟩
                have hLoNotPref : lo ∉ (workSet.filter (fun coord => coord.val < len)).erase hi :=
                  fun hIn => hLoNotWork (Finset.mem_filter.mp (Finset.mem_of_mem_erase hIn)).1
                have hEqSet :
                    shiftedSet.filter (fun coord => coord.val < len) =
                      insert lo ((workSet.filter (fun coord => coord.val < len)).erase hi) := by
                  ext coord
                  simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  have hLoVal : lo.val < hi.val := hLoLtHi
                  constructor
                  · rintro ⟨rfl | ⟨hNeHi, hInWork⟩, hCLt⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hNeHi, hInWork, hCLt⟩
                  · rintro (rfl | ⟨hNeHi, hInWork, hCLt⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr ⟨hNeHi, hInWork⟩, hCLt⟩
                unfold prefixCount
                rw [hEqSet, Finset.card_insert_of_notMem hLoNotPref,
                  Finset.card_erase_add_one hHiPref]
              rw [hEqCard]
              exact hD len hLen
            · 
              have hAgreeBetween :
                  ∀ coord : Fin dim, lo.val < coord.val → coord.val < len →
                    (coord ∈ workSet ↔ coord ∈ setB) := by
                intro coord hGtLo hLtLen
                have hLtHi : coord < hi := by show coord.val < hi.val; omega
                constructor
                · intro hInWork
                  by_contra hNotB
                  have hLeMin := hHiMin coord (Finset.mem_sdiff.mpr ⟨hInWork, hNotB⟩)
                  exact not_lt_of_ge hLeMin hLtHi
                · intro hInB
                  by_contra hNotWork
                  have hLeMax := hLoMax coord
                    (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hInB, hNotWork⟩, hLtHi⟩)
                  have hValLe : coord.val ≤ lo.val := hLeMax
                  omega

              have hShiftedInc : prefixCount shiftedSet len = prefixCount workSet len + 1 := by
                have hLoNotPref : lo ∉ workSet.filter (fun coord => coord.val < len) :=
                  fun hIn => hLoNotWork (Finset.mem_filter.mp hIn).1
                have hEqSet :
                    shiftedSet.filter (fun coord => coord.val < len) =
                      insert lo (workSet.filter (fun coord => coord.val < len)) := by
                  ext coord
                  simp only [hShiftedEq, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro ⟨rfl | ⟨_, hInWork⟩, hCLt⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hInWork, hCLt⟩
                  · rintro (rfl | ⟨hInWork, hCLt⟩)
                    · exact ⟨Or.inl rfl, by omega⟩
                    · exact ⟨Or.inr ⟨fun hEq => by subst hEq; omega, hInWork⟩, hCLt⟩
                unfold prefixCount
                rw [hEqSet, Finset.card_insert_of_notMem hLoNotPref]
              have hGapBound :
                  ∀ top : ℕ, lo.val + 1 ≤ top → top ≤ len →
                    prefixCount workSet top + 1 ≤ prefixCount setB top := by
                intro top hLoLe hTopLe
                have hIndTop :
                    ∀ extra : ℕ, lo.val + 1 + extra = top →
                      prefixCount workSet top + 1 ≤ prefixCount setB top := by
                  intro extra
                  induction extra generalizing top with
                  | zero =>
                      intro hEq
                      have hTopEq : top = lo.val + 1 := by omega
                      rw [hTopEq, prefixCount_succ workSet lo.isLt,
                        prefixCount_succ setB lo.isLt, if_neg hLoNotWork, if_pos hLoInB]
                      have hBaseLe := hD lo.val (le_of_lt lo.isLt)
                      omega
                  | succ extra ihE =>
                      intro hEq
                      have hPredLtDim : lo.val + 1 + extra < dim := by omega
                      have hTopEq : top = (lo.val + 1 + extra) + 1 := by omega
                      rw [hTopEq, prefixCount_succ workSet hPredLtDim,
                        prefixCount_succ setB hPredLtDim]
                      have hIff := hAgreeBetween ⟨lo.val + 1 + extra, hPredLtDim⟩ (by dsimp; omega)
                        (by dsimp; omega)
                      have hPredBound := ihE (lo.val + 1 + extra) (by omega) (by omega) rfl
                      by_cases hIn : (⟨lo.val + 1 + extra, hPredLtDim⟩ : Fin dim) ∈ workSet
                      · rw [if_pos hIn, if_pos (hIff.mp hIn)]
                        omega
                      · rw [if_neg hIn, if_neg (fun hB => hIn (hIff.mpr hB))]
                        omega
                exact hIndTop (top - (lo.val + 1)) (by omega)
              rw [hShiftedInc]
              exact hGapBound len (by omega) le_rfl
        exact ih shiftedSet hShiftedDiffCard hShiftedInFam hShiftedCard hShiftedDom
  exact hInd (setA \ setB).card setA rfl hA hCard hDom

def smallestSubset {dim : ℕ} (ground : Finset (Fin dim)) (count : ℕ) : Finset (Fin dim) :=
  ((ground.sort (· ≤ ·)).take count).toFinset

theorem smallestSubset_subset {dim : ℕ} (ground : Finset (Fin dim)) (count : ℕ) :
    smallestSubset ground count ⊆ ground := by
  intro coord hMem
  unfold smallestSubset at hMem
  rw [List.mem_toFinset] at hMem
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hMem)

theorem smallestSubset_card {dim : ℕ} {ground : Finset (Fin dim)} {count : ℕ}
    (hLe : count ≤ ground.card) :
    (smallestSubset ground count).card = count := by
  unfold smallestSubset
  have hNodup : ((ground.sort (· ≤ ·)).take count).Nodup :=
    (Finset.sort_nodup (r := (· ≤ ·)) ground).take
  rw [List.toFinset_card_of_nodup hNodup, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hLe

theorem prefixCount_smallestSubset_ge {dim : ℕ} {ground : Finset (Fin dim)} {count : ℕ}
    (hLe : count ≤ ground.card) (len : ℕ) :
    min count (prefixCount ground len) ≤ prefixCount (smallestSubset ground count) len := by
  set chosen := smallestSubset ground count
  by_cases hAllIn : ground.filter (fun coord => coord.val < len) ⊆ chosen
  · have hLePref : prefixCount ground len ≤ prefixCount chosen len := by
      refine Finset.card_le_card ?_
      intro coord hMem
      exact Finset.mem_filter.mpr ⟨hAllIn hMem, (Finset.mem_filter.mp hMem).2⟩
    exact (Nat.min_le_right _ _).trans hLePref
  · 
    
    have hExistsMiss : ∃ miss ∈ ground, miss.val < len ∧ miss ∉ chosen := by
      by_contra hNone
      push Not at hNone
      apply hAllIn
      intro coord hMem
      exact hNone coord (Finset.mem_filter.mp hMem).1 (Finset.mem_filter.mp hMem).2
    obtain ⟨miss, hMissGround, hMissLt, hMissNot⟩ := hExistsMiss
    have hChosenLt : ∀ coord ∈ chosen, coord.val < len := by
      intro coord hCoord
      have hSorted := Finset.pairwise_sort ground (· ≤ ·)
      set sorted := ground.sort (· ≤ ·)
      have hCoordTake : coord ∈ sorted.take count := List.mem_toFinset.mp hCoord
      have hMissInSorted : miss ∈ sorted := (Finset.mem_sort (r := (· ≤ ·))).mpr hMissGround
      have hMissNotTake : miss ∉ sorted.take count := fun h => hMissNot (List.mem_toFinset.mpr h)
      have hAppend : sorted.take count ++ sorted.drop count = sorted := List.take_append_drop count sorted
      have hMissDrop : miss ∈ sorted.drop count := by
        rw [← hAppend] at hMissInSorted
        rcases List.mem_append.mp hMissInSorted with hInT | hInD
        · exact absurd hInT hMissNotTake
        · exact hInD
      rw [← hAppend] at hSorted
      have hCoordLeMiss : coord ≤ miss :=
        (List.pairwise_append.mp hSorted).2.2 coord hCoordTake miss hMissDrop
      exact lt_of_le_of_lt hCoordLeMiss hMissLt
    have hFilterEq : chosen.filter (fun coord => coord.val < len) = chosen :=
      Finset.filter_true_of_mem hChosenLt
    have hCardEq : prefixCount chosen len = count := by
      unfold prefixCount
      rw [hFilterEq, smallestSubset_card hLe]
    rw [hCardEq]
    exact Nat.min_le_left _ _

theorem exists_balanced_prefix_of_not_mem_origin {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    {setA : Finset (Fin dim)} (hA : setA ∈ fam) (hNotOrig : (⟨0, hDim⟩ : Fin dim) ∉ setA) :
    ∃ len ∈ Finset.Icc 2 dim, 2 * prefixCount setA len = len := by
  by_contra hNone
  have hStrict : ∀ len : ℕ, 1 ≤ len → len ≤ dim → 2 * prefixCount setA len < len := by
    intro len hGe hLe
    induction len with
    | zero => omega
    | succ subLen ih =>
        by_cases hSubEmpty : subLen = 0
        · subst hSubEmpty
          have hEmpty : prefixCount setA 1 = 0 := by
            unfold prefixCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro coord hC hLt
            have hEq : coord = ⟨0, hDim⟩ := Fin.ext (by show coord.val = 0; omega)
            exact hNotOrig (hEq ▸ hC)
          change 2 * prefixCount setA 1 < 1
          omega
        · have hSubPred := ih (by omega) (by omega)
          have hAdd := prefixCount_succ setA (len := subLen) (by omega)
          have hLeSucc : 2 * prefixCount setA (subLen + 1) ≤ subLen + 1 := by
            split_ifs at hAdd <;> omega
          have hNe : 2 * prefixCount setA (subLen + 1) ≠ subLen + 1 := by
            intro hEq
            exact hNone ⟨subLen + 1, Finset.mem_Icc.mpr ⟨by omega, hLe⟩, hEq⟩
          omega
  
  have hComplPref : ∀ len ≤ dim, prefixCount setA len + prefixCount setAᶜ len = len := by
    intro len hLen
    have hDisj :
        Disjoint (setA.filter (fun coord => coord.val < len))
          (setAᶜ.filter (fun coord => coord.val < len)) :=
      Finset.disjoint_filter_filter disjoint_compl_right
    have hUnion :
        setA.filter (fun coord => coord.val < len) ∪
          setAᶜ.filter (fun coord => coord.val < len) =
        Finset.univ.filter (fun coord : Fin dim => coord.val < len) := by
      ext coord
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    have hUnivCard : (Finset.univ.filter (fun coord : Fin dim => coord.val < len)).card = len := by
      have hBij :
          (Finset.univ.filter (fun coord : Fin dim => coord.val < len)).card =
            (Finset.range len).card := by
        refine Finset.card_bij (fun coord _ => coord.val) ?_ ?_ ?_
        · intro coord hC
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hC).2
        · intro left _ right _ hEq
          exact Fin.ext hEq
        · intro idx hIdx
          have hLt : idx < len := Finset.mem_range.mp hIdx
          exact ⟨⟨idx, lt_of_lt_of_le hLt hLen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩, rfl⟩
      rw [hBij, Finset.card_range]
    unfold prefixCount
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, hUnivCard]
  have hPrefDimA : prefixCount setA dim = setA.card := by
    unfold prefixCount
    rw [Finset.filter_true_of_mem (fun coord _ => coord.isLt)]
  have hPrefDimC : prefixCount setAᶜ dim = setAᶜ.card := by
    unfold prefixCount
    rw [Finset.filter_true_of_mem (fun coord _ => coord.isLt)]
  have hCardLeCompl : setA.card ≤ setAᶜ.card := by
    have hS := hStrict dim hDim le_rfl
    have hSum := hComplPref dim le_rfl
    omega
  set disjSet := smallestSubset setAᶜ setA.card
  have hDisjSub : disjSet ⊆ setAᶜ := smallestSubset_subset setAᶜ setA.card
  have hDisjCard : disjSet.card = setA.card := smallestSubset_card hCardLeCompl
  have hDom : ∀ len ≤ dim, prefixCount setA len ≤ prefixCount disjSet len := by
    intro len hLen
    have hMin := prefixCount_smallestSubset_ge hCardLeCompl len
    have hAValLeCard : prefixCount setA len ≤ setA.card := Finset.card_filter_le _ _
    have hAValLeCompl : prefixCount setA len ≤ prefixCount setAᶜ len := by
      by_cases hLenEmpty : len = 0
      · subst hLenEmpty
        simp [prefixCount]
      · have hS := hStrict len (by omega) hLen
        have hSum := hComplPref len hLen
        omega
    exact (le_min hAValLeCard hAValLeCompl).trans hMin
  have hDisjInFam : disjSet ∈ fam :=
    mem_of_isLeftShifted_of_prefixCount_le hShift hA hDisjCard hDom
  obtain ⟨coord, hCoord⟩ := hInter setA hA disjSet hDisjInFam
  rcases Finset.mem_inter.mp hCoord with ⟨hInA, hInD⟩
  exact Finset.mem_compl.mp (hDisjSub hInD) hInA

def reflectPrefix {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) : Finset (Fin dim) :=
  (Finset.univ.filter (fun coord => coord.val < len) \ setA) ∪
    setA.filter (fun coord => len ≤ coord.val)

theorem reflectPrefix_involutive {dim : ℕ} (setA : Finset (Fin dim)) (len : ℕ) :
    reflectPrefix (reflectPrefix setA len) len = setA := by
  ext coord
  simp only [reflectPrefix, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hLt : coord.val < len
  · have hNotGe : ¬ len ≤ coord.val := by omega
    simp [hLt, hNotGe]
  · have hGe : len ≤ coord.val := by omega
    simp [hLt, hGe]

theorem prefixCount_reflectPrefix_of_le {dim : ℕ} (setA : Finset (Fin dim)) {len cut : ℕ}
    (hCut : cut ≤ len) (hLen : len ≤ dim) :
    prefixCount (reflectPrefix setA len) cut + prefixCount setA cut = cut := by
  have hFilterEq :
      (reflectPrefix setA len).filter (fun coord => coord.val < cut) =
        Finset.univ.filter (fun coord : Fin dim => coord.val < cut) \
          setA.filter (fun coord => coord.val < cut) := by
    ext coord
    simp only [reflectPrefix, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hNotA⟩ | ⟨_, hGe⟩, hLtCut⟩
      · exact ⟨hLtCut, fun h => hNotA h.1⟩
      · omega
    · rintro ⟨hLtCut, hNot⟩
      exact ⟨Or.inl ⟨by omega, fun hIn => hNot ⟨hIn, hLtCut⟩⟩, hLtCut⟩
  have hSub :
      setA.filter (fun coord => coord.val < cut) ⊆
        Finset.univ.filter (fun coord : Fin dim => coord.val < cut) := by
    intro coord hMem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hMem).2⟩
  have hUnivCard : (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card = cut := by
    have hBij :
        (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card =
          (Finset.range cut).card := by
      refine Finset.card_bij (fun coord _ => coord.val) ?_ ?_ ?_
      · intro coord hC
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hC).2
      · intro left _ right _ hEq
        exact Fin.ext hEq
      · intro idx hIdx
        have hLt : idx < cut := Finset.mem_range.mp hIdx
        exact ⟨⟨idx, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩, rfl⟩
    rw [hBij, Finset.card_range]
  unfold prefixCount
  rw [hFilterEq, Finset.card_sdiff_of_subset hSub, hUnivCard]
  have hLe : (setA.filter (fun coord => coord.val < cut)).card ≤ cut := by
    have hCardSub :
        (setA.filter (fun coord => coord.val < cut)).card ≤
          (Finset.univ.filter (fun coord : Fin dim => coord.val < cut)).card :=
      Finset.card_le_card hSub
    rwa [hUnivCard] at hCardSub
  omega

theorem prefixCount_reflectPrefix_of_ge {dim : ℕ} (setA : Finset (Fin dim)) {len cut : ℕ}
    (hGe : len ≤ cut) (hLen : len ≤ dim) (hBal : 2 * prefixCount setA len = len) :
    prefixCount (reflectPrefix setA len) cut = prefixCount setA cut := by
  have hSplitA :
      setA.filter (fun coord => coord.val < cut) =
        setA.filter (fun coord => coord.val < len) ∪
          setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut) := by
    ext coord
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hA, hLt⟩
      by_cases hL : coord.val < len
      · exact Or.inl ⟨hA, hL⟩
      · exact Or.inr ⟨hA, by omega, hLt⟩
    · rintro (⟨hA, hL⟩ | ⟨hA, _, hLt⟩)
      · exact ⟨hA, by omega⟩
      · exact ⟨hA, hLt⟩
  have hSplitR :
      (reflectPrefix setA len).filter (fun coord => coord.val < cut) =
        (reflectPrefix setA len).filter (fun coord => coord.val < len) ∪
          setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut) := by
    ext coord
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hR, hLt⟩
      by_cases hL : coord.val < len
      · exact Or.inl ⟨hR, hL⟩
      · rcases Finset.mem_union.mp hR with hPre | hTail
        · exact absurd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hPre).1).2 hL
        · exact Or.inr ⟨(Finset.mem_filter.mp hTail).1, by omega, hLt⟩
    · rintro (⟨hR, hL⟩ | ⟨hA, hGeL, hLt⟩)
      · exact ⟨hR, by omega⟩
      · exact ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hGeL⟩), hLt⟩
  have hDisjA :
      Disjoint (setA.filter (fun coord => coord.val < len))
        (setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut)) := by
    refine Finset.disjoint_left.mpr ?_
    intro coord hL hR
    have hLt := (Finset.mem_filter.mp hL).2
    have hGeL := (Finset.mem_filter.mp hR).2.1
    omega
  have hDisjR :
      Disjoint ((reflectPrefix setA len).filter (fun coord => coord.val < len))
        (setA.filter (fun coord => len ≤ coord.val ∧ coord.val < cut)) := by
    refine Finset.disjoint_left.mpr ?_
    intro coord hL hR
    have hLt := (Finset.mem_filter.mp hL).2
    have hGeL := (Finset.mem_filter.mp hR).2.1
    omega
  have hAtLen := prefixCount_reflectPrefix_of_le setA le_rfl hLen
  unfold prefixCount at hAtLen hBal ⊢
  rw [hSplitR, Finset.card_union_of_disjoint hDisjR, hSplitA, Finset.card_union_of_disjoint hDisjA]
  omega

def balTimes {dim : ℕ} (setA : Finset (Fin dim)) : Finset ℕ :=
  (Finset.Icc 2 dim).filter (fun len => 2 * prefixCount setA len = len)

def reflectTime {dim : ℕ} (setA : Finset (Fin dim)) : ℕ :=
  if hNe : (balTimes setA).Nonempty then (balTimes setA).min' hNe else 0

def franklReflect {dim : ℕ} (setA : Finset (Fin dim)) : Finset (Fin dim) :=
  reflectPrefix setA (reflectTime setA)

theorem frankl_reflection_level_le {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    (level : ℕ) :
    (fam.filter (fun setA => setA.card = level ∧ (⟨0, hDim⟩ : Fin dim) ∉ setA)).card ≤
      (fam.filter (fun setA => setA.card = level ∧ (⟨0, hDim⟩ : Fin dim) ∈ setA)).card := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hTimeSpec :
      ∀ setA ∈ fam, origin ∉ setA →
        2 ≤ reflectTime setA ∧ reflectTime setA ≤ dim ∧
        2 * prefixCount setA (reflectTime setA) = reflectTime setA ∧
        ∀ cut : ℕ, 1 ≤ cut → cut < reflectTime setA → 2 * prefixCount setA cut < cut := by
    intro setA hA hNotOrig
    obtain ⟨len, hLenIcc, hBal⟩ :=
      exists_balanced_prefix_of_not_mem_origin hDim hInter hShift hA hNotOrig
    have hNonempty : (balTimes setA).Nonempty := ⟨len, Finset.mem_filter.mpr ⟨hLenIcc, hBal⟩⟩
    have hEqMin : reflectTime setA = (balTimes setA).min' hNonempty := dif_pos hNonempty
    have hMinMem := Finset.min'_mem (balTimes setA) hNonempty
    rw [← hEqMin] at hMinMem
    rcases Finset.mem_filter.mp hMinMem with ⟨hIcc, hBalMin⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨hGe, hLe⟩
    refine ⟨hGe, hLe, hBalMin, ?_⟩
    intro cut hCutGe hCutLt
    induction cut with
    | zero => omega
    | succ subCut ih =>
        by_cases hSubEmpty : subCut = 0
        · subst hSubEmpty
          have hEmpty : prefixCount setA 1 = 0 := by
            unfold prefixCount
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro coord hC hLt
            have hEq : coord = origin := Fin.ext (by show coord.val = 0; omega)
            exact hNotOrig (hEq ▸ hC)
          change 2 * prefixCount setA 1 < 1
          omega
        · have hPred := ih (by omega) (by omega)
          have hAdd := prefixCount_succ setA (len := subCut) (by omega)
          have hLeSucc : 2 * prefixCount setA (subCut + 1) ≤ subCut + 1 := by
            split_ifs at hAdd <;> omega
          have hNe : 2 * prefixCount setA (subCut + 1) ≠ subCut + 1 := by
            intro hEq
            have hInBal : subCut + 1 ∈ balTimes setA :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEq⟩
            have hMinLe : reflectTime setA ≤ subCut + 1 := by
              rw [hEqMin]
              exact Finset.min'_le _ _ hInBal
            omega
          omega
  have hPhiTime :
      ∀ setA ∈ fam, origin ∉ setA → reflectTime (franklReflect setA) = reflectTime setA := by
    intro setA hA hNotOrig
    obtain ⟨hGe, hLe, hBal, hStrictBefore⟩ := hTimeSpec setA hA hNotOrig
    set len := reflectTime setA
    have hPhiDef : franklReflect setA = reflectPrefix setA len := rfl
    have hBalPhi : 2 * prefixCount (franklReflect setA) len = len := by
      have hSum := prefixCount_reflectPrefix_of_le setA (len := len) (cut := len) le_rfl hLe
      rw [hPhiDef]
      omega
    have hLenInBal : len ∈ balTimes (franklReflect setA) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hGe, hLe⟩, hBalPhi⟩
    have hNonemptyPhi : (balTimes (franklReflect setA)).Nonempty := ⟨len, hLenInBal⟩
    have hEqMinPhi : reflectTime (franklReflect setA) =
        (balTimes (franklReflect setA)).min' hNonemptyPhi := dif_pos hNonemptyPhi
    rw [hEqMinPhi]
    refine le_antisymm (Finset.min'_le (balTimes (franklReflect setA)) len hLenInBal) ?_
    set minPhi := (balTimes (franklReflect setA)).min' hNonemptyPhi
    have hMinPhiMem := Finset.min'_mem (balTimes (franklReflect setA)) hNonemptyPhi
    rcases Finset.mem_filter.mp hMinPhiMem with ⟨hMinIcc, hMinBal⟩
    rcases Finset.mem_Icc.mp hMinIcc with ⟨hMinGe, _⟩
    change 2 * prefixCount (franklReflect setA) minPhi = minPhi at hMinBal
    change 2 ≤ minPhi at hMinGe
    by_contra hLt
    push Not at hLt
    have hSum := prefixCount_reflectPrefix_of_le setA (len := len) (cut := minPhi) hLt.le hLe
    rw [← hPhiDef] at hSum
    have hStrict := hStrictBefore minPhi (by omega) hLt
    omega
  refine Finset.card_le_card_of_injOn franklReflect ?_ ?_
  · intro setA hA
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAFam, hACard, hNotOrig⟩
    obtain ⟨hGe, hLe, hBal, hStrictBefore⟩ := hTimeSpec setA hAFam hNotOrig
    set len := reflectTime setA
    have hPhiDef : franklReflect setA = reflectPrefix setA len := rfl
    have hPhiCard : (franklReflect setA).card = setA.card := by
      have hAtDim := prefixCount_reflectPrefix_of_ge setA (len := len) (cut := dim) hLe hLe hBal
      rw [← hPhiDef] at hAtDim
      unfold prefixCount at hAtDim
      simpa [Finset.filter_true_of_mem (fun coord : Fin dim => fun _ => coord.isLt)] using hAtDim
    have hPhiOrig : origin ∈ franklReflect setA := by
      rw [hPhiDef]
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp [origin]; omega⟩, hNotOrig⟩)
    have hDom : ∀ cut ≤ dim, prefixCount setA cut ≤ prefixCount (franklReflect setA) cut := by
      intro cut hCut
      rw [hPhiDef]
      by_cases hCutEmpty : cut = 0
      · subst hCutEmpty
        simp [prefixCount]
      · by_cases hCutLt : cut < len
        · have hStrict := hStrictBefore cut (by omega) hCutLt
          have hSum := prefixCount_reflectPrefix_of_le setA hCutLt.le hLe
          omega
        · have hGeCut : len ≤ cut := by omega
          rw [prefixCount_reflectPrefix_of_ge setA hGeCut hLe hBal]
    have hPhiInFam : franklReflect setA ∈ fam :=
      mem_of_isLeftShifted_of_prefixCount_le hShift hAFam hPhiCard hDom
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hPhiInFam, hPhiCard.trans hACard, hPhiOrig⟩)
  · intro setA hA setB hB hEq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hA) with ⟨hAFam, _, hANotOrig⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hB) with ⟨hBFam, _, hBNotOrig⟩
    have hSameTime : reflectTime setA = reflectTime setB := by
      rw [← hPhiTime setA hAFam hANotOrig, ← hPhiTime setB hBFam hBNotOrig, hEq]
    have hInv :
        reflectPrefix (franklReflect setA) (reflectTime setA) =
          reflectPrefix (franklReflect setB) (reflectTime setB) := by
      rw [hEq, hSameTime]
    simpa [franklReflect, reflectPrefix_involutive] using hInv

theorem frankl_reflection_weighted {dim : ℕ} (hDim : 1 ≤ dim)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam) (hShift : IsLeftShifted fam)
    (weight : ℕ → ℕ) :
    weightedSum weight fam ≤ 2 * weightedDeg weight fam ⟨0, hDim⟩ := by
  set origin : Fin dim := ⟨0, hDim⟩
  have hSplit :
      weightedSum weight fam =
        weightedSum weight (fam.filter (origin ∈ ·)) +
          weightedSum weight (fam.filter (origin ∉ ·)) := by
    unfold weightedSum
    exact (Finset.sum_filter_add_sum_filter_not fam (origin ∈ ·) (fun setA => weight setA.card)).symm
  have hByLevel :
      ∀ subFam : Finset (Finset (Fin dim)),
        weightedSum weight subFam =
          ∑ level ∈ Finset.range (dim + 1),
            (subFam.filter (fun setA => setA.card = level)).card * weight level := by
    intro subFam
    have hPart :
        subFam = (Finset.range (dim + 1)).biUnion (fun level =>
          subFam.filter (fun setA => setA.card = level)) := by
      ext setA
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hA
        have hLe : setA.card ≤ dim := by simpa [Fintype.card_fin] using Finset.card_le_univ setA
        exact ⟨setA.card, by omega, hA, rfl⟩
      · rintro ⟨_, _, hA, _⟩
        exact hA
    unfold weightedSum
    conv_lhs => rw [hPart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun level _ => ?_
      have hC : ∑ setA ∈ subFam.filter (fun setA => setA.card = level), weight setA.card =
          ∑ _setA ∈ subFam.filter (fun setA => setA.card = level), weight level :=
        Finset.sum_congr rfl fun setA hA => by rw [(Finset.mem_filter.mp hA).2]
      rw [hC, Finset.sum_const_nat (fun _ _ => rfl)]
    · intro levelA _ levelB _ hNe
      refine Finset.disjoint_left.mpr ?_
      intro setA hA hB
      exact hNe ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
  have hAvoidLeStar :
      weightedSum weight (fam.filter (origin ∉ ·)) ≤
        weightedSum weight (fam.filter (origin ∈ ·)) := by
    rw [hByLevel, hByLevel]
    refine Finset.sum_le_sum fun level _ => ?_
    refine Nat.mul_le_mul_right _ ?_
    have hEqOut :
        (fam.filter (origin ∉ ·)).filter (fun setA => setA.card = level) =
          fam.filter (fun setA => setA.card = level ∧ origin ∉ setA) := by
      ext setA
      simp only [Finset.mem_filter]
      tauto
    have hEqIn :
        (fam.filter (origin ∈ ·)).filter (fun setA => setA.card = level) =
          fam.filter (fun setA => setA.card = level ∧ origin ∈ setA) := by
      ext setA
      simp only [Finset.mem_filter]
      tauto
    rw [hEqOut, hEqIn]
    exact frankl_reflection_level_le hDim hInter hShift level
  unfold weightedDeg
  omega

theorem leftShift_degree_or_total_lt {dim : ℕ} (hDim : 1 ≤ dim) (weight : ℕ → ℕ) (thresh : ℕ)
    {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (hDegLt : ∀ coord : Fin dim, weightedDeg weight fam coord < thresh) :
    (∃ shifted : Finset (Finset (Fin dim)),
      SetIntersecting shifted ∧
      weightedSum weight shifted = weightedSum weight fam ∧
      ∃ coord : Fin dim,
        thresh ≤ weightedDeg weight shifted coord ∧
        weightedDeg weight shifted coord < 2 * thresh) ∨
    weightedSum weight fam < 2 * thresh := by
  have hInd :
      ∀ potential : ℕ,
        ∀ work : Finset (Finset (Fin dim)),
          totalCoordSum work = potential →
          SetIntersecting work →
          (∀ coord : Fin dim, weightedDeg weight work coord < thresh) →
          (∃ shifted : Finset (Finset (Fin dim)),
            SetIntersecting shifted ∧
            weightedSum weight shifted = weightedSum weight work ∧
            ∃ coord : Fin dim,
              thresh ≤ weightedDeg weight shifted coord ∧
              weightedDeg weight shifted coord < 2 * thresh) ∨
          weightedSum weight work < 2 * thresh := by
    intro potential
    induction potential using Nat.strong_induction_on with
    | ind potential ih =>
        intro work hPot hWInter hWDeg
        by_cases hLs : IsLeftShifted work
        · right
          have hFrankl := frankl_reflection_weighted hDim hWInter hLs weight
          have hOrig := hWDeg ⟨0, hDim⟩
          omega
        · have hExPair : ∃ lo hi : Fin dim, lo < hi ∧ leftShift lo hi work ≠ work := by
            by_contra hNone
            push Not at hNone
            exact hLs hNone
          obtain ⟨lo, hi, hLt, hNe⟩ := hExPair
          set moved := leftShift lo hi work
          have hMovedInter : SetIntersecting moved := setIntersecting_leftShift lo hi hWInter
          have hMovedWeight : weightedSum weight moved = weightedSum weight work :=
            weightedSum_leftShift weight lo hi work
          have hMovedPot : totalCoordSum moved < potential := by
            rw [← hPot]
            exact totalCoordSum_leftShift_lt hLt hNe
          have hMovedDouble : ∀ coord : Fin dim, weightedDeg weight moved coord < 2 * thresh := by
            intro coord
            by_cases hIsLo : coord = lo
            · subst hIsLo
              have hLe : weightedDeg weight moved coord ≤
                  weightedDeg weight work coord + weightedDeg weight work hi :=
                weightedDeg_leftShift_lo_le weight coord hi work
              have hA := hWDeg coord
              have hB := hWDeg hi
              omega
            · by_cases hIsHi : coord = hi
              · subst hIsHi
                have hLe : weightedDeg weight moved coord ≤ weightedDeg weight work coord :=
                  weightedDeg_leftShift_hi_le weight hLt work
                have hB := hWDeg coord
                omega
              · rw [weightedDeg_leftShift_other weight hIsLo hIsHi work]
                have hC := hWDeg coord
                omega
          by_cases hReached : ∃ coord : Fin dim, thresh ≤ weightedDeg weight moved coord
          · left
            obtain ⟨coord, hGe⟩ := hReached
            exact ⟨moved, hMovedInter, hMovedWeight, coord, hGe, hMovedDouble coord⟩
          · push Not at hReached
            rcases ih _ hMovedPot moved rfl hMovedInter hReached with hFound | hSmall
            · left
              obtain ⟨sh, hShI, hShW, hDeg⟩ := hFound
              exact ⟨sh, hShI, hShW.trans hMovedWeight, hDeg⟩
            · right
              rwa [hMovedWeight] at hSmall
  exact hInd (totalCoordSum fam) fam rfl hInter hDegLt

end EarIntersectingTriangulations
