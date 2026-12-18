import Conjectures.ArxivProblems.KalaiTriangulations.EarIntersectingTriangulations.EarCompressionPart01

noncomputable section
namespace EarIntersectingTriangulations
open Finset

theorem cross_cube_range_cover {sides dim avoidReal excess : ℕ} (hSides : 15 ≤ sides)
    (hDimEq : dim = sides / 2 - 1)
    {famU famV : Finset (Finset (Fin dim))} (hCross : CrossIntersecting famU famV)
    (hAvoidLe : avoidReal ≤ weightedSum (avoidEarWeight sides dim) famV)
    (hDeltaLo : 4 * polyTriangCount (sides - 2) ≤ 3 * weightedSum (withEarWeight sides dim) famU)
    (hDeltaHi : weightedSum (withEarWeight sides dim) famU ≤
      3 * polyTriangCount (sides - 2) + excess) :
    weightedSum (withEarWeight sides dim) famU + avoidReal + polyTriangCount (sides - 3) <
      polyTriangCount (sides - 1) + excess := by
  set delta := weightedSum (withEarWeight sides dim) famU
  set triHi := polyTriangCount (sides - 1)
  set triCent := polyTriangCount (sides - 2)
  set triLo := polyTriangCount (sides - 3)
  by_cases hVEmpty : famV = ∅
  · have hAvoidEmpty : avoidReal = 0 := by
      rw [hVEmpty] at hAvoidLe
      simp only [weightedSum, Finset.sum_empty] at hAvoidLe
      omega
    have hGap := polyTriangCount_star_gap_ineq hSides
    omega
  · have hVNe : famV.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVEmpty
    have hTriCentPos : 0 < triCent := polyTriangCount_pos (sides - 2)
    have hDeltaPos : 0 < delta := by omega
    have hUNe : famU.Nonempty := by
      by_contra hUEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hUEmpty
      have hZ : delta = 0 := by simp [delta, hUEmpty, weightedSum]
      omega
    by_cases hZone : 13 * delta ≤ 25 * triCent
    · 
      have hDimPos : 1 ≤ dim := by omega
      have hSidesDim : dim + 4 ≤ sides := by omega
      have hBorg := weighted_borg_product_bound hDimPos
        (weightA := withEarWeight sides dim) (weightB := avoidEarWeight sides dim)
        (fun lo hi _ hLe _ => withEarWeight_antitone hLe hSidesDim)
        (fun lo hi hLo hLe hHi => avoidEarWeight_antitone hLo hLe hHi hSidesDim)
        hCross
      rw [sum_Icc_choose_mul_withEarWeight hDimPos (by omega),
        sum_Icc_choose_mul_avoidEarWeight hDimPos (by omega)] at hBorg
      have hProdNat : delta * avoidReal ≤ triCent * (triHi - triCent) :=
        (Nat.mul_le_mul_left delta hAvoidLe).trans hBorg
      have hThree : 3 * triCent ≤ triHi := three_mul_polyTriangCount_le_succ (by omega)
      have hLoIneq : 7 * triCent + 12 * triLo < 3 * triHi := polyTriangCount_borg_lo_ineq hSides
      have hHiIneq : 456 * triCent + 325 * triLo < 156 * triHi := polyTriangCount_borg_hi_ineq hSides
      
      have hProdInt : (delta : ℤ) * (avoidReal : ℤ) ≤ (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ)) := by
        have hCast : ((delta * avoidReal : ℕ) : ℤ) ≤ ((triCent * (triHi - triCent) : ℕ) : ℤ) := by
          exact_mod_cast hProdNat
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : triCent ≤ triHi)] at hCast
      have hU : (0 : ℤ) ≤ 3 * (delta : ℤ) - 4 * (triCent : ℤ) := by omega
      have hV : (0 : ℤ) ≤ 25 * (triCent : ℤ) - 13 * (delta : ℤ) := by omega
      have hPosSum :
          (0 : ℤ) < 13 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) +
            3 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) := by
        have hPosInt : (0 : ℤ) < (triCent : ℤ) := by exact_mod_cast hTriCentPos
        linarith
      have hLoInt : 7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ) < 0 := by omega
      have hHiInt : 456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ) < 0 := by omega
      have hQuadId :
          897 * ((delta : ℤ) * (delta : ℤ) - ((triHi : ℤ) - (triLo : ℤ)) * (delta : ℤ) +
              (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ))) +
            23 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) =
          13 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) *
              (7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ)) +
            3 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) *
              (456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ)) := by
        ring
      have hRhsNeg :
          13 * (25 * (triCent : ℤ) - 13 * (delta : ℤ)) *
              (7 * (triCent : ℤ) + 12 * (triLo : ℤ) - 3 * (triHi : ℤ)) +
            3 * (3 * (delta : ℤ) - 4 * (triCent : ℤ)) *
              (456 * (triCent : ℤ) + 325 * (triLo : ℤ) - 156 * (triHi : ℤ)) < 0 := by
        nlinarith
      have hQuadNeg :
          (delta : ℤ) * (delta : ℤ) - ((triHi : ℤ) - (triLo : ℤ)) * (delta : ℤ) +
            (triCent : ℤ) * ((triHi : ℤ) - (triCent : ℤ)) < 0 := by
        nlinarith
      have hMulStrict :
          (delta : ℤ) * ((delta : ℤ) + (avoidReal : ℤ) + (triLo : ℤ)) <
            (delta : ℤ) * (triHi : ℤ) := by
        nlinarith
      have hDeltaIntPos : (0 : ℤ) < (delta : ℤ) := by exact_mod_cast hDeltaPos
      have hStrictInt : (delta : ℤ) + (avoidReal : ℤ) + (triLo : ℤ) < (triHi : ℤ) := by
        nlinarith
      omega
    · 
      have hThresh : 25 * triCent < 13 * delta := by omega
      have hShifted := shifted_level_sum_bound hSides hDimEq hCross hUNe hVNe hThresh
      have hShiftIneq := polyTriangCount_shifted_ineq hSides
      omega

theorem split_intersecting_cube_on_coord {sides dim : ℕ} (hDim : 2 ≤ dim)
    (hSides : dim + 3 ≤ sides) {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (coord : Fin dim) :
    ∃ famU famV : Finset (Finset (Fin (dim - 1))),
      CrossIntersecting famU famV ∧
      weightedSum (withEarWeight sides (dim - 1)) famU =
        weightedDeg (cubeWeight sides dim) fam coord ∧
      weightedSum (avoidEarWeight sides (dim - 1)) famV =
        weightedSum (cubeWeight sides dim) (fam.filter (coord ∉ ·)) := by
  have hDimEq : (dim - 1) + 1 = dim := by omega
  let eFin : Fin ((dim - 1) + 1) ≃ Fin dim := finCongr hDimEq
  let dropEmb : Fin (dim - 1) ↪ Fin dim :=
    ⟨fun idx => eFin (Fin.succAbove (eFin.symm coord) idx),
     fun _ _ h => Fin.succAbove_right_injective (eFin.injective h)⟩
  have hDropNe : ∀ idx : Fin (dim - 1), dropEmb idx ≠ coord := by
    intro idx hEq
    have hApp := congrArg eFin.symm hEq
    change eFin.symm (eFin (Fin.succAbove (eFin.symm coord) idx)) = eFin.symm coord at hApp
    rw [Equiv.symm_apply_apply] at hApp
    exact Fin.succAbove_ne (eFin.symm coord) idx hApp
  have hDropSurj : ∀ other : Fin dim, other ≠ coord → ∃ idx : Fin (dim - 1), dropEmb idx = other := by
    intro other hNe
    have hNeSymm : eFin.symm other ≠ eFin.symm coord := fun h => hNe (eFin.symm.injective h)
    obtain ⟨idx, hIdx⟩ := Fin.exists_succAbove_eq hNeSymm
    refine ⟨idx, ?_⟩
    change eFin (Fin.succAbove (eFin.symm coord) idx) = other
    rw [hIdx, Equiv.apply_symm_apply]
  let restrict : Finset (Fin dim) → Finset (Fin (dim - 1)) := fun setA =>
    setA.preimage dropEmb dropEmb.injective.injOn
  have hLiftWithout : ∀ setA : Finset (Fin dim), coord ∉ setA →
      (restrict setA).map dropEmb = setA := by
    intro setA hNot
    ext x
    simp only [restrict, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨idx, hIn, rfl⟩; exact hIn
    · intro hIn
      obtain ⟨idx, rfl⟩ := hDropSurj x (fun h => hNot (h ▸ hIn))
      exact ⟨idx, hIn, rfl⟩
  have hLiftWith : ∀ setA : Finset (Fin dim), coord ∈ setA →
      insert coord ((restrict setA).map dropEmb) = setA := by
    intro setA hIn
    ext x
    simp only [restrict, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro (rfl | ⟨idx, hM, rfl⟩)
      · exact hIn
      · exact hM
    · intro hM
      by_cases hEq : x = coord
      · exact Or.inl hEq
      · obtain ⟨idx, rfl⟩ := hDropSurj x hEq
        exact Or.inr ⟨idx, hM, rfl⟩
  set famU := (fam.filter (coord ∈ ·)).image restrict
  set famV := (fam.filter (coord ∉ ·)).image restrict
  refine ⟨famU, famV, ?_, ?_, ?_⟩
  · intro setU hU setV hV
    rcases Finset.mem_image.mp hU with ⟨origU, hOrigU, rfl⟩
    rcases Finset.mem_image.mp hV with ⟨origV, hOrigV, rfl⟩
    obtain ⟨hit, hHit⟩ :=
      hInter origU (Finset.mem_filter.mp hOrigU).1 origV (Finset.mem_filter.mp hOrigV).1
    rcases Finset.mem_inter.mp hHit with ⟨hHitU, hHitV⟩
    have hNe : hit ≠ coord := fun hEq => (Finset.mem_filter.mp hOrigV).2 (hEq ▸ hHitV)
    obtain ⟨idx, rfl⟩ := hDropSurj hit hNe
    exact ⟨idx, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hHitU, Finset.mem_preimage.mpr hHitV⟩⟩
  · unfold weightedDeg weightedSum famU
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun setA hA => ?_
      have hCoordIn := (Finset.mem_filter.mp hA).2
      have hNotMap : coord ∉ (restrict setA).map dropEmb := by
        simp only [Finset.mem_map]
        rintro ⟨idx, _, hEq⟩
        exact hDropNe idx hEq
      have hCard : setA.card = (restrict setA).card + 1 := by
        conv_lhs => rw [← hLiftWith setA hCoordIn]
        rw [Finset.card_insert_of_notMem hNotMap, Finset.card_map]
      rw [hCard]
      unfold withEarWeight cubeWeight
      congr 1 <;> omega
    · intro setA hA setB hB hEq
      have hInA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hInB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      rw [← hLiftWith setA hInA, ← hLiftWith setB hInB, hEq]
  · unfold weightedSum famV
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun setA hA => ?_
      have hAFam := (Finset.mem_filter.mp hA).1
      have hCoordNot := (Finset.mem_filter.mp hA).2
      have hCard : (restrict setA).card = setA.card := by
        conv_rhs => rw [← hLiftWithout setA hCoordNot]
        rw [Finset.card_map]
      have hNonemptyA : setA.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr
          (fun hE => not_empty_mem_of_setIntersecting hInter (hE ▸ hAFam))
      have hCardPos : 1 ≤ (restrict setA).card := by rw [hCard]; exact Finset.card_pos.mpr hNonemptyA
      have hCardLe : (restrict setA).card ≤ dim - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (restrict setA)
      rw [avoidEarWeight_eq_withEarWeight_pred hCardPos hCardLe (by omega), hCard]
      unfold withEarWeight cubeWeight
      congr 1 <;> omega
    · intro setA hA setB hB hEq
      have hNotA := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      have hNotB := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
      rw [← hLiftWithout setA hNotA, ← hLiftWithout setB hNotB, hEq]

theorem intersecting_cube_range_cover {sides dim excess : ℕ} (hSides : 15 ≤ sides)
    (hDimEq : dim = sides / 2) {fam : Finset (Finset (Fin dim))} (hInter : SetIntersecting fam)
    (hDegLe : ∀ coord : Fin dim,
      weightedDeg (cubeWeight sides dim) fam coord ≤ 3 * polyTriangCount (sides - 2) + excess) :
    weightedSum (cubeWeight sides dim) fam + polyTriangCount (sides - 3) <
      polyTriangCount (sides - 1) + excess := by
  set thresh := (4 * polyTriangCount (sides - 2) + 2) / 3
  have hFourLe : 4 * polyTriangCount (sides - 2) ≤ 3 * thresh := by omega
  have hThreeThresh : 3 * thresh ≤ 4 * polyTriangCount (sides - 2) + 2 := by omega
  
  have hTriCentGeFive : 5 ≤ polyTriangCount (sides - 2) := by
    have hCatMono : ∀ a b : ℕ, a ≤ b → catalan a ≤ catalan b := by
      intro a b hLe
      induction hLe with
      | refl => exact le_rfl
      | @step m _ ih =>
          have hRec := catalan_recurrence m
          have hMul : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by nlinarith
          exact ih.trans (Nat.le_of_mul_le_mul_left hMul (by omega))
    have hGe : catalan 3 ≤ catalan (sides - 2 - 2) := hCatMono 3 (sides - 2 - 2) (by omega)
    rw [catalan_three] at hGe
    exact hGe
  have hDoubleLeThree : 2 * thresh ≤ 3 * polyTriangCount (sides - 2) := by omega
  have hDoubleGap : 2 * thresh + polyTriangCount (sides - 3) < polyTriangCount (sides - 1) := by
    have hGap := polyTriangCount_star_gap_ineq hSides
    omega

  have hFromHighCoord :
      ∀ {work : Finset (Finset (Fin dim))}, SetIntersecting work →
        ∀ coord : Fin dim,
          thresh ≤ weightedDeg (cubeWeight sides dim) work coord →
          weightedDeg (cubeWeight sides dim) work coord ≤ 3 * polyTriangCount (sides - 2) + excess →
          weightedSum (cubeWeight sides dim) work + polyTriangCount (sides - 3) <
            polyTriangCount (sides - 1) + excess := by
    intro work hWInter coord hLo hHi
    have hDimPair : 2 ≤ dim := by omega
    have hDimSides : dim + 3 ≤ sides := by omega
    obtain ⟨famU, famV, hCross, hEqU, hEqV⟩ :=
      split_intersecting_cube_on_coord hDimPair hDimSides hWInter coord
    have hSplit :
        weightedSum (cubeWeight sides dim) work =
          weightedDeg (cubeWeight sides dim) work coord +
            weightedSum (cubeWeight sides dim) (work.filter (coord ∉ ·)) := by
      unfold weightedDeg weightedSum
      exact (Finset.sum_filter_add_sum_filter_not work (coord ∈ ·)
        (fun setA => cubeWeight sides dim setA.card)).symm
    have hRC := cross_cube_range_cover hSides (dim := dim - 1) (by omega) hCross
      (avoidReal := weightedSum (cubeWeight sides dim) (work.filter (coord ∉ ·)))
      (excess := excess) hEqV.symm.le (by rw [hEqU]; omega) (by rw [hEqU]; exact hHi)
    rw [hSplit, ← hEqU]
    exact hRC
  by_cases hSomeHigh : ∃ coord : Fin dim, thresh ≤ weightedDeg (cubeWeight sides dim) fam coord
  · obtain ⟨coord, hLo⟩ := hSomeHigh
    exact hFromHighCoord hInter coord hLo (hDegLe coord)
  · push Not at hSomeHigh
    rcases leftShift_degree_or_total_lt (by omega : 1 ≤ dim) (cubeWeight sides dim) thresh
        hInter hSomeHigh with hShifted | hTotalLt
    · obtain ⟨shifted, hShInter, hShWeight, coord, hShLo, hShHi⟩ := hShifted
      rw [← hShWeight]
      exact hFromHighCoord hShInter coord hShLo (by omega)
    · omega

def sweepPool (sides : ℕ) (hSides : 5 ≤ sides) (keepOrigin : Bool) (count : ℕ) :
    Finset (Chord sides) :=
  (Finset.univ.filter (fun ap : Fin sides =>
    (ap.val = 0 ∧ keepOrigin = true) ∨
    (1 ≤ ap.val ∧ ap.val < 2 * count ∧ ¬ Even ap.val) ∨
    (2 * count + 1 ≤ ap.val))).image (earChord sides (by omega))

theorem sweep_odd_pairs {sides : ℕ} (hSides : 15 ≤ sides) (keepOrigin : Bool)
    (bound : ℕ) (hBound : bound = polyTriangCount (sides - 2))
    {famInit : Finset (Triangulation sides)}
    (hInterInit : IntersectsOn (sweepPool sides (by omega) keepOrigin 1) famInit)
    (hDegOrigin : keepOrigin = true → earDeg famInit (earChord sides (by omega) ⟨0, by omega⟩) ≤ bound)
    (hDegUnit : earDeg famInit (earChord sides (by omega) ⟨1, by omega⟩) ≤
      if keepOrigin then 2 * bound else 3 * bound)
    (hDegTriple : earDeg famInit (earChord sides (by omega) ⟨3, by omega⟩) ≤ 2 * bound)
    (hDegTail : ∀ ap : Fin sides, 4 ≤ ap.val → ap.val + 1 < sides →
      earDeg famInit (earChord sides (by omega) ap) ≤ bound)
    (hDegTop : earDeg famInit (earChord sides (by omega) ⟨sides - 1, by omega⟩) ≤
      if keepOrigin then bound else 2 * bound) :
    ∀ count : ℕ, 1 ≤ count →
      (hBoundCount : 2 * count + 1 < sides - (if keepOrigin then 0 else 1)) →
      ∃ famWork : Finset (Triangulation sides),
        famWork.card = famInit.card ∧
        IntersectsOn (sweepPool sides (by omega) keepOrigin count) famWork ∧
        (keepOrigin = true → earDeg famWork (earChord sides (by omega) ⟨0, by omega⟩) ≤ bound) ∧
        earDeg famWork (earChord sides (by omega) ⟨1, by omega⟩) ≤
          (if keepOrigin then 2 * bound else 3 * bound) ∧
        (∀ ap : Fin sides, 3 ≤ ap.val → ap.val < 2 * count → ¬ Even ap.val →
          earDeg famWork (earChord sides (by omega) ap) ≤ 3 * bound) ∧
        earDeg famWork (earChord sides (by omega) ⟨2 * count + 1, by
          cases keepOrigin <;> simp at hBoundCount <;> omega⟩) ≤ 2 * bound ∧
        (∀ ap : Fin sides, 2 * count + 2 ≤ ap.val → ap.val + 1 < sides →
          earDeg famWork (earChord sides (by omega) ap) ≤ bound) ∧
        (2 * count + 1 < sides - 1 →
          earDeg famWork (earChord sides (by omega) ⟨sides - 1, by omega⟩) ≤
            if keepOrigin then bound else 2 * bound) := by
  have hFive : 5 ≤ sides := by omega
  intro count
  induction count with
  | zero => intro hGe; omega
  | succ sub ih =>
      intro _ hLtSides
      have hSubLimit : 2 * (sub + 1) + 1 < sides := by
        cases keepOrigin <;> simp at hLtSides <;> omega
      by_cases hBase : sub = 0
      · subst hBase
        refine ⟨famInit, rfl, hInterInit, hDegOrigin, hDegUnit, ?_, hDegTriple, ?_, ?_⟩
        · intro ap hGe hLt; omega
        · intro ap hGe hLt; exact hDegTail ap (by omega) hLt
        · intro _; exact hDegTop
      · obtain ⟨famPrior, hCardP, hInterP, hOrigP, hUnitP, hOddP, hFrontP, hTailP, hTopP⟩ :=
          ih (by omega) (by cases keepOrigin <;> simp at hLtSides ⊢ <;> omega)
        set dstVal := 2 * sub + 1
        set srcVal := 2 * sub + 2
        set spillVal := 2 * sub + 3
        set dstAp : Fin sides := ⟨dstVal, by omega⟩
        set srcAp : Fin sides := ⟨srcVal, by omega⟩
        set spillAp : Fin sides := ⟨spillVal, by omega⟩
        have hAdj : cyclicAdj sides dstAp srcAp := by
          left; apply Fin.ext
          simp only [cyclicSucc_val, dstAp, srcAp, dstVal, srcVal]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hAdjSpill : cyclicAdj sides srcAp spillAp := by
          left; apply Fin.ext
          simp only [cyclicSucc_val, srcAp, spillAp, srcVal, spillVal]
          rw [Nat.mod_eq_of_lt (by omega)]
        have hPoolSub : sweepPool sides hFive keepOrigin sub ⊆ allEars sides (by omega) := by
          intro c hC
          rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩
          exact earChord_mem_allEars _ _ _
        have hDstIn : earChord sides (by omega) dstAp ∈ sweepPool sides hFive keepOrigin sub := by
          refine Finset.mem_image.mpr ⟨dstAp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          right; right; dsimp [dstAp, dstVal]; omega
        
        have hAvoidDstNeighbor : ∀ ap : Fin sides, cyclicAdj sides dstAp ap → ap ≠ srcAp →
            earChord sides (by omega) ap ∉ sweepPool sides hFive keepOrigin sub := by
          intro ap hAdjD hNeS hIn
          rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
          have hApEq : origAp = ap := earChord_injective hFive hEq
          subst origAp
          have hCond := (Finset.mem_filter.mp hOrig).2
          have hApVal : ap.val = 2 * sub := by
            rcases hAdjD with hR | hL
            · exfalso; apply hNeS; apply Fin.ext
              rw [hR]; simp only [cyclicSucc_val, dstAp, srcAp, dstVal, srcVal]
              exact Nat.mod_eq_of_lt (by omega)
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, dstAp, dstVal] at hV
              have hLt := ap.isLt
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hGe
          · omega
          · exact hOdd ⟨sub, by omega⟩
          · omega
        set famMoved := earCompress hFive (sweepPool sides hFive keepOrigin sub) dstAp srcAp hAdj famPrior
        have hEraseEq :
            (sweepPool sides hFive keepOrigin sub).erase (earChord sides (by omega) srcAp) =
              sweepPool sides hFive keepOrigin (sub + 1) := by
          ext c
          simp only [sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hNe, ap, hCond, rfl⟩
            have hValNe : ap.val ≠ 2 * sub + 2 := fun hV =>
              hNe (by congr 1; exact Fin.ext hV)
            refine ⟨ap, ?_, rfl⟩
            rcases hCond with hO | ⟨hG, hL, hOdd⟩ | hTail
            · exact Or.inl hO
            · exact Or.inr (Or.inl ⟨hG, by omega, hOdd⟩)
            · by_cases hEqDst : ap.val = 2 * sub + 1
              · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
                rintro ⟨k, hk⟩; omega
              · exact Or.inr (Or.inr (by omega))
          · rintro ⟨ap, hCond, rfl⟩
            refine ⟨?_, ap, ?_, rfl⟩
            · intro hEq
              have hV := congrArg Fin.val (earChord_injective hFive hEq)
              dsimp [srcAp, srcVal] at hV
              rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, hOdd⟩ | hTail
              · omega
              · exact hOdd ⟨sub + 1, by omega⟩
              · omega
            · rcases hCond with hO | ⟨hG, hL, hOdd⟩ | hTail
              · exact Or.inl hO
              · by_cases hLtOld : ap.val < 2 * sub
                · exact Or.inr (Or.inl ⟨hG, hLtOld, hOdd⟩)
                · have hNotEvenSub : ap.val ≠ 2 * sub := fun hEv => hOdd ⟨sub, by omega⟩
                  exact Or.inr (Or.inr (by omega))
              · exact Or.inr (Or.inr (by omega))
        have hInterMoved := intersectsOn_earCompress hFive hPoolSub hAdj hDstIn hInterP
          (fun _ _ _ ap hAD hNS hIn => absurd hIn (hAvoidDstNeighbor ap hAD hNS))
        rw [hEraseEq] at hInterMoved
        
        have hOutside : ∀ ap : Fin sides,
            ap.val ≠ 2 * sub → ap.val ≠ 2 * sub + 1 →
            ap.val ≠ 2 * sub + 2 → ap.val ≠ 2 * sub + 3 →
            earDeg famMoved (earChord sides (by omega) ap) =
              earDeg famPrior (earChord sides (by omega) ap) := by
          intro ap hA hB hC hD
          have hApLt := ap.isLt
          have hNotAdjVal : ∀ u : Fin sides, 1 ≤ u.val → u.val + 1 < sides →
              ap.val + 1 ≠ u.val → u.val + 1 ≠ ap.val → ¬ cyclicAdj sides u ap := by
            intro u hULo hUHi hNeLo hNeHi hAdjU
            rcases hAdjU with hR | hL
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, Nat.mod_eq_of_lt hUHi] at hV; omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val] at hV
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          exact earDeg_earCompress_outside hFive (sweepPool sides hFive keepOrigin sub) hAdj
            (hNotAdjVal dstAp (by dsimp [dstAp, dstVal]; omega) (by dsimp [dstAp, dstVal]; omega)
              (by dsimp [dstAp, dstVal]; omega) (by dsimp [dstAp, dstVal]; omega))
            (hNotAdjVal srcAp (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega)
              (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega))
            famPrior
        refine ⟨famMoved, ?_, hInterMoved, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [card_earCompress, hCardP]
        · intro hK
          rw [hOutside ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          exact hOrigP hK
        · rw [hOutside ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          exact hUnitP
        · intro ap hGe hLt hOdd
          by_cases hEqDst : ap.val = 2 * sub + 1
          · have hApEq : ap = dstAp := Fin.ext hEqDst
            rw [hApEq]
            have hDstLe : earDeg famMoved (earChord sides (by omega) dstAp) ≤
                earDeg famPrior (earChord sides (by omega) dstAp) +
                earDeg famPrior (earChord sides (by omega) srcAp) :=
              earDeg_earCompress_dst_le hFive (sweepPool sides hFive keepOrigin sub) hAdj famPrior
            have hSrcLe := hTailP srcAp (by dsimp [srcAp, srcVal]; omega) (by dsimp [srcAp, srcVal]; omega)
            omega
          · have hLtOld : ap.val < 2 * sub := by
              by_contra hGeOld
              have hEqEven : ap.val = 2 * sub := by omega
              exact hOdd ⟨sub, by omega⟩
            rw [hOutside ap (by omega) (by omega) (by omega) (by omega)]
            exact hOddP ap hGe hLtOld hOdd
        · 
          have hSpillEq : (⟨2 * (sub + 1) + 1, by
              cases keepOrigin <;> simp at hLtSides <;> omega⟩ : Fin sides) = spillAp := by
            apply Fin.ext; dsimp [spillAp, spillVal]; omega
          rw [hSpillEq]
          have hSpillLe : earDeg famMoved (earChord sides (by omega) spillAp) ≤
              bound + earDeg famPrior (earChord sides (by omega) spillAp) := by
            have hRaw : earDeg famMoved (earChord sides (by omega) spillAp) ≤
                polyTriangCount (sides - 2) + earDeg famPrior (earChord sides (by omega) spillAp) :=
              earDeg_earCompress_neighbor_src_le hFive
                (sweepPool sides hFive keepOrigin sub) hAdj hAdjSpill
                (fun h => by have hV := congrArg Fin.val h; dsimp [spillAp, dstAp, spillVal, dstVal] at hV; omega)
                famPrior
            omega
          by_cases hSpillTop : spillVal + 1 < sides
          · have hPriorLe := hTailP spillAp (by dsimp [spillAp, spillVal]; omega) hSpillTop
            omega
          · have hTopEq : spillAp = ⟨sides - 1, by omega⟩ := by
              apply Fin.ext; dsimp [spillAp, spillVal]; omega
            rw [hTopEq] at hSpillLe ⊢
            have hTopPrior := hTopP (by omega)
            cases keepOrigin
            · simp at hLtSides; omega
            · simp only [↓reduceIte] at hTopPrior
              omega
        · intro ap hGe hLt
          rw [hOutside ap (by omega) (by omega) (by omega) (by omega)]
          exact hTailP ap (by omega) hLt
        · intro hStrictTop
          rw [hOutside ⟨sides - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)]
          exact hTopP (by omega)

theorem low_degree_ear_strict_large {sides : ℕ} (hSides : 15 ≤ sides)
    {fam : Finset (Triangulation sides)} (hInter : IsEarIntersectingAt (by omega) fam)
    (hLowDeg : ∀ ear ∈ allEars sides (by omega), earDeg fam ear ≤ polyTriangCount (sides - 2)) :
    fam.card < polyTriangCount (sides - 1) := by
  have hFive : 5 ≤ sides := by omega
  set bound := polyTriangCount (sides - 2)
  
  obtain ⟨shift, hSmallPair⟩ := exists_rotated_small_pair_intersection hSides hInter
  set rotFam := fam.image (rotateTriangulation sides shift)
  have hRotCard : rotFam.card = fam.card :=
    Finset.card_image_of_injective _ (rotateTriangulation sides shift).injective
  have hRotInter : IsEarIntersectingAt (by omega) rotFam :=
    isEarIntersecting_rotate (by omega) shift hInter
  have hRotLowDeg : ∀ ear ∈ allEars sides (by omega), earDeg rotFam ear ≤ bound := by
    intro ear hEar
    set preEar := (rotateChord sides shift).symm ear
    have hPreAll : preEar ∈ allEars sides (by omega) := by
      rw [← rotateChord_mem_allEars_iff sides (by omega) shift preEar, Equiv.apply_symm_apply]
      exact hEar
    have hEqDeg : earDeg rotFam ear = earDeg fam preEar := by
      have h := earDeg_rotate shift fam preEar
      rwa [Equiv.apply_symm_apply] at h
    rw [hEqDeg]
    exact hLowDeg preEar hPreAll
  rw [← hRotCard]
  
  set apOrigin : Fin sides := ⟨0, by omega⟩
  set apUnit : Fin sides := ⟨1, by omega⟩
  set apPair : Fin sides := ⟨2, by omega⟩
  set apTriple : Fin sides := ⟨3, by omega⟩
  set earOrigin := earChord sides (by omega) apOrigin
  set earUnit := earChord sides (by omega) apUnit
  set earPair := earChord sides (by omega) apPair
  set earTriple := earChord sides (by omega) apTriple
  set famStart := rotFam.filter (fun tri => ¬ (earOrigin ∈ tri ∧ earPair ∈ tri))
  have hStartCard : rotFam.card ≤ famStart.card + polyTriangCount (sides - 3) := by
    have hAdd := card_filter_add_card_filter_not rotFam (fun tri => earOrigin ∈ tri ∧ earPair ∈ tri)
    change (rotFam.filter (fun tri => earOrigin ∈ tri ∧ earPair ∈ tri)).card + famStart.card = rotFam.card at hAdd
    omega
  
  have hAdjOpen : cyclicAdj sides apUnit apPair := by
    left; apply Fin.ext
    simp [cyclicSucc_val, apUnit, apPair, Nat.mod_eq_of_lt (by omega : 2 < sides)]
  have hAdjTriple : cyclicAdj sides apPair apTriple := by
    left; apply Fin.ext
    simp [cyclicSucc_val, apPair, apTriple, Nat.mod_eq_of_lt (by omega : 3 < sides)]
  have hAdjOrigin : cyclicAdj sides apUnit apOrigin := by
    right; apply Fin.ext
    simp [cyclicSucc_val, apUnit, apOrigin, Nat.mod_eq_of_lt (by omega : 1 < sides)]
  set famOpen := earCompress hFive (allEars sides (by omega)) apUnit apPair hAdjOpen famStart
  have hOpenCard : famOpen.card = famStart.card :=
    card_earCompress hFive (allEars sides (by omega)) apUnit apPair hAdjOpen famStart
  have hStartInter : IntersectsOn (allEars sides (by omega)) famStart := fun triA hA triB hB =>
    hRotInter triA (Finset.mem_filter.mp hA).1 triB (Finset.mem_filter.mp hB).1
  have hOpenInter : IntersectsOn ((allEars sides (by omega)).erase earPair) famOpen := by
    refine intersectsOn_earCompress hFive le_rfl hAdjOpen (earChord_mem_allEars _ _ _) hStartInter ?_
    intro tri hTri hPairIn ap hAdjU hNeP _
    have hApOrigin : ap = apOrigin := by
      rcases hAdjU with hR | hL
      · exfalso; apply hNeP; apply Fin.ext
        rw [hR]; simp [cyclicSucc_val, apUnit, apPair, Nat.mod_eq_of_lt (by omega : 2 < sides)]
      · apply Fin.ext
        have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val, apUnit] at hV
        have hLt := ap.isLt
        by_cases hWrap : ap.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apOrigin]; omega
        · have hTop : ap.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV; omega
    subst hApOrigin
    intro hZIn
    exact (Finset.mem_filter.mp hTri).2 ⟨hZIn, hPairIn⟩
  have hStartDegLe : ∀ ear ∈ allEars sides (by omega), earDeg famStart ear ≤ bound := fun ear hE =>
    (earDeg_mono (Finset.filter_subset _ _) ear).trans (hRotLowDeg ear hE)
  have hOpenDegOrigin : earDeg famOpen earOrigin ≤ bound :=
    (earDeg_earCompress_neighbor_dst_le hFive _ hAdjOpen hAdjOrigin famStart).trans
      (hStartDegLe earOrigin (earChord_mem_allEars _ _ _))
  have hOpenDegUnit : earDeg famOpen earUnit ≤ 2 * bound := by
    have hLe : earDeg famOpen earUnit ≤ earDeg famStart earUnit + earDeg famStart earPair :=
      earDeg_earCompress_dst_le hFive (allEars sides (by omega)) hAdjOpen famStart
    have hA := hStartDegLe earUnit (earChord_mem_allEars _ _ _)
    have hB := hStartDegLe earPair (earChord_mem_allEars _ _ _)
    omega
  have hOpenDegTriple : earDeg famOpen earTriple ≤ 2 * bound := by
    have hLe : earDeg famOpen earTriple ≤ bound + earDeg famStart earTriple :=
      earDeg_earCompress_neighbor_src_le hFive (allEars sides (by omega)) hAdjOpen
        hAdjTriple (by intro h; have hV := congrArg Fin.val h; dsimp [apTriple, apUnit] at hV; omega) famStart
    have hA := hStartDegLe earTriple (earChord_mem_allEars _ _ _)
    omega
  have hOpenDegTail : ∀ ap : Fin sides, 4 ≤ ap.val →
      earDeg famOpen (earChord sides (by omega) ap) ≤ bound := by
    intro ap hGe
    have hApLt := ap.isLt
    have hNotAdj : ∀ u : Fin sides, 1 ≤ u.val → u.val ≤ 2 → ¬ cyclicAdj sides u ap := by
      intro u hULo hUHi hAdjU
      rcases hAdjU with hR | hL
      · have hV := congrArg Fin.val hR
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : u.val + 1 < sides)] at hV; omega
      · have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val] at hV
        by_cases hWrap : ap.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
        · have hTop : ap.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV; omega
    rw [earDeg_earCompress_outside hFive (allEars sides (by omega)) hAdjOpen
      (hNotAdj apUnit (by dsimp [apUnit]; omega) (by dsimp [apUnit]; omega))
      (hNotAdj apPair (by dsimp [apPair]; omega) (by dsimp [apPair]; omega)) famStart]
    exact hStartDegLe _ (earChord_mem_allEars _ _ _)
  have hOpenPoolEq : (allEars sides (by omega)).erase earPair = sweepPool sides hFive true 1 := by
    ext c
    simp only [allEars, sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hNe, ap, rfl⟩
      have hVNe : ap.val ≠ 2 := fun hV => hNe (by congr 1; exact Fin.ext hV)
      refine ⟨ap, ?_, rfl⟩
      by_cases hZ : ap.val = 0
      · exact Or.inl ⟨hZ, trivial⟩
      · by_cases hU : ap.val = 1
        · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
          rintro ⟨k, hk⟩; omega
        · exact Or.inr (Or.inr (by omega))
    · rintro ⟨ap, hCond, rfl⟩
      refine ⟨?_, ap, rfl⟩
      intro hEq
      have hV := congrArg Fin.val (earChord_injective hFive hEq)
      dsimp [apPair] at hV
      rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, _⟩ | hG <;> omega
  rw [hOpenPoolEq] at hOpenInter
  
  by_cases hEven : Even sides
  · 
    rcases hEven with ⟨half, hHalfEq⟩
    have hSweep := sweep_odd_pairs hSides true bound rfl hOpenInter
      (fun _ => hOpenDegOrigin) (by simpa using hOpenDegUnit) hOpenDegTriple
      (fun ap hGe _ => hOpenDegTail ap hGe) (by simpa using hOpenDegTail ⟨sides - 1, by omega⟩ (by dsimp; omega))
      (half - 1) (by omega) (by simp; omega)
    obtain ⟨famSweep, hCardS, hInterS, hDegZ, hDegU, hDegOdds, hDegFront, _, _⟩ := hSweep
    
    set apTop : Fin sides := ⟨sides - 1, by omega⟩
    have hAdjClose : cyclicAdj sides apTop apOrigin := by
      left; apply Fin.ext
      simp [cyclicSucc_val, apTop, apOrigin, show sides - 1 + 1 = sides by omega]
    have hAdjCloseSpill : cyclicAdj sides apOrigin apUnit := by
      left; apply Fin.ext
      simp [cyclicSucc_val, apOrigin, apUnit, Nat.mod_eq_of_lt (by omega : 1 < sides)]
    have hPoolSubS : sweepPool sides hFive true (half - 1) ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hTopInS : earChord sides (by omega) apTop ∈ sweepPool sides hFive true (half - 1) := by
      refine Finset.mem_image.mpr ⟨apTop, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      right; right; dsimp [apTop]; omega
    have hAvoidPenult : ∀ ap : Fin sides, cyclicAdj sides apTop ap → ap ≠ apOrigin →
        earChord sides (by omega) ap ∉ sweepPool sides hFive true (half - 1) := by
      intro ap hAdjT hNeZ hIn
      rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
      have hApEq : origAp = ap := earChord_injective hFive hEq
      subst origAp
      have hCond := (Finset.mem_filter.mp hOrig).2
      have hApVal : ap.val = sides - 2 := by
        rcases hAdjT with hR | hL
        · exfalso; apply hNeZ; apply Fin.ext
          rw [hR]; simp [cyclicSucc_val, apTop, apOrigin, show sides - 1 + 1 = sides by omega]
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apTop] at hV
          have hLt := ap.isLt
          by_cases hWrap : ap.val + 1 < sides
          · rw [Nat.mod_eq_of_lt hWrap] at hV; omega
          · have hTop : ap.val + 1 = sides := by omega
            rw [hTop, Nat.mod_self] at hV; omega
      rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hG
      · omega
      · exact hOdd ⟨half - 1, by omega⟩
      · omega
    set famDone := earCompress hFive (sweepPool sides hFive true (half - 1)) apTop apOrigin hAdjClose famSweep
    have hDoneCard : famDone.card = famStart.card := by
      rw [card_earCompress, hCardS, hOpenCard]
    have hDoneInter := intersectsOn_earCompress hFive hPoolSubS hAdjClose hTopInS hInterS
      (fun _ _ _ ap hAT hNZ hIn => absurd hIn (hAvoidPenult ap hAT hNZ))
    set oddEars : Finset (Chord sides) :=
      (Finset.univ.filter (fun ap : Fin sides => ¬ Even ap.val)).image (earChord sides (by omega))
    have hDonePoolEq : (sweepPool sides hFive true (half - 1)).erase earOrigin = oddEars := by
      ext c
      simp only [sweepPool, oddEars, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hNe, ap, hCond, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hV => hNe (by congr 1; exact Fin.ext hV)
        refine ⟨ap, ?_, rfl⟩
        rcases hCond with ⟨hZ, _⟩ | ⟨_, _, hOdd⟩ | hG
        · omega
        · exact hOdd
        · have hApLt := ap.isLt
          have hEqTop : ap.val = sides - 1 := by omega
          rintro ⟨k, hk⟩; omega
      · rintro ⟨ap, hOdd, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hZ => hOdd ⟨0, by omega⟩
        refine ⟨fun hEq => hVNe (congrArg Fin.val (earChord_injective hFive hEq)), ap, ?_, rfl⟩
        by_cases hLt : ap.val < 2 * (half - 1)
        · exact Or.inr (Or.inl ⟨by omega, hLt, hOdd⟩)
        · have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact Or.inr (Or.inr (by omega))
    rw [hDonePoolEq] at hDoneInter
    have hOddCard : oddEars.card = sides / 2 := by
      unfold oddEars
      rw [Finset.card_image_of_injective _ (earChord_injective hFive)]
      have hBi : (Finset.univ.filter (fun ap : Fin sides => ¬ Even ap.val)).card =
          (Finset.range half).card := by
        refine Finset.card_bij (fun ap _ => ap.val / 2) ?_ ?_ ?_
        · intro ap _; exact Finset.mem_range.mpr (by have := ap.isLt; omega)
        · intro apA hA apB hB hEq
          have hOA := (Finset.mem_filter.mp hA).2
          have hOB := (Finset.mem_filter.mp hB).2
          have hModA : apA.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
            · exact absurd ⟨apA.val / 2, by omega⟩ hOA
            · exact hOd
          have hModB : apB.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
            · exact absurd ⟨apB.val / 2, by omega⟩ hOB
            · exact hOd
          exact Fin.ext (by omega)
        · intro idx hIdx
          have hLt := Finset.mem_range.mp hIdx
          refine ⟨⟨2 * idx + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rintro ⟨k, hk⟩; dsimp at hk; omega⟩,
            by dsimp; omega⟩
      rw [hBi, Finset.card_range]; omega
    have hOddSub : oddEars ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hOddNC : ∀ chordA ∈ oddEars, ∀ chordB ∈ oddEars, ¬ ChordsCross chordA chordB := by
      intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨apA, hApA, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨apB, hApB, rfl⟩
      have hOA := (Finset.mem_filter.mp hApA).2
      have hOB := (Finset.mem_filter.mp hApB).2
      have hAdj := (chordsCross_earChord_iff hFive apA apB).mp hCross
      have hFlip : ∀ u v : Fin sides, v = cyclicSucc u → ¬ Even u.val → Even v.val := by
        intro u v hEq hOU
        have hV := congrArg Fin.val hEq
        simp only [cyclicSucc_val] at hV
        have hULt := u.isLt
        by_cases hWrap : u.val + 1 < sides
        · rw [Nat.mod_eq_of_lt hWrap] at hV
          rcases Nat.mod_two_eq_zero_or_one u.val with hEv | hOd
          · exact absurd ⟨u.val / 2, by omega⟩ hOU
          · exact ⟨(u.val + 1) / 2, by omega⟩
        · have hTop : u.val + 1 = sides := by omega
          rw [hTop, Nat.mod_self] at hV
          exact ⟨0, by omega⟩
      rcases hAdj with hR | hL
      · exact hOB (hFlip apA apB hR hOA)
      · exact hOA (hFlip apB apA hL hOB)
    
    have hDoneDegLe : ∀ ear ∈ oddEars, earDeg famDone ear ≤ 3 * bound := by
      intro ear hIn
      rcases Finset.mem_image.mp hIn with ⟨ap, hAp, rfl⟩
      have hOdd := (Finset.mem_filter.mp hAp).2
      have hApLt := ap.isLt
      by_cases hIsTop : ap.val = sides - 1
      · have hEq : ap = apTop := Fin.ext hIsTop
        rw [hEq]
        have hLe : earDeg famDone (earChord sides (by omega) apTop) ≤
            earDeg famSweep (earChord sides (by omega) apTop) +
            earDeg famSweep (earChord sides (by omega) apOrigin) :=
          earDeg_earCompress_dst_le hFive _ hAdjClose famSweep
        have hFrontEq : (⟨2 * (half - 1) + 1, by omega⟩ : Fin sides) = apTop := by
          apply Fin.ext; dsimp [apTop]; omega
        rw [hFrontEq] at hDegFront
        have hZ : earDeg famSweep (earChord sides (by omega) apOrigin) ≤ bound := hDegZ rfl
        omega
      · by_cases hIsUnit : ap.val = 1
        · have hEq : ap = apUnit := Fin.ext hIsUnit
          rw [hEq]
          have hLe : earDeg famDone earUnit ≤ bound + earDeg famSweep earUnit :=
            earDeg_earCompress_neighbor_src_le hFive _ hAdjClose hAdjCloseSpill
              (by intro h; have hV := congrArg Fin.val h; dsimp [apUnit, apTop] at hV; omega) famSweep
          simp only [↓reduceIte] at hDegU
          change earDeg famSweep earUnit ≤ 2 * bound at hDegU
          change earDeg famDone earUnit ≤ 3 * bound
          omega
        · have hApGe : 3 ≤ ap.val := by
            have hNeZ : ap.val ≠ 0 := fun h => hOdd ⟨0, by omega⟩
            have hNePair : ap.val ≠ 2 := fun h => hOdd ⟨1, by omega⟩
            omega
          have hApLtPenult : ap.val < sides - 2 := by
            have hNePen : ap.val ≠ sides - 2 := fun h => hOdd ⟨half - 1, by omega⟩
            omega
          have hNotAdjTop : ¬ cyclicAdj sides apTop ap := by
            rintro (hR | hL)
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, apTop, show sides - 1 + 1 = sides by omega, Nat.mod_self] at hV
              omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apTop, Nat.mod_eq_of_lt (by omega : ap.val + 1 < sides)] at hV
              omega
          have hNotAdjOrigin : ¬ cyclicAdj sides apOrigin ap := by
            rintro (hR | hL)
            · have hV := congrArg Fin.val hR
              simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : 0 + 1 < sides)] at hV
              omega
            · have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : ap.val + 1 < sides)] at hV
              omega
          rw [earDeg_earCompress_outside hFive _ hAdjClose hNotAdjTop hNotAdjOrigin famSweep]
          exact hDegOdds ap hApGe (by omega) hOdd
    
    obtain ⟨hCardLe, hDegCube⟩ := card_le_weightedSum_projToFinCube oddEars
      (pred := fun _ => True) (weight := cubeWeight sides oddEars.card)
      (fun sub hSub => by
        simpa [earProj] using card_triangulations_inter_eq_noncrossing hFive hOddSub hOddNC hSub)
      (fun _ _ => trivial) (fam := famDone)
    set excess := weightedSum (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) - famDone.card
    have hDegCubeBound : ∀ coord : Fin oddEars.card,
        weightedDeg (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) coord ≤
          3 * bound + excess := by
      intro coord
      have hC := hDegCube coord
      have hD := hDoneDegLe (oddEars.equivFin.symm coord).val (oddEars.equivFin.symm coord).property
      omega
    have hRC :
        weightedSum (cubeWeight sides oddEars.card) (projToFinCube oddEars famDone) +
          polyTriangCount (sides - 3) < polyTriangCount (sides - 1) + excess :=
      intersecting_cube_range_cover hSides hOddCard (excess := excess)
        (setIntersecting_projToFinCube oddEars hDoneInter) hDegCubeBound
    omega
  · 
    set half := sides / 2
    have hOddSides : sides = 2 * half + 1 := by
      rcases Nat.mod_two_eq_zero_or_one sides with hEv | hOd
      · exact absurd ⟨sides / 2, by omega⟩ hEven
      · omega
    
    set apTop : Fin sides := ⟨sides - 1, by omega⟩
    have hAdjOriginTop : cyclicAdj sides apOrigin apTop := by
      right; apply Fin.ext
      simp [cyclicSucc_val, apOrigin, apTop, show sides - 1 + 1 = sides by omega]
    have hOpenPoolSub : sweepPool sides hFive true 1 ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hUnitInOpen : earUnit ∈ sweepPool sides hFive true 1 := by
      refine Finset.mem_image.mpr ⟨apUnit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      right; left; refine ⟨by dsimp [apUnit]; omega, by dsimp [apUnit]; omega, ?_⟩
      rintro ⟨k, hk⟩; dsimp [apUnit] at hk; omega
    have hAvoidPair : ∀ ap : Fin sides, cyclicAdj sides apUnit ap → ap ≠ apOrigin →
        earChord sides (by omega) ap ∉ sweepPool sides hFive true 1 := by
      intro ap hAdjU hNeZ hIn
      rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
      have hApEq : origAp = ap := earChord_injective hFive hEq
      subst origAp
      have hCond := (Finset.mem_filter.mp hOrig).2
      have hApVal : ap.val = 2 := by
        rcases hAdjU with hR | hL
        · rw [hR]; simp [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt (by omega : 2 < sides)]
        · exfalso; apply hNeZ; apply Fin.ext
          have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apUnit] at hV
          have hLt := ap.isLt
          by_cases hWrap : ap.val + 1 < sides
          · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apOrigin]; omega
          · have hTop : ap.val + 1 = sides := by omega
            rw [hTop, Nat.mod_self] at hV; omega
      rcases hCond with ⟨hZ, _⟩ | ⟨_, hL, _⟩ | hG <;> omega
    set famIso := earCompress hFive (sweepPool sides hFive true 1) apUnit apOrigin hAdjOrigin famOpen
    have hIsoCard : famIso.card = famStart.card := by rw [card_earCompress, hOpenCard]
    have hIsoInter := intersectsOn_earCompress hFive hOpenPoolSub hAdjOrigin hUnitInOpen hOpenInter
      (fun _ _ _ ap hAU hNZ hIn => absurd hIn (hAvoidPair ap hAU hNZ))
    have hIsoPoolEq :
        (sweepPool sides hFive true 1).erase earOrigin = sweepPool sides hFive false 1 := by
      ext c
      simp only [sweepPool, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hNe, ap, hCond, rfl⟩
        have hVNe : ap.val ≠ 0 := fun hV => hNe (by congr 1; exact Fin.ext hV)
        refine ⟨ap, ?_, rfl⟩
        rcases hCond with ⟨hZ, _⟩ | hSpan | hTail
        · omega
        · exact Or.inr (Or.inl hSpan)
        · exact Or.inr (Or.inr hTail)
      · rintro ⟨ap, hCond, rfl⟩
        rcases hCond with ⟨_, hF⟩ | hSpan | hTail
        · exact absurd hF (by decide)
        · refine ⟨fun hEq => by
              have hV := congrArg Fin.val (earChord_injective hFive hEq); dsimp [apOrigin] at hV; omega,
            ap, Or.inr (Or.inl hSpan), rfl⟩
        · refine ⟨fun hEq => by
              have hV := congrArg Fin.val (earChord_injective hFive hEq); dsimp [apOrigin] at hV; omega,
            ap, Or.inr (Or.inr hTail), rfl⟩
    rw [hIsoPoolEq] at hIsoInter
    have hIsoDegUnit : earDeg famIso earUnit ≤ 3 * bound := by
      have hLe : earDeg famIso earUnit ≤ earDeg famOpen earUnit + earDeg famOpen earOrigin :=
        earDeg_earCompress_dst_le hFive _ hAdjOrigin famOpen
      omega
    have hIsoDegTop : earDeg famIso (earChord sides (by omega) apTop) ≤ 2 * bound := by
      have hLe : earDeg famIso (earChord sides (by omega) apTop) ≤
          bound + earDeg famOpen (earChord sides (by omega) apTop) :=
        earDeg_earCompress_neighbor_src_le hFive _ hAdjOrigin hAdjOriginTop
          (by intro h; have hV := congrArg Fin.val h; dsimp [apTop, apUnit] at hV; omega) famOpen
      have hPrior := hOpenDegTail apTop (by dsimp [apTop]; omega)
      omega
    have hIsoDegInside : ∀ ap : Fin sides, 3 ≤ ap.val → ap.val + 1 < sides →
        earDeg famIso (earChord sides (by omega) ap) =
          earDeg famOpen (earChord sides (by omega) ap) := by
      intro ap hGe hLt
      have hNotAdjU : ¬ cyclicAdj sides apUnit ap := by
        rintro (hR | hL)
        · have hV := congrArg Fin.val hR
          simp only [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt (by omega : 2 < sides)] at hV; omega
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apUnit, Nat.mod_eq_of_lt hLt] at hV; omega
      have hNotAdjZ : ¬ cyclicAdj sides apOrigin ap := by
        rintro (hR | hL)
        · have hV := congrArg Fin.val hR
          simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt (by omega : 1 < sides)] at hV; omega
        · have hV := congrArg Fin.val hL
          simp only [cyclicSucc_val, apOrigin, Nat.mod_eq_of_lt hLt] at hV; omega
      exact earDeg_earCompress_outside hFive _ hAdjOrigin hNotAdjU hNotAdjZ famOpen
    obtain ⟨famSweep, hCardS, hInterS, _, hDegU, hDegOdds, hDegPenult, _, hDegTop⟩ :=
      sweep_odd_pairs hSides false bound rfl hIsoInter
        (fun h => absurd h (by decide))
        (by simpa using hIsoDegUnit)
        (by rw [hIsoDegInside apTriple (by dsimp [apTriple]; omega) (by dsimp [apTriple]; omega)]
            exact hOpenDegTriple)
        (fun ap hGe hLt => by rw [hIsoDegInside ap (by omega) hLt]; exact hOpenDegTail ap hGe)
        (by simpa using hIsoDegTop)
        (half - 1) (by omega) (by simp; omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hDegU hDegTop
    have hDegTop' : earDeg famSweep (earChord sides (by omega) apTop) ≤ 2 * bound :=
      hDegTop (by omega)
    set apPenult : Fin sides := ⟨sides - 2, by omega⟩
    have hPenultEq : (⟨2 * (half - 1) + 1, by omega⟩ : Fin sides) = apPenult := by
      apply Fin.ext; dsimp [apPenult]; omega
    rw [hPenultEq] at hDegPenult
    set earPenult := earChord sides (by omega) apPenult
    set earTop := earChord sides (by omega) apTop
    set baseNon : Finset (Chord sides) :=
      (Finset.univ.filter (fun ap : Fin sides =>
        1 ≤ ap.val ∧ ap.val < sides - 2 ∧ ¬ Even ap.val)).image (earChord sides (by omega))
    have hBaseNonCard : baseNon.card = sides / 2 - 1 := by
      unfold baseNon
      rw [Finset.card_image_of_injective _ (earChord_injective hFive)]
      have hBi : (Finset.univ.filter (fun ap : Fin sides =>
          1 ≤ ap.val ∧ ap.val < sides - 2 ∧ ¬ Even ap.val)).card = (Finset.range (half - 1)).card := by
        refine Finset.card_bij (fun ap _ => ap.val / 2) ?_ ?_ ?_
        · intro ap hM
          have hHi := (Finset.mem_filter.mp hM).2.2.1
          have hOdd := (Finset.mem_filter.mp hM).2.2.2
          have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact Finset.mem_range.mpr (by omega)
        · intro apA hA apB hB hEq
          have hOA := (Finset.mem_filter.mp hA).2.2.2
          have hOB := (Finset.mem_filter.mp hB).2.2.2
          have hMA : apA.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
            · exact absurd ⟨apA.val / 2, by omega⟩ hOA
            · exact hOd
          have hMB : apB.val % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
            · exact absurd ⟨apB.val / 2, by omega⟩ hOB
            · exact hOd
          exact Fin.ext (by omega)
        · intro idx hIdx
          have hLt := Finset.mem_range.mp hIdx
          refine ⟨⟨2 * idx + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega,
              by rintro ⟨k, hk⟩; dsimp at hk; omega⟩, by dsimp; omega⟩
      rw [hBi, Finset.card_range]
    have hBaseNonSub : baseNon ⊆ allEars sides (by omega) := by
      intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
    have hBaseNonNC : ∀ chordA ∈ baseNon, ∀ chordB ∈ baseNon, ¬ ChordsCross chordA chordB := by
      intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨apA, hApA, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨apB, hApB, rfl⟩
      rcases (Finset.mem_filter.mp hApA).2 with ⟨hALo, hAHi, hOA⟩
      rcases (Finset.mem_filter.mp hApB).2 with ⟨hBLo, hBHi, hOB⟩
      have hAdj := (chordsCross_earChord_iff hFive apA apB).mp hCross
      rcases hAdj with hR | hL
      · have hV := congrArg Fin.val hR
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : apA.val + 1 < sides)] at hV
        rcases Nat.mod_two_eq_zero_or_one apA.val with hEv | hOd
        · exact hOA ⟨apA.val / 2, by omega⟩
        · exact hOB ⟨(apA.val + 1) / 2, by omega⟩
      · have hV := congrArg Fin.val hL
        simp only [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : apB.val + 1 < sides)] at hV
        rcases Nat.mod_two_eq_zero_or_one apB.val with hEv | hOd
        · exact hOB ⟨apB.val / 2, by omega⟩
        · exact hOA ⟨(apB.val + 1) / 2, by omega⟩
    have hSweepPoolEq :
        sweepPool sides hFive false (half - 1) = insert earPenult (insert earTop baseNon) := by
      ext c
      simp only [sweepPool, baseNon, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ap, hCond, rfl⟩
        rcases hCond with ⟨_, hF⟩ | ⟨hLo, hHi, hOdd⟩ | hTail
        · exact absurd hF (by decide)
        · exact Or.inr (Or.inr ⟨ap, ⟨hLo, by omega, hOdd⟩, rfl⟩)
        · have hApLt := ap.isLt
          by_cases hP : ap.val = sides - 2
          · left; congr 1; exact Fin.ext hP
          · right; left; congr 1; apply Fin.ext; dsimp [apTop]; omega
      · rintro (rfl | rfl | ⟨ap, ⟨hLo, hHi, hOdd⟩, rfl⟩)
        · exact ⟨apPenult, Or.inr (Or.inr (by dsimp [apPenult]; omega)), rfl⟩
        · exact ⟨apTop, Or.inr (Or.inr (by dsimp [apTop]; omega)), rfl⟩
        · have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
          exact ⟨ap, Or.inr (Or.inl ⟨hLo, by omega, hOdd⟩), rfl⟩
    have hAdjPT : cyclicAdj sides apTop apPenult := by
      right; apply Fin.ext
      simp only [cyclicSucc_val, apTop, apPenult, Nat.mod_eq_of_lt (by omega : sides - 2 + 1 < sides)]
      omega
    have hCrossPT : ChordsCross earTop earPenult :=
      (chordsCross_earChord_iff hFive apTop apPenult).mpr hAdjPT
    have hEndDisjNC : ∀ endAp : Fin sides, (endAp = apPenult ∨ endAp = apTop) →
        earChord sides (by omega) endAp ∉ baseNon ∧
        ∀ ear ∈ baseNon, ¬ ChordsCross (earChord sides (by omega) endAp) ear := by
      intro endAp hEnd
      have hEndGe : sides - 2 ≤ endAp.val := by
        rcases hEnd with rfl | rfl <;> (dsimp [apPenult, apTop]; omega)
      refine ⟨fun hIn => ?_, fun ear hIn hCross => ?_⟩
      · rcases Finset.mem_image.mp hIn with ⟨ap, hAp, hEq⟩
        have hV := congrArg Fin.val (earChord_injective hFive hEq)
        have hHi := (Finset.mem_filter.mp hAp).2.2.1
        omega
      · rcases Finset.mem_image.mp hIn with ⟨ap, hAp, rfl⟩
        rcases (Finset.mem_filter.mp hAp).2 with ⟨hLo, hHi, hOdd⟩
        have hAdj := (chordsCross_earChord_iff hFive endAp ap).mp hCross
        have hLt : ap.val < endAp.val := by omega
        rw [show cyclicAdj sides endAp ap ↔ cyclicAdj sides ap endAp from
          ⟨cyclicAdj_symm, cyclicAdj_symm⟩, cyclicAdj_iff_val hLt] at hAdj
        rcases hAdj with hInc | ⟨hZ, _⟩
        · rcases hEnd with rfl | rfl
          · dsimp [apPenult] at hInc
            exact hOdd ⟨half - 1, by omega⟩
          · dsimp [apTop] at hInc; omega
        · omega
    
    set thresh := (4 * bound + 2) / 3
    have hDirectSplit :
        ∀ (extAp otherAp : Fin sides),
          (extAp = apPenult ∧ otherAp = apTop) ∨ (extAp = apTop ∧ otherAp = apPenult) →
          thresh ≤ earDeg famSweep (earChord sides (by omega) extAp) →
          earDeg famSweep (earChord sides (by omega) extAp) ≤ 2 * bound →
          famStart.card + polyTriangCount (sides - 3) < polyTriangCount (sides - 1) := by
      intro extAp otherAp hPair hLoDeg hHiDeg
      set extEar := earChord sides (by omega) extAp
      set otherEar := earChord sides (by omega) otherAp
      have hCrossEO : ChordsCross extEar otherEar := by
        rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact chordsCross_symm hCrossPT
        · exact hCrossPT
      have hExtOr : extAp = apPenult ∨ extAp = apTop := by
        rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      set famH := famSweep.filter (extEar ∈ ·)
      set famA := famSweep.filter (extEar ∉ ·)
      have hCrossHA : CrossIntersectsOn baseNon famH famA := by
        intro triH hH triA hA
        obtain ⟨ear, hEarPool, hInH, hInA⟩ :=
          hInterS triH (Finset.mem_filter.mp hH).1 triA (Finset.mem_filter.mp hA).1
        rw [hSweepPoolEq] at hEarPool
        simp only [Finset.mem_insert] at hEarPool
        have hExtInH : extEar ∈ triH := (Finset.mem_filter.mp hH).2
        have hExtNotA : extEar ∉ triA := (Finset.mem_filter.mp hA).2
        have hOtherNotH : otherEar ∉ triH := fun hIn =>
          triH.property.2 extEar hExtInH otherEar hIn hCrossEO
        rcases hEarPool with rfl | rfl | hInBase
        · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hInA hExtNotA
          · exact absurd hInH hOtherNotH
        · rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hInH hOtherNotH
          · exact absurd hInA hExtNotA
        · exact ⟨ear, hInBase, hInH, hInA⟩
      have hBoundH := (card_le_weightedSum_projToFinCube baseNon
        (pred := (extEar ∈ ·)) (weight := withEarWeight sides baseNon.card)
        (fun sub hSub => card_triangulations_withEar_inter_eq hFive hBaseNonSub hBaseNonNC
          (earChord_mem_allEars _ _ _) (hEndDisjNC extAp hExtOr).1 (hEndDisjNC extAp hExtOr).2 hSub)
        (fun _ hM => (Finset.mem_filter.mp hM).2) (fam := famH)).1
      have hBoundA := (card_le_weightedSum_projToFinCube baseNon
        (pred := (extEar ∉ ·)) (weight := avoidEarWeight sides baseNon.card)
        (fun sub hSub => card_triangulations_avoidEar_inter_eq hFive hBaseNonSub hBaseNonNC
          (earChord_mem_allEars _ _ _) (hEndDisjNC extAp hExtOr).1 (hEndDisjNC extAp hExtOr).2 hSub)
        (fun _ hM => (Finset.mem_filter.mp hM).2) (fam := famA)).1
      set excessH := weightedSum (withEarWeight sides baseNon.card) (projToFinCube baseNon famH) - famH.card
      have hLoH : thresh ≤ famH.card := hLoDeg
      have hHiH : famH.card ≤ 2 * bound := hHiDeg
      have hRC := cross_cube_range_cover hSides hBaseNonCard (avoidReal := famA.card)
        (excess := excessH) (crossIntersecting_projToFinCube baseNon hCrossHA)
        hBoundA (by change 4 * bound ≤ _; omega) (by change _ ≤ 3 * bound + excessH; omega)
      have hSumS := earDeg_add_avoid_eq_card famSweep extEar
      change famH.card + famA.card = famSweep.card at hSumS
      rw [hCardS, hIsoCard] at hSumS
      omega
    by_cases hPenHigh : thresh ≤ earDeg famSweep earPenult
    · have hLt := hDirectSplit apPenult apTop (Or.inl ⟨rfl, rfl⟩) hPenHigh hDegPenult
      omega
    · by_cases hTopHigh : thresh ≤ earDeg famSweep earTop
      · have hLt := hDirectSplit apTop apPenult (Or.inr ⟨rfl, rfl⟩) hTopHigh hDegTop'
        omega
      · 
        have hPoolSubS : sweepPool sides hFive false (half - 1) ⊆ allEars sides (by omega) := by
          intro c hC; rcases Finset.mem_image.mp hC with ⟨ap, _, rfl⟩; exact earChord_mem_allEars _ _ _
        have hTopInS : earTop ∈ sweepPool sides hFive false (half - 1) := by
          rw [hSweepPoolEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hAvoidOrigin : ∀ ap : Fin sides, cyclicAdj sides apTop ap → ap ≠ apPenult →
            earChord sides (by omega) ap ∉ sweepPool sides hFive false (half - 1) := by
          intro ap hAdjT hNeP hIn
          rcases Finset.mem_image.mp hIn with ⟨origAp, hOrig, hEq⟩
          have hApEq : origAp = ap := earChord_injective hFive hEq
          subst origAp
          have hCond := (Finset.mem_filter.mp hOrig).2
          have hApZ : ap.val = 0 := by
            rcases hAdjT with hR | hL
            · rw [hR]; simp [cyclicSucc_val, apTop, show sides - 1 + 1 = sides by omega]
            · exfalso; apply hNeP; apply Fin.ext
              have hV := congrArg Fin.val hL
              simp only [cyclicSucc_val, apTop] at hV
              have hLt := ap.isLt
              by_cases hWrap : ap.val + 1 < sides
              · rw [Nat.mod_eq_of_lt hWrap] at hV; dsimp [apPenult]; omega
              · have hTop : ap.val + 1 = sides := by omega
                rw [hTop, Nat.mod_self] at hV; omega
          rcases hCond with ⟨_, hF⟩ | ⟨hLo, _, _⟩ | hG
          · exact absurd hF (by decide)
          · omega
          · omega
        set famDone := earCompress hFive (sweepPool sides hFive false (half - 1)) apTop apPenult hAdjPT famSweep
        have hDoneCard : famDone.card = famStart.card := by
          rw [card_earCompress, hCardS, hIsoCard]
        have hDoneInter := intersectsOn_earCompress hFive hPoolSubS hAdjPT hTopInS hInterS
          (fun _ _ _ ap hAT hNP hIn => absurd hIn (hAvoidOrigin ap hAT hNP))
        set doneEars := insert earTop baseNon
        have hDonePoolEq : (sweepPool sides hFive false (half - 1)).erase earPenult = doneEars := by
          rw [hSweepPoolEq]
          have hPenNotIn : earPenult ∉ insert earTop baseNon := by
            simp only [Finset.mem_insert]
            rintro (hEq | hInBase)
            · have hV := congrArg Fin.val (earChord_injective hFive hEq)
              dsimp [apPenult, apTop] at hV; omega
            · exact (hEndDisjNC apPenult (Or.inl rfl)).1 hInBase
          exact Finset.erase_insert hPenNotIn
        rw [hDonePoolEq] at hDoneInter
        have hDoneEarsCard : doneEars.card = sides / 2 := by
          unfold doneEars
          rw [Finset.card_insert_of_notMem (hEndDisjNC apTop (Or.inr rfl)).1, hBaseNonCard]
          omega
        have hDoneEarsSub : doneEars ⊆ allEars sides (by omega) :=
          Finset.insert_subset (earChord_mem_allEars _ _ _) hBaseNonSub
        have hDoneEarsNC : ∀ chordA ∈ doneEars, ∀ chordB ∈ doneEars, ¬ ChordsCross chordA chordB := by
          intro chordA hA chordB hB
          rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
            rcases Finset.mem_insert.mp hB with rfl | hBMem
          · exact chordsCross_irrefl _
          · exact (hEndDisjNC apTop (Or.inr rfl)).2 chordB hBMem
          · exact fun h => (hEndDisjNC apTop (Or.inr rfl)).2 chordA hAMem (chordsCross_symm h)
          · exact hBaseNonNC chordA hAMem chordB hBMem
        
        have hBoundGeFive : 5 ≤ bound := by
          have hCatMono : ∀ a b : ℕ, a ≤ b → catalan a ≤ catalan b := by
            intro a b hLe
            induction hLe with
            | refl => exact le_rfl
            | @step m _ ih =>
                have hRec := catalan_recurrence m
                have hMul : (m + 2) * catalan m ≤ (m + 2) * catalan (m + 1) := by nlinarith
                exact ih.trans (Nat.le_of_mul_le_mul_left hMul (by omega))
          have hGe := hCatMono 3 (sides - 2 - 2) (by omega)
          rw [catalan_three] at hGe
          exact hGe
        have hDoneDegLe : ∀ ear ∈ doneEars, earDeg famDone ear ≤ 3 * bound := by
          intro ear hIn
          rcases Finset.mem_insert.mp hIn with rfl | hInBase
          · have hLe : earDeg famDone earTop ≤ earDeg famSweep earTop + earDeg famSweep earPenult :=
              earDeg_earCompress_dst_le hFive _ hAdjPT famSweep
            omega
          · rcases Finset.mem_image.mp hInBase with ⟨ap, hAp, rfl⟩
            rcases (Finset.mem_filter.mp hAp).2 with ⟨hLo, hHi, hOdd⟩
            have hNotAdjTop : ¬ cyclicAdj sides apTop ap := fun h =>
              (hEndDisjNC apTop (Or.inr rfl)).2 (earChord sides (by omega) ap) hInBase
                ((chordsCross_earChord_iff hFive apTop ap).mpr h)
            have hNotAdjPen : ¬ cyclicAdj sides apPenult ap := fun h =>
              (hEndDisjNC apPenult (Or.inl rfl)).2 (earChord sides (by omega) ap) hInBase
                ((chordsCross_earChord_iff hFive apPenult ap).mpr h)
            rw [earDeg_earCompress_outside hFive _ hAdjPT hNotAdjTop hNotAdjPen famSweep]
            by_cases hIsU : ap.val = 1
            · have hEq : ap = apUnit := Fin.ext hIsU
              rw [hEq]; exact hDegU
            · have hGeThree : 3 ≤ ap.val := by
                have hNePair : ap.val ≠ 2 := fun h => hOdd ⟨1, by omega⟩
                omega
              have hNeEven : ap.val ≠ 2 * (half - 1) := fun hE => hOdd ⟨half - 1, by omega⟩
              exact hDegOdds ap hGeThree (by omega) hOdd
        obtain ⟨hCardLe, hDegCube⟩ := card_le_weightedSum_projToFinCube doneEars
          (pred := fun _ => True) (weight := cubeWeight sides doneEars.card)
          (fun sub hSub => by
            simpa [earProj] using card_triangulations_inter_eq_noncrossing hFive hDoneEarsSub hDoneEarsNC hSub)
          (fun _ _ => trivial) (fam := famDone)
        set excess :=
          weightedSum (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) - famDone.card
        have hDegCubeBound : ∀ coord : Fin doneEars.card,
            weightedDeg (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) coord ≤
              3 * bound + excess := by
          intro coord
          have hC := hDegCube coord
          have hD := hDoneDegLe (doneEars.equivFin.symm coord).val
            (doneEars.equivFin.symm coord).property
          omega
        have hRC :
            weightedSum (cubeWeight sides doneEars.card) (projToFinCube doneEars famDone) +
              polyTriangCount (sides - 3) < polyTriangCount (sides - 1) + excess :=
          intersecting_cube_range_cover hSides hDoneEarsCard (excess := excess)
            (setIntersecting_projToFinCube doneEars hDoneInter) hDegCubeBound
        omega

end EarIntersectingTriangulations
