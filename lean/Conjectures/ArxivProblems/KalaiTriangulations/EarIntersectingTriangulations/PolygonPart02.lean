import Conjectures.ArxivProblems.KalaiTriangulations.EarIntersectingTriangulations.PolygonPart01

noncomputable section
namespace EarIntersectingTriangulations
open Finset

theorem card_triangulation_eq :
    ∀ sides : ℕ, 2 ≤ sides → Fintype.card (Triangulation sides) = polyTriangCount sides := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | ind sides ih =>
      intro hSides
      by_cases hBase : sides = 2
      · subst hBase
        have hUnique : Unique (Triangulation 2) :=
          { default := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
            uniq := fun tri => by
              apply Triangulation.ext
              exact Finset.card_eq_zero.mp tri.property.1 }
        rw [Fintype.card_unique]
        simp [polyTriangCount, catalan_zero]
      · obtain ⟨sub, rfl⟩ : ∃ sub, sides = sub + 3 := ⟨sides - 3, by omega⟩
        rw [Fintype.card_congr (apexDecompEquiv sub), Fintype.card_sigma]
        simp only [Fintype.card_prod]
        have hTerm : ∀ apex : Fin (sub + 1),
            Fintype.card (Triangulation (apex.val + 2)) *
              Fintype.card (Triangulation (sub + 2 - apex.val)) =
            catalan apex.val * catalan (sub - apex.val) := by
          intro apex
          have hApLt := apex.isLt
          rw [ih (apex.val + 2) (by omega) (by omega),
            ih (sub + 2 - apex.val) (by omega) (by omega)]
          unfold polyTriangCount
          rw [show apex.val + 2 - 2 = apex.val by omega,
            show sub + 2 - apex.val - 2 = sub - apex.val by omega]
        simp only [hTerm]
        unfold polyTriangCount
        rw [show sub + 3 - 2 = sub + 1 by omega, catalan_succ]

def embedBelowTop (sides : ℕ) (hsides : 4 ≤ sides) (chord : Chord (sides - 1)) :
    Chord sides where
  lo := ⟨chord.lo.val, by have := chord.lo.isLt; omega⟩
  hi := ⟨chord.hi.val, by have := chord.hi.isLt; omega⟩
  lo_add_pair_le := chord.lo_add_pair_le
  hi_add_succ_lt := by have := chord.hi_add_succ_lt; dsimp only; omega

theorem embedBelowTop_injective (sides : ℕ) (hsides : 4 ≤ sides) :
    Function.Injective (embedBelowTop sides hsides) := by
  intro chordA chordB hEq
  have hLo := congrArg (fun c : Chord sides => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord sides => c.hi.val) hEq
  exact Chord.ext (Fin.ext hLo) (Fin.ext hHi)

theorem chordsCross_embedBelowTop_iff (sides : ℕ) (hsides : 4 ≤ sides)
    (chordA chordB : Chord (sides - 1)) :
    ChordsCross (embedBelowTop sides hsides chordA) (embedBelowTop sides hsides chordB) ↔
      ChordsCross chordA chordB := Iff.rfl

theorem embedBelowTop_ne_topEar (sides : ℕ) (hsides : 4 ≤ sides)
    (chord : Chord (sides - 1)) :
    embedBelowTop sides hsides chord ≠ topEar sides hsides := by
  intro hEq
  have hLo := congrArg (fun c : Chord sides => c.lo.val) hEq
  have hHi := congrArg (fun c : Chord sides => c.hi.val) hEq
  rw [topEar_lo_val] at hLo
  rw [topEar_hi_val] at hHi
  dsimp [embedBelowTop] at hLo hHi
  have := chord.hi_add_succ_lt
  omega

theorem embedBelowTop_not_cross_topEar (sides : ℕ) (hsides : 4 ≤ sides)
    (chord : Chord (sides - 1)) :
    ¬ ChordsCross (topEar sides hsides) (embedBelowTop sides hsides chord) := by
  unfold ChordsCross
  rw [topEar_lo_val, topEar_hi_val]
  dsimp [embedBelowTop]
  have := chord.hi.isLt
  omega

theorem mem_tri_with_topEar_bounds {sides : ℕ} (hsides : 4 ≤ sides)
    {tri : Triangulation sides} (hTop : topEar sides hsides ∈ tri)
    {chord : Chord sides} (hIn : chord ∈ tri.val) (hNe : chord ≠ topEar sides hsides) :
    chord.hi.val < sides - 1 ∧ chord.hi.val + 1 < chord.lo.val + (sides - 1) := by
  have hNC := tri.property.2 (topEar sides hsides) hTop chord hIn
  unfold ChordsCross at hNC
  rw [topEar_lo_val, topEar_hi_val] at hNC
  have hGap := chord.lo_add_pair_le
  have hWrap := chord.hi_add_succ_lt
  have hHiLt := chord.hi.isLt
  have hNePair : ¬ (chord.lo.val = 0 ∧ chord.hi.val = sides - 2) := by
    rintro ⟨hL, hH⟩
    apply hNe
    exact Chord.ext (Fin.ext (by rw [topEar_lo_val]; exact hL))
      (Fin.ext (by rw [topEar_hi_val]; exact hH))
  omega

def topEarCutEquiv (sides : ℕ) (hsides : 4 ≤ sides) :
    { tri : Triangulation sides // topEar sides hsides ∈ tri } ≃ Triangulation (sides - 1) where
  toFun packed := by
    let stripped := packed.1.val.erase (topEar sides hsides)
    let subChords : Finset (Chord (sides - 1)) :=
      stripped.attach.image fun x =>
        let hMem := Finset.mem_erase.mp x.2
        let hB := mem_tri_with_topEar_bounds hsides packed.2 hMem.2 hMem.1
        { lo := ⟨x.1.lo.val, by have := chord_lo_lt_hi x.1; omega⟩
          hi := ⟨x.1.hi.val, hB.1⟩
          lo_add_pair_le := x.1.lo_add_pair_le
          hi_add_succ_lt := hB.2 }
    refine ⟨subChords, ?_, ?_⟩
    · have hInj : Function.Injective (fun x : { c // c ∈ stripped } =>
          ({ lo := ⟨x.1.lo.val, by
                have hM := Finset.mem_erase.mp x.2
                have hB := mem_tri_with_topEar_bounds hsides packed.2 hM.2 hM.1
                have := chord_lo_lt_hi x.1; omega⟩
             hi := ⟨x.1.hi.val, (mem_tri_with_topEar_bounds hsides packed.2
                (Finset.mem_erase.mp x.2).2 (Finset.mem_erase.mp x.2).1).1⟩
             lo_add_pair_le := x.1.lo_add_pair_le
             hi_add_succ_lt := (mem_tri_with_topEar_bounds hsides packed.2
                (Finset.mem_erase.mp x.2).2 (Finset.mem_erase.mp x.2).1).2 } : Chord (sides - 1))) := by
        intro x y hEq
        have hLo := congrArg (fun c : Chord (sides - 1) => c.lo.val) hEq
        have hHi := congrArg (fun c : Chord (sides - 1) => c.hi.val) hEq
        exact Subtype.ext (Chord.ext (Fin.ext hLo) (Fin.ext hHi))
      rw [Finset.card_image_of_injective _ hInj, Finset.card_attach,
        Finset.card_erase_of_mem packed.2, packed.1.property.1]
      omega
    · intro chordA hA chordB hB hCross
      rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
      exact packed.1.property.2 x.1 (Finset.mem_of_mem_erase x.2)
        y.1 (Finset.mem_of_mem_erase y.2) hCross
  invFun subTri := by
    let lifted := subTri.val.map ⟨embedBelowTop sides hsides, embedBelowTop_injective sides hsides⟩
    have hNotMem : topEar sides hsides ∉ lifted := by
      simp only [lifted, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨c, _, hEq⟩
      exact embedBelowTop_ne_topEar sides hsides c hEq
    refine ⟨⟨insert (topEar sides hsides) lifted, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_insert_of_notMem hNotMem, Finset.card_map, subTri.property.1]
      omega
    · intro chordA hA chordB hB
      rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
        rcases Finset.mem_insert.mp hB with rfl | hBMem
      · exact chordsCross_irrefl _
      · rcases Finset.mem_map.mp hBMem with ⟨origB, _, rfl⟩
        exact embedBelowTop_not_cross_topEar sides hsides origB
      · rcases Finset.mem_map.mp hAMem with ⟨origA, _, rfl⟩
        exact fun h => embedBelowTop_not_cross_topEar sides hsides origA (chordsCross_symm h)
      · rcases Finset.mem_map.mp hAMem with ⟨origA, hOrigA, rfl⟩
        rcases Finset.mem_map.mp hBMem with ⟨origB, hOrigB, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [chordsCross_embedBelowTop_iff]
        exact subTri.property.2 origA hOrigA origB hOrigB
  left_inv packed := by
    apply Subtype.ext
    apply Triangulation.ext
    ext c
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_erase, Function.Embedding.coeFn_mk]
    constructor
    · rintro (rfl | ⟨orig, ⟨origTop, ⟨hNe, hIn⟩, rfl⟩, rfl⟩)
      · exact packed.2
      · have hEq :
            embedBelowTop sides hsides
              { lo := ⟨origTop.lo.val, by
                  have hB := mem_tri_with_topEar_bounds hsides packed.2 hIn hNe
                  have := chord_lo_lt_hi origTop; omega⟩
                hi := ⟨origTop.hi.val, (mem_tri_with_topEar_bounds hsides packed.2 hIn hNe).1⟩
                lo_add_pair_le := origTop.lo_add_pair_le
                hi_add_succ_lt := (mem_tri_with_topEar_bounds hsides packed.2 hIn hNe).2 } =
              origTop := by
          apply Chord.ext <;> apply Fin.ext <;> rfl
        rwa [hEq]
    · intro hIn
      by_cases hEq : c = topEar sides hsides
      · exact Or.inl hEq
      · right
        refine ⟨_, ⟨c, ⟨hEq, hIn⟩, rfl⟩, ?_⟩
        apply Chord.ext <;> apply Fin.ext <;> rfl
  right_inv subTri := by
    apply Triangulation.ext
    ext c
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨d, ⟨hNe, rfl | ⟨orig, hOrig, rfl⟩⟩, hEq⟩
      · exact absurd rfl hNe
      · have hOrigEq : orig = c := by
          rw [← hEq]; apply Chord.ext <;> apply Fin.ext <;> rfl
        rwa [← hOrigEq]
    · intro hIn
      refine ⟨embedBelowTop sides hsides c,
        ⟨embedBelowTop_ne_topEar sides hsides c, Or.inr ⟨c, hIn, rfl⟩⟩, ?_⟩
      apply Chord.ext <;> apply Fin.ext <;> rfl

theorem mem_topEarCutEquiv_iff {sides : ℕ} (hsides : 4 ≤ sides)
    (packed : { tri : Triangulation sides // topEar sides hsides ∈ tri })
    (chord : Chord (sides - 1)) :
    chord ∈ topEarCutEquiv sides hsides packed ↔
      embedBelowTop sides hsides chord ∈ packed.1 := by
  have hInv :
      embedBelowTop sides hsides chord ∈ packed.1 ↔
        embedBelowTop sides hsides chord ∈
          ((topEarCutEquiv sides hsides).symm (topEarCutEquiv sides hsides packed)).1 := by
    rw [Equiv.symm_apply_apply]
  rw [hInv]
  change chord ∈ (topEarCutEquiv sides hsides packed).val ↔
    embedBelowTop sides hsides chord ∈
      insert (topEar sides hsides)
        ((topEarCutEquiv sides hsides packed).val.map
          ⟨embedBelowTop sides hsides, embedBelowTop_injective sides hsides⟩)
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · intro hIn
    exact Or.inr ⟨chord, hIn, rfl⟩
  · rintro (hEq | ⟨orig, hOrig, hEq⟩)
    · exact absurd hEq (embedBelowTop_ne_topEar sides hsides chord)
    · dsimp only [Function.Embedding.coeFn_mk] at hEq
      rwa [← embedBelowTop_injective sides hsides hEq]

def earCutEquiv (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) :
    { tri : Triangulation sides // earChord sides hsides apex ∈ tri } ≃
      Triangulation (sides - 1) :=
  let shift := sides - 1 - apex.val
  have hRotApex : rotateVertex sides shift apex = topApex sides hsides := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apex.val + (sides - 1 - apex.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotEar : rotateChord sides shift (earChord sides hsides apex) = topEar sides hsides := by
    rw [rotateChord_earChord, hRotApex]; rfl
  let rotSub : { tri : Triangulation sides // earChord sides hsides apex ∈ tri } ≃
      { tri : Triangulation sides // topEar sides hsides ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1) }
  rotSub.trans (topEarCutEquiv sides hsides)

theorem card_earStar {sides : ℕ} (hsides : 4 ≤ sides) {ear : Chord sides}
    (hEar : ear ∈ allEars sides hsides) :
    (earStar sides ear).card = polyTriangCount (sides - 1) := by
  rcases Finset.mem_image.mp hEar with ⟨apex, _, rfl⟩
  have hCardSub :
      (earStar sides (earChord sides hsides apex)).card =
        Fintype.card { tri : Triangulation sides // earChord sides hsides apex ∈ tri } := by
    unfold earStar
    rw [Fintype.card_subtype]
  rw [hCardSub, Fintype.card_congr (earCutEquiv sides hsides apex),
    card_triangulation_eq (sides - 1) (by omega)]

theorem exists_interior_ear :
    ∀ sides : ℕ, ∀ hsides : 4 ≤ sides,
      ∀ tri : Triangulation sides,
        ∃ apex : Fin sides, 1 ≤ apex.val ∧ apex.val + 1 < sides ∧
          earChord sides hsides apex ∈ tri := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | ind sides ih =>
      intro hsides tri
      by_cases hQuad : sides = 4
      · subst hQuad
        have hCard : tri.val.card = 1 := tri.property.1
        obtain ⟨c, hIn⟩ := Finset.card_pos.mp (by omega : 0 < tri.val.card)
        have hLo := c.lo_add_pair_le
        have hWrap := c.hi_add_succ_lt
        have hHiLt := c.hi.isLt
        by_cases hAtOrigin : c.lo.val = 0
        · refine ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hInt := earChord_interior_vals hsides ⟨1, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hInt
          have hEq : earChord 4 hsides ⟨1, by omega⟩ = c :=
            Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [hEq]
        · refine ⟨⟨2, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hInt := earChord_interior_vals hsides ⟨2, by omega⟩
            (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hInt
          have hEq : earChord 4 hsides ⟨2, by omega⟩ = c :=
            Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          rwa [hEq]
      · obtain ⟨sub, rfl⟩ : ∃ sub, sides = sub + 3 := ⟨sides - 3, by omega⟩
        have hSubGe : 2 ≤ sub := by omega
        set dec := apexDecompEquiv sub tri
        set apex := dec.1
        set leftTri := dec.2.1
        set rightTri := dec.2.2
        have hRec : assembleApexTriang sub apex leftTri rightTri = tri :=
          (apexDecompEquiv sub).left_inv tri
        by_cases hApOrigin : apex.val = 0
        · 
          have hRightGe : 4 ≤ sub + 2 - apex.val := by omega
          obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
            ih (sub + 2 - apex.val) (by omega) hRightGe rightTri
          have hSubInt := earChord_interior_vals hRightGe subAp hSubLo hSubHi
          refine ⟨⟨subAp.val + (apex.val + 1), by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
          have hFullInt := earChord_interior_vals hsides
            ⟨subAp.val + (apex.val + 1), by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          dsimp only at hFullInt
          have hLiftEq :
              earChord (sub + 3) hsides ⟨subAp.val + (apex.val + 1), by omega⟩ =
                embedRightChord sub apex (earChord (sub + 2 - apex.val) hRightGe subAp) := by
            apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedRightChord] <;> omega
          rw [hLiftEq, ← hRec, mem_triangulation_iff]
          simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          left; left; right
          exact ⟨earChord (sub + 2 - apex.val) hRightGe subAp, hSubEar, rfl⟩
        · by_cases hApUnit : apex.val = 1
          · 
            refine ⟨⟨1, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hFullInt := earChord_interior_vals hsides
              ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hFullInt
            rw [← hRec, mem_triangulation_iff]
            simp only [assembleApexTriang, Finset.mem_union]
            left; right
            unfold leftSepSet
            rw [dif_pos (by omega), Finset.mem_singleton]
            apply Chord.ext <;> apply Fin.ext <;> dsimp only <;> omega
          · 
            have hLeftGe : 4 ≤ apex.val + 2 := by omega
            have hApLt := apex.isLt
            obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
              ih (apex.val + 2) (by omega) hLeftGe leftTri
            have hSubInt := earChord_interior_vals hLeftGe subAp hSubLo hSubHi
            refine ⟨⟨subAp.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hFullInt := earChord_interior_vals hsides
              ⟨subAp.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hFullInt
            have hLiftEq :
                earChord (sub + 3) hsides ⟨subAp.val, by omega⟩ =
                  embedLeftChord sub apex (earChord (apex.val + 2) hLeftGe subAp) := by
              apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedLeftChord] <;> omega
            rw [hLiftEq, ← hRec, mem_triangulation_iff]
            simp only [assembleApexTriang, Finset.mem_union, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            left; left; left
            exact ⟨earChord (apex.val + 2) hLeftGe subAp, hSubEar, rfl⟩

theorem exists_ear_mem {sides : ℕ} (hsides : 4 ≤ sides) (tri : Triangulation sides) :
    ∃ apex : Fin sides, earChord sides hsides apex ∈ tri := by
  obtain ⟨apex, _, _, hMem⟩ := exists_interior_ear sides hsides tri
  exact ⟨apex, hMem⟩

theorem card_ears_pos {sides : ℕ} (hsides : 4 ≤ sides) (tri : Triangulation sides) :
    1 ≤ ((allEars sides hsides).filter (· ∈ tri)).card := by
  obtain ⟨apex, hMem⟩ := exists_ear_mem hsides tri
  exact Finset.card_pos.mpr ⟨earChord sides hsides apex,
    Finset.mem_filter.mpr ⟨earChord_mem_allEars sides hsides apex, hMem⟩⟩

theorem pair_le_card_ears {sides : ℕ} (hSides : 5 ≤ sides) (tri : Triangulation sides) :
    2 ≤ ((allEars sides (by omega)).filter (· ∈ tri)).card := by
  obtain ⟨apexA, hInA⟩ := exists_ear_mem (by omega : 4 ≤ sides) tri
  set shift := sides - 1 - apexA.val
  have hRotApex : rotateVertex sides shift apexA = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show apexA.val + (sides - 1 - apexA.val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  set rotTri := rotateTriangulation sides shift tri
  have hTopIn : topEar sides (by omega) ∈ rotTri := by
    change earChord sides (by omega) (topApex sides (by omega)) ∈ rotTri
    rw [← hRotApex, ← rotateChord_earChord, mem_rotateTriangulation_iff]
    exact hInA
  set cutTri := topEarCutEquiv sides (by omega) ⟨rotTri, hTopIn⟩
  obtain ⟨subAp, hSubLo, hSubHi, hSubEar⟩ :=
    exists_interior_ear (sides - 1) (by omega) cutTri
  have hSubInt := earChord_interior_vals (by omega : 4 ≤ sides - 1) subAp hSubLo hSubHi
  set liftAp : Fin sides := ⟨subAp.val, by omega⟩
  have hFullInt := earChord_interior_vals (by omega : 4 ≤ sides) liftAp
    (by dsimp only [liftAp]; omega) (by dsimp only [liftAp]; omega)
  dsimp only [liftAp] at hFullInt
  have hLiftEq : earChord sides (by omega) liftAp =
      embedBelowTop sides (by omega) (earChord (sides - 1) (by omega) subAp) := by
    apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedBelowTop, liftAp] <;> omega
  have hLiftInRot : earChord sides (by omega) liftAp ∈ rotTri := by
    rw [hLiftEq, ← mem_topEarCutEquiv_iff (by omega) ⟨rotTri, hTopIn⟩]
    exact hSubEar
  set apexB := (rotateVertex sides shift).symm liftAp
  have hInB : earChord sides (by omega) apexB ∈ tri := by
    rw [← mem_rotateTriangulation_iff sides shift, rotateChord_earChord, Equiv.apply_symm_apply]
    exact hLiftInRot
  have hNeEar : earChord sides (by omega) apexA ≠ earChord sides (by omega) apexB := by
    intro hEq
    have hApEq := earChord_injective hSides hEq
    have hRotEq := congrArg (rotateVertex sides shift) hApEq
    rw [hRotApex, Equiv.apply_symm_apply] at hRotEq
    have hVal := congrArg Fin.val hRotEq
    dsimp [topApex, liftAp] at hVal
    omega
  have hPairSub :
      ({earChord sides (by omega) apexA, earChord sides (by omega) apexB} : Finset (Chord sides)) ⊆
        (allEars sides (by omega)).filter (· ∈ tri) := by
    intro c hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨earChord_mem_allEars _ _ _, hInA⟩
    · exact Finset.mem_filter.mpr ⟨earChord_mem_allEars _ _ _, hInB⟩
  calc
    2 = ({earChord sides (by omega) apexA,
          earChord sides (by omega) apexB} : Finset (Chord sides)).card :=
        (Finset.card_pair hNeEar).symm
    _ ≤ ((allEars sides (by omega)).filter (· ∈ tri)).card := Finset.card_le_card hPairSub

theorem card_noncrossing_ears_le_half {sides : ℕ} (hSides : 5 ≤ sides)
    {earSet : Finset (Chord sides)} (hSub : earSet ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) :
    2 * earSet.card ≤ sides := by
  set apices := Finset.univ.filter (fun apex : Fin sides => earChord sides (by omega) apex ∈ earSet)
  have hCardEq : apices.card = earSet.card := by
    have hImg : apices.image (earChord sides (by omega)) = earSet := by
      ext c
      simp only [apices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨apex, hIn, rfl⟩; exact hIn
      · intro hIn
        rcases Finset.mem_image.mp (hSub hIn) with ⟨apex, _, rfl⟩
        exact ⟨apex, hIn, rfl⟩
    rw [← hImg, Finset.card_image_of_injective _ (earChord_injective hSides)]
  have hDisj : Disjoint apices (apices.image cyclicSucc) := by
    refine Finset.disjoint_left.mpr fun apex hIn hImg => ?_
    rcases Finset.mem_image.mp hImg with ⟨predAp, hPredIn, hEq⟩
    have hCross : ChordsCross (earChord sides (by omega) predAp) (earChord sides (by omega) apex) :=
      (chordsCross_earChord_iff hSides predAp apex).mpr (Or.inl hEq.symm)
    exact hNonCross _ (Finset.mem_filter.mp hPredIn).2 _ (Finset.mem_filter.mp hIn).2 hCross
  have hUnionLe : (apices ∪ apices.image cyclicSucc).card ≤ sides := by
    calc
      (apices ∪ apices.image cyclicSucc).card ≤ (Finset.univ : Finset (Fin sides)).card :=
        Finset.card_le_univ _
      _ = sides := by rw [Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hDisj,
    Finset.card_image_of_injective _ (cyclicSucc_injective sides), hCardEq] at hUnionLe
  omega

theorem card_triangulations_superset_noncrossing :
    ∀ sides : ℕ, ∀ hsides : 4 ≤ sides,
      ∀ earSet : Finset (Chord sides),
        earSet ⊆ allEars sides hsides →
        (∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) →
        (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card =
          polyTriangCount (sides - earSet.card) := by
  intro sides
  induction sides using Nat.strong_induction_on with
  | ind sides ih =>
      intro hsides earSet hSub hNonCross
      by_cases hEmpty : earSet = ∅
      · subst hEmpty
        simp only [Finset.empty_subset, Finset.filter_true, Finset.card_univ,
          Finset.card_empty, Nat.sub_zero]
        exact card_triangulation_eq sides (by omega)
      · obtain ⟨pivotEar, hPivotIn⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        set rest := earSet.erase pivotEar
        by_cases hQuad : sides = 4
        · subst hQuad
          have hRestEmpty : rest = ∅ := by
            by_contra hNotEmpty
            obtain ⟨otherEar, hOther⟩ := Finset.nonempty_iff_ne_empty.mpr hNotEmpty
            rcases Finset.mem_erase.mp hOther with ⟨hNe, hOtherIn⟩
            
            have hA := hSub hPivotIn
            have hB := hSub hOtherIn
            have hNC := hNonCross pivotEar hPivotIn otherEar hOtherIn
            have hPairChoice : ∀ c ∈ allEars 4 (by omega),
                (c.lo.val = 0 ∧ c.hi.val = 2) ∨ (c.lo.val = 1 ∧ c.hi.val = 3) := by
              intro c _
              have hGap := c.lo_add_pair_le
              have hWrap := c.hi_add_succ_lt
              have hHi := c.hi.isLt
              omega
            rcases hPairChoice pivotEar hA with ⟨hPL, hPH⟩ | ⟨hPL, hPH⟩ <;>
              rcases hPairChoice otherEar hB with ⟨hOL, hOH⟩ | ⟨hOL, hOH⟩
            · exact hNe (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
            · exact hNC (Or.inl (by omega))
            · exact hNC (Or.inr (by omega))
            · exact hNe (Chord.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          have hSingle : earSet = {pivotEar} := by
            have hEraseEmpty : earSet.erase pivotEar = ∅ := hRestEmpty
            rw [← Finset.insert_erase hPivotIn, hEraseEmpty]
            rfl
          rw [hSingle, Finset.card_singleton]
          have hStarEq :
              Finset.univ.filter (fun tri : Triangulation 4 => ({pivotEar} : Finset (Chord 4)) ⊆ tri.val) =
                earStar 4 pivotEar := by
            ext tri; simp [earStar]
          rw [hStarEq]
          exact card_earStar (by omega) (hSub hPivotIn)
        · have hFive : 5 ≤ sides := by omega
          rcases Finset.mem_image.mp (hSub hPivotIn) with ⟨pivotAp, _, rfl⟩
          set shift := sides - 1 - pivotAp.val
          have hRotApex : rotateVertex sides shift pivotAp = topApex sides hsides := by
            apply Fin.ext
            simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
            rw [show pivotAp.val + (sides - 1 - pivotAp.val) = sides - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hRotPivot :
              rotateChord sides shift (earChord sides hsides pivotAp) = topEar sides hsides := by
            rw [rotateChord_earChord, hRotApex]; rfl
          set rotRest := rest.image (rotateChord sides shift)
          have hRotCard :
              (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card =
              (Finset.univ.filter (fun tri : Triangulation sides =>
                topEar sides hsides ∈ tri ∧ rotRest ⊆ tri.val)).card := by
            refine Finset.card_bij (fun tri _ => rotateTriangulation sides shift tri) ?_ ?_ ?_
            · intro tri hMem
              have hSubTri := (Finset.mem_filter.mp hMem).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [← hRotPivot, mem_rotateTriangulation_iff]
                exact hSubTri hPivotIn
              · intro c hC
                rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
                exact (mem_rotateTriangulation_iff sides shift orig tri).mpr
                  (hSubTri (Finset.mem_of_mem_erase hOrig))
            · intro triA _ triB _ hEq
              exact (rotateTriangulation sides shift).injective hEq
            · intro tri hMem
              rcases (Finset.mem_filter.mp hMem).2 with ⟨hTopIn, hRestIn⟩
              refine ⟨(rotateTriangulation sides shift).symm tri,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                (rotateTriangulation sides shift).apply_symm_apply tri⟩
              intro c hC
              rw [← mem_triangulation_iff]
              by_cases hEq : c = earChord sides hsides pivotAp
              · subst hEq
                rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotPivot]
                exact hTopIn
              · rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply]
                exact hRestIn (Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hEq, hC⟩, rfl⟩)
          
          have hRotRestInterior : ∀ c ∈ rotRest,
              ∃ subAp : Fin (sides - 1),
                1 ≤ subAp.val ∧ subAp.val + 1 < sides - 1 ∧
                c = embedBelowTop sides hsides (earChord (sides - 1) (by omega) subAp) := by
            intro c hC
            rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
            rcases Finset.mem_erase.mp hOrig with ⟨hNe, hOrigIn⟩
            have hOrigEar : orig ∈ allEars sides hsides := hSub hOrigIn
            have hRotEar : rotateChord sides shift orig ∈ allEars sides hsides :=
              (rotateChord_mem_allEars_iff sides hsides shift orig).mpr hOrigEar
            rcases Finset.mem_image.mp hRotEar with ⟨rotAp, _, hEqRot⟩
            have hNeTop : rotAp ≠ topApex sides hsides := by
              intro hEqAp
              apply hNe
              apply (rotateChord sides shift).injective
              rw [hRotPivot, ← hEqRot, hEqAp]; rfl
            have hNotCross : ¬ ChordsCross (topEar sides hsides) (earChord sides hsides rotAp) := by
              rw [hEqRot, ← hRotPivot, chordsCross_rotateChord_iff]
              exact hNonCross _ hPivotIn _ hOrigIn
            have hNotAdj : ¬ cyclicAdj sides (topApex sides hsides) rotAp := by
              intro hAdj
              exact hNotCross ((chordsCross_earChord_iff hFive _ _).mpr hAdj)
            have hApLt : rotAp.val < sides - 1 := by
              have hLt := rotAp.isLt
              have hNeVal : rotAp.val ≠ sides - 1 := fun h => hNeTop (Fin.ext h)
              omega
            have hNotOrigin : rotAp.val ≠ 0 := by
              intro hAtOrigin
              apply hNotAdj
              left
              apply Fin.ext
              simp only [cyclicSucc_val, topApex, Nat.sub_add_cancel (by omega : 1 ≤ sides),
                Nat.mod_self, hAtOrigin]
            have hNotPenult : rotAp.val ≠ sides - 2 := by
              intro hP
              apply hNotAdj
              right
              apply Fin.ext
              simp only [cyclicSucc_val, topApex, hP, show sides - 2 + 1 = sides - 1 by omega,
                Nat.mod_eq_of_lt (by omega : sides - 1 < sides)]
            refine ⟨⟨rotAp.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
            have hIntFull := earChord_interior_vals hsides rotAp (by omega) (by omega)
            have hIntSub := earChord_interior_vals (by omega : 4 ≤ sides - 1)
              ⟨rotAp.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            dsimp only at hIntSub
            rw [← hEqRot]
            apply Chord.ext <;> apply Fin.ext <;> dsimp only [embedBelowTop] <;> omega
          set subRest : Finset (Chord (sides - 1)) :=
            rotRest.preimage (embedBelowTop sides hsides)
              (embedBelowTop_injective sides hsides).injOn
          have hSubRestImg : subRest.image (embedBelowTop sides hsides) = rotRest := by
            ext c
            simp only [subRest, Finset.mem_image, Finset.mem_preimage]
            constructor
            · rintro ⟨orig, hIn, rfl⟩; exact hIn
            · intro hC
              obtain ⟨subAp, _, _, hEq⟩ := hRotRestInterior c hC
              refine ⟨earChord (sides - 1) (by omega) subAp, ?_, hEq.symm⟩
              rwa [← hEq]
          have hSubRestCard : subRest.card = rest.card := by
            have hA : subRest.card = rotRest.card := by
              rw [← hSubRestImg, Finset.card_image_of_injective _ (embedBelowTop_injective sides hsides)]
            have hB : rotRest.card = rest.card :=
              Finset.card_image_of_injective _ (rotateChord sides shift).injective
            omega
          have hSubRestEars : subRest ⊆ allEars (sides - 1) (by omega) := by
            intro c hC
            have hEmbedIn : embedBelowTop sides hsides c ∈ rotRest := Finset.mem_preimage.mp hC
            obtain ⟨subAp, _, _, hEq⟩ := hRotRestInterior _ hEmbedIn
            have hCEq : c = earChord (sides - 1) (by omega) subAp :=
              embedBelowTop_injective sides hsides hEq
            rw [hCEq]
            exact earChord_mem_allEars _ _ _
          have hSubRestNC : ∀ chordA ∈ subRest, ∀ chordB ∈ subRest, ¬ ChordsCross chordA chordB := by
            intro chordA hA chordB hB
            rw [← chordsCross_embedBelowTop_iff sides hsides]
            have hAIn : embedBelowTop sides hsides chordA ∈ rotRest := Finset.mem_preimage.mp hA
            have hBIn : embedBelowTop sides hsides chordB ∈ rotRest := Finset.mem_preimage.mp hB
            rcases Finset.mem_image.mp hAIn with ⟨origA, hOrigA, hEqA⟩
            rcases Finset.mem_image.mp hBIn with ⟨origB, hOrigB, hEqB⟩
            rw [← hEqA, ← hEqB, chordsCross_rotateChord_iff]
            exact hNonCross origA (Finset.mem_of_mem_erase hOrigA)
              origB (Finset.mem_of_mem_erase hOrigB)
          have hCutCard :
              (Finset.univ.filter (fun tri : Triangulation sides =>
                topEar sides hsides ∈ tri ∧ rotRest ⊆ tri.val)).card =
              (Finset.univ.filter (fun tri : Triangulation (sides - 1) =>
                subRest ⊆ tri.val)).card := by
            refine Finset.card_bij
              (fun tri hMem => topEarCutEquiv sides hsides ⟨tri, (Finset.mem_filter.mp hMem).2.1⟩)
              ?_ ?_ ?_
            · intro tri hMem
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              intro c hC
              rw [← mem_triangulation_iff, mem_topEarCutEquiv_iff]
              exact (Finset.mem_filter.mp hMem).2.2 (Finset.mem_preimage.mp hC)
            · intro triA hA triB hB hEq
              exact congrArg Subtype.val ((topEarCutEquiv sides hsides).injective hEq)
            · intro subTri hMem
              set lifted := (topEarCutEquiv sides hsides).symm subTri
              refine ⟨lifted.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lifted.2, ?_⟩,
                (topEarCutEquiv sides hsides).apply_symm_apply subTri⟩
              intro c hC
              rw [← hSubRestImg] at hC
              rcases Finset.mem_image.mp hC with ⟨orig, hOrig, rfl⟩
              have hInSub : orig ∈ subTri := (Finset.mem_filter.mp hMem).2 hOrig
              rw [← (topEarCutEquiv sides hsides).apply_symm_apply subTri,
                mem_topEarCutEquiv_iff] at hInSub
              exact hInSub
          have hEarCard : earSet.card = rest.card + 1 :=
            (Finset.card_erase_add_one hPivotIn).symm
          rw [hRotCard, hCutCard, ih (sides - 1) (by omega) (by omega) subRest hSubRestEars hSubRestNC,
            hSubRestCard, hEarCard]
          congr 1
          omega

theorem ear_extension_exists {sides : ℕ} (hsides : 4 ≤ sides) {earSet : Finset (Chord sides)}
    (hSub : earSet ⊆ allEars sides hsides)
    (hNonCross : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB) :
    ∃ tri : Triangulation sides, earSet ⊆ tri.val := by
  have hPos : 0 < (Finset.univ.filter (fun tri : Triangulation sides => earSet ⊆ tri.val)).card := by
    rw [card_triangulations_superset_noncrossing sides hsides earSet hSub hNonCross]
    exact polyTriangCount_pos _
  obtain ⟨tri, hMem⟩ := Finset.card_pos.mp hPos
  exact ⟨tri, (Finset.mem_filter.mp hMem).2⟩

theorem card_triangulations_mustHave_mustAvoid {sides : ℕ} (hsides : 4 ≤ sides)
    (mustAvoid : Finset (Chord sides)) :
    ∀ mustHave : Finset (Chord sides),
      Disjoint mustHave mustAvoid →
      mustHave ∪ mustAvoid ⊆ allEars sides hsides →
      (∀ chordA ∈ mustHave ∪ mustAvoid, ∀ chordB ∈ mustHave ∪ mustAvoid, ¬ ChordsCross chordA chordB) →
      mustHave.card + mustAvoid.card + 2 ≤ sides →
      (Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint mustAvoid tri.val)).card =
      earAvoidWeight (sides - mustHave.card - mustAvoid.card - 2) mustAvoid.card := by
  induction mustAvoid using Finset.induction_on with
  | empty =>
      intro mustHave _ hSub hNC _
      simp only [Finset.disjoint_empty_left, and_true, Finset.card_empty, Nat.sub_zero,
        earAvoidWeight_base]
      rw [Finset.union_empty] at hSub hNC
      rw [card_triangulations_superset_noncrossing sides hsides mustHave hSub hNC]
      rfl
  | @insert ear rest hNotMem ih =>
      intro mustHave hDisj hSub hNC hBound
      have hEarNotHave : ear ∉ mustHave :=
        Finset.disjoint_right.mp hDisj (Finset.mem_insert_self ear rest)
      have hDisjRest : Disjoint mustHave rest :=
        hDisj.mono_right (Finset.subset_insert ear rest)
      have hDisjIns : Disjoint (insert ear mustHave) rest :=
        Finset.disjoint_insert_left.mpr ⟨hNotMem, hDisjRest⟩
      have hSubRest : mustHave ∪ rest ⊆ allEars sides hsides :=
        (Finset.union_subset_union_right (Finset.subset_insert ear rest)).trans hSub
      have hUnionEq : insert ear mustHave ∪ rest = mustHave ∪ insert ear rest := by
        ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hNCRest : ∀ chordA ∈ mustHave ∪ rest, ∀ chordB ∈ mustHave ∪ rest,
          ¬ ChordsCross chordA chordB := fun chordA hA chordB hB =>
        hNC chordA (Finset.union_subset_union_right (Finset.subset_insert ear rest) hA)
          chordB (Finset.union_subset_union_right (Finset.subset_insert ear rest) hB)
      have hNCIns : ∀ chordA ∈ insert ear mustHave ∪ rest, ∀ chordB ∈ insert ear mustHave ∪ rest,
          ¬ ChordsCross chordA chordB := by
        rw [hUnionEq]; exact hNC
      have hCardInsAvoid : (insert ear rest).card = rest.card + 1 :=
        Finset.card_insert_of_notMem hNotMem
      have hCardInsHave : (insert ear mustHave).card = mustHave.card + 1 :=
        Finset.card_insert_of_notMem hEarNotHave
      set allRest := Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint rest tri.val)
      set withEar := Finset.univ.filter (fun tri : Triangulation sides =>
        insert ear mustHave ⊆ tri.val ∧ Disjoint rest tri.val)
      set withoutEar := Finset.univ.filter (fun tri : Triangulation sides =>
        mustHave ⊆ tri.val ∧ Disjoint (insert ear rest) tri.val)
      have hPartDisj : Disjoint withoutEar withEar := by
        refine Finset.disjoint_left.mpr fun tri hWo hW => ?_
        have hNo := Finset.disjoint_left.mp (Finset.mem_filter.mp hWo).2.2 (Finset.mem_insert_self ear rest)
        have hYes := (Finset.mem_filter.mp hW).2.1 (Finset.mem_insert_self ear mustHave)
        exact hNo hYes
      have hPartUnion : withoutEar ∪ withEar = allRest := by
        ext tri
        simp only [withoutEar, withEar, allRest, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.insert_subset_iff, Finset.disjoint_insert_left]
        tauto
      have hAddCard : withoutEar.card + withEar.card = allRest.card := by
        rw [← Finset.card_union_of_disjoint hPartDisj, hPartUnion]
      have hAllRestEq := ih mustHave hDisjRest hSubRest hNCRest (by omega)
      have hWithEarEq := ih (insert ear mustHave) hDisjIns (by rwa [hUnionEq]) hNCIns (by omega)
      rw [hCardInsAvoid]
      rw [hCardInsHave] at hWithEarEq
      have hSlackEq :
          sides - mustHave.card - rest.card - 2 =
            (sides - mustHave.card - (rest.card + 1) - 2) + 1 := by omega
      have hSlackEqIns :
          sides - (mustHave.card + 1) - rest.card - 2 =
            sides - mustHave.card - (rest.card + 1) - 2 := by omega
      rw [hSlackEq] at hAllRestEq
      rw [hSlackEqIns] at hWithEarEq
      have hSubEq : withoutEar.card = allRest.card - withEar.card := by omega
      rw [hSubEq, hAllRestEq, hWithEarEq, ← earAvoidWeight_succ]

theorem card_triangulations_inter_eq_noncrossing {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      baseEars.filter (· ∈ tri) = sub)).card =
    cubeWeight sides baseEars.card sub.card := by
  have hFilterEq :
      Finset.univ.filter (fun tri : Triangulation sides => baseEars.filter (· ∈ tri) = sub) =
      Finset.univ.filter (fun tri : Triangulation sides =>
        sub ⊆ tri.val ∧ Disjoint (baseEars \ sub) tri.val) := by
    ext tri
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left,
      Finset.mem_sdiff, mem_triangulation_iff]
    constructor
    · intro hEq
      refine ⟨fun c hC => ?_, fun c hDiff hIn => ?_⟩
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := by rwa [hEq]
        exact (Finset.mem_filter.mp hM).2
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := Finset.mem_filter.mpr ⟨hDiff.1, hIn⟩
        rw [hEq] at hM
        exact hDiff.2 hM
    · rintro ⟨hHave, hAvoid⟩
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        by_contra hNotSub
        exact hAvoid ⟨hInBase, hNotSub⟩ hInTri
      · intro hInSub
        exact ⟨hSub hInSub, hHave hInSub⟩
  have hHalf := card_noncrossing_ears_le_half hSides hBase hNonCross
  have hUnion : sub ∪ (baseEars \ sub) = baseEars := Finset.union_sdiff_of_subset hSub
  have hSdiffCard : (baseEars \ sub).card = baseEars.card - sub.card :=
    Finset.card_sdiff_of_subset hSub
  have hSubLe : sub.card ≤ baseEars.card := Finset.card_le_card hSub
  rw [hFilterEq,
    card_triangulations_mustHave_mustAvoid (by omega) (baseEars \ sub) sub
      Finset.disjoint_sdiff (by rwa [hUnion]) (by rwa [hUnion]) (by omega)]
  unfold cubeWeight
  rw [hSdiffCard]
  congr 1
  omega

theorem card_triangulations_withEar_inter_eq {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)} {extEar : Chord sides}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hExt : extEar ∈ allEars sides (by omega))
    (hExtNot : extEar ∉ baseEars)
    (hExtNC : ∀ ear ∈ baseEars, ¬ ChordsCross extEar ear)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub)).card =
    withEarWeight sides baseEars.card sub.card := by
  have hFilterEq :
      Finset.univ.filter (fun tri : Triangulation sides =>
        extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub) =
      Finset.univ.filter (fun tri : Triangulation sides =>
        insert extEar sub ⊆ tri.val ∧ Disjoint (baseEars \ sub) tri.val) := by
    ext tri
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
      Finset.disjoint_left, Finset.mem_sdiff, mem_triangulation_iff]
    constructor
    · rintro ⟨hExtIn, hEq⟩
      refine ⟨⟨hExtIn, fun c hC => ?_⟩, fun c hDiff hIn => ?_⟩
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := by rwa [hEq]
        exact (Finset.mem_filter.mp hM).2
      · have hM : c ∈ baseEars.filter (· ∈ tri.val) := Finset.mem_filter.mpr ⟨hDiff.1, hIn⟩
        rw [hEq] at hM
        exact hDiff.2 hM
    · rintro ⟨⟨hExtIn, hHave⟩, hAvoid⟩
      refine ⟨hExtIn, ?_⟩
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hInBase, hInTri⟩
        by_contra hNotSub
        exact hAvoid ⟨hInBase, hNotSub⟩ hInTri
      · intro hInSub
        exact ⟨hSub hInSub, hHave hInSub⟩
  have hExtNotSub : extEar ∉ sub := fun h => hExtNot (hSub h)
  have hExtNotDiff : extEar ∉ baseEars \ sub := fun h => hExtNot (Finset.mem_sdiff.mp h).1
  have hUnion : insert extEar sub ∪ (baseEars \ sub) = insert extEar baseEars := by
    rw [Finset.insert_union, Finset.union_sdiff_of_subset hSub]
  have hInsEars : insert extEar baseEars ⊆ allEars sides (by omega) :=
    Finset.insert_subset hExt hBase
  have hInsNC : ∀ chordA ∈ insert extEar baseEars, ∀ chordB ∈ insert extEar baseEars,
      ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB
    rcases Finset.mem_insert.mp hA with rfl | hAMem <;>
      rcases Finset.mem_insert.mp hB with rfl | hBMem
    · exact chordsCross_irrefl _
    · exact hExtNC chordB hBMem
    · exact fun h => hExtNC chordA hAMem (chordsCross_symm h)
    · exact hNonCross chordA hAMem chordB hBMem
  have hHalf := card_noncrossing_ears_le_half hSides hInsEars hInsNC
  rw [Finset.card_insert_of_notMem hExtNot] at hHalf
  have hDisj : Disjoint (insert extEar sub) (baseEars \ sub) :=
    Finset.disjoint_insert_left.mpr ⟨hExtNotDiff, Finset.disjoint_sdiff⟩
  have hSdiffCard : (baseEars \ sub).card = baseEars.card - sub.card :=
    Finset.card_sdiff_of_subset hSub
  have hInsSubCard : (insert extEar sub).card = sub.card + 1 :=
    Finset.card_insert_of_notMem hExtNotSub
  have hSubLe : sub.card ≤ baseEars.card := Finset.card_le_card hSub
  rw [hFilterEq,
    card_triangulations_mustHave_mustAvoid (by omega) (baseEars \ sub) (insert extEar sub)
      hDisj (by rwa [hUnion]) (by rwa [hUnion]) (by omega)]
  unfold withEarWeight cubeWeight
  rw [hSdiffCard, hInsSubCard]
  congr 1
  omega

theorem card_triangulations_avoidEar_inter_eq {sides : ℕ} (hSides : 5 ≤ sides)
    {baseEars sub : Finset (Chord sides)} {extEar : Chord sides}
    (hBase : baseEars ⊆ allEars sides (by omega))
    (hNonCross : ∀ chordA ∈ baseEars, ∀ chordB ∈ baseEars, ¬ ChordsCross chordA chordB)
    (hExt : extEar ∈ allEars sides (by omega))
    (hExtNot : extEar ∉ baseEars)
    (hExtNC : ∀ ear ∈ baseEars, ¬ ChordsCross extEar ear)
    (hSub : sub ⊆ baseEars) :
    (Finset.univ.filter (fun tri : Triangulation sides =>
      extEar ∉ tri ∧ baseEars.filter (· ∈ tri) = sub)).card =
    avoidEarWeight sides baseEars.card sub.card := by
  set allFib := Finset.univ.filter (fun tri : Triangulation sides =>
    baseEars.filter (· ∈ tri) = sub)
  set withFib := Finset.univ.filter (fun tri : Triangulation sides =>
    extEar ∈ tri ∧ baseEars.filter (· ∈ tri) = sub)
  set avoidFib := Finset.univ.filter (fun tri : Triangulation sides =>
    extEar ∉ tri ∧ baseEars.filter (· ∈ tri) = sub)
  have hDisj : Disjoint avoidFib withFib := by
    refine Finset.disjoint_left.mpr fun tri hA hW =>
      (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hW).2.1
  have hUnion : avoidFib ∪ withFib = allFib := by
    ext tri
    simp only [avoidFib, withFib, allFib, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hSum : avoidFib.card + withFib.card = allFib.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  have hAllEq : allFib.card = cubeWeight sides baseEars.card sub.card :=
    card_triangulations_inter_eq_noncrossing hSides hBase hNonCross hSub
  have hWithEq : withFib.card = withEarWeight sides baseEars.card sub.card :=
    card_triangulations_withEar_inter_eq hSides hBase hNonCross hExt hExtNot hExtNC hSub
  unfold avoidEarWeight
  change avoidFib.card = cubeWeight sides baseEars.card sub.card - withEarWeight sides baseEars.card sub.card
  omega

def topEarSwapEquiv (sides : ℕ) (hSides : 5 ≤ sides) :
    { tri : Triangulation sides // topEar sides (by omega) ∈ tri } ≃
      { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } :=
  have hShiftEar :
      rotateChord sides (sides - 1) (topEar sides (by omega)) =
        earChord sides (by omega) ⟨sides - 2, by omega⟩ := by
    change rotateChord sides (sides - 1) (earChord sides (by omega) (topApex sides (by omega))) = _
    rw [rotateChord_earChord]
    congr 1
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let rotBack :
      { tri : Triangulation sides // topEar sides (by omega) ∈ tri } ≃
        { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides (sides - 1) packed.1, by
          rw [← hShiftEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides (sides - 1)).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides (sides - 1), Equiv.apply_symm_apply, hShiftEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides (sides - 1)).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides (sides - 1)).right_inv packed.1) }
  ((topEarCutEquiv sides (by omega)).trans (rotateTriangulation (sides - 1) 1)).trans
    ((topEarCutEquiv sides (by omega)).symm.trans rotBack)

theorem mem_topEarSwapEquiv_of_hi_lt {sides : ℕ} (hSides : 5 ≤ sides)
    (packed : { tri : Triangulation sides // topEar sides (by omega) ∈ tri })
    (chord : Chord sides) (hHiLt : chord.hi.val < sides - 2) :
    chord ∈ (topEarSwapEquiv sides hSides packed).1 ↔ chord ∈ packed.1 := by
  have hLoLt : chord.lo.val < chord.hi.val := chord_lo_lt_hi chord
  let subChord : Chord (sides - 1) :=
    { lo := ⟨chord.lo.val, by omega⟩
      hi := ⟨chord.hi.val, by omega⟩
      lo_add_pair_le := chord.lo_add_pair_le
      hi_add_succ_lt := by dsimp only; omega }
  have hEmbedSub : embedBelowTop sides (by omega) subChord = chord := by
    apply Chord.ext <;> apply Fin.ext <;> rfl
  let rotSub : Chord (sides - 1) := rotateChord (sides - 1) 1 subChord
  have hRotSubVals : rotSub.lo.val = chord.lo.val + 1 ∧ rotSub.hi.val = chord.hi.val + 1 := by
    have hV := shiftChord_succ_vals subChord
    rcases hV with ⟨_, hL, hH⟩ | ⟨hTop, _, _⟩
    · exact ⟨hL, hH⟩
    · dsimp [subChord] at hTop; omega
  have hBackEq :
      rotateChord sides (sides - 1) (embedBelowTop sides (by omega) rotSub) = chord := by
    apply chord_eq_of_endpoints_eq
    rw [rotateChord_apply, shiftChord_endpoints]
    have hLoBack : rotateVertex sides (sides - 1) (embedBelowTop sides (by omega) rotSub).lo = chord.lo := by
      apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, embedBelowTop, hRotSubVals.1]
      rw [show chord.lo.val + 1 + (sides - 1) = sides + chord.lo.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hHiBack : rotateVertex sides (sides - 1) (embedBelowTop sides (by omega) rotSub).hi = chord.hi := by
      apply Fin.ext
      simp only [rotateVertex_apply, cyclicShift_val, embedBelowTop, hRotSubVals.2]
      rw [show chord.hi.val + 1 + (sides - 1) = sides + chord.hi.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hLoBack, hHiBack]
  
  change chord ∈ rotateTriangulation sides (sides - 1)
    ((topEarCutEquiv sides (by omega)).symm
      (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 ↔
    chord ∈ packed.1
  calc
    chord ∈ rotateTriangulation sides (sides - 1)
        ((topEarCutEquiv sides (by omega)).symm
          (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1
        ↔ rotateChord sides (sides - 1) (embedBelowTop sides (by omega) rotSub) ∈
            rotateTriangulation sides (sides - 1)
              ((topEarCutEquiv sides (by omega)).symm
                (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 := by
          rw [hBackEq]
    _ ↔ embedBelowTop sides (by omega) rotSub ∈
          ((topEarCutEquiv sides (by omega)).symm
            (rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed))).1 :=
          mem_rotateTriangulation_iff sides (sides - 1) _ _
    _ ↔ rotSub ∈ rotateTriangulation (sides - 1) 1 (topEarCutEquiv sides (by omega) packed) := by
          rw [← mem_topEarCutEquiv_iff (by omega), Equiv.apply_symm_apply]
    _ ↔ subChord ∈ topEarCutEquiv sides (by omega) packed :=
          mem_rotateTriangulation_iff (sides - 1) 1 subChord _
    _ ↔ embedBelowTop sides (by omega) subChord ∈ packed.1 :=
          mem_topEarCutEquiv_iff (by omega) packed subChord
    _ ↔ chord ∈ packed.1 := by rw [hEmbedSub]

def earSwapEquiv (sides : ℕ) (hSides : 5 ≤ sides) (apex : Fin sides) :
    { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri } ≃
      { tri : Triangulation sides // earChord sides (by omega) apex ∈ tri } :=
  let shift := sides - 1 - (cyclicSucc apex).val
  have hRotSucc : rotateVertex sides shift (cyclicSucc apex) = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show (cyclicSucc apex).val + (sides - 1 - (cyclicSucc apex).val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotApex : rotateVertex sides shift apex = ⟨sides - 2, by omega⟩ := by
    have hPred := congrArg cyclicPred hRotSucc
    rw [rotateVertex_apply, ← cyclicShift_cyclicPred, cyclicPred_cyclicSucc] at hPred
    rw [rotateVertex_apply, hPred]
    apply Fin.ext
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hRotRightEar :
      rotateChord sides shift (earChord sides (by omega) (cyclicSucc apex)) =
        topEar sides (by omega) := by
    rw [rotateChord_earChord, hRotSucc]; rfl
  have hRotLeftEar :
      rotateChord sides shift (earChord sides (by omega) apex) =
        earChord sides (by omega) ⟨sides - 2, by omega⟩ := by
    rw [rotateChord_earChord, hRotApex]
  let conjIn :
      { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri } ≃
        { tri : Triangulation sides // topEar sides (by omega) ∈ tri } :=
    { toFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotRightEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      invFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotRightEar]
          exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1) }
  let conjOut :
      { tri : Triangulation sides // earChord sides (by omega) ⟨sides - 2, by omega⟩ ∈ tri } ≃
        { tri : Triangulation sides // earChord sides (by omega) apex ∈ tri } :=
    { toFun := fun packed =>
        ⟨(rotateTriangulation sides shift).symm packed.1, by
          rw [← mem_rotateTriangulation_iff sides shift, Equiv.apply_symm_apply, hRotLeftEar]
          exact packed.2⟩
      invFun := fun packed =>
        ⟨rotateTriangulation sides shift packed.1, by
          rw [← hRotLeftEar, mem_rotateTriangulation_iff]; exact packed.2⟩
      left_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).right_inv packed.1)
      right_inv := fun packed => Subtype.ext ((rotateTriangulation sides shift).left_inv packed.1) }
  (conjIn.trans (topEarSwapEquiv sides hSides)).trans conjOut

theorem mem_earSwapEquiv_chord_iff {sides : ℕ} (hSides : 5 ≤ sides) (apex : Fin sides)
    (packed : { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri })
    (chord : Chord sides)
    (hLoNeA : chord.lo ≠ apex) (hLoNeB : chord.lo ≠ cyclicSucc apex)
    (hHiNeA : chord.hi ≠ apex) (hHiNeB : chord.hi ≠ cyclicSucc apex) :
    chord ∈ (earSwapEquiv sides hSides apex packed).1 ↔ chord ∈ packed.1 := by
  set shift := sides - 1 - (cyclicSucc apex).val
  have hRotSucc : rotateVertex sides shift (cyclicSucc apex) = topApex sides (by omega) := by
    apply Fin.ext
    simp only [rotateVertex_apply, cyclicShift_val, topApex, shift]
    rw [show (cyclicSucc apex).val + (sides - 1 - (cyclicSucc apex).val) = sides - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  have hRotApex : rotateVertex sides shift apex = ⟨sides - 2, by omega⟩ := by
    have hPred := congrArg cyclicPred hRotSucc
    rw [rotateVertex_apply, ← cyclicShift_cyclicPred, cyclicPred_cyclicSucc] at hPred
    rw [rotateVertex_apply, hPred]
    apply Fin.ext
    simp only [cyclicPred_val, topApex]
    rw [show sides - 1 + (sides - 1) = sides + (sides - 2) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  set rotC := rotateChord sides shift chord
  have hRotCHiLt : rotC.hi.val < sides - 2 := by
    have hEnd := shiftChord_endpoints shift chord
    have hHiMem : rotC.hi ∈ ({rotateVertex sides shift chord.lo,
        rotateVertex sides shift chord.hi} : Finset (Fin sides)) := by
      rw [← hEnd]; simp [rotC]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hHiMem
    have hNeA : rotC.hi ≠ ⟨sides - 2, by omega⟩ := by
      rw [← hRotApex]
      rcases hHiMem with hE | hE
      · rw [hE]; exact fun h => hLoNeA ((rotateVertex sides shift).injective h)
      · rw [hE]; exact fun h => hHiNeA ((rotateVertex sides shift).injective h)
    have hNeB : rotC.hi ≠ topApex sides (by omega) := by
      rw [← hRotSucc]
      rcases hHiMem with hE | hE
      · rw [hE]; exact fun h => hLoNeB ((rotateVertex sides shift).injective h)
      · rw [hE]; exact fun h => hHiNeB ((rotateVertex sides shift).injective h)
    have hLt := rotC.hi.isLt
    have hNeValA : rotC.hi.val ≠ sides - 2 := fun h => hNeA (Fin.ext h)
    have hNeValB : rotC.hi.val ≠ sides - 1 := fun h => hNeB (Fin.ext h)
    omega
  rw [← mem_rotateTriangulation_iff sides shift chord (earSwapEquiv sides hSides apex packed).1,
    ← mem_rotateTriangulation_iff sides shift chord packed.1]
  have hUnfold :
      rotateTriangulation sides shift (earSwapEquiv sides hSides apex packed).1 =
        (topEarSwapEquiv sides hSides
          ⟨rotateTriangulation sides shift packed.1, by
            have hRotRightEar :
                rotateChord sides shift (earChord sides (by omega) (cyclicSucc apex)) =
                  topEar sides (by omega) := by
              rw [rotateChord_earChord, hRotSucc]; rfl
            rw [← hRotRightEar, mem_rotateTriangulation_iff]; exact packed.2⟩).1 := by
    exact (rotateTriangulation sides shift).apply_symm_apply _
  rw [hUnfold]
  exact mem_topEarSwapEquiv_of_hi_lt hSides _ rotC hRotCHiLt

theorem mem_earSwapEquiv_iff {sides : ℕ} (hSides : 5 ≤ sides) (apex otherApex : Fin sides)
    (packed : { tri : Triangulation sides // earChord sides (by omega) (cyclicSucc apex) ∈ tri })
    (hNePred : otherApex ≠ cyclicPred apex)
    (hNeApex : otherApex ≠ apex)
    (hNeSucc : otherApex ≠ cyclicSucc apex)
    (hNeSuccSucc : otherApex ≠ cyclicSucc (cyclicSucc apex)) :
    earChord sides (by omega) otherApex ∈ (earSwapEquiv sides hSides apex packed).1 ↔
      earChord sides (by omega) otherApex ∈ packed.1 := by
  have hEnd := earChord_endpoints sides (by omega) otherApex
  have hAvoid : ∀ v : Fin sides, v ∈ ({(earChord sides (by omega) otherApex).lo,
      (earChord sides (by omega) otherApex).hi} : Finset (Fin sides)) →
      v ≠ apex ∧ v ≠ cyclicSucc apex := by
    intro v hMem
    rw [hEnd] at hMem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
    rcases hMem with rfl | rfl
    · refine ⟨fun h => hNeSucc (by rw [← h, cyclicSucc_cyclicPred]),
        fun h => hNeSuccSucc (by rw [← h, cyclicSucc_cyclicPred])⟩
    · refine ⟨fun h => hNePred (by rw [← h, cyclicPred_cyclicSucc]),
        fun h => hNeApex (cyclicSucc_injective sides h)⟩
  have hLo := hAvoid _ (Finset.mem_insert_self _ _)
  have hHi := hAvoid _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact mem_earSwapEquiv_chord_iff hSides apex packed (earChord sides (by omega) otherApex)
    hLo.1 hLo.2 hHi.1 hHi.2

theorem card_triangulations_half_ears {half : ℕ} (hHalf : 3 ≤ half) :
    (Finset.univ.filter (fun tri : Triangulation (2 * half) =>
      half ≤ ((allEars (2 * half) (by omega)).filter (· ∈ tri)).card)).card =
    2 * polyTriangCount half := by
  have hSides : 5 ≤ 2 * half := by omega
  set evenApices : Finset (Fin (2 * half)) := Finset.univ.filter (fun v => Even v.val)
  set oddApices : Finset (Fin (2 * half)) := Finset.univ.filter (fun v => ¬ Even v.val)
  set evenEars : Finset (Chord (2 * half)) := evenApices.image (earChord (2 * half) (by omega))
  set oddEars : Finset (Chord (2 * half)) := oddApices.image (earChord (2 * half) (by omega))
  have hEvenSucc : ∀ v : Fin (2 * half), Even (cyclicSucc v).val ↔ ¬ Even v.val := by
    intro v
    have hV := v.isLt
    simp only [cyclicSucc_val]
    by_cases hWrap : v.val + 1 < 2 * half
    · rw [Nat.mod_eq_of_lt hWrap, Nat.even_add_one]
    · have hTop : v.val + 1 = 2 * half := by omega
      rw [hTop, Nat.mod_self]
      have hOdd : ¬ Even v.val := by
        rintro ⟨k, hk⟩; omega
      simp [hOdd]
  have hEvenCard : evenApices.card = half := by
    have hBi : evenApices.card = (Finset.range half).card := by
      refine Finset.card_bij (fun v _ => v.val / 2) ?_ ?_ ?_
      · intro v hV; exact Finset.mem_range.mpr (by have := v.isLt; omega)
      · intro vA hA vB hB hEq
        rcases (Finset.mem_filter.mp hA).2 with ⟨kA, hkA⟩
        rcases (Finset.mem_filter.mp hB).2 with ⟨kB, hkB⟩
        exact Fin.ext (by omega)
      · intro idx hIdx
        have hLt := Finset.mem_range.mp hIdx
        refine ⟨⟨2 * idx, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, by dsimp only; omega⟩⟩, by dsimp only; omega⟩
    rw [hBi, Finset.card_range]
  have hOddCard : oddApices.card = half := by
    have hDisj : Disjoint evenApices oddApices := by
      refine Finset.disjoint_left.mpr fun v hE hO =>
        (Finset.mem_filter.mp hO).2 (Finset.mem_filter.mp hE).2
    have hUnion : evenApices ∪ oddApices = Finset.univ := by
      ext v; simp only [evenApices, oddApices, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hSum : evenApices.card + oddApices.card = 2 * half := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ, Fintype.card_fin]
    omega
  have hEvenEarsCard : evenEars.card = half := by
    rw [Finset.card_image_of_injective _ (earChord_injective hSides), hEvenCard]
  have hOddEarsCard : oddEars.card = half := by
    rw [Finset.card_image_of_injective _ (earChord_injective hSides), hOddCard]
  have hEvenSub : evenEars ⊆ allEars (2 * half) (by omega) := by
    intro c hC; rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩; exact earChord_mem_allEars _ _ _
  have hOddSub : oddEars ⊆ allEars (2 * half) (by omega) := by
    intro c hC; rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩; exact earChord_mem_allEars _ _ _
  have hEvenNC : ∀ chordA ∈ evenEars, ∀ chordB ∈ evenEars, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨vA, hVA, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨vB, hVB, rfl⟩
    have hAdj := (chordsCross_earChord_iff hSides vA vB).mp hCross
    have hEA := (Finset.mem_filter.mp hVA).2
    have hEB := (Finset.mem_filter.mp hVB).2
    rcases hAdj with rfl | rfl
    · exact (hEvenSucc vA).mp hEB hEA
    · exact (hEvenSucc vB).mp hEA hEB
  have hOddNC : ∀ chordA ∈ oddEars, ∀ chordB ∈ oddEars, ¬ ChordsCross chordA chordB := by
    intro chordA hA chordB hB hCross
    rcases Finset.mem_image.mp hA with ⟨vA, hVA, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨vB, hVB, rfl⟩
    have hAdj := (chordsCross_earChord_iff hSides vA vB).mp hCross
    have hOA := (Finset.mem_filter.mp hVA).2
    have hOB := (Finset.mem_filter.mp hVB).2
    rcases hAdj with rfl | rfl
    · exact hOA ((hEvenSucc vA).not.mp hOB |> not_not.mp)
    · exact hOB ((hEvenSucc vB).not.mp hOA |> not_not.mp)
  set target := Finset.univ.filter (fun tri : Triangulation (2 * half) =>
    half ≤ ((allEars (2 * half) (by omega)).filter (· ∈ tri)).card)
  set evenTri := Finset.univ.filter (fun tri : Triangulation (2 * half) => evenEars ⊆ tri.val)
  set oddTri := Finset.univ.filter (fun tri : Triangulation (2 * half) => oddEars ⊆ tri.val)
  have hDisjTri : Disjoint evenTri oddTri := by
    refine Finset.disjoint_left.mpr fun tri hE hO => ?_
    have hInOrigin : earChord (2 * half) (by omega) ⟨0, by omega⟩ ∈ tri.val :=
      (Finset.mem_filter.mp hE).2 (Finset.mem_image.mpr
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩, rfl⟩)
    have hInUnit : earChord (2 * half) (by omega) ⟨1, by omega⟩ ∈ tri.val :=
      (Finset.mem_filter.mp hO).2 (Finset.mem_image.mpr
        ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rintro ⟨k, hk⟩; dsimp only at hk; omega⟩, rfl⟩)
    apply tri.property.2 _ hInOrigin _ hInUnit
    rw [chordsCross_earChord_iff hSides]
    left
    apply Fin.ext
    simp [cyclicSucc_val, Nat.mod_eq_of_lt (by omega : 1 < 2 * half)]
  have hUnionEq : target = evenTri ∪ oddTri := by
    ext tri
    simp only [target, evenTri, oddTri, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hGe
      set earSet := (allEars (2 * half) (by omega)).filter (· ∈ tri)
      have hSubAll : earSet ⊆ allEars (2 * half) (by omega) := Finset.filter_subset _ _
      have hEarNC : ∀ chordA ∈ earSet, ∀ chordB ∈ earSet, ¬ ChordsCross chordA chordB :=
        fun chordA hA chordB hB =>
          tri.property.2 chordA (Finset.mem_filter.mp hA).2 chordB (Finset.mem_filter.mp hB).2
      have hLe := card_noncrossing_ears_le_half hSides hSubAll hEarNC
      have hExact : earSet.card = half := by omega
      set apices := Finset.univ.filter (fun v : Fin (2 * half) => earChord (2 * half) (by omega) v ∈ earSet)
      have hApCard : apices.card = half := by
        have hImg : apices.image (earChord (2 * half) (by omega)) = earSet := by
          ext c
          simp only [apices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hIn, rfl⟩; exact hIn
          · intro hIn
            rcases Finset.mem_image.mp (hSubAll hIn) with ⟨v, _, rfl⟩
            exact ⟨v, hIn, rfl⟩
        rw [← hImg, Finset.card_image_of_injective _ (earChord_injective hSides)] at hExact
        exact hExact
      have hDisjAp : Disjoint apices (apices.image cyclicSucc) := by
        refine Finset.disjoint_left.mpr fun v hIn hImg => ?_
        rcases Finset.mem_image.mp hImg with ⟨predAp, hPredIn, hEq⟩
        exact hEarNC _ (Finset.mem_filter.mp hPredIn).2 _ (Finset.mem_filter.mp hIn).2
          ((chordsCross_earChord_iff hSides predAp v).mpr (Or.inl hEq.symm))
      have hCover : apices ∪ apices.image cyclicSucc = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hDisjAp,
          Finset.card_image_of_injective _ (cyclicSucc_injective (2 * half)), hApCard,
          Fintype.card_fin]
        omega
      have hFlip : ∀ v : Fin (2 * half), cyclicSucc v ∈ apices ↔ v ∉ apices := by
        intro v
        constructor
        · intro hSucc hV
          exact Finset.disjoint_left.mp hDisjAp hSucc (Finset.mem_image.mpr ⟨v, hV, rfl⟩)
        · intro hNotV
          have hInCov : cyclicSucc v ∈ apices ∪ apices.image cyclicSucc := by
            rw [hCover]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hInCov with hIn | hImg
          · exact hIn
          · rcases Finset.mem_image.mp hImg with ⟨u, hU, hEq⟩
            exact absurd (cyclicSucc_injective (2 * half) hEq ▸ hU) hNotV
      have hParity : ∀ k : ℕ, ∀ hLt : k < 2 * half,
          (⟨k, hLt⟩ : Fin (2 * half)) ∈ apices ↔
            (Even k ↔ (⟨0, by omega⟩ : Fin (2 * half)) ∈ apices) := by
        intro k
        induction k with
        | zero =>
            intro _; simp
        | succ k ih =>
            intro hLt
            have hSuccEq : cyclicSucc (⟨k, by omega⟩ : Fin (2 * half)) = ⟨k + 1, hLt⟩ := by
              apply Fin.ext
              simp only [cyclicSucc_val, Nat.mod_eq_of_lt hLt]
            rw [← hSuccEq, hFlip, ih (by omega), Nat.even_add_one]
            tauto
      by_cases hOrigin : (⟨0, by omega⟩ : Fin (2 * half)) ∈ apices
      · left
        intro c hC
        rcases Finset.mem_image.mp hC with ⟨v, hV, rfl⟩
        have hEvenV := (Finset.mem_filter.mp hV).2
        have hInAp : v ∈ apices := by
          have hP := hParity v.val v.isLt
          exact hP.mpr (by simp [hEvenV, hOrigin])
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hInAp).2).2
      · right
        intro c hC
        rcases Finset.mem_image.mp hC with ⟨v, hV, rfl⟩
        have hOddV := (Finset.mem_filter.mp hV).2
        have hInAp : v ∈ apices := by
          have hP := hParity v.val v.isLt
          exact hP.mpr (by simp [hOddV, hOrigin])
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hInAp).2).2
    · rintro (hSubE | hSubO)
      · have hInc : evenEars ⊆ (allEars (2 * half) (by omega)).filter (· ∈ tri) := fun c hC =>
          Finset.mem_filter.mpr ⟨hEvenSub hC, hSubE hC⟩
        simpa [hEvenEarsCard] using Finset.card_le_card hInc
      · have hInc : oddEars ⊆ (allEars (2 * half) (by omega)).filter (· ∈ tri) := fun c hC =>
          Finset.mem_filter.mpr ⟨hOddSub hC, hSubO hC⟩
        simpa [hOddEarsCard] using Finset.card_le_card hInc
  rw [hUnionEq, Finset.card_union_of_disjoint hDisjTri]
  rw [card_triangulations_superset_noncrossing (2 * half) (by omega) evenEars hEvenSub hEvenNC,
    card_triangulations_superset_noncrossing (2 * half) (by omega) oddEars hOddSub hOddNC,
    hEvenEarsCard, hOddEarsCard, show 2 * half - half = half by omega]
  omega

theorem card_triangulations_hexagon_triple_ears :
    (Finset.univ.filter (fun tri : Triangulation 6 =>
      3 ≤ ((allEars 6 (by omega)).filter (· ∈ tri)).card)).card = 2 := by
  have h := card_triangulations_half_ears (half := 3) le_rfl
  simpa [polyTriangCount, catalan_one] using h

theorem card_triangulations_octagon_quad_ears :
    (Finset.univ.filter (fun tri : Triangulation 8 =>
      4 ≤ ((allEars 8 (by omega)).filter (· ∈ tri)).card)).card = 4 := by
  have h := card_triangulations_half_ears (half := 4) (by omega)
  have hCat : catalan 2 = 2 := by
    rw [catalan_succ, Fin.sum_univ_two]
    simp [catalan_zero, catalan_one]
  simpa [polyTriangCount, hCat] using h

end EarIntersectingTriangulations
