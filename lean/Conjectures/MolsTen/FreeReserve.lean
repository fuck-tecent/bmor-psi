import Mathlib

theorem Conjectures.MolsTen.FreeReserve : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let NoSwap : Base → Line → Prop := fun F R => ∀ i j, i ≠ j → ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, (Finset.card {x,y,z,w} = 4) → F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x
  let Free : Base → Pool → Line → Prop := fun F E W => Pass F E W 1 ∧ NoSwap F (Rest E) ∧ ∀ T ∈ E, ∀ V ∈ E, T ≠ V → NoSwap F (T ∪ V)
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 1 → ∃ E W, Free F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box Clean Tight Normal Pass NoSwap Free Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, Clean, Tight, Normal, Pass, NoSwap, Free, Anchor]
  intro F C ⟨hFour, hNormal, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  obtain ⟨U, hUC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hCer_card : (C.erase U).card = 9 := by
    rw [Finset.card_erase_of_mem hUC, hCcard]
  obtain ⟨V, hVCer⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase U).card)
  have hVU : V ≠ U := (Finset.mem_erase.mp hVCer).1
  have hVC : V ∈ C := (Finset.mem_erase.mp hVCer).2
  let E := (C.erase U).erase V
  have hEcard : E.card = 8 := by
    rw [show E = (C.erase U).erase V from rfl, Finset.card_erase_of_mem hVCer, hCer_card]
  have hEC : E ⊆ C := (Finset.erase_subset V (C.erase U)).trans (Finset.erase_subset U C)
  have hPackE : (∀ T ∈ E, ∀ U' ∈ E, T ≠ U' → Disjoint T U') ∧
      ∀ T ∈ E, ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT U' hU' hTU' => hPairC T (hEC hT) U' (hEC hU') hTU', fun T hT => hTransC T (hEC hT)⟩
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hRest_eq : Finset.univ \ E.biUnion id = U ∪ V := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      Finset.mem_union]
    constructor
    · intro hx_not
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      by_cases hTU : T = U
      · exact Or.inl (hTU ▸ hxT)
      · by_cases hTV : T = V
        · exact Or.inr (hTV ▸ hxT)
        · exact False.elim (hx_not ⟨T, Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, hxT⟩)
    · rintro (hxU | hxV) ⟨T, hTE, hxT⟩
      · have hTU : T ≠ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hTE).2).1 h
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxU⟩ (hPairC T (hEC hTE) U hUC hTU)
      · have hTV : T ≠ V := (Finset.mem_erase.mp hTE).1
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxV⟩ (hPairC T (hEC hTE) V hVC hTV)
  have hRest_diff : (Finset.univ \ E.biUnion id) \ U = V := by
    rw [hRest_eq]
    have hdisj : Disjoint U V := hPairC U hUC V hVC hVU.symm
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxV, hnotU⟩
      · exact absurd hxU hnotU
      · exact hxV
    · intro hxV
      exact ⟨Or.inr hxV, Finset.disjoint_right.mp hdisj hxV⟩
  have hFilled_eq : insert U (insert ((Finset.univ \ E.biUnion id) \ U) E) = C := by
    rw [hRest_diff]
    dsimp only [E]
    rw [Finset.insert_erase hVCer, Finset.insert_erase hUC]
  have hCols : U ⊆ Finset.univ \ E.biUnion id ∧
      ∀ x ∈ Finset.univ \ E.biUnion id, ∀ y ∈ Finset.univ \ E.biUnion id,
        x ≠ y → (∃ i, F i x = F i y) → (x ∈ U ↔ y ∉ U) := by
    refine ⟨hRest_eq ▸ Finset.subset_union_left, ?_⟩
    intro x hxR y hyR hxy ⟨i, hfi⟩
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i
    obtain ⟨hVc, hVimg⟩ := hTransC V hVC i
    have hinjU : Set.InjOn (F i) (U : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hUimg.trans hUc.symm)
    have hinjV : Set.InjOn (F i) (V : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hVimg.trans hVc.symm)
    rw [hRest_eq, Finset.mem_union] at hxR hyR
    constructor
    · intro hxU hyU
      exact hxy (hinjU hxU hyU hfi)
    · intro hyU
      by_contra hxU
      exact hxy (hinjV (hxR.resolve_left hxU) (hyR.resolve_left hyU) hfi)
  have hNoSwap : ∀ A ∈ C, ∀ B ∈ C, A ≠ B →
      ∀ i j, i ≠ j → ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B,
        ({x, y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 →
        F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x := by
    intro A hAC B hBC hAB i j hij x hx y hy z hz w hw hcard hxy hyz hzw hwx
    have le3 : ∀ u v t : Fin 10 × Fin 10, ({u, v, t} : Finset (Fin 10 × Fin 10)).card ≤ 3 := by
      intro u v t
      exact (Finset.card_insert_le u {v, t}).trans
        (Nat.succ_le_succ ((Finset.card_insert_le v {t}).trans (by simp)))
    have hxy_ne : x ≠ y := by
      intro h
      have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        have : (insert y ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
          simpa [h] using hcard
        rwa [Finset.insert_eq_self.mpr (by simp)] at this
      have := le3 y z w
      omega
    have hxz_ne : x ≠ z := by
      intro h
      have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        have : (insert z ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
          simpa [h] using hcard
        rwa [Finset.insert_eq_self.mpr (by simp)] at this
      have := le3 y z w
      omega
    have hyz_ne : y ≠ z := by
      intro h
      have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
        rw [h]; ext a; simp
      have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
      have := le3 x z w
      omega
    have hyw_ne : y ≠ w := by
      intro h
      have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
        rw [h]; ext a; simp [or_comm]
      have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
      have := le3 x z w
      omega
    have hzw_ne : z ≠ w := by
      intro h
      have h1 : ({x, y, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        simpa [h] using hcard
      have := le3 x y w
      omega
    have inj_on_trans : ∀ S ∈ C, ∀ k : Fin 4,
        Set.InjOn (F k) (S : Set (Fin 10 × Fin 10)) := by
      intro S hS k
      obtain ⟨hS_card, hS_img⟩ := hTransC S hS k
      exact Finset.card_image_iff.mp (hS_img.trans hS_card.symm)
    have diff_class : ∀ a b : Fin 10 × Fin 10, a ≠ b →
        (∃ k : Fin 4, F k a = F k b) → ∀ S ∈ C, a ∈ S → b ∉ S := by
      intro a b hab ⟨k, hfk⟩ S hS ha hb
      exact hab (inj_on_trans S hS k ha hb hfk)
    have hmem : ((x ∈ A ∧ y ∈ B ∧ z ∈ A ∧ w ∈ B) ∨
        (x ∈ B ∧ y ∈ A ∧ z ∈ B ∧ w ∈ A)) := by
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hyA : y ∉ A := diff_class x y hxy_ne ⟨i, hxy⟩ A hAC hxA
        have hyB : y ∈ B := (Finset.mem_union.mp hy).resolve_left hyA
        have hzB : z ∉ B := diff_class y z hyz_ne ⟨j, hyz⟩ B hBC hyB
        have hzA : z ∈ A := (Finset.mem_union.mp hz).resolve_right hzB
        have hwA : w ∉ A := diff_class z w hzw_ne ⟨i, hzw⟩ A hAC hzA
        have hwB : w ∈ B := (Finset.mem_union.mp hw).resolve_left hwA
        exact Or.inl ⟨hxA, hyB, hzA, hwB⟩
      · have hyB : y ∉ B := diff_class x y hxy_ne ⟨i, hxy⟩ B hBC hxB
        have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyB
        have hzA : z ∉ A := diff_class y z hyz_ne ⟨j, hyz⟩ A hAC hyA
        have hzB : z ∈ B := (Finset.mem_union.mp hz).resolve_left hzA
        have hwB : w ∉ B := diff_class z w hzw_ne ⟨i, hzw⟩ B hBC hzB
        have hwA : w ∈ A := (Finset.mem_union.mp hw).resolve_right hwB
        exact Or.inr ⟨hxB, hyA, hzB, hwA⟩
    have hFix_ne : F i x ≠ F i z := by
      intro hEq
      rcases hmem with ⟨hxA, _, hzA, _⟩ | ⟨hxB, _, hzB, _⟩
      · exact hxz_ne (inj_on_trans A hAC i hxA hzA hEq)
      · exact hxz_ne (inj_on_trans B hBC i hxB hzB hEq)
    have hFjy_ne : F j y ≠ F j w := by
      intro hEq
      rcases hmem with ⟨_, hyB, _, hwB⟩ | ⟨_, hyA, _, hwA⟩
      · exact hyw_ne (inj_on_trans B hBC j hyB hwB hEq)
      · exact hyw_ne (inj_on_trans A hAC j hyA hwA hEq)
    let U' : Finset (Fin 10 × Fin 10) := {x, y, z, w}
    have hUcard : U'.card = 2 * 2 := by simpa using hcard
    have hFi : (U'.image (F i)).card = 2 := by
      have himg : U'.image (F i) = {F i x, F i z} := by
        ext a
        simp only [U', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl hxy.symm
          · exact Or.inr rfl
          · exact Or.inr hzw.symm
        · rintro (rfl | rfl)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨z, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      rw [himg, Finset.card_pair hFix_ne]
    have hFj : (U'.image (F j)).card = 2 := by
      have hFxy_j : F j x ≠ F j y := by
        rw [← hwx]
        exact hFjy_ne.symm
      have himg : U'.image (F j) = {F j x, F j y} := by
        ext a
        simp only [U', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr hyz.symm
          · exact Or.inl hwx
        · rintro (rfl | rfl)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
      rw [himg, Finset.card_pair hFxy_j]
    have hfilter : (C.filter (fun S => ¬ Disjoint S U')).card = 2 := by
      have hfilt : C.filter (fun S => ¬ Disjoint S U') = {A, B} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hSC, hnot⟩
          obtain ⟨u, huS, huU⟩ := Finset.not_disjoint_iff.mp hnot
          have huAB : u ∈ A ∪ B := by
            simp only [U', Finset.mem_insert, Finset.mem_singleton] at huU
            rcases huU with rfl | rfl | rfl | rfl <;> assumption
          rcases Finset.mem_union.mp huAB with huA | huB
          · left
            by_contra hSA
            exact Finset.not_disjoint_iff.mpr ⟨u, huS, huA⟩ (hPairC S hSC A hAC hSA)
          · right
            by_contra hSB
            exact Finset.not_disjoint_iff.mpr ⟨u, huS, huB⟩ (hPairC S hSC B hBC hSB)
        · rintro (rfl | rfl)
          · refine ⟨hAC, Finset.not_disjoint_iff.mpr ?_⟩
            rcases hmem with ⟨hxA, _, _, _⟩ | ⟨_, hyA, _, _⟩
            · exact ⟨x, hxA, by simp [U']⟩
            · exact ⟨y, hyA, by simp [U']⟩
          · refine ⟨hBC, Finset.not_disjoint_iff.mpr ?_⟩
            rcases hmem with ⟨_, hyB, _, _⟩ | ⟨hxB, _, _, _⟩
            · exact ⟨y, hyB, by simp [U']⟩
            · exact ⟨x, hxB, by simp [U']⟩
      rw [hfilt, Finset.card_pair hAB]
    exact hTight i j hij U' 2 (by norm_num) (by norm_num) hUcard hFi hFj hfilter
  refine ⟨E, U, ⟨⟨hFour, hNormal, hClean, hPackE, hEcard, hCols, ?_⟩, ?_, ?_⟩, hFilled_eq⟩
  · rw [hFilled_eq]
    exact hTight
  · rw [hRest_eq]
    exact hNoSwap U hUC V hVC hVU.symm
  · intro T hTE V' hV'E hTV'
    exact hNoSwap T (hEC hTE) V' (hEC hV'E) hTV'
