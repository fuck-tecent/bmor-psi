import Mathlib

theorem Conjectures.MolsTen.RainbowReserve : (by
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
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let SideTwo : Base → Pool → Line → Prop := fun F E W => Pass F E W 2 ∧ Disjoint (Rest E) (Box 2) ∧ Amount E (Box 2) 1 = 4 ∧ ((Box 2).image (F 3)).card = 4
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 2 → ∃ E W, SideTwo F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box Clean Tight Normal Amount Pass SideTwo Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, Clean, Tight, Normal, Amount, Pass, SideTwo, Anchor]
  intro F C ⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  generalize (Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < 2 ∧ x.2.val < 2)) = B at hBcard hBimg ⊢
  have hintercalate : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ i : Fin 3, F i.castSucc x = F i.castSucc y := by
    intro x hxB y hyB hxy
    by_contra hnone
    have hnone' : ∀ i : Fin 3, F i.castSucc x ≠ F i.castSucc y := fun i h => hnone ⟨i, h⟩
    have hne0 : F 0 x ≠ F 0 y := hnone' 0
    have hne1 : F 1 x ≠ F 1 y := hnone' 1
    have hne2 : F 2 x ≠ F 2 y := hnone' 2
    let S0 := B.image (F 0)
    let S1 := B.image (F 1)
    have hS0_sub : {F 0 x, F 0 y} ⊆ S0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS0_eq : S0 = {F 0 x, F 0 y} :=
      (Finset.eq_of_subset_of_card_le hS0_sub
        (by rw [Finset.card_pair hne0]; exact (hBimg 0).le)).symm
    have hS1_sub : {F 1 x, F 1 y} ⊆ S1 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS1_eq : S1 = {F 1 x, F 1 y} :=
      (Finset.eq_of_subset_of_card_le hS1_sub
        (by rw [Finset.card_pair hne1]; exact (hBimg 1).le)).symm
    let P01 := B.image (fun z => (F 0 z, F 1 z))
    have hP_sub : P01 ⊆ S0 ×ˢ S1 := by
      intro p hp
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hzB, Finset.mem_image_of_mem _ hzB⟩
    have hP_card : (S0 ×ˢ S1).card ≤ P01.card := by
      rw [Finset.card_product, hS0_eq, hS1_eq, Finset.card_pair hne0, Finset.card_pair hne1,
        Finset.card_image_of_injective _ (hFour 0 1 (by decide)).1, hBcard]
    have hP_eq : P01 = S0 ×ˢ S1 := Finset.eq_of_subset_of_card_le hP_sub hP_card
    have hmem_prod : (F 0 x, F 1 y) ∈ P01 := by
      rw [hP_eq, hS0_eq, hS1_eq]
      exact Finset.mem_product.mpr ⟨by simp, by simp⟩
    obtain ⟨z, hzB, hzeq⟩ := Finset.mem_image.mp hmem_prod
    have hz0 : F 0 z = F 0 x := (Prod.mk.inj hzeq).1
    have hz1 : F 1 z = F 1 y := (Prod.mk.inj hzeq).2
    have hzx : z ≠ x := fun h => hne1 (by rw [← hz1, h])
    have hzy : z ≠ y := fun h => hne0 (by rw [← hz0, h])
    have hne2_zx : F 2 z ≠ F 2 x := fun h =>
      hzx ((hFour 0 2 (by decide)).1 (Prod.ext hz0 h))
    have hne2_zy : F 2 z ≠ F 2 y := fun h =>
      hzy ((hFour 1 2 (by decide)).1 (Prod.ext hz1 h))
    have h3_sub : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)) ⊆ B.image (F 2) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have h3_card : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)).card = 3 := by
      have hnot_x : F 2 x ∉ ({F 2 y, F 2 z} : Finset (Fin 10)) := by
        simp [hne2, hne2_zx.symm]
      rw [Finset.card_insert_of_notMem hnot_x, Finset.card_pair hne2_zy.symm]
    have hle := (Finset.card_le_card h3_sub).trans (hBimg 2).le
    omega
  have hB3_card : (B.image (F 3)).card = 4 := by
    have hinj3 : Set.InjOn (F 3) (B : Set (Fin 10 × Fin 10)) := by
      intro x hx y hy hf3
      by_contra hxy
      obtain ⟨i, hfi⟩ := hintercalate x hx y hy hxy
      have hi3 : i.castSucc ≠ 3 := (Fin.castSucc_lt_last i).ne
      exact hxy ((hFour i.castSucc 3 hi3).1 (Prod.ext hfi hf3))
    rw [Finset.card_image_of_injOn hinj3, hBcard]
  have hcap_le1 : ∀ T ∈ C, (T ∩ B).card ≤ 1 := by
    intro T hTC
    by_contra hgt
    have hge : 2 ≤ (T ∩ B).card := by omega
    obtain ⟨x, hxTB⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ B).card)
    have her_pos : 0 < ((T ∩ B).erase x).card := by
      rw [Finset.card_erase_of_mem hxTB]
      omega
    obtain ⟨y, hyer⟩ := Finset.card_pos.mp her_pos
    have hyx : y ≠ x := (Finset.mem_erase.mp hyer).1
    have hyTB : y ∈ T ∩ B := (Finset.mem_erase.mp hyer).2
    obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hxTB
    obtain ⟨hyT, hyB⟩ := Finset.mem_inter.mp hyTB
    obtain ⟨i, hfi⟩ := hintercalate x hxB y hyB hyx.symm
    obtain ⟨hTc, hTimg⟩ := hTransC T hTC i.castSucc
    have hinj : Set.InjOn (F i.castSucc) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    exact hyx.symm (hinj hxT hyT hfi)
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hB_eq : B = C.biUnion (fun T => T ∩ B) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hxB
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      exact ⟨T, hTC, hxT, hxB⟩
    · rintro ⟨_, _, _, hxB⟩
      exact hxB
  have hB_sum : B.card = ∑ T ∈ C, (T ∩ B).card := by
    conv_lhs => rw [hB_eq]
    refine Finset.card_biUnion (fun T hT V' hV' hTV' => ?_)
    exact (hPairC T hT V' hV' hTV').mono Finset.inter_subset_left Finset.inter_subset_left
  let HitC := C.filter (fun T => ¬ Disjoint T B)
  let MissC := C.filter (fun T => Disjoint T B)
  have hHit_one : ∀ T ∈ HitC, (T ∩ B).card = 1 := by
    intro T hT
    obtain ⟨hTC, hnot⟩ := Finset.mem_filter.mp hT
    obtain ⟨x, hxT, hxB⟩ := Finset.not_disjoint_iff.mp hnot
    have hpos : 0 < (T ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxB⟩⟩
    have hle := hcap_le1 T hTC
    omega
  have hHit_card : HitC.card = 4 := by
    have hsum_filt : B.card = ∑ T ∈ HitC, (T ∩ B).card := by
      rw [hB_sum]
      symm
      refine Finset.sum_filter_of_ne ?_
      intro T _ hne hdisj
      exact hne (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty])
    have hsum_one : ∑ T ∈ HitC, (T ∩ B).card = ∑ _T ∈ HitC, 1 :=
      Finset.sum_congr rfl (fun T hT => hHit_one T hT)
    rw [hsum_filt, hsum_one, Finset.sum_const, smul_eq_mul, mul_one] at hBcard
    omega
  have hMiss_card : MissC.card = 6 := by
    have hmiss_eq : MissC = C \ HitC := by
      ext T
      simp only [MissC, HitC, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hmiss_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ C), hCcard, hHit_card]
  obtain ⟨U, hUMiss⟩ := Finset.card_pos.mp (by omega : 0 < MissC.card)
  have hUC : U ∈ C := (Finset.mem_filter.mp hUMiss).1
  have hUdisj : Disjoint U B := (Finset.mem_filter.mp hUMiss).2
  have hMer_card : (MissC.erase U).card = 5 := by
    rw [Finset.card_erase_of_mem hUMiss, hMiss_card]
  obtain ⟨V, hVMer⟩ := Finset.card_pos.mp (by omega : 0 < (MissC.erase U).card)
  have hVU : V ≠ U := (Finset.mem_erase.mp hVMer).1
  have hVMiss : V ∈ MissC := (Finset.mem_erase.mp hVMer).2
  have hVC : V ∈ C := (Finset.mem_filter.mp hVMiss).1
  have hVdisj : Disjoint V B := (Finset.mem_filter.mp hVMiss).2
  let E := (C.erase U).erase V
  have hVCer : V ∈ C.erase U := Finset.mem_erase.mpr ⟨hVU, hVC⟩
  have hEcard : E.card = 8 := by
    rw [show E = (C.erase U).erase V from rfl, Finset.card_erase_of_mem hVCer,
      Finset.card_erase_of_mem hUC, hCcard]
  have hEC : E ⊆ C := (Finset.erase_subset V (C.erase U)).trans (Finset.erase_subset U C)
  have hPackE : (∀ T ∈ E, ∀ U' ∈ E, T ≠ U' → Disjoint T U') ∧
      ∀ T ∈ E, ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT U' hU' hTU' => hPairC T (hEC hT) U' (hEC hU') hTU', fun T hT => hTransC T (hEC hT)⟩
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
  have hDisj_Rest_B : Disjoint (Finset.univ \ E.biUnion id) B := by
    rw [hRest_eq]
    exact Finset.disjoint_union_left.mpr ⟨hUdisj, hVdisj⟩
  have hAmount : (E.filter (fun T => (T ∩ B).card = 1)).card = 4 := by
    have heq : E.filter (fun T => (T ∩ B).card = 1) = HitC := by
      ext T
      simp only [Finset.mem_filter, HitC]
      constructor
      · rintro ⟨hTE, hcard1⟩
        refine ⟨hEC hTE, ?_⟩
        intro hdisj
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard1
        omega
      · rintro ⟨hTC, hnot⟩
        have hTU : T ≠ U := fun h => hnot (h ▸ hUdisj)
        have hTV : T ≠ V := fun h => hnot (h ▸ hVdisj)
        refine ⟨Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, ?_⟩
        exact hHit_one T (Finset.mem_filter.mpr ⟨hTC, hnot⟩)
    rw [heq, hHit_card]
  refine ⟨E, U, ⟨⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, hPackE, hEcard, hCols, ?_⟩,
    hDisj_Rest_B, hAmount, hB3_card⟩, hFilled_eq⟩
  rw [hFilled_eq]
  exact hTight
