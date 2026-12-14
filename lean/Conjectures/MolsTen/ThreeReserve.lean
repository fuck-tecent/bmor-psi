import Mathlib

theorem Conjectures.MolsTen.ThreeReserve : (by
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
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let SideThree : Base → Pool → Line → Prop := fun F E W => Pass F E W 3 ∧ Disjoint W (Box 3) ∧ (W ∩ Far F (Box 3)).card = 1 ∧ 1 ≤ (Rest E ∩ Box 3).card ∧ (Rest E ∩ Box 3).card ≤ 3
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 3 → ∃ E W, SideThree F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box InBox Far Clean Tight Normal Pass SideThree Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, InBox, Far, Clean, Tight, Normal, Pass, SideThree, Anchor]
  intro F C ⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  generalize (Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < 3 ∧ x.2.val < 3)) = B at hBcard hBimg ⊢
  have hcap_le3 : ∀ T ∈ C, (T ∩ B).card ≤ 3 := by
    intro T hTC
    obtain ⟨hTc, hTimg⟩ := hTransC T hTC 0
    have hinjT : Set.InjOn (F 0) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    have hinjTB : Set.InjOn (F 0) ((T ∩ B : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      hinjT.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    rw [← Finset.card_image_of_injOn hinjTB]
    exact (Finset.card_le_card (Finset.image_subset_image (Finset.inter_subset_right : T ∩ B ⊆ B))).trans (hBimg 0).le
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
  have hex_U : ∃ U ∈ C, Disjoint U B := by
    by_contra hnone
    have hge1 : ∀ T ∈ C, 1 ≤ (T ∩ B).card := by
      intro T hTC
      have hnot : ¬ Disjoint T B := fun h => hnone ⟨T, hTC, h⟩
      obtain ⟨x, hxT, hxB⟩ := Finset.not_disjoint_iff.mp hnot
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxB⟩⟩
    have hsum_ge : 10 ≤ ∑ T ∈ C, (T ∩ B).card := by
      calc 10 = ∑ _T ∈ C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hCcard]
      _ ≤ ∑ T ∈ C, (T ∩ B).card := Finset.sum_le_sum hge1
    rw [← hB_sum, hBcard] at hsum_ge
    omega
  obtain ⟨U, hUC, hUdisj⟩ := hex_U
  obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨V, hVC, hb0V⟩ := Finset.mem_biUnion.mp (hbi_univ ▸ Finset.mem_univ b0)
  have hVnot : ¬ Disjoint V B := Finset.not_disjoint_iff.mpr ⟨b0, hb0V, hb0B⟩
  have hVU : V ≠ U := fun h => hVnot (h ▸ hUdisj)
  have hB_sat : ∀ (i j : Fin 3), i ≠ j → ∀ x : Fin 10 × Fin 10,
      F i.castSucc x ∈ B.image (F i.castSucc) →
      F j.castSucc x ∈ B.image (F j.castSucc) → x ∈ B := by
    intro i j hij x hxi hxj
    let Pij := B.image (fun y => (F i.castSucc y, F j.castSucc y))
    let Si := B.image (F i.castSucc)
    let Sj := B.image (F j.castSucc)
    have hij' : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective 3).ne hij
    have hPsub : Pij ⊆ Si ×ˢ Sj := by
      intro p hp
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hyB, Finset.mem_image_of_mem _ hyB⟩
    have hPcard : (Si ×ˢ Sj).card ≤ Pij.card := by
      rw [Finset.card_product, Finset.card_image_of_injective _ (hFour _ _ hij').1,
        hBimg i, hBimg j, hBcard]
    have hPeq : Pij = Si ×ˢ Sj := Finset.eq_of_subset_of_card_le hPsub hPcard
    have hmem : (F i.castSucc x, F j.castSucc x) ∈ Pij := by
      rw [hPeq]
      exact Finset.mem_product.mpr ⟨hxi, hxj⟩
    obtain ⟨y, hyB, hyeq⟩ := Finset.mem_image.mp hmem
    have hyx : y = x := (hFour _ _ hij').1 hyeq
    exact hyx ▸ hyB
  let Ui : Fin 3 → Finset (Fin 10 × Fin 10) := fun i =>
    U.filter (fun x => F i.castSucc x ∈ B.image (F i.castSucc))
  have hUi_card : ∀ i : Fin 3, (Ui i).card = 3 := by
    intro i
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i.castSucc
    have hinj : Set.InjOn (F i.castSucc) ((Ui i : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      (Finset.card_image_iff.mp (hUimg.trans hUc.symm)).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have himg : (Ui i).image (F i.castSucc) = B.image (F i.castSucc) := by
      ext a
      simp only [Ui, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxa⟩, rfl⟩
        exact hxa
      · intro ha
        have hUuniv : U.image (F i.castSucc) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hUimg)
        obtain ⟨x, hxU, hfx⟩ := Finset.mem_image.mp (hUuniv ▸ Finset.mem_univ a)
        exact ⟨x, ⟨hxU, hfx ▸ ha⟩, hfx⟩
    rw [← Finset.card_image_of_injOn hinj, himg, hBimg i]
  have hUi_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) Ui := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hxU, hxiB⟩ := Finset.mem_filter.mp hxi
    obtain ⟨_, hxjB⟩ := Finset.mem_filter.mp hxj
    have hxB : x ∈ B := hB_sat i j hij x hxiB hxjB
    exact Finset.disjoint_left.mp hUdisj hxU hxB
  have hU_union_card : (Finset.univ.biUnion Ui).card = 9 := by
    rw [Finset.card_biUnion (fun i hi j hj hij => hUi_disj hi hj hij)]
    have hsum : ∑ i : Fin 3, (Ui i).card = ∑ _i : Fin 3, 3 :=
      Finset.sum_congr rfl (fun i _ => hUi_card i)
    rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hU_union_sub : Finset.univ.biUnion Ui ⊆ U := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxi).1
  have hUFar_card : (U ∩ Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ F i.castSucc x ∈ B.image (F i.castSucc))).card = 1 := by
    have heq : U ∩ Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ F i.castSucc x ∈ B.image (F i.castSucc)) =
        U \ Finset.univ.biUnion Ui := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_biUnion, Ui]
      constructor
      · rintro ⟨hxU, hnot⟩
        exact ⟨hxU, fun ⟨i, _, hi⟩ => hnot i hi⟩
      · rintro ⟨hxU, hnot⟩
        exact ⟨hxU, fun i hi => hnot ⟨i, hxU, hi⟩⟩
    rw [heq, Finset.card_sdiff_of_subset hU_union_sub, (hTransC U hUC 0).1, hU_union_card]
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
  have hRest_B : (Finset.univ \ E.biUnion id) ∩ B = V ∩ B := by
    rw [hRest_eq, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hUdisj,
      Finset.empty_union]
  have hVB_ge1 : 1 ≤ (Finset.univ \ E.biUnion id ∩ B).card := by
    rw [hRest_B]
    exact Finset.card_pos.mpr ⟨b0, Finset.mem_inter.mpr ⟨hb0V, hb0B⟩⟩
  have hVB_le3 : (Finset.univ \ E.biUnion id ∩ B).card ≤ 3 := by
    rw [hRest_B]
    exact hcap_le3 V hVC
  refine ⟨E, U, ⟨⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, hPackE, hEcard, hCols, ?_⟩,
    hUdisj, hUFar_card, hVB_ge1, hVB_le3⟩, hFilled_eq⟩
  rw [hFilled_eq]
  exact hTight
