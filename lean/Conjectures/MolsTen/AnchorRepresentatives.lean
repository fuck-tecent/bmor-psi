import Mathlib

theorem Conjectures.MolsTen.AnchorRepresentatives : (by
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
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Candidates : Base → Line → Pool := fun F R => Finset.univ.filter (fun T => T ⊆ R ∧ Trans F T)
  let Extend : Base → Pool → Prop := fun F E => ∃ C, Cover F C ∧ E ⊆ C
  exact (∀ F U E, Four F → Points F U 2 → Packing F E → Extend F E → ∀ J ⊆ U ∩ Rest E, J.card ≤ ((Candidates F (Rest E)).filter (fun T => ¬ Disjoint T J)).card)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Points Candidates Extend
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover, Points, Candidates, Extend]
  intro F U E hFour ⟨hU_card, hU_img⟩ _hPack ⟨C, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hEC⟩ J hJsub
  have hintercalate : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ i : Fin 3, F i.castSucc x = F i.castSucc y := by
    intro x hxU y hyU hxy
    by_contra hnone
    push_neg at hnone
    have hne0 : F 0 x ≠ F 0 y := hnone 0
    have hne1 : F 1 x ≠ F 1 y := hnone 1
    have hne2 : F 2 x ≠ F 2 y := hnone 2
    let S0 := U.image (F 0)
    let S1 := U.image (F 1)
    have hS0_sub : {F 0 x, F 0 y} ⊆ S0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS0_eq : S0 = {F 0 x, F 0 y} :=
      (Finset.eq_of_subset_of_card_le hS0_sub
        (by rw [Finset.card_pair hne0]; exact (hU_img 0).le)).symm
    have hS1_sub : {F 1 x, F 1 y} ⊆ S1 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS1_eq : S1 = {F 1 x, F 1 y} :=
      (Finset.eq_of_subset_of_card_le hS1_sub
        (by rw [Finset.card_pair hne1]; exact (hU_img 1).le)).symm
    let P01 := U.image (fun z => (F 0 z, F 1 z))
    have hP_sub : P01 ⊆ S0 ×ˢ S1 := by
      intro p hp
      obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hzU, Finset.mem_image_of_mem _ hzU⟩
    have hP_card : (S0 ×ˢ S1).card ≤ P01.card := by
      rw [Finset.card_product, hS0_eq, hS1_eq, Finset.card_pair hne0, Finset.card_pair hne1,
        Finset.card_image_of_injective _ (hFour 0 1 (by decide)).1, hU_card]
    have hP_eq : P01 = S0 ×ˢ S1 := Finset.eq_of_subset_of_card_le hP_sub hP_card
    have hmem_prod : (F 0 x, F 1 y) ∈ P01 := by
      rw [hP_eq, hS0_eq, hS1_eq]
      exact Finset.mem_product.mpr ⟨by simp, by simp⟩
    obtain ⟨z, hzU, hzeq⟩ := Finset.mem_image.mp hmem_prod
    have hz0 : F 0 z = F 0 x := (Prod.mk.inj hzeq).1
    have hz1 : F 1 z = F 1 y := (Prod.mk.inj hzeq).2
    have hzx : z ≠ x := fun h => hne1 (by rw [← hz1, h])
    have hzy : z ≠ y := fun h => hne0 (by rw [← hz0, h])
    have hne2_zx : F 2 z ≠ F 2 x := fun h =>
      hzx ((hFour 0 2 (by decide)).1 (Prod.ext hz0 h))
    have hne2_zy : F 2 z ≠ F 2 y := fun h =>
      hzy ((hFour 1 2 (by decide)).1 (Prod.ext hz1 h))
    have h3_sub : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)) ⊆ U.image (F 2) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have h3_card : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)).card = 3 := by
      have hnot_x : F 2 x ∉ ({F 2 y, F 2 z} : Finset (Fin 10)) := by
        simp [hne2, hne2_zx.symm]
      rw [Finset.card_insert_of_notMem hnot_x, Finset.card_pair hne2_zy.symm]
    have hle := (Finset.card_le_card h3_sub).trans (hU_img 2).le
    omega
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V hV hTV => hPairC T hT V hV hTV)]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  let pick : (Fin 10 × Fin 10) → Finset (Fin 10 × Fin 10) := fun x =>
    if h : ∃ T ∈ C, x ∈ T then Classical.choose h else ∅
  have hpick_spec : ∀ x : Fin 10 × Fin 10, pick x ∈ C ∧ x ∈ pick x := by
    intro x
    have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
    obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
    have hex : ∃ T ∈ C, x ∈ T := ⟨T, hTC, hxT⟩
    simpa [pick, hex] using Classical.choose_spec hex
  have hpick_cand : ∀ x ∈ J, pick x ∈ (Finset.univ.filter
      (fun T => T ⊆ Finset.univ \ E.biUnion id ∧ ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10)).filter
      (fun T => ¬ Disjoint T J) := by
    intro x hxJ
    obtain ⟨hTC, hxT⟩ := hpick_spec x
    have hx_rest : x ∈ Finset.univ \ E.biUnion id := (Finset.mem_inter.mp (hJsub hxJ)).2
    have hx_not_bi : x ∉ E.biUnion id := (Finset.mem_sdiff.mp hx_rest).2
    have hTE : pick x ∉ E := fun h => hx_not_bi (Finset.mem_biUnion.mpr ⟨pick x, h, hxT⟩)
    have hsub_rest : pick x ⊆ Finset.univ \ E.biUnion id := by
      intro y hyT
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hy_bi
      obtain ⟨V, hVE, hyV⟩ := Finset.mem_biUnion.mp hy_bi
      have hVT : V ≠ pick x := fun h => hTE (h ▸ hVE)
      exact Finset.not_disjoint_iff.mpr ⟨y, hyV, hyT⟩ (hPairC V (hEC hVE) (pick x) hTC hVT)
    have hnot : ¬ Disjoint (pick x) J := Finset.not_disjoint_iff.mpr ⟨x, hxT, hxJ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_rest, hTransC _ hTC⟩, hnot⟩
  have hpick_inj : Set.InjOn pick (J : Set (Fin 10 × Fin 10)) := by
    intro x hxJ y hyJ heq
    by_contra hxy
    have hxU : x ∈ U := (Finset.mem_inter.mp (hJsub hxJ)).1
    have hyU : y ∈ U := (Finset.mem_inter.mp (hJsub hyJ)).1
    obtain ⟨i, hfi⟩ := hintercalate x hxU y hyU hxy
    obtain ⟨hTC, hxT⟩ := hpick_spec x
    have hyT : y ∈ pick x := heq ▸ (hpick_spec y).2
    obtain ⟨hTc, hTimg⟩ := hTransC (pick x) hTC i.castSucc
    have hinj : Set.InjOn (F i.castSucc) ((pick x : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    exact hxy (hinj hxT hyT hfi)
  rw [← Finset.card_image_of_injOn hpick_inj]
  refine Finset.card_le_card ?_
  intro T hT
  obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp hT
  exact hpick_cand x hxJ
