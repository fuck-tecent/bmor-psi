import Mathlib

theorem Conjectures.MolsTen.EightPlusTwo : (by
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
  let Extend : Base → Pool → Prop := fun F E => ∃ C, Cover F C ∧ E ⊆ C
  exact (∀ F E, Four F → Packing F E → E.card = 8 → (Extend F E ↔ ∃ W, Cols F (Rest E) W))) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Extend
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover, Cols, Extend]
  intro F E hFour ⟨hPairE, hTransE⟩ hEcard
  constructor
  · rintro ⟨C, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hEC⟩
    have hsdiff_card : (C \ E).card = 2 := by
      rw [Finset.card_sdiff_of_subset hEC, hCcard, hEcard]
    obtain ⟨U, hUC_E⟩ := Finset.card_pos.mp (by omega : 0 < (C \ E).card)
    have hUC : U ∈ C := (Finset.mem_sdiff.mp hUC_E).1
    have hUE : U ∉ E := (Finset.mem_sdiff.mp hUC_E).2
    have herase_card : ((C \ E).erase U).card = 1 := by
      rw [Finset.card_erase_of_mem hUC_E, hsdiff_card]
    obtain ⟨V, hV_er⟩ := Finset.card_pos.mp (by omega : 0 < ((C \ E).erase U).card)
    have hVU : V ≠ U := (Finset.mem_erase.mp hV_er).1
    have hVC_E : V ∈ C \ E := (Finset.mem_erase.mp hV_er).2
    have hVC : V ∈ C := (Finset.mem_sdiff.mp hVC_E).1
    have hCE_eq : C \ E = {U, V} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro T hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hT
        rcases hT with rfl | rfl <;> assumption
      · rw [Finset.card_pair hVU.symm, hsdiff_card]
    have hbi_card : (C.biUnion id).card = 100 := by
      rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
        Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
      have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
        Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
      rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
    have hbi_univ : C.biUnion id = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hbi_card)
    have hRest_UV : ∀ x ∈ Finset.univ \ E.biUnion id, x ∈ U ∨ x ∈ V := by
      intro x hx
      have hx_not_bi : x ∉ E.biUnion id := (Finset.mem_sdiff.mp hx).2
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      have hTE : T ∉ E := fun h => hx_not_bi (Finset.mem_biUnion.mpr ⟨T, h, hxT⟩)
      have hT_CE : T ∈ C \ E := Finset.mem_sdiff.mpr ⟨hTC, hTE⟩
      rw [hCE_eq, Finset.mem_insert, Finset.mem_singleton] at hT_CE
      rcases hT_CE with rfl | rfl
      · exact Or.inl hxT
      · exact Or.inr hxT
    refine ⟨U, ?_, ?_⟩
    · intro x hxU
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxbi
      obtain ⟨T, hTE, hxT⟩ := Finset.mem_biUnion.mp hxbi
      have hTU : T ≠ U := fun h => hUE (h ▸ hTE)
      exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxU⟩ (hPairC T (hEC hTE) U hUC hTU)
    · intro x hxR y hyR hxy ⟨i, hfi⟩
      obtain ⟨hUc, hUimg⟩ := hTransC U hUC i
      obtain ⟨hVc, hVimg⟩ := hTransC V hVC i
      have hinjU : Set.InjOn (F i) (U : Set (Fin 10 × Fin 10)) :=
        Finset.card_image_iff.mp (hUimg.trans hUc.symm)
      have hinjV : Set.InjOn (F i) (V : Set (Fin 10 × Fin 10)) :=
        Finset.card_image_iff.mp (hVimg.trans hVc.symm)
      have hdisj : Disjoint U V := hPairC U hUC V hVC hVU.symm
      constructor
      · intro hxU hyU
        exact hxy (hinjU hxU hyU hfi)
      · intro hyU
        by_contra hxU
        have hxV : x ∈ V := (hRest_UV x hxR).resolve_left hxU
        have hyV : y ∈ V := (hRest_UV y hyR).resolve_left hyU
        exact hxy (hinjV hxV hyV hfi)
  · rintro ⟨W, hWsub, hCols⟩
    let R := Finset.univ \ E.biUnion id
    have hfib_rest : ∀ (i : Fin 4) (a : Fin 10), (R.filter (fun x => F i x = a)).card = 2 := by
      intro i a
      let Fib := Finset.univ.filter (fun x : Fin 10 × Fin 10 => F i x = a)
      have hfib_card : Fib.card = 10 := by
        let j : Fin 4 := if i = 0 then 1 else 0
        have hij : i ≠ j := by fin_cases i <;> decide
        let e := Equiv.ofBijective (fun y : Fin 10 × Fin 10 => (F i y, F j y)) (hFour i j hij)
        have hset : Fib = Finset.univ.image (fun b : Fin 10 => e.symm (a, b)) := by
          ext y
          simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            refine ⟨F j y, ?_⟩
            have he : e y = (a, F j y) := by ext <;> simp [e, hy]
            exact he ▸ e.symm_apply_apply y
          · rintro ⟨b, rfl⟩
            exact congrArg Prod.fst (e.apply_symm_apply (a, b))
        have hinj : Function.Injective (fun b : Fin 10 => e.symm (a, b)) := by
          intro b₁ b₂ hb
          exact (Prod.mk.inj (e.symm.injective hb)).2
        rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hfib_T : ∀ T ∈ E, (Fib ∩ T).card = 1 := by
        intro T hT
        obtain ⟨hTc, hTimg⟩ := hTransE T hT i
        have hinj : Set.InjOn (F i) (T : Set (Fin 10 × Fin 10)) :=
          Finset.card_image_iff.mp (hTimg.trans hTc.symm)
        have himg_univ : T.image (F i) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hTimg)
        obtain ⟨y0, hy0T, hy0eq⟩ := Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ a)
        have heq : Fib ∩ T = {y0} := by
          ext y
          simp only [Fib, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hfi, hyT⟩
            exact hinj hyT hy0T (hfi.trans hy0eq.symm)
          · rintro rfl
            exact ⟨hy0eq, hy0T⟩
        rw [heq, Finset.card_singleton]
      have hinter_eq : Fib ∩ E.biUnion id = E.biUnion (fun T => Fib ∩ T) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
        tauto
      have hinter_card : (Fib ∩ E.biUnion id).card = 8 := by
        rw [hinter_eq, Finset.card_biUnion (fun T hT V hV hTV =>
          (hPairE T hT V hV hTV).mono Finset.inter_subset_right Finset.inter_subset_right)]
        have hsum : ∑ T ∈ E, (Fib ∩ T).card = ∑ _T ∈ E, 1 :=
          Finset.sum_congr rfl (fun T hT => hfib_T T hT)
        rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hEcard]
      have hfilt_eq : R.filter (fun x => F i x = a) = Fib \ E.biUnion id := by
        ext y
        simp only [R, Fib, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hadd := Finset.card_sdiff_add_card_inter Fib (E.biUnion id)
      rw [hfilt_eq]
      omega
    have hboth_hit : ∀ (i : Fin 4) (a : Fin 10),
        (∃ x ∈ W, F i x = a) ∧ (∃ y ∈ R \ W, F i y = a) := by
      intro i a
      have hcard2 := hfib_rest i a
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter (fun x => F i x = a)).card)
      have herase_pos : 0 < ((R.filter (fun x => F i x = a)).erase u).card := by
        rw [Finset.card_erase_of_mem hu, hcard2]
        decide
      obtain ⟨v, hv⟩ := Finset.card_pos.mp herase_pos
      have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
      have hv_in : v ∈ R.filter (fun x => F i x = a) := (Finset.mem_erase.mp hv).2
      obtain ⟨huR, hfu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvR, hfv⟩ := Finset.mem_filter.mp hv_in
      have hflip := hCols u huR v hvR hvu.symm ⟨i, hfu.trans hfv.symm⟩
      by_cases huW : u ∈ W
      · have hvW : v ∉ W := hflip.mp huW
        exact ⟨⟨u, huW, hfu⟩, ⟨v, Finset.mem_sdiff.mpr ⟨hvR, hvW⟩, hfv⟩⟩
      · have hvW : v ∈ W := by tauto
        exact ⟨⟨v, hvW, hfv⟩, ⟨u, Finset.mem_sdiff.mpr ⟨huR, huW⟩, hfu⟩⟩
    have htrans_of : ∀ S ⊆ R,
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∃ i, F i x = F i y) → False) →
        (∀ i a, ∃ x ∈ S, F i x = a) →
        ∀ i, S.card = 10 ∧ (S.image (F i)).card = 10 := by
      intro S _hSR hindep hsurj
      have himg_card : ∀ k : Fin 4, (S.image (F k)).card = 10 := by
        intro k
        have himg_univ : S.image (F k) = Finset.univ := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, iff_true]
          exact hsurj k a
        rw [himg_univ, Finset.card_fin]
      have hinj0 : Set.InjOn (F 0) (S : Set (Fin 10 × Fin 10)) := by
        intro x hx y hy hf
        by_contra hxy
        exact hindep x hx y hy hxy ⟨0, hf⟩
      have hScard : S.card = 10 := by
        rw [← Finset.card_image_of_injOn hinj0, himg_card 0]
      intro i
      exact ⟨hScard, himg_card i⟩
    have hTransW : ∀ i, W.card = 10 ∧ (W.image (F i)).card = 10 := by
      refine htrans_of W hWsub ?_ (fun i a => (hboth_hit i a).1)
      intro x hxW y hyW hxy hcoord
      have := (hCols x (hWsub hxW) y (hWsub hyW) hxy hcoord).mp hxW
      exact this hyW
    have hTransW' : ∀ i, (R \ W).card = 10 ∧ ((R \ W).image (F i)).card = 10 := by
      refine htrans_of (R \ W) Finset.sdiff_subset ?_ (fun i a => (hboth_hit i a).2)
      intro x hx y hy hxy hcoord
      obtain ⟨hxR, hxW⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hyR, hyW⟩ := Finset.mem_sdiff.mp hy
      have := (hCols x hxR y hyR hxy hcoord).mpr hyW
      exact hxW this
    have hW_not_E : W ∉ E := by
      intro hWE
      obtain ⟨x, hxW⟩ := Finset.card_pos.mp (by rw [(hTransW 0).1]; decide : 0 < W.card)
      have hxR : x ∈ R := hWsub hxW
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨W, hWE, hxW⟩)
    have hW'_not_E : R \ W ∉ E := by
      intro hWE
      obtain ⟨x, hxW'⟩ := Finset.card_pos.mp (by rw [(hTransW' 0).1]; decide : 0 < (R \ W).card)
      have hxR : x ∈ R := Finset.sdiff_subset hxW'
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨R \ W, hWE, hxW'⟩)
    have hW_ne_W' : W ≠ R \ W := by
      intro heq
      obtain ⟨x, hxW⟩ := Finset.card_pos.mp (by rw [(hTransW 0).1]; decide : 0 < W.card)
      have hxW' : x ∈ R \ W := heq ▸ hxW
      exact (Finset.mem_sdiff.mp hxW').2 hxW
    let C := insert W (insert (R \ W) E)
    refine ⟨C, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro T hTC U hUC hTU
      simp only [C, Finset.mem_insert] at hTC hUC
      have hdisj_W_W' : Disjoint W (R \ W) := by
        rw [Finset.disjoint_left]
        intro x hxW hxW'
        exact (Finset.mem_sdiff.mp hxW').2 hxW
      have hdisj_R_E : ∀ S ⊆ R, ∀ T' ∈ E, Disjoint S T' := by
        intro S hSR T' hTE
        rw [Finset.disjoint_left]
        intro x hxS hxT'
        exact (Finset.mem_sdiff.mp (hSR hxS)).2 (Finset.mem_biUnion.mpr ⟨T', hTE, hxT'⟩)
      rcases hTC with hTW | hTW' | hTE <;> rcases hUC with hUW | hUW' | hUE
      · exact absurd (hTW.trans hUW.symm) hTU
      · rw [hTW, hUW']; exact hdisj_W_W'
      · rw [hTW]; exact hdisj_R_E W hWsub U hUE
      · rw [hTW', hUW]; exact hdisj_W_W'.symm
      · exact absurd (hTW'.trans hUW'.symm) hTU
      · rw [hTW']; exact hdisj_R_E (R \ W) Finset.sdiff_subset U hUE
      · rw [hUW]; exact (hdisj_R_E W hWsub T hTE).symm
      · rw [hUW']; exact (hdisj_R_E (R \ W) Finset.sdiff_subset T hTE).symm
      · exact hPairE T hTE U hUE hTU
    · intro T hTC
      simp only [C, Finset.mem_insert] at hTC
      rcases hTC with rfl | rfl | hTE
      · exact hTransW
      · exact hTransW'
      · exact hTransE T hTE
    · have hW_not_ins : W ∉ insert (R \ W) E := by
        simp [hW_ne_W', hW_not_E]
      rw [show C = insert W (insert (R \ W) E) from rfl,
        Finset.card_insert_of_notMem hW_not_ins,
        Finset.card_insert_of_notMem hW'_not_E, hEcard]
    · exact (Finset.subset_insert (R \ W) E).trans (Finset.subset_insert W (insert (R \ W) E))
