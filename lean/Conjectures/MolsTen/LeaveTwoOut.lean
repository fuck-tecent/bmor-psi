import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk

theorem Conjectures.MolsTen.LeaveTwoOut : (by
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
  exact (∀ F C, Four F → Cover F C → ∀ U ∈ C, ∀ V ∈ C, U ≠ V → let E := (C.erase U).erase V
        E.card = 8 ∧ Packing F E ∧ Rest E = U ∪ V ∧ Cols F (Rest E) U ∧ Filled E U = C)) := by
  classical
  dsimp only
  intro F C hFour ⟨⟨hPair, hTrans⟩, hC10⟩ U hUC V hVC hUV
  let E := (C.erase U).erase V
  have hVC_er : V ∈ C.erase U := Finset.mem_erase.mpr ⟨hUV.symm, hVC⟩
  have hE8 : E.card = 8 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem hVC_er, Finset.card_erase_of_mem hUC, hC10]
  have hEsub : ∀ T ∈ E, T ∈ C := fun T hT => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT)
  have hPackE : (∀ T ∈ E, ∀ W ∈ E, T ≠ W → Disjoint T W) ∧ ∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT W hW hne => hPair T (hEsub T hT) W (hEsub W hW) hne, fun T hT => hTrans T (hEsub T hT)⟩
  have hbi_card : (C.biUnion id).card = 100 := by
    change (C.biUnion (fun T => T)).card = 100
    rw [Finset.card_biUnion (fun T hT W hW hne => hPair T hT W hW hne)]
    calc (∑ T ∈ C, T.card) = ∑ _ ∈ C, 10 := Finset.sum_congr rfl (fun T hT => (hTrans T hT 0).1)
      _ = C.card * 10 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 100 := by rw [hC10]
  have hcov_univ : C.biUnion id = Finset.univ := Finset.eq_univ_of_card _ (by rw [hbi_card, Fintype.card_prod, Fintype.card_fin])
  have hRest : Finset.univ \ E.biUnion id = U ∪ V := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq, Finset.mem_union]
    constructor
    · intro hxRest
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp (hcov_univ ▸ Finset.mem_univ x)
      by_cases hTU : T = U
      · exact Or.inl (hTU ▸ hxT)
      · by_cases hTV : T = V
        · exact Or.inr (hTV ▸ hxT)
        · exact absurd ⟨T, Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, hxT⟩ hxRest
    · rintro (hxU | hxV) ⟨T, hTE, hxT⟩
      · have hTU : T ≠ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hTE).2).1 h
        exact Finset.disjoint_left.mp (hPair T (hEsub T hTE) U hUC hTU) hxT hxU
      · have hTV : T ≠ V := (Finset.mem_erase.mp hTE).1
        exact Finset.disjoint_left.mp (hPair T (hEsub T hTE) V hVC hTV) hxT hxV
  have trans_inj : ∀ T ∈ C, ∀ k : Fin 4, Set.InjOn (F k) T := fun T hTC k =>
    Finset.card_image_iff.mp ((hTrans T hTC k).2.trans (hTrans T hTC k).1.symm)
  have hCols : U ⊆ Finset.univ \ E.biUnion id ∧ ∀ x ∈ Finset.univ \ E.biUnion id, ∀ y ∈ Finset.univ \ E.biUnion id, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ U) ↔ (y ∉ U)) := by
    rw [hRest]
    refine ⟨Finset.subset_union_left, ?_⟩
    rintro x hxUV y hyUV hxy ⟨k, hfk⟩
    constructor
    · intro hxU hyU
      exact hxy (trans_inj U hUC k hxU hyU hfk)
    · intro hyU
      by_contra hxU
      have hxV : x ∈ V := (Finset.mem_union.mp hxUV).elim (fun h => absurd h hxU) id
      have hyV : y ∈ V := (Finset.mem_union.mp hyUV).elim (fun h => absurd h hyU) id
      exact hxy (trans_inj V hVC k hxV hyV hfk)
  have hFill : insert U (insert ((Finset.univ \ E.biUnion id) \ U) E) = C := by
    have hsdiff : (Finset.univ \ E.biUnion id) \ U = V := by
      rw [hRest]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxU | hxV, hnxU⟩
        · exact absurd hxU hnxU
        · exact hxV
      · intro hxV
        exact ⟨Or.inr hxV, Finset.disjoint_right.mp (hPair U hUC V hVC hUV) hxV⟩
    rw [hsdiff]
    dsimp [E]
    rw [Finset.insert_erase hVC_er, Finset.insert_erase hUC]
  exact ⟨hE8, hPackE, hRest, hCols, hFill⟩
