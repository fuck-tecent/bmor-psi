import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk

theorem Conjectures.MolsTen.ThreeMissingTrace : (by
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
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  exact (∀ F C U, Four F → Cover F C → Points F U 3 → ∃ T ∈ C, Disjoint T U ∧ (T ∩ Far F U).card = 1)) := by
  classical
  dsimp only
  intro F C U hFour ⟨⟨hPairC, hTransC⟩, hC10⟩ ⟨hUcard, hUi⟩
  have hex : ∃ T ∈ C, Disjoint T U := by
    by_contra hnone
    have hall : ∀ T ∈ C, ¬ Disjoint T U := fun T hT hd => hnone ⟨T, hT, hd⟩
    let wit : Finset (Fin 10 × Fin 10) → Fin 10 × Fin 10 := fun T => if h : ¬ Disjoint T U then Classical.choose (Finset.not_disjoint_iff.mp h) else (0, 0)
    have hle : C.card ≤ U.card := by
      refine Finset.card_le_card_of_injOn wit ?_ ?_
      · intro T hTC
        exact (by simpa [wit, hall T hTC] using (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall T hTC))).2)
      · intro T1 hT1 T2 hT2 heq
        by_contra hne
        have hw1 : wit T1 ∈ T1 := by simpa [wit, hall T1 hT1] using (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall T1 hT1))).1
        have hw2 : wit T2 ∈ T2 := by simpa [wit, hall T2 hT2] using (Classical.choose_spec (Finset.not_disjoint_iff.mp (hall T2 hT2))).1
        exact Finset.disjoint_left.mp (hPairC T1 hT1 T2 hT2 hne) hw1 (heq ▸ hw2)
    omega
  obtain ⟨T, hTC, hdisj⟩ := hex
  have hSat : ∀ (i j : Fin 3), i ≠ j → ∀ x, F i.castSucc x ∈ U.image (F i.castSucc) → F j.castSucc x ∈ U.image (F j.castSucc) → x ∈ U := by
    intro i j hij x hxi hxj
    have hij4 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
    let P := U.image (fun u => (F i.castSucc u, F j.castSucc u))
    have hP_card : P.card = 3 * 3 := by
      rw [Finset.card_image_of_injective _ (hFour i.castSucc j.castSucc hij4).injective, hUcard]
    have hP_sub : P ⊆ U.image (F i.castSucc) ×ˢ U.image (F j.castSucc) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨u, huU, huv⟩ := Finset.mem_image.mp hab
      have ha : a = F i.castSucc u := (congrArg Prod.fst huv).symm
      have hb : b = F j.castSucc u := (congrArg Prod.snd huv).symm
      exact Finset.mem_product.mpr ⟨ha ▸ Finset.mem_image_of_mem _ huU, hb ▸ Finset.mem_image_of_mem _ huU⟩
    have hprod_card : (U.image (F i.castSucc) ×ˢ U.image (F j.castSucc)).card = 3 * 3 := by
      rw [Finset.card_product, hUi i, hUi j]
    have hP_eq : P = U.image (F i.castSucc) ×ˢ U.image (F j.castSucc) := Finset.eq_of_subset_of_card_le hP_sub (by rw [hP_card, hprod_card])
    have hxP : (F i.castSucc x, F j.castSucc x) ∈ P := hP_eq ▸ Finset.mem_product.mpr ⟨hxi, hxj⟩
    obtain ⟨u, huU, huv⟩ := Finset.mem_image.mp hxP
    have hux : u = x := (hFour i.castSucc j.castSucc hij4).injective huv
    exact hux ▸ huU
  let B : Fin 3 → Finset (Fin 10 × Fin 10) := fun k => T.filter (fun x => F k.castSucc x ∈ U.image (F k.castSucc))
  have hB_card : ∀ k : Fin 3, (B k).card = 3 := by
    intro k
    obtain ⟨hT10, hTk10⟩ := hTransC T hTC k.castSucc
    have hInj : Set.InjOn (F k.castSucc) T := Finset.card_image_iff.mp (hTk10.trans hT10.symm)
    have hUniv : T.image (F k.castSucc) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hTk10, Fintype.card_fin])
    have hcard : (B k).card = (U.image (F k.castSucc)).card := by
      refine Finset.card_bij (fun x _ => F k.castSucc x) (fun _ hx => (Finset.mem_filter.mp hx).2) ?_ ?_
      · intro x1 hx1 x2 hx2 hf
        exact hInj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1 hf
      · intro b hb
        have hb2 : b ∈ T.image (F k.castSucc) := hUniv ▸ Finset.mem_univ b
        obtain ⟨x, hxT, hxb⟩ := Finset.mem_image.mp hb2
        exact ⟨x, Finset.mem_filter.mpr ⟨hxT, by rw [hxb]; exact hb⟩, hxb⟩
    exact hcard.trans (hUi k)
  have hB_disj : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ (Finset.univ : Finset (Fin 3)), i ≠ j → Disjoint (B i) (B j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hxi).1 (hSat i j hij x (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2)
  let FarSet := Finset.univ.filter (fun x : Fin 10 × Fin 10 => ∀ i : Fin 3, ¬ (F i.castSucc x ∈ U.image (F i.castSucc)))
  have hsplit_T : (T ∩ FarSet) ∪ ((Finset.univ : Finset (Fin 3)).biUnion B) = T := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp h2
        exact (Finset.mem_filter.mp hxk).1
    · intro hxT
      by_cases hfar : ∀ i : Fin 3, ¬ F i.castSucc x ∈ U.image (F i.castSucc)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfar⟩⟩))
      · obtain ⟨k, hk⟩ : ∃ i : Fin 3, F i.castSucc x ∈ U.image (F i.castSucc) := Classical.byContradiction (fun hn => hfar (fun i hi => hn ⟨i, hi⟩))
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxT, hk⟩⟩))
  have hdisj_TF : Disjoint (T ∩ FarSet) ((Finset.univ : Finset (Fin 3)).biUnion B) := by
    rw [Finset.disjoint_left]
    intro x hxf hxb
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hxb
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hxf).2).2 k (Finset.mem_filter.mp hxk).2
  have hsum9 : ((Finset.univ : Finset (Fin 3)).biUnion B).card = 9 := by
    rw [Finset.card_biUnion hB_disj]
    calc (∑ k : Fin 3, (B k).card) = ∑ _ : Fin 3, 3 := Finset.sum_congr rfl (fun k _ => hB_card k)
      _ = 9 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hT_card := congrArg Finset.card hsplit_T
  rw [Finset.card_union_of_disjoint hdisj_TF, hsum9, (hTransC T hTC 0).1] at hT_card
  refine ⟨T, hTC, hdisj, ?_⟩
  change (T ∩ FarSet).card = 1
  omega
