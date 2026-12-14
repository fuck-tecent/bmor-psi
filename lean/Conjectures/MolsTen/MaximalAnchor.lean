import Mathlib

theorem Conjectures.MolsTen.MaximalAnchor : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (Triple → ∃ F C s, 1 ≤ s ∧ s ≤ 4 ∧ Anchor F C s)) := by
  classical
  intro Grid Line Pool Letter Base Square Latin Ortho Triple Joint Four Hit Trans Pair Packing Cover
    Points Box Clean Tight Normal Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Square, Latin, Ortho, Triple, Joint, Four, Hit, Trans,
    Pair, Packing, Cover, Points, Box, Clean, Tight, Normal, Anchor]
  rintro ⟨L, hLat, hOrt⟩
  let P0 : Fin 5 → (Fin 10 × Fin 10) → Fin 10 := fun i =>
    match i with
    | ⟨0, _⟩ => Prod.fst
    | ⟨1, _⟩ => Prod.snd
    | ⟨2, _⟩ => fun x => L 0 x.1 x.2
    | ⟨3, _⟩ => fun x => L 1 x.1 x.2
    | ⟨4, _⟩ => fun x => L 2 x.1 x.2
  have hJoint_symm : ∀ f g : (Fin 10 × Fin 10) → Fin 10,
      Function.Bijective (fun x => (f x, g x)) → Function.Bijective (fun x => (g x, f x)) := by
    intro f g hfg
    exact Equiv.prodComm (Fin 10) (Fin 10) |>.bijective.comp hfg
  have hFive0 : ∀ i j : Fin 5, i ≠ j → Function.Bijective (fun x => (P0 i x, P0 j x)) := by
    have hRow : ∀ k : Fin 3, Function.Bijective (fun x : Fin 10 × Fin 10 => (x.1, L k x.1 x.2)) := by
      intro k
      refine Finite.injective_iff_bijective.mp ?_
      intro x y hxy
      have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
      have h2_raw : L k x.1 x.2 = L k y.1 y.2 := (Prod.mk.inj hxy).2
      rw [← h1] at h2_raw
      exact Prod.ext h1 ((hLat k).1 x.1 |>.1 h2_raw)
    have hCol : ∀ k : Fin 3, Function.Bijective (fun x : Fin 10 × Fin 10 => (x.2, L k x.1 x.2)) := by
      intro k
      refine Finite.injective_iff_bijective.mp ?_
      intro x y hxy
      have h2 : x.2 = y.2 := (Prod.mk.inj hxy).1
      have h1_raw : L k x.1 x.2 = L k y.1 y.2 := (Prod.mk.inj hxy).2
      rw [← h2] at h1_raw
      exact Prod.ext ((hLat k).2 x.2 |>.1 h1_raw) h2
    intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> dsimp only [P0]
    · exact Function.bijective_id
    · exact hRow 0
    · exact hRow 1
    · exact hRow 2
    · exact hJoint_symm _ _ Function.bijective_id
    · exact hCol 0
    · exact hCol 1
    · exact hCol 2
    · exact hJoint_symm _ _ (hRow 0)
    · exact hJoint_symm _ _ (hCol 0)
    · exact hOrt 0 1 (by decide)
    · exact hOrt 0 2 (by decide)
    · exact hJoint_symm _ _ (hRow 1)
    · exact hJoint_symm _ _ (hCol 1)
    · exact hOrt 1 0 (by decide)
    · exact hOrt 1 2 (by decide)
    · exact hJoint_symm _ _ (hRow 2)
    · exact hJoint_symm _ _ (hCol 2)
    · exact hOrt 2 0 (by decide)
    · exact hOrt 2 1 (by decide)
  let HasBlock : ℕ → Prop := fun t => ∃ (e : Fin 3 ↪ Fin 5) (U : Finset (Fin 10 × Fin 10)),
    U.card = t * t ∧ ∀ i, (U.image (P0 (e i))).card = t
  let S_blocks : Finset ℕ := (Finset.Icc 1 9).filter HasBlock
  have h1_mem : 1 ∈ S_blocks := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    refine ⟨⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩, {(0, 0)}, by simp, ?_⟩
    intro i
    simp
  let s := S_blocks.max' ⟨1, h1_mem⟩
  have hs_max : s ∈ S_blocks := Finset.max'_mem S_blocks ⟨1, h1_mem⟩
  have hs_le : ∀ t ∈ S_blocks, t ≤ s := fun t ht => Finset.le_max' S_blocks t ht
  have hs_prop := Finset.mem_filter.mp hs_max
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_prop.1).1
  have hs9 : s ≤ 9 := (Finset.mem_Icc.mp hs_prop.1).2
  have hs10 : s < 10 := by omega
  obtain ⟨e0, U0, hU0_card, hU0_img⟩ := hs_prop.2
  have hfib_card : ∀ (k : Fin 5) (a : Fin 10),
      (Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a)).card = 10 := by
    intro k a
    let j : Fin 5 := if k = 0 then 1 else 0
    have hkj : k ≠ j := by fin_cases k <;> decide
    let e := Equiv.ofBijective (fun x : Fin 10 × Fin 10 => (P0 k x, P0 j x)) (hFive0 k j hkj)
    have hset : Finset.univ.filter (fun x => P0 k x = a) =
        Finset.univ.image (fun b : Fin 10 => e.symm (a, b)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        refine ⟨P0 j y, ?_⟩
        have he : e y = (a, P0 j y) := by ext <;> simp [e, hy]
        exact he ▸ e.symm_apply_apply y
      · rintro ⟨b, rfl⟩
        exact congrArg Prod.fst (e.apply_symm_apply (a, b))
    have hinj : Function.Injective (fun b : Fin 10 => e.symm (a, b)) := by
      intro b₁ b₂ hb
      exact (Prod.mk.inj (e.symm.injective hb)).2
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hsat0 : ∀ (i j : Fin 3), i ≠ j → ∀ x : Fin 10 × Fin 10,
      P0 (e0 i) x ∈ U0.image (P0 (e0 i)) →
      P0 (e0 j) x ∈ U0.image (P0 (e0 j)) → x ∈ U0 := by
    intro i j hij x hxi hxj
    let Pij := U0.image (fun y => (P0 (e0 i) y, P0 (e0 j) y))
    let Si := U0.image (P0 (e0 i))
    let Sj := U0.image (P0 (e0 j))
    have hij' : e0 i ≠ e0 j := e0.injective.ne hij
    have hPsub : Pij ⊆ Si ×ˢ Sj := by
      intro p hp
      obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hyU, Finset.mem_image_of_mem _ hyU⟩
    have hPcard : (Si ×ˢ Sj).card ≤ Pij.card := by
      rw [Finset.card_product, Finset.card_image_of_injective _ (hFive0 _ _ hij').1,
        hU0_img i, hU0_img j, hU0_card]
    have hPeq : Pij = Si ×ˢ Sj := Finset.eq_of_subset_of_card_le hPsub hPcard
    have hmem : (P0 (e0 i) x, P0 (e0 j) x) ∈ Pij := by
      rw [hPeq]
      exact Finset.mem_product.mpr ⟨hxi, hxj⟩
    obtain ⟨y, hyU, hyeq⟩ := Finset.mem_image.mp hmem
    have hyx : y = x := (hFive0 _ _ hij').1 hyeq
    exact hyx ▸ hyU
  have hs_le5 : s ≤ 5 := by
    have hnot_sub : ¬ (Finset.univ ⊆ U0.image (P0 (e0 0))) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin, hU0_img 0] at hle
      omega
    obtain ⟨a, _, ha_not⟩ := Finset.not_subset.mp hnot_sub
    let La := Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 (e0 0) x = a)
    have hLa_card : La.card = 10 := hfib_card (e0 0) a
    have hLa_disj_U : Disjoint La U0 := by
      rw [Finset.disjoint_left]
      intro x hxL hxU
      have hxa : P0 (e0 0) x = a := (Finset.mem_filter.mp hxL).2
      exact ha_not (hxa ▸ Finset.mem_image_of_mem _ hxU)
    have hLa_img : ∀ k : Fin 5, k ≠ e0 0 → La.image (P0 k) = Finset.univ := by
      intro k hk
      have hinj : Set.InjOn (P0 k) (La : Set (Fin 10 × Fin 10)) := by
        intro x hx y hy hfk
        have hfx : P0 (e0 0) x = a := (Finset.mem_filter.mp hx).2
        have hfy : P0 (e0 0) y = a := (Finset.mem_filter.mp hy).2
        exact (hFive0 (e0 0) k hk.symm).1 (Prod.ext (hfx.trans hfy.symm) hfk)
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hLa_card, Fintype.card_fin]
    let B1 := La.filter (fun x => P0 (e0 1) x ∈ U0.image (P0 (e0 1)))
    let B2 := La.filter (fun x => P0 (e0 2) x ∈ U0.image (P0 (e0 2)))
    have hB1_card : B1.card = s := by
      have hinj : Set.InjOn (P0 (e0 1)) (B1 : Set (Fin 10 × Fin 10)) := by
        intro x hx y hy hfk
        have hfx : P0 (e0 0) x = a := (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).2
        have hfy : P0 (e0 0) y = a := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
        exact (hFive0 (e0 0) (e0 1) (e0.injective.ne (by decide))).1 (Prod.ext (hfx.trans hfy.symm) hfk)
      have himg : B1.image (P0 (e0 1)) = U0.image (P0 (e0 1)) := by
        ext b
        simp only [B1, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxb⟩, rfl⟩
          exact hxb
        · intro hb
          have hmem : b ∈ La.image (P0 (e0 1)) :=
            (hLa_img (e0 1) (e0.injective.ne (by decide))).symm ▸ Finset.mem_univ b
          obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨x, ⟨hxL, hb⟩, rfl⟩
      rw [← Finset.card_image_of_injOn hinj, himg, hU0_img 1]
    have hB2_card : B2.card = s := by
      have hinj : Set.InjOn (P0 (e0 2)) (B2 : Set (Fin 10 × Fin 10)) := by
        intro x hx y hy hfk
        have hfx : P0 (e0 0) x = a := (Finset.mem_filter.mp (Finset.filter_subset _ _ hx)).2
        have hfy : P0 (e0 0) y = a := (Finset.mem_filter.mp (Finset.filter_subset _ _ hy)).2
        exact (hFive0 (e0 0) (e0 2) (e0.injective.ne (by decide))).1 (Prod.ext (hfx.trans hfy.symm) hfk)
      have himg : B2.image (P0 (e0 2)) = U0.image (P0 (e0 2)) := by
        ext b
        simp only [B2, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxb⟩, rfl⟩
          exact hxb
        · intro hb
          have hmem : b ∈ La.image (P0 (e0 2)) :=
            (hLa_img (e0 2) (e0.injective.ne (by decide))).symm ▸ Finset.mem_univ b
          obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hmem
          exact ⟨x, ⟨hxL, hb⟩, rfl⟩
      rw [← Finset.card_image_of_injOn hinj, himg, hU0_img 2]
    have hB_disj : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨hxL, hx1U⟩ := Finset.mem_filter.mp hx1
      obtain ⟨_, hx2U⟩ := Finset.mem_filter.mp hx2
      have hxU : x ∈ U0 := hsat0 1 2 (by decide) x hx1U hx2U
      exact Finset.disjoint_left.mp hLa_disj_U hxL hxU
    have hB1_sub : B1 ⊆ La := Finset.filter_subset _ La
    have hB2_sub : B2 ⊆ La := Finset.filter_subset _ La
    have hle_La := Finset.card_le_card (Finset.union_subset hB1_sub hB2_sub)
    rw [Finset.card_union_of_disjoint hB_disj, hB1_card, hB2_card, hLa_card] at hle_La
    omega
  have hs_ne5 : s ≠ 5 := by
    intro hs5
    have hrem : (Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5))).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsub : ({e0 0, e0 1, e0 2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      have h3 : ({e0 0, e0 1, e0 2} : Finset (Fin 5)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    obtain ⟨k, hk_mem⟩ := hrem
    have hk_ne : ∀ i : Fin 3, k ≠ e0 i := by
      intro i hi
      have h1 : k ∉ ({e0 0, e0 1, e0 2} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hk_mem).2
      fin_cases i <;> simp_all
    have htrace_ge3 : ∀ a : Fin 10,
        3 ≤ (Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a) ∩ U0).card := by
      intro a
      let Fa := Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a)
      let Ua := Fa ∩ U0
      have hFa_card : Fa.card = 10 := hfib_card k a
      have hFa_img : ∀ i : Fin 3, Fa.image (P0 (e0 i)) = Finset.univ := by
        intro i
        have hinj : Set.InjOn (P0 (e0 i)) (Fa : Set (Fin 10 × Fin 10)) := by
          intro x hx y hy hfi
          exact (hFive0 k (e0 i) (hk_ne i)).1
            (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hfi)
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn hinj, hFa_card, Fintype.card_fin]
      let Ai : Fin 3 → Finset (Fin 10 × Fin 10) := fun i =>
        Fa.filter (fun x => P0 (e0 i) x ∈ U0.image (P0 (e0 i)))
      let Di : Fin 3 → Finset (Fin 10 × Fin 10) := fun i => Ai i \ Ua
      have hUa_sub : ∀ i : Fin 3, Ua ⊆ Ai i := by
        intro i x hx
        obtain ⟨hxF, hxU⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_filter.mpr ⟨hxF, Finset.mem_image_of_mem _ hxU⟩
      have hAi_card : ∀ i : Fin 3, (Ai i).card = 5 := by
        intro i
        have hinj : Set.InjOn (P0 (e0 i)) (Ai i : Set (Fin 10 × Fin 10)) := by
          intro x hx y hy hfi
          have hxF : x ∈ Fa := Finset.filter_subset _ _ hx
          have hyF : y ∈ Fa := Finset.filter_subset _ _ hy
          exact (hFive0 k (e0 i) (hk_ne i)).1
            (Prod.ext ((Finset.mem_filter.mp hxF).2.trans (Finset.mem_filter.mp hyF).2.symm) hfi)
        have himg : (Ai i).image (P0 (e0 i)) = U0.image (P0 (e0 i)) := by
          ext b
          simp only [Ai, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hxb⟩, rfl⟩
            exact hxb
          · intro hb
            have hmem : b ∈ Fa.image (P0 (e0 i)) := (hFa_img i).symm ▸ Finset.mem_univ b
            obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hmem
            exact ⟨x, ⟨hxF, hb⟩, rfl⟩
        rw [← Finset.card_image_of_injOn hinj, himg, hU0_img i, hs5]
      have hDi_card : ∀ i : Fin 3, (Di i).card = 5 - Ua.card := by
        intro i
        rw [show Di i = Ai i \ Ua from rfl, Finset.card_sdiff_of_subset (hUa_sub i), hAi_card i]
      have hDi_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) Di := by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxi hxj
        obtain ⟨hxiA, hxnU⟩ := Finset.mem_sdiff.mp hxi
        obtain ⟨hxjA, _⟩ := Finset.mem_sdiff.mp hxj
        obtain ⟨hxF, hxiU⟩ := Finset.mem_filter.mp hxiA
        obtain ⟨_, hxjU⟩ := Finset.mem_filter.mp hxjA
        exact hxnU (Finset.mem_inter.mpr ⟨hxF, hsat0 i j hij x hxiU hxjU⟩)
      have hUnion_sub : Finset.univ.biUnion Di ⊆ Fa \ Ua := by
        intro x hx
        obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hxiA, hxnU⟩ := Finset.mem_sdiff.mp hxi
        exact Finset.mem_sdiff.mpr ⟨Finset.filter_subset _ _ hxiA, hxnU⟩
      have hle_Fa := Finset.card_le_card hUnion_sub
      rw [Finset.card_biUnion (fun i hi j hj hij => hDi_disj hi hj hij),
        Finset.sum_congr rfl (fun i _ => hDi_card i),
        Finset.sum_const, Finset.card_fin, smul_eq_mul,
        Finset.card_sdiff_of_subset Finset.inter_subset_left, hFa_card] at hle_Fa
      change 3 * (5 - Ua.card) ≤ 10 - Ua.card at hle_Fa
      change 3 ≤ Ua.card
      omega
    have hU0_part : U0 = Finset.univ.biUnion (fun a : Fin 10 =>
        Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a) ∩ U0) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_filter]
      constructor
      · intro hxU
        exact ⟨P0 k x, rfl, hxU⟩
      · rintro ⟨a, _, hxU⟩
        exact hxU
    have hU0_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10)) (fun a : Fin 10 =>
        Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a) ∩ U0) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxa hxb
      have h1 : P0 k x = a := (Finset.mem_filter.mp (Finset.mem_inter.mp hxa).1).2
      have h2 : P0 k x = b := (Finset.mem_filter.mp (Finset.mem_inter.mp hxb).1).2
      exact hab (h1.symm.trans h2)
    have hsum_ge : 30 ≤ U0.card := by
      calc 30 = ∑ _a : Fin 10, 3 := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ ∑ a : Fin 10, (Finset.univ.filter (fun x : Fin 10 × Fin 10 => P0 k x = a) ∩ U0).card :=
        Finset.sum_le_sum (fun a _ => htrace_ge3 a)
      _ = U0.card := by
        conv_rhs => rw [hU0_part]
        exact (Finset.card_biUnion (fun a ha b hb hab => hU0_disj ha hb hab)).symm
    rw [hU0_card, hs5] at hsum_ge
    omega
  have hs4 : s ≤ 4 := by omega
  have hrem2 : ((Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5)))).card = 2 := by
    have hsub : ({e0 0, e0 1, e0 2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    have hnot : e0 0 ∉ ({e0 1, e0 2} : Finset (Fin 5)) := by
      simp [e0.injective.ne (by decide : (0 : Fin 3) ≠ 1), e0.injective.ne (by decide : (0 : Fin 3) ≠ 2)]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_pair (e0.injective.ne (by decide))]
  obtain ⟨r3, hr3⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5))).card)
  have her_card : ((Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5))).erase r3).card = 1 := by
    rw [Finset.card_erase_of_mem hr3, hrem2]
  obtain ⟨r4, hr4⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5))).erase r3).card)
  have hr4_ne : r4 ≠ r3 := (Finset.mem_erase.mp hr4).1
  have hr4_mem : r4 ∈ Finset.univ \ ({e0 0, e0 1, e0 2} : Finset (Fin 5)) := (Finset.mem_erase.mp hr4).2
  have hr3_ne : ∀ i : Fin 3, r3 ≠ e0 i := by
    intro i hi
    have hnot := (Finset.mem_sdiff.mp hr3).2
    fin_cases i <;> simp_all
  have hr4_ne_e : ∀ i : Fin 3, r4 ≠ e0 i := by
    intro i hi
    have hnot := (Finset.mem_sdiff.mp hr4_mem).2
    fin_cases i <;> simp_all
  let π_fn : Fin 5 → Fin 5 := fun i =>
    match i with
    | ⟨0, _⟩ => e0 0
    | ⟨1, _⟩ => e0 1
    | ⟨2, _⟩ => e0 2
    | ⟨3, _⟩ => r3
    | ⟨4, _⟩ => r4
  have hπ_bij : Function.Bijective π_fn := by
    refine Finite.injective_iff_bijective.mp ?_
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (e0.injective.ne (by decide : (0 : Fin 3) ≠ 1) hab)
    · exact False.elim (e0.injective.ne (by decide : (0 : Fin 3) ≠ 2) hab)
    · exact False.elim (hr3_ne 0 hab.symm)
    · exact False.elim (hr4_ne_e 0 hab.symm)
    · exact False.elim (e0.injective.ne (by decide : (1 : Fin 3) ≠ 0) hab)
    · rfl
    · exact False.elim (e0.injective.ne (by decide : (1 : Fin 3) ≠ 2) hab)
    · exact False.elim (hr3_ne 1 hab.symm)
    · exact False.elim (hr4_ne_e 1 hab.symm)
    · exact False.elim (e0.injective.ne (by decide : (2 : Fin 3) ≠ 0) hab)
    · exact False.elim (e0.injective.ne (by decide : (2 : Fin 3) ≠ 1) hab)
    · rfl
    · exact False.elim (hr3_ne 2 hab.symm)
    · exact False.elim (hr4_ne_e 2 hab.symm)
    · exact False.elim (hr3_ne 0 hab)
    · exact False.elim (hr3_ne 1 hab)
    · exact False.elim (hr3_ne 2 hab)
    · rfl
    · exact False.elim (hr4_ne hab.symm)
    · exact False.elim (hr4_ne_e 0 hab)
    · exact False.elim (hr4_ne_e 1 hab)
    · exact False.elim (hr4_ne_e 2 hab)
    · exact False.elim (hr4_ne hab)
    · rfl
  let π : Fin 5 ≃ Fin 5 := Equiv.ofBijective π_fn hπ_bij
  let Is : Finset (Fin 10) := Finset.univ.filter (fun a : Fin 10 => a.val < s)
  have hIs_card : Is.card = s := by
    have hinj : Function.Injective (fun k : Fin s => (⟨k.1, by omega⟩ : Fin 10)) := by
      intro a b hab
      ext
      simpa using congrArg Fin.val hab
    have hIs_eq : Is = (Finset.univ : Finset (Fin s)).image (fun k => (⟨k.1, by omega⟩ : Fin 10)) := by
      ext a
      simp only [Is, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨⟨a.1, ha⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.2
    rw [hIs_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have mk_relab : ∀ S : Finset (Fin 10), S.card = s →
      ∃ α : Fin 10 ≃ Fin 10, S.image α = Is := by
    intro S hScard
    let e1 : {a : Fin 10 // a ∈ S} ≃ {a : Fin 10 // a ∈ Is} :=
      Fintype.equivOfCardEq (by simp [hScard, hIs_card])
    let e2 : {a : Fin 10 // a ∈ Finset.univ \ S} ≃ {a : Fin 10 // a ∈ Finset.univ \ Is} :=
      Fintype.equivOfCardEq (by simp [hScard, hIs_card])
    let α_fn : Fin 10 → Fin 10 := fun a =>
      if ha : a ∈ S then (e1 ⟨a, ha⟩).1
      else (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1
    have hα_bij : Function.Bijective α_fn := by
      refine Finite.injective_iff_bijective.mp ?_
      intro a b hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · simp only [α_fn, ha, hb, ↓reduceDIte] at hab
        exact congrArg Subtype.val (e1.injective (Subtype.ext hab))
      · exfalso
        simp only [α_fn, ha, hb, ↓reduceDIte] at hab
        have h1 : (e1 ⟨a, ha⟩).1 ∈ Is := (e1 ⟨a, ha⟩).2
        have h2 : (e2 ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).1 ∉ Is :=
          (Finset.mem_sdiff.mp (e2 ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).2).2
        exact h2 (hab ▸ h1)
      · exfalso
        simp only [α_fn, ha, hb, ↓reduceDIte] at hab
        have h1 : (e1 ⟨b, hb⟩).1 ∈ Is := (e1 ⟨b, hb⟩).2
        have h2 : (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).1 ∉ Is :=
          (Finset.mem_sdiff.mp (e2 ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).2).2
        exact h2 (hab.symm ▸ h1)
      · simp only [α_fn, ha, hb, ↓reduceDIte] at hab
        exact congrArg Subtype.val (e2.injective (Subtype.ext hab))
    let α : Fin 10 ≃ Fin 10 := Equiv.ofBijective α_fn hα_bij
    refine ⟨α, ?_⟩
    have hsub : S.image α ⊆ Is := by
      intro b hb
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hb
      change α_fn a ∈ Is
      simp only [α_fn, haS, ↓reduceDIte]
      exact (e1 ⟨a, haS⟩).2
    have hle : Is.card ≤ (S.image α).card := by
      rw [Finset.card_image_of_injective _ α.injective, hScard, hIs_card]
    exact Finset.eq_of_subset_of_card_le hsub hle
  obtain ⟨α₀, hα₀⟩ := mk_relab (U0.image (P0 (e0 0))) (hU0_img 0)
  obtain ⟨α₁, hα₁⟩ := mk_relab (U0.image (P0 (e0 1))) (hU0_img 1)
  have hgrid_bij : Function.Bijective
      (fun x : Fin 10 × Fin 10 => (α₀ (P0 (π 0) x), α₁ (P0 (π 1) x))) := by
    have hcomp : (fun x : Fin 10 × Fin 10 => (α₀ (P0 (π 0) x), α₁ (P0 (π 1) x))) =
        (Equiv.prodCongr α₀ α₁) ∘ (fun x => (P0 (π 0) x, P0 (π 1) x)) := rfl
    rw [hcomp]
    exact (Equiv.prodCongr α₀ α₁).bijective.comp (hFive0 (π 0) (π 1) (π.injective.ne (by decide)))
  let σ₀ : (Fin 10 × Fin 10) ≃ (Fin 10 × Fin 10) := Equiv.ofBijective _ hgrid_bij
  let τ₀ : Fin 5 → (Fin 10 ≃ Fin 10) := fun i =>
    match i with
    | ⟨0, _⟩ => α₀
    | ⟨1, _⟩ => α₁
    | ⟨2, _⟩ => Equiv.refl (Fin 10)
    | ⟨3, _⟩ => Equiv.refl (Fin 10)
    | ⟨4, _⟩ => Equiv.refl (Fin 10)
  let P1 : Fin 5 → (Fin 10 × Fin 10) → Fin 10 := fun i x => τ₀ i (P0 (π i) (σ₀.symm x))
  have hFive1 : ∀ i j : Fin 5, i ≠ j → Function.Bijective (fun x => (P1 i x, P1 j x)) := by
    intro i j hij
    have hcomp : (fun x : Fin 10 × Fin 10 => (P1 i x, P1 j x)) =
        (Equiv.prodCongr (τ₀ i) (τ₀ j)) ∘ (fun y => (P0 (π i) y, P0 (π j) y)) ∘ σ₀.symm := rfl
    rw [hcomp]
    exact (Equiv.prodCongr (τ₀ i) (τ₀ j)).bijective.comp
      ((hFive0 (π i) (π j) (π.injective.ne hij)).comp σ₀.symm.bijective)
  have hRC1 : ∀ x : Fin 10 × Fin 10, P1 0 x = x.1 ∧ P1 1 x = x.2 := by
    intro x
    constructor
    · change (σ₀ (σ₀.symm x)).1 = x.1
      rw [σ₀.apply_symm_apply]
    · change (σ₀ (σ₀.symm x)).2 = x.2
      rw [σ₀.apply_symm_apply]
  have hBox_eq : Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s) =
      Is ×ˢ Is := by
    ext ⟨r, c⟩
    simp [Is, Finset.mem_product]
  have hBox_card1 : (Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s)).card =
      s * s := by
    rw [hBox_eq, Finset.card_product, hIs_card]
  have hU0_σ₀ : U0.image σ₀ =
      Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s) := by
    rw [hBox_eq]
    have hsub : U0.image σ₀ ⊆ Is ×ˢ Is := by
      intro x hx
      obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · have hmem : P0 (e0 0) y ∈ U0.image (P0 (e0 0)) := Finset.mem_image_of_mem _ hyU
        rw [← hα₀]
        exact Finset.mem_image_of_mem _ hmem
      · have hmem : P0 (e0 1) y ∈ U0.image (P0 (e0 1)) := Finset.mem_image_of_mem _ hyU
        rw [← hα₁]
        exact Finset.mem_image_of_mem _ hmem
    have hle : (Is ×ˢ Is).card ≤ (U0.image σ₀).card := by
      rw [Finset.card_product, hIs_card, Finset.card_image_of_injective _ σ₀.injective, hU0_card]
    exact Finset.eq_of_subset_of_card_le hsub hle
  have hBox_img1 : ∀ i : Fin 3,
      ((Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s)).image
        (P1 i.castSucc.castSucc)).card = s := by
    intro i
    rw [← hU0_σ₀]
    have himg : (U0.image σ₀).image (P1 i.castSucc.castSucc) =
        (U0.image (P0 (e0 i))).image (τ₀ i.castSucc.castSucc) := by
      ext a
      simp only [Finset.mem_image, P1]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        have hpi : π i.castSucc.castSucc = e0 i := by
          fin_cases i <;> rfl
        rw [σ₀.symm_apply_apply, hpi]
        exact ⟨P0 (e0 i) y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨σ₀ y, ⟨y, hy, rfl⟩, ?_⟩
        have hpi : π i.castSucc.castSucc = e0 i := by
          fin_cases i <;> rfl
        rw [σ₀.symm_apply_apply, hpi]
    rw [himg, Finset.card_image_of_injective _ (τ₀ i.castSucc.castSucc).injective, hU0_img i]
  have hMax1 : ∀ (e : Fin 3 ↪ Fin 5) (U : Finset (Fin 10 × Fin 10)) (t : ℕ),
      1 ≤ t → t < 10 → U.card = t * t → (∀ i, (U.image (P1 (e i))).card = t) → t ≤ s := by
    intro e U t ht1 ht10 hUc hUimg
    let e' : Fin 3 ↪ Fin 5 := e.trans π.toEmbedding
    let U' := U.image σ₀.symm
    have ht_mem : t ∈ S_blocks := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩, e', U', ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ σ₀.symm.injective, hUc]
      · intro i
        have himg : (U'.image (P0 (e' i))).image (τ₀ (e i)) = U.image (P1 (e i)) := by
          ext a
          simp only [U', e', Finset.mem_image, P1]
          constructor
          · rintro ⟨b, ⟨y, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨P0 (π (e i)) (σ₀.symm x), ⟨σ₀.symm x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ (τ₀ (e i)).injective, himg, hUimg i]
    exact hs_le t ht_mem
  have rowBij : ∀ k : Fin 5, k ≠ 0 → Function.Bijective (fun a : Fin 10 => P1 k (0, a)) := by
    intro k hk
    refine Finite.injective_iff_bijective.mp ?_
    intro a b hab
    have h0 : P1 0 (0, a) = P1 0 (0, b) := by
      rw [(hRC1 (0, a)).1, (hRC1 (0, b)).1]
    have hpair : (P1 0 (0, a), P1 k (0, a)) = (P1 0 (0, b), P1 k (0, b)) := Prod.ext h0 hab
    have heq : ((0, a) : Fin 10 × Fin 10) = (0, b) := (hFive1 0 k hk.symm).1 hpair
    exact (Prod.mk.inj heq).2
  let π₂ : Fin 10 ≃ Fin 10 := Equiv.ofBijective (fun a => P1 2 (0, a)) (rowBij 2 (by decide))
  let π₃ : Fin 10 ≃ Fin 10 := Equiv.ofBijective (fun a => P1 3 (0, a)) (rowBij 3 (by decide))
  have hρ_bij : Function.Bijective (fun r : Fin 10 => π₂.symm (P1 2 (r, 0))) := by
    refine Finite.injective_iff_bijective.mp ?_
    intro r₁ r₂ hr
    have hp2 : P1 2 (r₁, 0) = P1 2 (r₂, 0) := π₂.symm.injective hr
    have hp1 : P1 1 (r₁, 0) = P1 1 (r₂, 0) := by
      rw [(hRC1 (r₁, 0)).2, (hRC1 (r₂, 0)).2]
    have hpair : (P1 1 (r₁, 0), P1 2 (r₁, 0)) = (P1 1 (r₂, 0), P1 2 (r₂, 0)) := Prod.ext hp1 hp2
    have heq : ((r₁, 0) : Fin 10 × Fin 10) = (r₂, 0) := (hFive1 1 2 (by decide)).1 hpair
    exact (Prod.mk.inj heq).1
  let ρ : Fin 10 ≃ Fin 10 := Equiv.ofBijective (fun r : Fin 10 => π₂.symm (P1 2 (r, 0))) hρ_bij
  have hρ0 : ρ 0 = 0 := by
    change π₂.symm (P1 2 (0, 0)) = 0
    exact π₂.symm_apply_apply 0
  have hρ0_symm : ρ.symm 0 = 0 := by
    calc ρ.symm 0 = ρ.symm (ρ 0) := by rw [hρ0]
    _ = 0 := ρ.symm_apply_apply 0
  have hBox_img2 : (Is ×ˢ Is).image (fun x : Fin 10 × Fin 10 => π₂.symm (P1 2 x)) = Is := by
    have hsub : Is ⊆ (Is ×ˢ Is).image (fun x : Fin 10 × Fin 10 => π₂.symm (P1 2 x)) := by
      intro a ha
      have ha_lt : a.val < s := (Finset.mem_filter.mp ha).2
      have h0_mem : (0 : Fin 10) ∈ Is := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
      rw [Finset.mem_image]
      refine ⟨(0, a), Finset.mem_product.mpr ⟨h0_mem, ha⟩, ?_⟩
      exact π₂.symm_apply_apply a
    have hcard_le : ((Is ×ˢ Is).image (fun x : Fin 10 × Fin 10 => π₂.symm (P1 2 x))).card ≤ Is.card := by
      have himg_eq : (Is ×ˢ Is).image (fun x : Fin 10 × Fin 10 => π₂.symm (P1 2 x)) =
          ((Is ×ˢ Is).image (P1 2)).image π₂.symm := by
        rw [Finset.image_image]; rfl
      rw [himg_eq, Finset.card_image_of_injective _ π₂.symm.injective, ← hBox_eq,
        show ((Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s)).image (P1 2)).card = s
          from hBox_img1 2, hIs_card]
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  have hIs_img : Is.image ρ = Is := by
    have hsub : Is.image ρ ⊆ Is := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
      have h0_mem : (0 : Fin 10) ∈ Is := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩
      have hmem : ρ r ∈ (Is ×ˢ Is).image (fun x : Fin 10 × Fin 10 => π₂.symm (P1 2 x)) := by
        rw [Finset.mem_image]
        exact ⟨(r, 0), Finset.mem_product.mpr ⟨hr, h0_mem⟩, rfl⟩
      rwa [hBox_img2] at hmem
    have hle : Is.card ≤ (Is.image ρ).card := by
      rw [Finset.card_image_of_injective _ ρ.injective]
    exact Finset.eq_of_subset_of_card_le hsub hle
  have hρ_symm_lt : ∀ r : Fin 10, (ρ.symm r).val < s ↔ r.val < s := by
    intro r
    constructor
    · intro hlt
      have h1 : ρ.symm r ∈ Is := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have h2 : ρ (ρ.symm r) ∈ Is.image ρ := Finset.mem_image_of_mem ρ h1
      rw [Equiv.apply_symm_apply, hIs_img] at h2
      exact (Finset.mem_filter.mp h2).2
    · intro hlt
      have h1 : r ∈ Is := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [← hIs_img] at h1
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp h1
      have ha_symm : ρ.symm r = a := ρ.symm_apply_eq.mpr ha_eq.symm
      rw [ha_symm]
      exact (Finset.mem_filter.mp ha).2
  let σ : (Fin 10 × Fin 10) ≃ (Fin 10 × Fin 10) := Equiv.prodCongr ρ.symm (Equiv.refl (Fin 10))
  let τ : Fin 5 → (Fin 10 ≃ Fin 10) := fun i =>
    match i with
    | ⟨0, _⟩ => ρ
    | ⟨1, _⟩ => Equiv.refl (Fin 10)
    | ⟨2, _⟩ => π₂.symm
    | ⟨3, _⟩ => π₃.symm
    | ⟨4, _⟩ => Equiv.refl (Fin 10)
  let Q : Fin 5 → (Fin 10 × Fin 10) → Fin 10 := fun i x => τ i (P1 i (σ x))
  have hFiveQ : ∀ i j : Fin 5, i ≠ j → Function.Bijective (fun x => (Q i x, Q j x)) := by
    intro i j hij
    have hcomp : (fun x : Fin 10 × Fin 10 => (Q i x, Q j x)) =
        (Equiv.prodCongr (τ i) (τ j)) ∘ (fun y => (P1 i y, P1 j y)) ∘ σ := rfl
    rw [hcomp]
    exact (Equiv.prodCongr (τ i) (τ j)).bijective.comp ((hFive1 i j hij).comp σ.bijective)
  have hMaxQ : ∀ (e : Fin 3 ↪ Fin 5) (U : Finset (Fin 10 × Fin 10)) (t : ℕ),
      1 ≤ t → t < 10 → U.card = t * t → (∀ i, (U.image (Q (e i))).card = t) → t ≤ s := by
    intro e U t ht1 ht10 hUc hUimg
    refine hMax1 e (U.image σ) t ht1 ht10 ?_ ?_
    · rw [Finset.card_image_of_injective _ σ.injective, hUc]
    · intro i
      have himg : (U.image (Q (e i))).image (τ (e i)).symm = (U.image σ).image (P1 (e i)) := by
        ext a
        simp only [Finset.mem_image, Q]
        constructor
        · rintro ⟨b, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨σ x, ⟨x, hx, rfl⟩, by simp⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨τ (e i) (P1 (e i) (σ x)), ⟨x, hx, rfl⟩, by simp⟩
      rw [← himg, Finset.card_image_of_injective _ (τ (e i)).symm.injective, hUimg i]
  let F : Fin 4 → (Fin 10 × Fin 10) → Fin 10 := fun i => Q i.castSucc
  let Fib : Fin 10 → Finset (Fin 10 × Fin 10) := fun a =>
    Finset.univ.filter (fun x : Fin 10 × Fin 10 => Q 4 x = a)
  let C : Finset (Finset (Fin 10 × Fin 10)) := Finset.univ.image Fib
  have hFib_card : ∀ a : Fin 10, (Fib a).card = 10 := by
    intro a
    let e := Equiv.ofBijective (fun x : Fin 10 × Fin 10 => (Q 4 x, Q 0 x)) (hFiveQ 4 0 (by decide))
    have hset : Fib a = Finset.univ.image (fun b : Fin 10 => e.symm (a, b)) := by
      ext y
      simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hy
        refine ⟨Q 0 y, ?_⟩
        have he : e y = (a, Q 0 y) := by ext <;> simp [e, hy]
        exact he ▸ e.symm_apply_apply y
      · rintro ⟨b, rfl⟩
        exact congrArg Prod.fst (e.apply_symm_apply (a, b))
    have hinj : Function.Injective (fun b : Fin 10 => e.symm (a, b)) := by
      intro b₁ b₂ hb
      exact (Prod.mk.inj (e.symm.injective hb)).2
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hFib_inj : Function.Injective Fib := by
    intro a b hab
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hFib_card a]; decide : 0 < (Fib a).card)
    have hxa : Q 4 x = a := (Finset.mem_filter.mp hx).2
    have hxb : Q 4 x = b := (Finset.mem_filter.mp (hab ▸ hx : x ∈ Fib b)).2
    exact hxa.symm.trans hxb
  refine ⟨F, C, s, hs1, hs4, ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j hij
    exact hFiveQ i.castSucc j.castSucc (Fin.castSucc_injective 4 |>.ne hij)
  · refine ⟨?_, ?_, hBox_card1, ?_⟩
    · intro x
      constructor
      · change ρ (P1 0 (ρ.symm x.1, x.2)) = x.1
        rw [(hRC1 (ρ.symm x.1, x.2)).1]
        exact ρ.apply_symm_apply x.1
      · change P1 1 (ρ.symm x.1, x.2) = x.2
        exact (hRC1 (ρ.symm x.1, x.2)).2
    · intro a
      refine ⟨?_, ?_, ?_⟩
      · change π₂.symm (P1 2 (ρ.symm 0, a)) = a
        rw [hρ0_symm]
        exact π₂.symm_apply_apply a
      · change π₂.symm (P1 2 (ρ.symm a, 0)) = a
        change ρ (ρ.symm a) = a
        exact ρ.apply_symm_apply a
      · change π₃.symm (P1 3 (ρ.symm 0, a)) = a
        rw [hρ0_symm]
        exact π₃.symm_apply_apply a
    · intro i
      have hBox_σ : (Is ×ˢ Is).image σ = Is ×ˢ Is := by
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Is, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨(hρ_symm_lt y.1).mpr hy1, hy2⟩
        · rintro ⟨hx1, hx2⟩
          refine ⟨σ.symm x, ⟨?_, ?_⟩, σ.apply_symm_apply x⟩
          · change (ρ x.1).val < s
            have h1 : x.1 ∈ Is := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
            have h2 : ρ x.1 ∈ Is.image ρ := Finset.mem_image_of_mem ρ h1
            rw [hIs_img] at h2
            exact (Finset.mem_filter.mp h2).2
          · exact hx2
      rw [hBox_eq]
      have himg : (Is ×ˢ Is).image (F i.castSucc) =
          ((Is ×ˢ Is).image (P1 i.castSucc.castSucc)).image (τ i.castSucc.castSucc) := by
        ext a
        simp only [Finset.mem_image, F, Q]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hσx : σ x ∈ Is ×ˢ Is := hBox_σ ▸ Finset.mem_image_of_mem σ hx
          exact ⟨P1 i.castSucc.castSucc (σ x), ⟨σ x, hσx, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨y, hy, rfl⟩, rfl⟩
          rw [← hBox_σ] at hy
          obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
          exact ⟨x, hx, by rw [hxy]⟩
      rw [himg, Finset.card_image_of_injective _ (τ i.castSucc.castSucc).injective, ← hBox_eq,
        hBox_img1 i]
  · intro e U t hst ht10 hUc hUimg
    let e' : Fin 3 ↪ Fin 5 := e.trans ⟨Fin.castSucc, Fin.castSucc_injective 4⟩
    have hle := hMaxQ e' U t (by omega) ht10 hUc hUimg
    omega
  · intro T hTC U hUC hTU
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hTC
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hUC
    have hab : a ≠ b := fun h => hTU (congrArg Fib h)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
  · intro T hTC i
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hTC
    refine ⟨hFib_card a, ?_⟩
    let e := Equiv.ofBijective (fun x : Fin 10 × Fin 10 => (Q 4 x, Q i.castSucc x))
      (hFiveQ 4 i.castSucc (Fin.castSucc_lt_last i).ne')
    have himg_univ : (Fib a).image (F i) = Finset.univ := by
      ext b
      simp only [Fib, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      refine ⟨e.symm (a, b), ?_, ?_⟩
      · exact congrArg Prod.fst (e.apply_symm_apply (a, b))
      · exact congrArg Prod.snd (e.apply_symm_apply (a, b))
    rw [himg_univ, Finset.card_fin]
  · rw [Finset.card_image_of_injective _ hFib_inj, Finset.card_univ, Fintype.card_fin]
  · intro i j hij U t hst ht10 hUc hUi hUj hfilt
    let SA := Finset.univ.filter (fun a : Fin 10 => ¬ Disjoint (Fib a) U)
    have hSA_eq : SA = U.image (Q 4) := by
      ext a
      simp only [SA, Fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff,
        Finset.mem_image]
      constructor
      · rintro ⟨x, hxa, hxU⟩
        exact ⟨x, hxU, hxa⟩
      · rintro ⟨x, hxU, hxa⟩
        exact ⟨x, hxa, hxU⟩
    have hfilt_eq : C.filter (fun T => ¬ Disjoint T U) = SA.image Fib := by
      ext T
      simp only [C, SA, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hnot⟩
        exact ⟨a, hnot, rfl⟩
      · rintro ⟨a, hnot, rfl⟩
        exact ⟨⟨a, rfl⟩, hnot⟩
    have hU4 : (U.image (Q 4)).card = t := by
      rw [← hSA_eq, ← Finset.card_image_of_injective _ hFib_inj, ← hfilt_eq]
      exact hfilt
    let e_fn : Fin 3 → Fin 5 := fun m =>
      match m with
      | ⟨0, _⟩ => i.castSucc
      | ⟨1, _⟩ => j.castSucc
      | ⟨2, _⟩ => 4
    have he_inj : Function.Injective e_fn := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij (Fin.castSucc_injective 4 hab))
      · exact False.elim ((Fin.castSucc_lt_last i).ne hab)
      · exact False.elim (hij.symm (Fin.castSucc_injective 4 hab))
      · rfl
      · exact False.elim ((Fin.castSucc_lt_last j).ne hab)
      · exact False.elim ((Fin.castSucc_lt_last i).ne hab.symm)
      · exact False.elim ((Fin.castSucc_lt_last j).ne hab.symm)
      · rfl
    have hle := hMaxQ ⟨e_fn, he_inj⟩ U t (by omega) ht10 hUc (by
      intro m
      fin_cases m
      · exact hUi
      · exact hUj
      · exact hU4)
    omega
