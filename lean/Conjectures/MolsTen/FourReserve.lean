import Mathlib

private theorem molsRemovePair
    (F : Fin 4 → (Fin 10 × Fin 10) → Fin 10)
    (C : Finset (Finset (Fin 10 × Fin 10)))
    (hN : C.card = 10)
    (hPair : ∀ T ∈ C, ∀ V ∈ C, T ≠ V → Disjoint T V)
    (hHit : ∀ T ∈ C, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10)
    (P Q : Finset (Fin 10 × Fin 10)) (hP : P ∈ C) (hQ : Q ∈ C) (hpq : P ≠ Q) :
    let E := (C.erase P).erase Q
    let R := Finset.univ \ E.biUnion id
    E.card = 8 ∧
    (∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) ∧
    (∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) ∧
    R = P ∪ Q ∧
    (P ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ P) ↔ (y ∉ P))) ∧
    R \ P = Q ∧
    insert P (insert (R \ P) E) = C := by
  classical
  let E := (C.erase P).erase Q
  let R := Finset.univ \ E.biUnion id
  change E.card = 8 ∧ _ ∧ _ ∧ R = P ∪ Q ∧ _ ∧ R \ P = Q ∧ insert P (insert (R \ P) E) = C
  have hnQ : Q ∈ C.erase P := Finset.mem_erase.mpr ⟨Ne.symm hpq, hQ⟩
  have hEc : E.card = 8 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem hnQ, Finset.card_erase_of_mem hP, hN]
  have hsub : E ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hd : (↑C : Set (Finset (Fin 10 × Fin 10))).PairwiseDisjoint id := by
    intro T hT V hV hne
    exact hPair T hT V hV hne
  have hfull : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hd]
    have hs : (∑ T ∈ C, (id T).card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T hT => (hHit T hT 0).1)
    rw [hs]
    simp [hN]
  have hPQ : Disjoint P Q := hPair P hP Q hQ hpq
  have hR : R = P ∪ Q := by
    ext x
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, id_eq]
    constructor
    · intro hn
      have hx : x ∈ C.biUnion id := by rw [hfull]; simp
      obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
      by_cases hTP : T = P
      · exact Or.inl (hTP ▸ hxT)
      by_cases hTQ : T = Q
      · exact Or.inr (hTQ ▸ hxT)
      exact False.elim (hn ⟨T, Finset.mem_erase.mpr ⟨hTQ, Finset.mem_erase.mpr ⟨hTP,hT⟩⟩, hxT⟩)
    · rintro (hx | hx) ⟨T, hT, hxT⟩
      · have hne : T ≠ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
        exact Finset.disjoint_left.mp (hPair T (hsub hT) P hP hne) hxT hx
      · have hne : T ≠ Q := (Finset.mem_erase.mp hT).1
        exact Finset.disjoint_left.mp (hPair T (hsub hT) Q hQ hne) hxT hx
  have hinj (T : Finset (Fin 10 × Fin 10)) (hT : T ∈ C) (i : Fin 4) :
      Set.InjOn (F i) (↑T : Set (Fin 10 × Fin 10)) :=
    Finset.card_image_iff.mp ((hHit T hT i).2.trans (hHit T hT i).1.symm)
  have hcol : P ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) →
      ((x ∈ P) ↔ (y ∉ P)) := by
    constructor
    · rw [hR]
      exact Finset.subset_union_left
    · intro x hx y hy hne hxy
      obtain ⟨i, he⟩ := hxy
      rw [hR] at hx hy
      by_cases hxP : x ∈ P
      · exact ⟨fun _ hyP => hne (hinj P hP i hxP hyP he), fun _ => hxP⟩
      · have hxQ := (Finset.mem_union.mp hx).resolve_left hxP
        refine ⟨fun hx' => False.elim (hxP hx'), ?_⟩
        intro hyP
        have hyQ := (Finset.mem_union.mp hy).resolve_left hyP
        exact False.elim (hne (hinj Q hQ i hxQ hyQ he))
  have hRQ : R \ P = Q := by
    rw [hR]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun h => h.1.resolve_left h.2
    · intro hx
      exact ⟨Or.inr hx, fun hxP => Finset.disjoint_left.mp hPQ hxP hx⟩
  have hfill : insert P (insert (R \ P) E) = C := by
    rw [hRQ]
    ext T
    simp only [Finset.mem_insert, E, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | hT)
      · exact hP
      · exact hQ
      · exact hT.2.2
    · intro hT
      by_cases hTP : T = P
      · exact Or.inl hTP
      by_cases hTQ : T = Q
      · exact Or.inr (Or.inl hTQ)
      · exact Or.inr (Or.inr ⟨hTQ,hTP,hT⟩)
  exact ⟨hEc, fun T hT V hV hne => hPair T (hsub hT) V (hsub hV) hne,
    fun T hT => hHit T (hsub hT), hR, hcol, hRQ, hfill⟩

private theorem molsFourProfile : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  exact (∀ F U E, Four F → Points F U 4 → E.card = 10 → Pair E → Rest E = ∅ → (∀ T ∈ E, ∀ i : Fin 3, Hit (F i.castSucc) T) → Amount E U 1 + Amount E U 2 + Amount E U 3 + Amount E U 4 = 10 ∧ Amount E U 2 + 2*Amount E U 3 + 3*Amount E U 4 = 6)) := by
  classical
  dsimp only
  intro F U E hF hU hE hPair hRest hHit
  let Grid := Fin 10 × Fin 10
  let A (i : Fin 3) := U.image (F i.castSucc)
  have hA (i : Fin 3) : (A i).card = 4 := hU.2 i
  have hUcard : U.card = 16 := hU.1
  have hIn (i j : Fin 3) (hij : i ≠ j) (x : Grid)
      (hi : F i.castSucc x ∈ A i) (hj : F j.castSucc x ∈ A j) : x ∈ U := by
    have hne : i.castSucc ≠ j.castSucc := by
      intro he
      apply hij
      exact Fin.ext (congrArg (fun t : Fin 4 => t.val) he)
    have hinj := (hF _ _ hne).1
    have hprod : U.image (fun z => (F i.castSucc z, F j.castSucc z)) = A i ×ˢ A j := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
      · rw [Finset.card_product, hA i, hA j, Finset.card_image_of_injective _ hinj, hUcard]
    have hx : (F i.castSucc x, F j.castSucc x) ∈ U.image (fun z => (F i.castSucc z, F j.castSucc z)) := by
      rw [hprod]
      exact Finset.mem_product.mpr ⟨hi, hj⟩
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
    have eq : z = x := hinj he
    exact eq ▸ hz
  let k (T : Finset Grid) := (T ∩ U).card
  have bounds (T : Finset Grid) (hT : T ∈ E) : 1 ≤ k T ∧ k T ≤ 4 := by
    have hcard : T.card = 10 := (hHit T hT 0).1
    have hsur (i : Fin 3) : T.image (F i.castSucc) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [(hHit T hT i).2]
    have hf (i : Fin 3) : Set.InjOn (F i.castSucc) (↑T : Set Grid) :=
      Finset.card_image_iff.mp ((hHit T hT i).2.trans hcard.symm)
    let S (i : Fin 3) := T.filter (fun x => F i.castSucc x ∈ A i)
    have hSsub (i : Fin 3) : S i ⊆ T := Finset.filter_subset _ _
    have hScard (i : Fin 3) : (S i).card = 4 := by
      have he : (S i).image (F i.castSucc) = A i := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hx).2
        · intro hy
          have hy' : y ∈ T.image (F i.castSucc) := by rw [hsur i]; simp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hy⟩)
      have hc : ((S i).image (F i.castSucc)).card = (S i).card :=
        Finset.card_image_iff.mpr ((hf i).mono (hSsub i))
      exact hc.symm.trans ((congrArg Finset.card he).trans (hA i))
    constructor
    · by_contra! hn
      have hzero : (T ∩ U).card = 0 := by
        change (T ∩ U).card < 1 at hn
        omega
      have hd : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S := by
        intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have hxT : x ∈ T := hSsub i hx
        have hxU : x ∈ U := hIn i j hij x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        have hp := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩
        omega
      have hsub : (Finset.univ : Finset (Fin 3)).biUnion S ⊆ T := by
        intro x hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact hSsub i hi
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hd, hcard] at hc
      simp [hScard] at hc
    · have hsub : T ∩ U ⊆ S 0 := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (hScard 0))
  have hall (x : Grid) : x ∈ E.biUnion id := by
    by_contra hx
    have hb : x ∈ Finset.univ \ E.biUnion id := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hRest] at hb
    exact Finset.notMem_empty _ hb
  have hc : E.biUnion (fun T => T ∩ U) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hT).2
    · intro hx
      obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp (hall x)
      exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_inter.mpr ⟨hxT, hx⟩⟩
  have hd : (↑E : Set (Finset Grid)).PairwiseDisjoint (fun T => T ∩ U) := by
    intro T hT V hV hn
    exact (hPair T hT V hV hn).mono Finset.inter_subset_left Finset.inter_subset_left
  have hk : (∑ T ∈ E, k T) = 16 := by
    change (∑ T ∈ E, (T ∩ U).card) = 16
    rw [← Finset.card_biUnion hd, hc, hUcard]
  let a (n : ℕ) := (E.filter (fun T => k T = n)).card
  have ha (n : ℕ) : a n = ∑ T ∈ E, if k T = n then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [a]
    congr 1
  have hsum : a 1 + a 2 + a 3 + a 4 = 10 := by
    simp only [ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _T ∈ E, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨h₁, h₂⟩ := bounds T hT
        interval_cases k T <;> simp
      _ = 10 := by simpa using hE
  have hweight : a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 = 16 := by
    simp only [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ T ∈ E, k T := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨h₁, h₂⟩ := bounds T hT
        interval_cases k T <;> simp
      _ = 16 := hk
  change a 1 + a 2 + a 3 + a 4 = 10 ∧ a 2 + 2 * a 3 + 3 * a 4 = 6
  exact ⟨hsum, by omega⟩

theorem Conjectures.MolsTen.FourReserve : (by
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
  let SideFour : Base → Pool → Line → Prop := fun F E W => Pass F E W 4 ∧ (W ∩ Box 4).card = 1 ∧ ((Rest E \ W) ∩ Box 4).card = 1 ∧ 2 ≤ Amount E (Box 4) 1
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 4 → ∃ E W, SideFour F E W ∧ Filled E W = C)) := by
  classical
  dsimp only
  intro F C hAnchor
  rcases hAnchor with ⟨hF,hNorm,hClean,⟨⟨hPair,hHit⟩,hCcard⟩,hTight⟩
  let B := (Finset.univ : Finset (Fin 10 × Fin 10)).filter
    (fun x => x.1.val < 4 ∧ x.2.val < 4)
  have hB : B.card = 4*4 ∧ ∀ i : Fin 3, (B.image (F i.castSucc)).card = 4 := hNorm.2.2
  have hd : (↑C : Set (Finset (Fin 10 × Fin 10))).PairwiseDisjoint id := by
    intro T hT V hV hne
    exact hPair T hT V hV hne
  have hfull : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hd]
    have hs : (∑ T ∈ C, (id T).card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T hT => (hHit T hT 0).1)
    rw [hs]
    simp [hCcard]
  have hEmpty : (Finset.univ \ C.biUnion id) = ∅ := by rw [hfull, Finset.sdiff_self]
  have hprofile := molsFourProfile F B C hF hB hCcard hPair hEmpty (fun T hT i => hHit T hT i.castSucc)
  let a (n : ℕ) := (C.filter (fun T => (T ∩ B).card = n)).card
  change a 1 + a 2 + a 3 + a 4 = 10 ∧ a 2 + 2 * a 3 + 3 * a 4 = 6 at hprofile
  have ha : 4 ≤ a 1 := by
    obtain ⟨ha,hb⟩ := hprofile
    omega
  let S := C.filter (fun T => (T ∩ B).card = 1)
  have hs : 1 < S.card := by
    change 1 < a 1
    omega
  obtain ⟨P,hPS,Q,hQS,hpq⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hP,hP1⟩ := Finset.mem_filter.mp hPS
  obtain ⟨hQ,hQ1⟩ := Finset.mem_filter.mp hQS
  let E := (C.erase P).erase Q
  let R := Finset.univ \ E.biUnion id
  have hh := molsRemovePair F C hCcard hPair hHit P Q hP hQ hpq
  change E.card = 8 ∧ _ ∧ _ ∧ R = P ∪ Q ∧ _ ∧ R \ P = Q ∧ insert P (insert (R \ P) E) = C at hh
  obtain ⟨hEc,hPairE,hHitE,_,hcol,hRQ,hfill⟩ := hh
  have hSF : E.filter (fun T => (T ∩ B).card = 1) = (S.erase P).erase Q := by
    ext T
    simp only [E,S,Finset.mem_filter,Finset.mem_erase]
    tauto
  have hQ' : Q ∈ S.erase P := Finset.mem_erase.mpr ⟨Ne.symm hpq,hQS⟩
  have hsE : 2 ≤ (E.filter (fun T => (T ∩ B).card = 1)).card := by
    rw [hSF,Finset.card_erase_of_mem hQ',Finset.card_erase_of_mem hPS]
    change 2 ≤ a 1 - 1 - 1
    omega
  refine ⟨E,P,⟨⟨hF,hNorm,hClean,⟨hPairE,hHitE⟩,hEc,hcol,?_⟩,hP1,?_,hsE⟩,hfill⟩
  · rw [hfill]
    exact hTight
  · rw [hRQ]
    exact hQ1
