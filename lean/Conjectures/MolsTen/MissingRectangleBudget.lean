import Mathlib

theorem Conjectures.MolsTen.MissingRectangleBudget : (by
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
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let GridBand : Base → Fin 4 → Fin 4 → Line → ℕ → Prop := fun F i j U s => i ≠ j ∧ U.card = s*s ∧ (U.image (F i)).card = s ∧ (U.image (F j)).card = s
  exact (∀ F E, Four F → Packing F E → ∀ C, Cover F C → E ⊆ C → Tight F C 1 → ∀ i j U t, 1 < t → t < 10 → GridBand F i j U t → t + 1 ≤ (E.filter (fun T => ¬ Disjoint T U)).card + min (10 - E.card) (Rest E ∩ U).card)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Tight GridBand
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover, Tight, GridBand]
  intro F E _hFour _hPack C ⟨⟨hPairC, hTransC⟩, hCcard⟩ hEC hTight i j U t ht1 ht10 ⟨hij, hUcard, hUi, hUj⟩
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V hV hTV => hPairC T hT V hV hTV)]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hU_eq : U = C.biUnion (fun T => T ∩ U) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hxU
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      exact ⟨T, hTC, hxT, hxU⟩
    · rintro ⟨_, _, _, hxU⟩
      exact hxU
  have hU_sum : U.card = ∑ T ∈ C, (T ∩ U).card := by
    conv_lhs => rw [hU_eq]
    refine Finset.card_biUnion (fun T hT V hV hTV => ?_)
    exact (hPairC T hT V hV hTV).mono Finset.inter_subset_left Finset.inter_subset_left
  let SC := C.filter (fun T => ¬ Disjoint T U)
  have hU_filt : U.card = ∑ T ∈ SC, (T ∩ U).card := by
    rw [hU_sum]
    symm
    refine Finset.sum_filter_of_ne ?_
    intro T _ hne hdisj
    exact hne (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty])
  have hpiece : ∀ T ∈ C, (T ∩ U).card ≤ t := by
    intro T hT
    obtain ⟨hTc, hTimg⟩ := hTransC T hT i
    have hinjT : Set.InjOn (F i) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    have hinjTU : Set.InjOn (F i) ((T ∩ U : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      hinjT.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    rw [← Finset.card_image_of_injOn hinjTU, ← hUi]
    exact Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)
  have hle_sum : t * t ≤ SC.card * t := by
    calc
      t * t = U.card := hUcard.symm
      _ = ∑ T ∈ SC, (T ∩ U).card := hU_filt
      _ ≤ ∑ _T ∈ SC, t := Finset.sum_le_sum (fun T hT => hpiece T (Finset.mem_filter.mp hT).1)
      _ = SC.card * t := by rw [Finset.sum_const, smul_eq_mul]
  have ht_pos : 0 < t := by omega
  have ht_le : t ≤ SC.card := Nat.le_of_mul_le_mul_right hle_sum ht_pos
  have hne : (C.filter (fun T => ¬ Disjoint T U)).card ≠ t :=
    hTight i j hij U t ht1 ht10 hUcard hUi hUj
  have hSC_lb : t + 1 ≤ SC.card := by
    have ht_le' : t ≤ (C.filter (fun T => ¬ Disjoint T U)).card := ht_le
    change t + 1 ≤ (C.filter (fun T => ¬ Disjoint T U)).card
    omega
  have hSC_split : SC.card = (E.filter (fun T => ¬ Disjoint T U)).card + (SC \ E).card := by
    have hinter_eq : SC ∩ E = E.filter (fun T => ¬ Disjoint T U) := by
      ext T
      simp only [SC, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hnot⟩, hTE⟩
        exact ⟨hTE, hnot⟩
      · rintro ⟨hTE, hnot⟩
        exact ⟨⟨hEC hTE, hnot⟩, hTE⟩
    rw [← hinter_eq, add_comm]
    exact (Finset.card_sdiff_add_card_inter SC E).symm
  have hdiff_le1 : (SC \ E).card ≤ 10 - E.card := by
    have hsub : SC \ E ⊆ C \ E :=
      Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (Finset.Subset.refl E)
    calc
      (SC \ E).card ≤ (C \ E).card := Finset.card_le_card hsub
      _ = C.card - E.card := Finset.card_sdiff_of_subset hEC
      _ = 10 - E.card := by rw [hCcard]
  let rep : Finset (Fin 10 × Fin 10) → (Fin 10 × Fin 10) := fun T =>
    if h : (T ∩ U).Nonempty then Classical.choose h else (0, 0)
  have hrep_mem : ∀ T ∈ SC \ E, rep T ∈ (Finset.univ \ E.biUnion id) ∩ U := by
    intro T hT
    obtain ⟨hTSC, hTE⟩ := Finset.mem_sdiff.mp hT
    obtain ⟨hTC, hnot⟩ := Finset.mem_filter.mp hTSC
    have hneTU : (T ∩ U).Nonempty := by
      obtain ⟨x, hxT, hxU⟩ := Finset.not_disjoint_iff.mp hnot
      exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩
    have hspec : rep T ∈ T ∩ U := by
      simpa [rep, hneTU] using Classical.choose_spec hneTU
    obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hspec
    have hx_not_bi : rep T ∉ E.biUnion id := by
      intro hxbi
      obtain ⟨V, hVE, hxV⟩ := Finset.mem_biUnion.mp hxbi
      have hVT : V ≠ T := fun h => hTE (h ▸ hVE)
      exact Finset.not_disjoint_iff.mpr ⟨rep T, hxV, hxT⟩ (hPairC V (hEC hVE) T hTC hVT)
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not_bi⟩, hxU⟩
  have hrep_inj : Set.InjOn rep ((SC \ E : Finset (Finset (Fin 10 × Fin 10))) : Set (Finset (Fin 10 × Fin 10))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    obtain ⟨hT₁SC, _⟩ := Finset.mem_sdiff.mp hT₁
    obtain ⟨hT₂SC, _⟩ := Finset.mem_sdiff.mp hT₂
    obtain ⟨hT₁C, hnot1⟩ := Finset.mem_filter.mp hT₁SC
    obtain ⟨hT₂C, hnot2⟩ := Finset.mem_filter.mp hT₂SC
    have hne1 : (T₁ ∩ U).Nonempty := by
      obtain ⟨x, hx1, hxU⟩ := Finset.not_disjoint_iff.mp hnot1
      exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hxU⟩⟩
    have hne2 : (T₂ ∩ U).Nonempty := by
      obtain ⟨x, hx2, hxU⟩ := Finset.not_disjoint_iff.mp hnot2
      exact ⟨x, Finset.mem_inter.mpr ⟨hx2, hxU⟩⟩
    have h1 : rep T₁ ∈ T₁ := (Finset.mem_inter.mp (by simpa [rep, hne1] using Classical.choose_spec hne1)).1
    have h2 : rep T₂ ∈ T₂ := (Finset.mem_inter.mp (by simpa [rep, hne2] using Classical.choose_spec hne2)).1
    by_contra hneT
    exact Finset.not_disjoint_iff.mpr ⟨rep T₁, h1, heq ▸ h2⟩ (hPairC T₁ hT₁C T₂ hT₂C hneT)
  have hdiff_le2 : (SC \ E).card ≤ ((Finset.univ \ E.biUnion id) ∩ U).card := by
    rw [← Finset.card_image_of_injOn hrep_inj]
    refine Finset.card_le_card ?_
    intro x hx
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
    exact hrep_mem T hT
  omega
