import Mathlib

theorem Conjectures.MolsTen.RectangularCut : (by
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
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let GridBand : Base → Fin 4 → Fin 4 → Line → ℕ → Prop := fun F i j U s => i ≠ j ∧ U.card = s*s ∧ (U.image (F i)).card = s ∧ (U.image (F j)).card = s
  exact (∀ F C, Four F → Cover F C → Tight F C 1 → ∀ i j U t, 1 < t → t < 10 → GridBand F i j U t → t + 1 ≤ (C.filter (fun T => ¬ Disjoint T U)).card)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Cover Tight GridBand
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Cover, Tight, GridBand]
  intro F C _hFour ⟨⟨hPair, hTrans⟩, hCcard⟩ hTight i j U t ht1 ht10 ⟨hij, hUcard, hUi, hUj⟩
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V hV hTV => hPair T hT V hV hTV)]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTrans T hT 0).1)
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
    exact (hPair T hT V hV hTV).mono Finset.inter_subset_left Finset.inter_subset_left
  let S := C.filter (fun T => ¬ Disjoint T U)
  have hU_filt : U.card = ∑ T ∈ S, (T ∩ U).card := by
    rw [hU_sum]
    symm
    refine Finset.sum_filter_of_ne ?_
    intro T _ hne hdisj
    exact hne (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty])
  have hpiece : ∀ T ∈ C, (T ∩ U).card ≤ t := by
    intro T hT
    obtain ⟨hTc, hTimg⟩ := hTrans T hT i
    have hinjT : Set.InjOn (F i) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    have hinjTU : Set.InjOn (F i) ((T ∩ U : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      hinjT.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    rw [← Finset.card_image_of_injOn hinjTU, ← hUi]
    exact Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_right)
  have hle_sum : t * t ≤ S.card * t := by
    calc
      t * t = U.card := hUcard.symm
      _ = ∑ T ∈ S, (T ∩ U).card := hU_filt
      _ ≤ ∑ _T ∈ S, t := Finset.sum_le_sum (fun T hT => hpiece T (Finset.mem_filter.mp hT).1)
      _ = S.card * t := by rw [Finset.sum_const, smul_eq_mul]
  have ht_pos : 0 < t := by omega
  have ht_le : t ≤ S.card := Nat.le_of_mul_le_mul_right hle_sum ht_pos
  have hne : (C.filter (fun T => ¬ Disjoint T U)).card ≠ t :=
    hTight i j hij U t ht1 ht10 hUcard hUi hUj
  have ht_le' : t ≤ (C.filter (fun T => ¬ Disjoint T U)).card := ht_le
  omega
