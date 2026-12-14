import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

namespace Conjectures.MolsTen.ProfileEquationsAux

private abbrev Grid := Fin 10 × Fin 10
private abbrev Letter := Fin 10
private abbrev Base := Fin 4 → Grid → Letter

private lemma mem_block_of_two {F : Base} {U : Finset Grid} {s : ℕ}
    (hFour : ∀ i j, i ≠ j → Function.Bijective (fun x : Grid => (F i x, F j x)))
    (hUcard : U.card = s * s)
    (hUimg : ∀ i : Fin 3, (U.image (F i.castSucc)).card = s)
    {i j : Fin 3} (hij : i ≠ j) {x : Grid}
    (hi : F i.castSucc x ∈ U.image (F i.castSucc))
    (hj : F j.castSucc x ∈ U.image (F j.castSucc)) : x ∈ U := by
  have hbij := hFour i.castSucc j.castSucc (by intro h; exact hij (Fin.castSucc_injective 3 h))
  let φ : Grid → Letter × Letter := fun y => (F i.castSucc y, F j.castSucc y)
  have hsub : U.image φ ⊆ (U.image (F i.castSucc)) ×ˢ (U.image (F j.castSucc)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hy, Finset.mem_image_of_mem _ hy⟩
  have hcard_eq : (U.image φ).card = ((U.image (F i.castSucc)) ×ˢ (U.image (F j.castSucc))).card := by
    rw [Finset.card_image_of_injective U hbij.injective, Finset.card_product, hUimg i, hUimg j, hUcard]
  have heq : U.image φ = (U.image (F i.castSucc)) ×ˢ (U.image (F j.castSucc)) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hmem : φ x ∈ U.image φ := by
    rw [heq]
    exact Finset.mem_product.mpr ⟨hi, hj⟩
  rcases Finset.mem_image.mp hmem with ⟨y, hy, hxy⟩
  have : y = x := hbij.injective hxy
  rwa [← this]

private lemma filter_hit_card {f : Grid → Letter} {T : Finset Grid}
    (hTcard : T.card = 10) (hTimg : (T.image f).card = 10) (A : Finset Letter) :
    (T.filter (fun x => f x ∈ A)).card = A.card := by
  have hinj : Set.InjOn f T := Finset.injOn_of_card_image_eq (hTimg.trans hTcard.symm)
  have himg_univ : T.image f = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using hTimg
  have hsub_inj : Set.InjOn f (T.filter (fun x => f x ∈ A)) :=
    hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have himg_eq : (T.filter (fun x => f x ∈ A)).image f = A := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, ha⟩, rfl⟩; exact ha
    · intro ha
      have : a ∈ T.image f := by rw [himg_univ]; exact Finset.mem_univ a
      rcases Finset.mem_image.mp this with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, ha⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hsub_inj, himg_eq]

private lemma trace_hits_eq {F : Base} {U T : Finset Grid} {s : ℕ}
    (hFour : ∀ i j, i ≠ j → Function.Bijective (fun x : Grid => (F i x, F j x)))
    (hUcard : U.card = s * s)
    (hUimg : ∀ i : Fin 3, (U.image (F i.castSucc)).card = s)
    (hHit : ∀ i : Fin 3, T.card = 10 ∧ (T.image (F i.castSucc)).card = 10) :
    (T ∩ U).card ≤ s ∧
    (((T \ U).filter (fun x => F (0 : Fin 3).castSucc x ∈ U.image (F (0 : Fin 3).castSucc)) ∪
      (T \ U).filter (fun x => F (1 : Fin 3).castSucc x ∈ U.image (F (1 : Fin 3).castSucc)) ∪
      (T \ U).filter (fun x => F (2 : Fin 3).castSucc x ∈ U.image (F (2 : Fin 3).castSucc))).card +
      3 * (T ∩ U).card = 3 * s) := by
  let B : Fin 3 → Finset Grid := fun i =>
    (T \ U).filter (fun x => F i.castSucc x ∈ U.image (F i.castSucc))
  have hBi : ∀ i : Fin 3, (B i).card + (T ∩ U).card = s := by
    intro i
    have hfilt := filter_hit_card (hHit i).1 (hHit i).2 (U.image (F i.castSucc))
    rw [hUimg i] at hfilt
    have hdisj : Disjoint (B i) (T ∩ U) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_inter.mp hx2).2
    have hunion : B i ∪ (T ∩ U) = T.filter (fun x => F i.castSucc x ∈ U.image (F i.castSucc)) := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨⟨hxT, _⟩, hxA⟩ | ⟨hxT, hxU⟩)
        · exact ⟨hxT, hxA⟩
        · exact ⟨hxT, Finset.mem_image_of_mem _ hxU⟩
      · rintro ⟨hxT, hxA⟩
        by_cases hxU : x ∈ U
        · exact Or.inr ⟨hxT, hxU⟩
        · exact Or.inl ⟨⟨hxT, hxU⟩, hxA⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hfilt]
  have hBdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxU : x ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxi).1).2
    exact hxU (mem_block_of_two hFour hUcard hUimg hij
      (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2)
  have h01 : Disjoint (B 0) (B 1) := hBdisj 0 1 (by decide)
  have h012 : Disjoint (B 0 ∪ B 1) (B 2) :=
    Finset.disjoint_union_left.mpr ⟨hBdisj 0 2 (by decide), hBdisj 1 2 (by decide)⟩
  have hB0 := hBi 0
  have hB1 := hBi 1
  have hB2 := hBi 2
  refine ⟨by omega, ?_⟩
  change (B 0 ∪ B 1 ∪ B 2).card + 3 * (T ∩ U).card = 3 * s
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]
  omega


theorem main :
    ∀ (F : Base) (U : Finset Grid) (E : Finset (Finset Grid)),
      (∀ i j, i ≠ j → Function.Bijective (fun x : Grid => (F i x, F j x))) →
      (U.card = 4 * 4 ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = 4) →
      E.card = 10 →
      (∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) →
      Finset.univ \ E.biUnion id = ∅ →
      (∀ T ∈ E, ∀ i : Fin 3, T.card = 10 ∧ (T.image (F i.castSucc)).card = 10) →
      (E.filter (fun T => (T ∩ U).card = 1)).card +
      (E.filter (fun T => (T ∩ U).card = 2)).card +
      (E.filter (fun T => (T ∩ U).card = 3)).card +
      (E.filter (fun T => (T ∩ U).card = 4)).card = 10 ∧
      (E.filter (fun T => (T ∩ U).card = 2)).card +
      2 * (E.filter (fun T => (T ∩ U).card = 3)).card +
      3 * (E.filter (fun T => (T ∩ U).card = 4)).card = 6 := by
  intro F U E hFour ⟨hUcard, hUimg⟩ hEcard hPair hRest hHit
  have hbounds : ∀ T ∈ E, 1 ≤ (T ∩ U).card ∧ (T ∩ U).card ≤ 4 := by
    intro T hT
    have ⟨hle4, hsum⟩ := trace_hits_eq hFour hUcard hUimg (hHit T hT)
    have hsub :
        ((T \ U).filter (fun x => F (0 : Fin 3).castSucc x ∈ U.image (F (0 : Fin 3).castSucc)) ∪
         (T \ U).filter (fun x => F (1 : Fin 3).castSucc x ∈ U.image (F (1 : Fin 3).castSucc)) ∪
         (T \ U).filter (fun x => F (2 : Fin 3).castSucc x ∈ U.image (F (2 : Fin 3).castSucc))) ⊆
        T \ U := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hle := Finset.card_le_card hsub
    have hsd : (T \ U).card + (T ∩ U).card = T.card := Finset.card_sdiff_add_card_inter T U
    have hTc : T.card = 10 := (hHit T hT 0).1
    omega
  have hcov : E.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have hmem : x ∈ Finset.univ \ E.biUnion id := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hRest] at hmem
    exact Finset.notMem_empty x hmem
  have hsumU : ∑ T ∈ E, (T ∩ U).card = 16 := by
    have hdisj : Set.PairwiseDisjoint (E : Set (Finset Grid)) (fun T => T ∩ U) := by
      intro T hT V hV hne
      exact (hPair T hT V hV hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj]
    have heq : E.biUnion (fun T => T ∩ U) = U := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · rintro ⟨T, _, _, hxU⟩; exact hxU
      · intro hxU
        have hx : x ∈ E.biUnion id := by rw [hcov]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx with ⟨T, hT, hxT⟩
        exact ⟨T, hT, hxT, hxU⟩
    rw [heq, hUcard]
  have hsum1 : ∑ T ∈ E, (1 : ℕ) =
      (E.filter (fun T => (T ∩ U).card = 1)).card +
      (E.filter (fun T => (T ∩ U).card = 2)).card +
      (E.filter (fun T => (T ∩ U).card = 3)).card +
      (E.filter (fun T => (T ∩ U).card = 4)).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hb := hbounds T hT
    split_ifs <;> omega
  have hsum2 : ∑ T ∈ E, (T ∩ U).card =
      1 * (E.filter (fun T => (T ∩ U).card = 1)).card +
      2 * (E.filter (fun T => (T ∩ U).card = 2)).card +
      3 * (E.filter (fun T => (T ∩ U).card = 3)).card +
      4 * (E.filter (fun T => (T ∩ U).card = 4)).card := by
    simp only [Finset.card_filter, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hb := hbounds T hT
    split_ifs <;> omega
  have hE1 : ∑ _T ∈ E, (1 : ℕ) = 10 := by simpa using hEcard
  omega


end Conjectures.MolsTen.ProfileEquationsAux

theorem Conjectures.MolsTen.ProfileEquations : (by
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
  exact Conjectures.MolsTen.ProfileEquationsAux.main
