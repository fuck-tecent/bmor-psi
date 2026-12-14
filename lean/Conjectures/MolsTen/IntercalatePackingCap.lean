import Mathlib

theorem Conjectures.MolsTen.IntercalatePackingCap : (by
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
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  exact (∀ F U E, Four F → Points F U 2 → Packing F E → Amount E U 1 + (Rest E ∩ U).card = 4)) := by
  classical
  dsimp only
  intro F U E hF hU hE
  have hUcard : U.card = 4 := hU.1
  have c0 : (U.image (F (0 : Fin 4))).card = 2 := hU.2 (0 : Fin 3)
  have c1 : (U.image (F (1 : Fin 4))).card = 2 := hU.2 (1 : Fin 3)
  have c2 : (U.image (F (2 : Fin 4))).card = 2 := hU.2 (2 : Fin 3)
  have hp : U.image (fun x => (F 0 x, F 1 x)) = (U.image (F 0)) ×ˢ (U.image (F 1)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    · rw [Finset.card_product, c0, c1,
        Finset.card_image_of_injective _ (hF 0 1 (by decide)).1, hUcard]
  have hshare (x y : Fin 10 × Fin 10) (hx : x ∈ U) (hy : y ∈ U) :
      ∃ i : Fin 4, F i x = F i y := by
    by_contra! hn
    have hz' : (F 0 x, F 1 y) ∈ U.image (fun q => (F 0 q, F 1 q)) := by
      rw [hp]
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hz, he⟩
    have hz0 : F 0 z = F 0 x := congrArg Prod.fst he
    have hz1 : F 1 z = F 1 y := congrArg Prod.snd he
    have hzx : z ≠ x := by
      intro h
      exact hn 1 (h ▸ hz1)
    have hzy : z ≠ y := by
      intro h
      exact hn 0 ((h ▸ hz0).symm)
    have hzx2 : F 2 z ≠ F 2 x := by
      intro h
      exact hzx ((hF 0 2 (by decide)).1 (Prod.ext hz0 h))
    have hzy2 : F 2 z ≠ F 2 y := by
      intro h
      exact hzy ((hF 1 2 (by decide)).1 (Prod.ext hz1 h))
    have hs : ({F 2 z, F 2 x, F 2 y} : Finset (Fin 10)) ⊆ U.image (F 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact Finset.mem_image_of_mem _ hz
      · exact Finset.mem_image_of_mem _ hx
      · exact Finset.mem_image_of_mem _ hy
    have hc := Finset.card_le_card hs
    simp [hzx2, hzy2, hn 2, c2] at hc
  have hcap (T : Finset (Fin 10 × Fin 10)) (hT : T ∈ E) : (T ∩ U).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨i, he⟩ := hshare x y (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
    have hf : Set.InjOn (F i) (↑T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp ((hE.2 T hT i).2.trans (hE.2 T hT i).1.symm)
    exact hne (hf (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 he)
  let W := E.biUnion (fun T => T ∩ U)
  have hWd : W ⊆ U := by
    intro x hx
    obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hT).2
  have hwcard : W.card = ∑ T ∈ E, (T ∩ U).card := by
    apply Finset.card_biUnion
    intro A hA B hB hab
    exact (hE.1 A hA B hB hab).mono Finset.inter_subset_left Finset.inter_subset_left
  have hwcnt : W.card = (E.filter (fun T => (T ∩ U).card = 1)).card := by
    calc
      W.card = ∑ T ∈ E, (T ∩ U).card := hwcard
      _ = ∑ T ∈ E, if (T ∩ U).card = 1 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro T hT
        have hh := hcap T hT
        split <;> omega
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hrem : (Finset.univ \ E.biUnion id) ∩ U = U \ W := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      W, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨hn, hx⟩
      refine ⟨hx, ?_⟩
      rintro ⟨T, hT, ht, _⟩
      exact hn ⟨T, hT, ht⟩
    · rintro ⟨hx, hn⟩
      refine ⟨?_, hx⟩
      rintro ⟨T, hT, ht⟩
      exact hn ⟨T, hT, ht, hx⟩
  change (E.filter (fun T => (T ∩ U).card = 1)).card + ((Finset.univ \ E.biUnion id) ∩ U).card = 4
  rw [hrem, ← hwcnt, Nat.add_comm]
  exact (Finset.card_sdiff_add_card_eq_card hWd).trans hUcard

