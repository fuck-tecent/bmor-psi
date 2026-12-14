import Mathlib

theorem Conjectures.MolsTen.TraceBalance : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  exact (∀ F U s T, Four F → Points F U s → (∀ i : Fin 3, Hit (F i.castSucc) T) → (T ∩ Far F U).card + 3*s = 10 + 2*(T ∩ U).card)) := by
  classical
  dsimp only
  intro F U s T hf hu ht
  let f := fun i : Fin 3 => F i.castSucc
  let A := fun i => T.filter (fun x => f i x ∈ U.image (f i))
  have size (i : Fin 3) : (A i).card = s := by
    have h := ht i
    have all : T.image (f i) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Fintype.card_fin]; exact h.2)
    have eq : (A i).image (f i) = U.image (f i) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        have t : y ∈ T.image (f i) := all.symm ▸ Finset.mem_univ _
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp t
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hy⟩)
    have inj : Set.InjOn (f i) ↑T := Finset.card_image_iff.mp (h.2.trans h.1.symm)
    have inj' : Set.InjOn (f i) ↑(A i) := by
      apply inj.mono
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    rw [← Finset.card_image_of_injOn inj',eq]
    exact hu.2 i
  have cap (i j : Fin 3) (hne : i ≠ j) : A i ∩ A j = T ∩ U := by
    let g := fun x => (f i x, f j x)
    have inj : Function.Injective g := (hf _ _ ((Fin.castSucc_injective 3).ne hne)).1
    have eq : U.image g = U.image (f i) ×ˢ U.image (f j) := by
      apply Finset.eq_of_subset_of_card_le
      · rw [Finset.image_subset_iff]
        intro x hx
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
      · rw [Finset.card_product,Finset.card_image_of_injective _ inj,hu.1]
        change (U.image (F i.castSucc)).card * (U.image (F j.castSucc)).card ≤ _
        rw [hu.2,hu.2]
    ext x
    simp only [A, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨xt,xi⟩,_,xj⟩
      have hx : g x ∈ U.image g := eq.symm ▸ Finset.mem_product.mpr ⟨xi,xj⟩
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
      exact ⟨xt,inj he ▸ hz⟩
    · rintro ⟨xt,xu⟩
      exact ⟨⟨xt,Finset.mem_image_of_mem _ xu⟩,xt,Finset.mem_image_of_mem _ xu⟩
  have hab := Finset.card_union_add_card_inter (A 0) (A 1)
  have hall := Finset.card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  rw [cap 0 1 (by decide),size,size] at hab
  rw [Finset.union_inter_distrib_right,cap 0 2 (by decide),cap 1 2 (by decide),
    Finset.union_idempotent,size] at hall
  have sub : A 0 ∪ A 1 ∪ A 2 ⊆ T := Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    (Finset.filter_subset _ _)
  have mass := Finset.card_sdiff_add_card_eq_card sub
  rw [(ht 0).1] at mass
  have far : T ∩ Finset.univ.filter (fun x => ∀ i, f i x ∉ U.image (f i)) =
      T \ (A 0 ∪ A 1 ∪ A 2) := by
    ext x
    simp only [A,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      rintro ((⟨_,h0⟩|⟨_,h1⟩)|⟨_,h2⟩)
      · exact h 0 h0
      · exact h 1 h1
      · exact h 2 h2
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun i hi => h ?_⟩
      fin_cases i
      · exact Or.inl (Or.inl ⟨hx,hi⟩)
      · exact Or.inl (Or.inr ⟨hx,hi⟩)
      · exact Or.inr ⟨hx,hi⟩
  rw [far]
  omega
