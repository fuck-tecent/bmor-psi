import Mathlib

theorem Conjectures.MolsTen.ResolutionToMate : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let First : Net → Base := fun P i => P i.castSucc
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  exact (∀ F E, Four F → Cover F E → ∃ P, Five P ∧ First P = F ∧ Finset.univ.image (Fib (P 4)) = E)) := by
  classical
  dsimp only
  rintro F E hf ⟨⟨hd,ht⟩,hc⟩
  have cov : E.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (t := id) (fun U hu V hv hn => hd U hu V hv hn)]
    calc
      _ = ∑ _ ∈ E, 10 := Finset.sum_congr rfl fun U hu => (ht U hu 0).1
      _ = _ := by simp [hc, Fintype.card_prod]
  have ex (x : Fin 10 × Fin 10) : ∃ t : E, x ∈ t.val := by
    have hx : x ∈ E.biUnion id := cov.symm ▸ Finset.mem_univ _
    obtain ⟨T,hT,hxT⟩ := Finset.mem_biUnion.mp hx
    exact ⟨⟨T,hT⟩,hxT⟩
  choose line mem using ex
  let e : E ≃ Fin 10 := Fintype.equivFinOfCardEq ((Fintype.card_coe E).trans hc)
  let g := fun x => e (line x)
  have eq (x : Fin 10 × Fin 10) (t : E) : g x = e t ↔ x ∈ t.val := by
    refine ⟨fun h => (e.injective h : line x = t) ▸ mem x, fun hx => ?_⟩
    apply congrArg e
    apply Subtype.ext
    by_contra ne
    exact Finset.disjoint_left.mp (hd _ (line x).property _ t.property ne) (mem x) hx
  have sep (i : Fin 4) {x y} (hg : g x = g y) (he : F i x = F i y) : x = y := by
    have c := ht _ (line y).property i
    exact Finset.card_image_iff.mp (c.2.trans c.1.symm) ((eq x (line y)).mp hg) (mem y) he
  let P : Fin 5 → Fin 10 × Fin 10 → Fin 10 :=
    Fin.snoc (α := fun _ => Fin 10 × Fin 10 → Fin 10) F g
  have last : P (Fin.last 4) = g := Fin.snoc_last _ _
  have prev (i : Fin 4) : P i.castSucc = F i := Fin.snoc_castSucc _ _ i
  refine ⟨P, ?_, funext prev, ?_⟩
  · intro i j hij
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    intro x y he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact False.elim (hij rfl)
    · rw [last] at hi
      rw [prev] at hj
      exact sep _ hi hj
    · rw [prev] at hi
      rw [last] at hj
      exact sep _ hj hi
    · rw [prev] at hi hj
      exact (hf _ _ (fun heq => hij (congrArg Fin.castSucc heq))).1 (Prod.ext hi hj)
  · have last' : P 4 = g := last
    rw [last']
    have fib (t : E) : Finset.univ.filter (fun x => g x = e t) = t.val := by
      ext x
      simp [eq x t]
    ext T
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩
      obtain ⟨t,rfl⟩ := e.surjective a
      rw [fib]
      exact t.property
    · intro h
      exact ⟨e ⟨T,h⟩, Finset.mem_univ _, fib ⟨T,h⟩⟩
