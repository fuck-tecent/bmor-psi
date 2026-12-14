import Mathlib
import Conjectures.ListEdgeColouring.CompressedSolvability

theorem Conjectures.ListEdgeColouring.CooccurrenceAfterMerge : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Pot : SetE → Lists → Finset ℕ := fun S L => S.biUnion L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Shared : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a ∩ Supp S L b
    let Joint : SetE → Lists → Prop := fun S L => ∀ a ∈ Pot S L, ∀ b ∈ Pot S L, (Shared S L a b).Nonempty
    (∀ S k L, Core S k L → Joint S L)) := by
  classical
  intro V E _ ends
  dsimp only
  intro S k L core a ha b hb
  by_contra dis
  obtain ⟨e, es, ea⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨f, fs, fb⟩ := Finset.mem_biUnion.mp hb
  have sep (i) (hi : i ∈ S) (ia : a ∈ L i) (ib : b ∈ L i) : False :=
    dis ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hi,ia⟩,
      Finset.mem_filter.mpr ⟨hi,ib⟩⟩⟩
  have ab : a ≠ b := fun eq => sep e es ea (eq ▸ ea)
  obtain ⟨c, proper, fit⟩ :=
    Conjectures.ListEdgeColouring.CompressedSolvability V E ends S k L core a b
      ⟨fun sub => sep e es ea (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨es,ea⟩))).2,
       fun sub => sep f fs (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨fs,fb⟩))).2 fb⟩
  -- Restore b exactly where the compressed colouring used a new entry.
  have valid (i) (hi : i ∈ S) :
      c i ≠ b ∧ (c i ∈ L i ∨ (c i = a ∧ b ∈ L i)) := by
    have h := fit i hi
    dsimp only at h
    split at h
    · next hpush =>
        rcases Finset.mem_insert.mp h with eq | h'
        · exact ⟨fun hbad => ab (eq.symm.trans hbad), Or.inr ⟨eq,hpush.1⟩⟩
        · exact ⟨(Finset.mem_erase.mp h').1, Or.inl (Finset.mem_erase.mp h').2⟩
    · next hkeep =>
        refine ⟨fun eq => ?_, Or.inl h⟩
        have ib : b ∈ L i := eq ▸ h
        exact hkeep ⟨ib, fun ia => sep i hi ia ib⟩
  let d (i : E) := if c i ∈ L i then c i else b
  have recover (i) (hi : i ∈ S) : (if d i = b then a else d i) = c i := by
    obtain ⟨ne, h⟩ := valid i hi
    by_cases hn : c i ∈ L i
    · simp [d, hn, ne]
    · simpa [d, hn] using (h.resolve_left hn).1.symm
  apply core.1.2.2
  refine ⟨d, ?_, ?_⟩
  · intro i hi j hj adj eq
    apply proper i hi j hj adj
    exact (recover i hi).symm.trans ((congrArg (fun x => if x = b then a else x) eq).trans (recover j hj))
  · intro i hi
    unfold d
    split
    · assumption
    · next hn => exact ((valid i hi).2.resolve_left hn).2
