import Mathlib


private theorem switchColor : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Band : SetE → Color → ℕ → ℕ → SetE := fun S c a b => S.filter (fun e => c e = a ∨ c e = b)
    let Switch : SetE → Color → ℕ → ℕ → Color := fun T c a b e => if e ∈ T then Equiv.swap a b (c e) else c e
    let Closed : SetE → SetE → Prop := fun T D => D ⊆ T ∧ ∀ e ∈ D, ∀ f ∈ T, Adj e f → f ∈ D
    (∀ S c a b T, Proper S c → Closed (Band S c a b) T → Proper S (Switch T c a b))) := by
  classical
  intro V E _ ends SetE Color Adj Proper Band Switch Closed S c a b T proper closed
  have outside (e f : E) (he : e ∈ T) (hf : f ∈ S) (hft : f ∉ T) (hadj : Adj e f) :
      Equiv.swap a b (c f) = c f := by
    have notBand : ¬ (c f = a ∨ c f = b) :=
      fun h => hft (closed.2 e he f (Finset.mem_filter.mpr ⟨hf, h⟩) hadj)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => notBand (.inl h)) (fun h => notBand (.inr h))
  intro e he f hf hadj
  have ne := proper e he f hf hadj
  dsimp only [Switch]
  by_cases et : e ∈ T
  · rw [ite_eq_left et]
    by_cases ft : f ∈ T
    · rw [ite_eq_left ft]
      exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right ft, ← outside e f et hf ft hadj]
      exact (Equiv.swap a b).injective.ne ne
  · rw [ite_eq_right et]
    by_cases ft : f ∈ T
    · have symm : Adj f e := by
        obtain ⟨h, v, hv, hw⟩ := hadj
        exact ⟨h.symm, v, hw, hv⟩
      rw [ite_eq_left ft, ← outside f e ft he et symm]
      exact (Equiv.swap a b).injective.ne ne
    · rw [ite_eq_right ft]
      exact ne

theorem Conjectures.ListEdgeColouring.ForcedComponentCollision : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Only : SetE → Lists → ℕ → ℕ → SetE := fun S L a b => Supp S L a \ Supp S L b
    let Push : Lists → ℕ → ℕ → Lists := fun L a b e => if b ∈ L e ∧ a ∉ L e then insert a ((L e).erase b) else L e
    let Band : SetE → Color → ℕ → ℕ → SetE := fun S c a b => S.filter (fun e => c e = a ∨ c e = b)
    let Reach : SetE → E → E → Prop := fun T => Relation.ReflTransGen (fun e f => e ∈ T ∧ f ∈ T ∧ Adj e f)
    let Forced : SetE → Lists → Color → ℕ → ℕ → SetE := fun S L c a b => (Only S L a b).filter (fun e => c e = a ∨ c e = b)
    (∀ S L a b c, a ≠ b → ¬ Sol S L → Fits S (Push L a b) c → ∃ e ∈ Forced S L c a b, ∃ f ∈ Forced S L c b a, Reach (Band S c a b) e f)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Supp Only Push Band Reach Forced
    S L a b c hab unsat fits
  let U := Band S c a b
  let T := U.filter (fun e => ∃ f ∈ Forced S L c b a, Reach U e f)
  by_contra bad
  have closed : ∀ e ∈ T, ∀ g ∈ U, Adj e g → g ∈ T := by
    intro e he g hg adj
    obtain ⟨heu, f, hf, path⟩ := Finset.mem_filter.mp he
    obtain ⟨ne, v, hv, hw⟩ := adj
    have symm : Adj g e := ⟨ne.symm, v, hw, hv⟩
    exact Finset.mem_filter.mpr
      ⟨hg, f, hf, Relation.ReflTransGen.head ⟨hg, heu, symm⟩ path⟩
  let d : Color := fun e => if e ∈ T then Equiv.swap a b (c e) else c e
  have pd : Proper S d := switchColor V E ends S c a b T fits.1
    ⟨Finset.filter_subset _ _, closed⟩
  apply unsat
  refine ⟨d, pd, ?_⟩
  intro e he
  have use := fits.2 e he
  dsimp only [Push] at use
  dsimp only [d]
  by_cases et : e ∈ T
  · rw [ite_eq_left et]
    obtain ⟨eU, f, hf, path⟩ := Finset.mem_filter.mp et
    rcases (Finset.mem_filter.mp eU).2 with ca | cb
    · rw [ca, Equiv.swap_apply_left]
      by_contra nb
      rw [ite_eq_right (fun h => nb h.1), ca] at use
      have ea : e ∈ Forced S L c a b := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, .inl ca⟩
        · exact Finset.mem_filter.mpr ⟨he, use⟩
        · exact fun h => nb (Finset.mem_filter.mp h).2
      exact bad ⟨e, ea, f, hf, path⟩
    · rw [cb, Equiv.swap_apply_right]
      rw [cb] at use
      by_contra na
      by_cases hb : b ∈ L e
      · rw [ite_eq_left ⟨hb, na⟩] at use
        rcases Finset.mem_insert.mp use with eq | rem
        · exact hab eq.symm
        · exact Finset.notMem_erase _ _ rem
      · rw [ite_eq_right (fun h => hb h.1)] at use
        exact hb use
  · rw [ite_eq_right et]
    by_cases h : b ∈ L e ∧ a ∉ L e
    · rw [ite_eq_left h] at use
      rcases Finset.mem_insert.mp use with ca | rem
      · have eb : e ∈ Forced S L c b a := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, .inr ca⟩
          · exact Finset.mem_filter.mpr ⟨he, h.1⟩
          · exact fun h' => h.2 (Finset.mem_filter.mp h').2
        have eu : e ∈ U := Finset.mem_filter.mpr ⟨he, .inl ca⟩
        exact (et (Finset.mem_filter.mpr ⟨eu, e, eb, .refl⟩)).elim
      · exact (Finset.mem_erase.mp rem).2
    · rwa [ite_eq_right h] at use
