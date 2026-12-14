import Mathlib

private theorem rankLabel {α : Type*} [LinearOrder α] {n a : ℕ} (f : Fin n → α)
    (hn : ¬ ∃ g : Fin (a+1) → Fin n, StrictMono g ∧ Monotone (f ∘ g)) :
    ∃ u : Fin n → Fin a, ∀ i j, i < j → f i ≤ f j → u i < u j := by
  classical
  let P (i : Fin n) (k : ℕ) := ∃ g : Fin (k+1) → Fin n,
    StrictMono g ∧ Monotone (f ∘ g) ∧ g (Fin.last k) = i
  let r (i : Fin n) := Nat.findGreatest (P i) a
  have spec (i : Fin n) : P i (r i) := by
    apply Nat.findGreatest_spec (m := 0) (Nat.zero_le _)
    exact ⟨fun _ => i, fun x y h => by omega, monotone_const, rfl⟩
  have bound (i : Fin n) : r i < a := by
    have h := Nat.findGreatest_le (P := P i) a
    change r i ≤ a at h
    apply lt_of_le_of_ne h
    intro he
    have hi := spec i
    rw [he] at hi
    obtain ⟨g,hg,hm,_⟩ := hi
    exact hn ⟨g,hg,hm⟩
  refine ⟨fun i => ⟨r i,bound i⟩, ?_⟩
  intro i j hij hv
  obtain ⟨g,hg,hm,hl⟩ := spec i
  change r i + 1 ≤ r j
  apply Nat.le_findGreatest (bound i)
  let g' : Fin (r i+1+1) → Fin n := Fin.snoc g j
  refine ⟨g',?_,?_,by simp [g']⟩
  · simpa only [g', ← Fin.insertNth_last'] using
      Fin.strictMono_insertNth_last hg j (by simpa only [hl] using hij)
  · change Monotone (f ∘ Fin.snoc g j)
    rw [Fin.comp_snoc]
    simpa only [← Fin.insertNth_last'] using
      Fin.insertNth_last_monotone hm (f j) (by simpa [Function.comp,hl] using hv)


theorem Conjectures.Goldbach.ErdosSzekeres1935MonotoneSubsequenceTheorem : (letI := Classical.propDecidable;
∀ (a b : ℕ) (f : Fin (a * b + 1) → ℝ),
  (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ Monotone (fun i => f (g i))) ∨
  (∃ h : Fin (b + 1) → Fin (a * b + 1), StrictMono h ∧ Antitone (fun i => f (h i)))) := by
  classical
  intro a b f
  by_contra! h
  obtain ⟨u,hu⟩ := rankLabel (a := a) f (by
    rintro ⟨g,hg,hm⟩
    exact h.1 g hg hm)
  obtain ⟨v,hv⟩ := rankLabel (α := ℝᵒᵈ) (a := b) f (by
    rintro ⟨g,hg,hm⟩
    exact h.2 g hg hm)
  let w : Fin (a*b+1) → Fin a × Fin b := fun i => (u i,v i)
  have sep {i j} (lt : i < j) : w i ≠ w j := by
    intro eq
    rcases le_total (f i) (f j) with inc | dec
    · exact (hu i j lt inc).ne (congrArg Prod.fst eq)
    · exact (hv i j lt dec).ne (congrArg Prod.snd eq)
  have hinj : Function.Injective w := by
    intro i j e
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (sep hlt e)
    · exact he
    · exact False.elim (sep hgt e.symm)
  have hc := Fintype.card_le_of_injective w hinj
  simp at hc
