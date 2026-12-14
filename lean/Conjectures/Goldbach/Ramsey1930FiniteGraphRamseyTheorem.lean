import Mathlib.Data.Finset.Card
import Mathlib.Tactic

private def monoSet {α : Type} (c : α → α → Bool) (X : Finset α) (n : ℕ) (b : Bool) :=
  ∃ S ⊆ X, S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = b

private theorem grow {α : Type} [DecidableEq α] {c : α → α → Bool}
    (sym : ∀ u v, c u v = c v u) {X : Finset α} {x : α} (hx : x ∈ X)
    {n : ℕ} {b : Bool} {Y : Finset α} (hy : Y ⊆ X.erase x)
    (col : ∀ y ∈ Y, c x y = b) (h : monoSet c Y n b) : monoSet c X (n+1) b := by
  obtain ⟨S, hs, hc, hm⟩ := h
  have hsub := hs.trans hy
  have hxS : x ∉ S := fun h => Finset.notMem_erase x X (hsub h)
  refine ⟨insert x S, Finset.insert_subset hx (hsub.trans (Finset.erase_subset _ _)), by simp [hxS,hc], ?_⟩
  intro u hu v hv huv
  simp only [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact (huv rfl).elim
  · exact col _ (hs hv)
  · rw [sym]; exact col _ (hs hu)
  · exact hm _ hu _ hv huv

private theorem weaken {α : Type} {c : α → α → Bool} {X Y : Finset α} {n b}
    (sub : Y ⊆ X) (h : monoSet c Y n b) : monoSet c X n b := by
  obtain ⟨S, hs, hc, hm⟩ := h
  exact ⟨S, hs.trans sub, hc, hm⟩

private theorem bound (s t : ℕ) : ∃ N : ℕ, ∀ {α : Type} [DecidableEq α]
    (c : α → α → Bool), (∀ u v, c u v = c v u) → ∀ X : Finset α, N ≤ X.card →
    monoSet c X s true ∨ monoSet c X t false := by
  induction s generalizing t with
  | zero => exact ⟨0, fun _ _ _ _ => Or.inl ⟨∅, by simp, by simp, by simp⟩⟩
  | succ s ih =>
    induction t with
    | zero => exact ⟨0, fun _ _ _ _ => Or.inr ⟨∅, by simp, by simp, by simp⟩⟩
    | succ t jt =>
      obtain ⟨a, ha⟩ := ih (t+1)
      obtain ⟨b, hb⟩ := jt
      refine ⟨a+b+1, ?_⟩
      intro α inst c sym X hX
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      let E := X.erase x
      let R := E.filter (fun y => c x y = true)
      let B := E.filter (fun y => ¬ c x y = true)
      have htotal : R.card + B.card = E.card := Finset.card_filter_add_card_filter_not ..
      have he : E.card = X.card - 1 := Finset.card_erase_of_mem hx
      have hr : R ⊆ E := Finset.filter_subset _ _
      have hbl : B ⊆ E := Finset.filter_subset _ _
      by_cases h : a ≤ R.card
      · rcases ha c sym R h with red | blue
        · exact Or.inl (grow sym hx hr (fun _ hy => (Finset.mem_filter.mp hy).2) red)
        · exact Or.inr (weaken (hr.trans (Finset.erase_subset _ _)) blue)
      · rcases hb c sym B (by omega) with red | blue
        · exact Or.inl (weaken (hbl.trans (Finset.erase_subset _ _)) red)
        · exact Or.inr (grow sym hx hbl (fun _ hy => by simpa using (Finset.mem_filter.mp hy).2) blue)


theorem Conjectures.Goldbach.Ramsey1930FiniteGraphRamseyTheorem : (letI := Classical.propDecidable;
∀ (s t : ℕ), 1 ≤ s → 1 ≤ t →
  ∃ N : ℕ, 1 ≤ N ∧
    ∀ (c : Fin N → Fin N → Bool),
      (∀ u v : Fin N, c u v = c v u) →
      (∃ S : Finset (Fin N), S.card = s ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c u v = true) ∨
      (∃ T : Finset (Fin N), T.card = t ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c u v = false)) := by
  intro s t _ _
  obtain ⟨N, hN⟩ := bound s t
  refine ⟨N+1, by omega, ?_⟩
  intro c sym
  simpa [monoSet] using hN c sym Finset.univ (by simp)
