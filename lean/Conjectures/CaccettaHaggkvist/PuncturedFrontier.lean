import Mathlib.Data.Finset.Card

theorem Conjectures.CaccettaHaggkvist.PuncturedFrontier : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    (2 ≤ k → ∀ A u m, Avoid A → m < k → ∀ v ∈ Ball A u m, Out A v ⊆ Ball A u (m+1) ∧ (v ∈ Ball A u (m-1) → Out A v ⊆ Ball A u m))) := by
  classical
  dsimp only
  intro k V _ _ hk2 A u m hAvoid hmk v hv
  have hstep_ball : ∀ b : ℕ, b < k → ∀ w1 w2 : V, w1 ≠ u → (∃ i ≤ b, ∃ f : ℕ → V, f 0 = u ∧ f i = w1 ∧ ∀ r < i, A (f r) (f (r + 1))) → A w1 w2 → w2 ∈ Finset.univ.filter (fun w => w ≠ u ∧ ∃ i ≤ b + 1, ∃ f : ℕ → V, f 0 = u ∧ f i = w ∧ ∀ r < i, A (f r) (f (r + 1))) := by
    intro b hbk w1 w2 hw1 ⟨i, hib, f, hf0, hfi, hfstep⟩ hAw
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hw1 (hf0.symm.trans hfi).symm
    have hwalk : ∃ g : ℕ → V, g 0 = u ∧ g (i + 1) = w2 ∧ ∀ r < i + 1, A (g r) (g (r + 1)) := by
      refine ⟨fun n => if n ≤ i then f n else w2, ?_, ?_, ?_⟩
      · simp [hf0]
      · have hn : ¬ (i + 1 ≤ i) := by omega
        simp [hn]
      · intro r hr
        by_cases hri : r < i
        · have h1 : r ≤ i := by omega
          have h2 : r + 1 ≤ i := by omega
          simp [h1, h2, hfstep r hri]
        · have heq : r = i := by omega
          rw [heq]
          have h2 : ¬ (i + 1 ≤ i) := by omega
          simp [le_refl i, h2, hfi, hAw]
    have hw2_ne : w2 ≠ u := by
      intro heq
      rw [heq] at hwalk
      exact hAvoid u (i + 1) (by omega) (by omega) hwalk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2_ne, i + 1, by omega, hwalk⟩
  constructor
  · intro w2 hw2
    obtain ⟨_, hv_ne, hwithin⟩ := Finset.mem_filter.mp hv
    exact hstep_ball m hmk v w2 hv_ne hwithin (Finset.mem_filter.mp hw2).2
  · intro hvm w2 hw2
    obtain ⟨_, hv_ne, i, him, hwalk⟩ := Finset.mem_filter.mp hvm
    have hi_pos : 0 < i := by
      rcases hwalk with ⟨f, hf0, hfi, _⟩
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hv_ne (hf0.symm.trans hfi).symm
    have hm1 : m - 1 + 1 = m := by omega
    rw [← hm1]
    exact hstep_ball (m - 1) (by omega) v w2 hv_ne ⟨i, him, hwalk⟩ (Finset.mem_filter.mp hw2).2
