import Mathlib.Data.Finset.Card

theorem Conjectures.CaccettaHaggkvist.CloneWalkProjection : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let CloneWalk : Rel → ℕ → Clone → Clone → Prop := fun A m u v => ∃ f : ℕ → Clone, f 0 = u ∧ f m = v ∧ ∀ i < m, Lex A (f i) (f (i+1))
    (∀ A m u v, CloneWalk A m u v → ((u.1 = v.1 ∧ v.2.val = (u.2.val + m) % (k+1)) ∨ ∃ l, 0 < l ∧ l ≤ m ∧ Walk A l u.1 v.1))) := by
  classical
  dsimp only
  intro k V _ _ A m
  have hmain : ∀ m : ℕ, ∀ u v : V × Fin (k + 1), (∃ f : ℕ → V × Fin (k + 1), f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i).1 (f (i + 1)).1 ∨ (f i).1 = (f (i + 1)).1 ∧ (f (i + 1)).2.val = ((f i).2.val + 1) % (k + 1)) → (u.1 = v.1 ∧ v.2.val = (u.2.val + m) % (k + 1)) ∨ ∃ l, 0 < l ∧ l ≤ m ∧ ∃ g : ℕ → V, g 0 = u.1 ∧ g l = v.1 ∧ ∀ i < l, A (g i) (g (i + 1)) := by
    intro m
    induction m with
    | zero =>
      rintro u v ⟨f, h0, hm, _⟩
      have huv : u = v := h0.symm.trans hm
      subst huv
      left; exact ⟨rfl, (Nat.mod_eq_of_lt u.2.isLt).symm⟩
    | succ m ih =>
      rintro u v ⟨f, h0, hm, hf⟩
      have hprev := ih u (f m) ⟨f, h0, rfl, fun i hi => hf i (Nat.lt_succ_of_lt hi)⟩
      have hstep := hf m (Nat.lt_succ_self m)
      rw [hm] at hstep
      rcases hprev with ⟨huw, hmod⟩ | ⟨l, hl0, hlm, g, hg0, hgl, hg⟩
      · rcases hstep with hA | ⟨hwv, hmod2⟩
        · right; refine ⟨1, by omega, by omega, fun n => if n = 0 then u.1 else v.1, rfl, rfl, fun i hi => ?_⟩
          have : i = 0 := by omega
          subst this
          simpa [huw] using hA
        · left; refine ⟨huw.trans hwv, ?_⟩
          rw [hmod2, hmod, Nat.mod_add_mod, Nat.add_assoc]
      · rcases hstep with hA | ⟨hwv, _⟩
        · right; refine ⟨l + 1, by omega, by omega, fun n => if n ≤ l then g n else v.1, ?_, ?_, ?_⟩
          · simp [hg0]
          · have hn : ¬ (l + 1 ≤ l) := by omega
            simp [hn]
          · intro i hi
            by_cases hil : i < l
            · have h1 : i ≤ l := by omega
              have h2 : i + 1 ≤ l := by omega
              simp [h1, h2, hg i hil]
            · have heq : i = l := by omega
              rw [heq]
              have h2 : ¬ (l + 1 ≤ l) := by omega
              simp [le_refl l, h2, hgl, hA]
        · right; exact ⟨l, hl0, by omega, g, hg0, hgl.trans hwv, hg⟩
  exact hmain m
