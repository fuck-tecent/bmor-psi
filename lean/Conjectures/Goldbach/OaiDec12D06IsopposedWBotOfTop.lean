import Mathlib

theorem Conjectures.Goldbach.OaiDec12D06IsopposedWBotOfTop : (by
  classical
  exact
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {W F G : ℤ → Submodule ℂ V} {a b w : ℤ},
    let opposed := Monotone W ∧ Antitone F ∧ Antitone G ∧
     (∃ n, W n = ⊥) ∧ (∃ n, W n = ⊤) ∧ (∃ p, F p = ⊥) ∧ (∃ p, F p = ⊤) ∧ (∃ q, G q = ⊥) ∧ (∃ q, G q = ⊤) ∧
     (∀ n p q : ℤ, p+q=n+1 → (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)) ∧
     (∀ n p q : ℤ, p+q=n+1 → W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q))
    ∀ (h : opposed)
        (ha : F a = ⊤) (hb : G b = ⊤) (hw : w < a+b), W w = ⊥) := by
  intro V _ _ W F G a b w _ h ha hb hw
  obtain ⟨hw',_,hg,⟨r,hr⟩,_,_,_,_,_,hm,_⟩ := h
  have step (n : ℤ) (hn : n ≤ w) : W n ≤ W (n-1) := by
    have hs := hm n a (n+1-a) (by omega)
    have ht : G (n+1-a) = ⊤ := top_unique (hb ▸ hg (by omega : n+1-a ≤ b))
    simp [ha,ht] at hs
    exact hs
  have down (k : ℕ) : W w ≤ W (w-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← sub_sub]
      exact ih.trans (step _ (by omega))
  apply bot_unique
  exact (down (w-r).toNat).trans ((hw' (by omega : w-↑(w-r).toNat ≤ r)).trans hr.le)
