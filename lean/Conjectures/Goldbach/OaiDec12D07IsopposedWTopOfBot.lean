import Mathlib

theorem Conjectures.Goldbach.OaiDec12D07IsopposedWTopOfBot : (by
  classical
  exact
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {W F G : ℤ → Submodule ℂ V} {a b w : ℤ},
    let opposed := Monotone W ∧ Antitone F ∧ Antitone G ∧
     (∃ n, W n = ⊥) ∧ (∃ n, W n = ⊤) ∧ (∃ p, F p = ⊥) ∧ (∃ p, F p = ⊤) ∧ (∃ q, G q = ⊥) ∧ (∃ q, G q = ⊤) ∧
     (∀ n p q : ℤ, p+q=n+1 → (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)) ∧
     (∀ n p q : ℤ, p+q=n+1 → W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q))
    ∀ (h : opposed)
        (ha : F a = ⊥) (hb : G b = ⊥) (hw : a+b-2 ≤ w), W w = ⊤) := by
  intro V _ _ W F G a b w _ h ha hb hw
  obtain ⟨hm,_,hg,_,⟨r,hr⟩,_,_,_,_,_,hs⟩ := h
  have step (n : ℤ) (hn : w < n) : W n ≤ W (n-1) := by
    have hh := hs n a (n+1-a) (by omega)
    have ht : G (n+1-a) = ⊥ := bot_unique ((hg (by omega : b ≤ n+1-a)).trans hb.le)
    simpa [ha,ht] using hh
  have down (k : ℕ) : W (w+k) ≤ W w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (step _ (by omega)).trans (by simpa using ih)
  apply top_unique
  exact hr.ge.trans ((hm (by omega : r ≤ w+↑(r-w).toNat)).trans (down _))
