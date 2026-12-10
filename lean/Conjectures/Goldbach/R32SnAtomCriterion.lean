import Mathlib

theorem Conjectures.Goldbach.R32SnAtomCriterion : (by
    classical
    have pn : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
    have Sn : ℕ → AddSubmonoid ℕ := fun n =>
      AddSubmonoid.closure {q : ℕ | q.Prime ∧ pn n ≤ q}
    have f : ℕ → ℕ := fun n => sSup {m : ℕ | m ∉ (Sn n : Set ℕ)}
    have atom : ℕ → ℕ → Prop := fun n m => m ∈ (Sn n : Set ℕ) ∧ m ≠ 0 ∧
      ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = m
    have u : ℕ → ℕ := fun n => sSup {m : ℕ | atom n m}
    have genus : ℕ → ℕ := fun n =>
      ((Finset.range (f n + 1)).filter (fun m : ℕ => m ∉ (Sn n : Set ℕ))).card
    have emb : ℕ → ℕ := fun n =>
      ((Finset.range (f n + pn n + 1)).filter (fun m : ℕ => atom n m)).card
    exact ∀ (n p : ℕ), 1 ≤ n → p.Prime → pn n ≤ p →
      (atom n p ↔ ¬ ∃ a b : ℕ, a ∈ (Sn n : Set ℕ) ∧ b ∈ (Sn n : Set ℕ) ∧
        pn n ≤ a ∧ a ≤ p - pn n ∧ pn n ≤ b ∧ b ≤ p - pn n ∧ a + b = p)) := by
  let z (n : ℕ) := Nat.nth Nat.Prime (n - 1)
  let S (n : ℕ) := AddSubmonoid.closure {q : ℕ | q.Prime ∧ z n ≤ q}
  change ∀ n p : ℕ, 1 ≤ n → p.Prime → z n ≤ p →
    ((p ∈ S n ∧ p ≠ 0 ∧ ¬ ∃ a b : ℕ, a ∈ S n ∧ b ∈ S n ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a+b = p) ↔
     ¬ ∃ a b : ℕ, a ∈ S n ∧ b ∈ S n ∧ z n ≤ a ∧ a ≤ p-z n ∧
       z n ≤ b ∧ b ≤ p-z n ∧ a+b = p)
  intro n p _ hp hzp
  have hz : 0 < z n := (Nat.prime_nth_prime (n-1)).pos
  have lower {m : ℕ} (hm : m ∈ S n) (h0 : m ≠ 0) : z n ≤ m := by
    have h : m = 0 ∨ z n ≤ m := by
      refine AddSubmonoid.closure_induction (s := {q : ℕ | q.Prime ∧ z n ≤ q})
        (motive := fun x _ => x = 0 ∨ z n ≤ x) ?_ ?_ ?_ hm
      · intro x hx
        exact Or.inr hx.2
      · exact Or.inl rfl
      · intro a b _ _ ia ib
        rcases ia with h | h
        · simpa only [h, zero_add] using ib
        · exact Or.inr (by omega)
    exact h.resolve_left h0
  constructor
  · rintro ⟨_, _, h⟩ ⟨a, b, ha, hb, hla, _, hlb, _, hsum⟩
    exact h ⟨a, b, ha, hb, by omega, by omega, hsum⟩
  · intro h
    have hmem : p ∈ S n := by
      apply AddSubmonoid.subset_closure
      exact ⟨hp, hzp⟩
    refine ⟨hmem, hp.ne_zero, ?_⟩
    rintro ⟨a, b, ha, hb, ha0, hb0, hsum⟩
    have hla := lower ha ha0
    have hlb := lower hb hb0
    exact h ⟨a, b, ha, hb, hla, by omega, hlb, by omega, hsum⟩
