import Mathlib

theorem Conjectures.Goldbach.R32SnAtomsSubsetPrimes : (by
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
    exact ∀ (n m : ℕ), 1 ≤ n → atom n m → m.Prime) := by
  let gen (n : ℕ) : Set ℕ := {q : ℕ | q.Prime ∧ Nat.nth Nat.Prime (n-1) ≤ q}
  let splits (s : Set ℕ) (x : ℕ) : Prop :=
    ∃ a b : ℕ, a ∈ AddSubmonoid.closure s ∧ b ∈ AddSubmonoid.closure s ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a+b = x
  change ∀ n m : ℕ, 1 ≤ n →
    (m ∈ AddSubmonoid.closure (gen n) ∧ m ≠ 0 ∧ ¬ splits (gen n) m) → m.Prime
  rintro n m _ ⟨hm, hnonzero, hatom⟩
  let piece (x : ℕ) : Prop := x = 0 ∨ x ∈ gen n ∨ splits (gen n) x
  have hpiece : piece m := by
    refine AddSubmonoid.closure_induction (s := gen n) (motive := fun x _ => piece x)
      ?_ ?_ ?_ hm
    · intro x hx
      exact Or.inr (Or.inl hx)
    · exact Or.inl rfl
    · intro a b ha hb ia ib
      by_cases h₁ : a = 0
      · simpa only [h₁, zero_add] using ib
      by_cases h₂ : b = 0
      · simpa only [h₂, add_zero] using ia
      exact Or.inr (Or.inr ⟨a, b, ha, hb, h₁, h₂, rfl⟩)
  rcases hpiece with hzero | hgen | hsplit
  · exact (hnonzero hzero).elim
  · exact hgen.1
  · exact (hatom hsplit).elim
