import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Group.Submonoid.Basic

private theorem zero_or_ge_generator_bound {k x : ℕ}
    (hx : x ∈ AddSubmonoid.closure {q : ℕ | q.Prime ∧ k ≤ q}) : x = 0 ∨ k ≤ x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => exact Or.inr hx.2
  | zero => exact Or.inl rfl
  | add x y hx hy ihx ihy => omega

theorem Conjectures.Goldbach.R32SnPrimesInRangeAtoms : (by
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
    exact ∀ (n p : ℕ), 1 ≤ n → p.Prime → pn n ≤ p → p < 2 * pn n → atom n p) := by
  let least (n : ℕ) := Nat.nth Nat.Prime (n - 1)
  let S (n : ℕ) := AddSubmonoid.closure {q : ℕ | q.Prime ∧ least n ≤ q}
  change ∀ n p : ℕ, 1 ≤ n → p.Prime → least n ≤ p → p < 2 * least n →
    p ∈ S n ∧ p ≠ 0 ∧ ¬ ∃ a b : ℕ,
      a ∈ S n ∧ b ∈ S n ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = p
  intro n p _ hp hmin hmax
  refine ⟨AddSubmonoid.subset_closure (show p.Prime ∧ least n ≤ p from ⟨hp, hmin⟩), hp.ne_zero, ?_⟩
  rintro ⟨a, b, ha, hb, ha0, hb0, hab⟩
  have h₁ := (zero_or_ge_generator_bound (k := least n) ha).resolve_left ha0
  have h₂ := (zero_or_ge_generator_bound (k := least n) hb).resolve_left hb0
  omega
