import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

lemma p012_not_unique_at_one :
    ¬ (∀ n : ℕ, 1 ≤ n →
      ∃! f : ℕ → ℕ, (∀ m, 0 < f m → Nat.Prime m) ∧
        (∏ m ∈ Finset.Icc 2 n, m ^ (f m)) = n) := by
  intro h
  obtain ⟨f, hf, huniq⟩ := h 1 le_rfl
  let g : ℕ → ℕ := fun m => if m = 2 then 1 else 0
  have hg : (∀ m, 0 < g m → Nat.Prime m) ∧
      (∏ m ∈ Finset.Icc 2 1, m ^ (g m)) = 1 := by
    constructor
    · intro m hm
      by_cases h2 : m = 2
      · subst h2
        norm_num
      · simp [g, h2] at hm
    · simp
  let z : ℕ → ℕ := fun _ => 0
  have hz : (∀ m, 0 < z m → Nat.Prime m) ∧
      (∏ m ∈ Finset.Icc 2 1, m ^ (z m)) = 1 := by
    constructor
    · intro m hm
      simp [z] at hm
    · simp
  have hg_eq : g = f := huniq g hg
  have hz_eq : z = f := huniq z hz
  have hgz : g = z := hg_eq.trans hz_eq.symm
  have h2 := congrFun hgz 2
  norm_num [g, z] at h2

theorem Conjectures.Cuts.Refute23ecc1c9365448c3d1921201 :
    ¬ (∀ (S : Set ℕ),
      (∀ m ∈ S, 2 ≤ m) →
      (∀ n : ℕ, 1 ≤ n →
        ∃! f : ℕ → ℕ, (∀ m, 0 < f m → m ∈ S) ∧
          (∏ m ∈ Finset.Icc 2 n, m ^ (f m)) = n) ↔
      S = {p : ℕ | Nat.Prime p}) := by
  intro H
  have hp : ∀ m ∈ ({p : ℕ | Nat.Prime p} : Set ℕ), 2 ≤ m := by
    intro m hm
    exact Nat.Prime.two_le hm
  have hAB := (H ({p : ℕ | Nat.Prime p} : Set ℕ)).mpr rfl
  have hB : (∀ n : ℕ, 1 ≤ n →
      ∃! f : ℕ → ℕ, (∀ m, 0 < f m → Nat.Prime m) ∧
        (∏ m ∈ Finset.Icc 2 n, m ^ (f m)) = n) := by
    simpa using hAB hp
  exact p012_not_unique_at_one hB
