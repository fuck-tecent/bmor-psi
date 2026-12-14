import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic

/- Statement from the spectral Chen project by Zhe Wei (nabla),
Higgsinos/goldbach at 8e970333. Independent proof for ZwsCount. -/

theorem Conjectures.Goldbach.ZwsCount : (by
  classical
  exact
    let count := fun (N : ℕ) (A : ℕ → Prop) =>
      ((Finset.range N).filter (fun p : ℕ => p.Prime ∧ 2 ≤ N-p ∧ A (N-p))).card
    let first := fun m : ℕ => m.primeFactorsList.length = 1
    let second := fun m : ℕ => m.primeFactorsList.length = 2
    let outside := fun (N m : ℕ) => (first m ∨ second m) ∧ ¬ (N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∀ (N : ℕ) (A : ℕ → Prop), (∀ m, A m → 2 ≤ m) →
    count N A = ((Finset.range N).filter (fun m : ℕ => A m ∧ (N-m).Prime)).card) := by
  classical
  intro count first second outside N A hA
  unfold count
  apply Finset.card_bij' (fun p _ => N-p) (fun m _ => N-m)
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_range] at hp ⊢
    have := hp.2.1.two_le
    rw [Nat.sub_sub_self hp.1.le]
    exact ⟨by omega,hp.2.2.2,hp.2.1⟩
  · intro m hm
    simp only [Finset.mem_filter,Finset.mem_range] at hm ⊢
    have := hA m hm.2.1
    rw [Nat.sub_sub_self hm.1.le]
    exact ⟨by omega,hm.2.2,this,hm.2.1⟩
  · intro p hp
    exact Nat.sub_sub_self (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
  · intro m hm
    exact Nat.sub_sub_self (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le
