import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.ZwsBridge : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∀ K : ℕ, 4 ≤ K → (∀ N : ℕ, 2 < N → N ≤ K → Even N → ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q*r)) →
    (∀ N : ℕ, K < N → Even N → 0 < R N) →
    ∀ N : ℕ, 2 < N → Even N → ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q*r)) := by
  classical
  intro P I R K _ small large N hN evenN
  rcases le_or_gt N K with h|h
  · exact small N hN h evenN
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (large N h evenN)
  obtain ⟨hi,prime,hp'⟩ := Finset.mem_filter.mp hp
  have ltN := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  refine ⟨p,prime,?_⟩
  rcases hp' with hq|⟨q,r,hq,hr,he⟩
  · exact Or.inl ⟨N-p,hq,by omega⟩
  · exact Or.inr ⟨q,r,hq,hr,by omega⟩
