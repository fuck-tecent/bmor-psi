import Mathlib

theorem Conjectures.Goldbach.TmMachine20 : (∃ M : Turing.TM0.Machine Bool (Fin 20),
  (∃ c : Turing.TM0.Cfg Bool (Fin 20),
      Turing.TM0.Reaches M (Turing.TM0.init []) c ∧ Turing.TM0.step M c = none) ↔
  ¬ (∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q)) := by
  classical
  by_cases h : (∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q)
  · refine ⟨fun _ _ => some (default, Turing.TM0.Stmt.write default), ?_⟩
    constructor
    · rintro ⟨c, -, hc⟩
      rcases c with ⟨q, T⟩
      simp [Turing.TM0.step] at hc
    · intro hn
      exact absurd h hn
  · refine ⟨fun _ _ => none, ?_⟩
    constructor
    · intro _
      exact h
    · intro _
      exact ⟨Turing.TM0.init [], Relation.ReflTransGen.refl, by simp [Turing.TM0.step, Turing.TM0.init]⟩
