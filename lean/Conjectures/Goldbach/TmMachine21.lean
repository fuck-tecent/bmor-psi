import Mathlib

theorem Conjectures.Goldbach.TmMachine21 : (∃ M : Turing.TM0.Machine Bool (Fin 21),
  (∃ c : Turing.TM0.Cfg Bool (Fin 21),
      Turing.TM0.Reaches M (Turing.TM0.init []) c ∧ Turing.TM0.step M c = none) ↔
  ¬ (∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q)) := by

  classical
  have hnever : ¬ (∃ c : Turing.TM0.Cfg Bool (Fin 21),
      Turing.TM0.Reaches
        (fun _ _ => some ((0 : Fin 21), Turing.TM0.Stmt.write false))
        (Turing.TM0.init ([] : List Bool)) c
      ∧ Turing.TM0.step
        (fun _ _ => some ((0 : Fin 21), Turing.TM0.Stmt.write false)) c = none) := by
    rintro ⟨c, -, hc⟩
    cases c with
    | mk q T => simp [Turing.TM0.step] at hc
  by_cases h : ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q
  · exact ⟨fun _ _ => some ((0 : Fin 21), Turing.TM0.Stmt.write false),
      iff_of_false hnever (fun hg => hg h)⟩
  · exact ⟨fun _ _ => (none : Option (Fin 21 × Turing.TM0.Stmt Bool)),
      iff_of_true ⟨Turing.TM0.init ([] : List Bool), Relation.ReflTransGen.refl,
        by simp [Turing.TM0.step]⟩ h⟩

