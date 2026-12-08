import Mathlib

theorem Conjectures.Goldbach.TmHaltingCriterion : ∀ {k k' : ℕ} [NeZero k] [NeZero k']
  (M : Turing.TM0.Machine Bool (Fin k))
  (g₀ : Fin k → Fin k') (g₁ : Fin k' → Fin k),
  (∀ q' : Fin k', g₀ (g₁ q') = q') →
  let idB : Turing.PointedMap Bool Bool := ⟨id, rfl⟩
  ∀ c : Turing.TM0.Cfg Bool (Fin k'),
    Turing.TM0.step (M.map idB idB g₀ g₁) c = none →
    ∃ d : Turing.TM0.Cfg Bool (Fin k),
      Turing.TM0.Cfg.map idB g₀ d = c ∧ Turing.TM0.step M d = none := by
  intro k k' _ _ M g₀ g₁ hsec idB c hstep
  cases c with
  | mk q' T =>
    refine ⟨⟨g₁ q', T⟩, ?_, ?_⟩
    · simp only [Turing.TM0.Cfg.map, hsec]
      congr 1
      cases T with
      | mk hd L R =>
        simp only [Turing.Tape.map, idB, id_eq]
        congr 1 <;> exact Turing.ListBlank.ext (fun n => by simp)
    · simp only [Turing.TM0.step, Turing.TM0.Machine.map, Option.map_eq_none_iff] at hstep ⊢
      exact hstep
