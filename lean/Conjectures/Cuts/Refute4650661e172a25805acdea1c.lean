import Mathlib

theorem Conjectures.Cuts.Refute4650661e172a25805acdea1c : ¬ (∀ {k k' : ℕ} [NeZero k] [NeZero k']
  (M : Turing.TM0.Machine Bool (Fin k))
  (f₀ : Turing.PointedMap Bool Bool) (f₁ : Turing.PointedMap Bool Bool)
  (g₀ : Fin k → Fin k') (g₁ : Fin k' → Fin k),
  Function.RightInverse f₀ f₁ →
  (∀ q : Fin k, g₁ (g₀ q) = q) →
  (∀ c : Turing.TM0.Cfg Bool (Fin k'),
      Turing.TM0.step (M.map f₀ f₁ g₀ g₁) c = none →
      ∃ d : Turing.TM0.Cfg Bool (Fin k),
        Turing.TM0.Cfg.map f₀ g₀ d = c ∧ Turing.TM0.step M d = none) →
  (∃ c' : Turing.TM0.Cfg Bool (Fin k'),
      Turing.TM0.Reaches (M.map f₀ f₁ g₀ g₁) (Turing.TM0.init []) c' ∧
        Turing.TM0.step (M.map f₀ f₁ g₀ g₁) c' = none) →
  (∃ c : Turing.TM0.Cfg Bool (Fin k),
      Turing.TM0.Reaches M (Turing.TM0.init []) c ∧ Turing.TM0.step M c = none)) := by
  intro h
  let M : Turing.TM0.Machine Bool (Fin 2) :=
    fun q _ => if q = 0 then some (0, Turing.TM0.Stmt.write false) else none
  let idB : Turing.PointedMap Bool Bool := ⟨id, rfl⟩
  let g : Fin 2 → Fin 2 := fun q => if q = 0 then 1 else 0
  have hri : Function.RightInverse idB idB := fun _ => rfl
  have hgg : ∀ q : Fin 2, g (g q) = q := by
    intro q
    fin_cases q <;> rfl
  have hsim : ∀ c : Turing.TM0.Cfg Bool (Fin 2),
      Turing.TM0.step (M.map idB idB g g) c = none →
      ∃ d : Turing.TM0.Cfg Bool (Fin 2),
        Turing.TM0.Cfg.map idB g d = c ∧ Turing.TM0.step M d = none := by
    intro c hstep
    cases c with
    | mk q' T =>
      refine ⟨⟨g q', T⟩, ?_, ?_⟩
      · simp only [Turing.TM0.Cfg.map, hgg]
        congr 1
        cases T with
        | mk hd L R =>
          simp only [Turing.Tape.map, idB, id_eq]
          congr 1 <;> exact Turing.ListBlank.ext (fun n => by simp)
      · simp only [Turing.TM0.step, Turing.TM0.Machine.map, Option.map_eq_none_iff] at hstep ⊢
        exact hstep
  have hhalt' : ∃ c' : Turing.TM0.Cfg Bool (Fin 2),
      Turing.TM0.Reaches (M.map idB idB g g) (Turing.TM0.init []) c' ∧
        Turing.TM0.step (M.map idB idB g g) c' = none := by
    refine ⟨Turing.TM0.init [], Relation.ReflTransGen.refl, ?_⟩
    rfl
  rcases h M idB idB g g hri hgg hsim hhalt' with ⟨c, hreach, hnone⟩
  have hinv : ∀ a b : Turing.TM0.Cfg Bool (Fin 2),
      Turing.TM0.Reaches M a b → a.q = 0 → b.q = 0 := by
    intro a b hr
    induction hr with
    | refl => exact id
    | @tail b₁ c₁ _ hstep ih =>
      intro ha
      have hq : b₁.q = 0 := ih ha
      have hst : Turing.TM0.step M b₁ = some ⟨0, Turing.Tape.write false b₁.Tape⟩ := by
        cases b₁ with
        | mk q T =>
          dsimp only at hq
          subst hq
          rfl
      rw [hst, Option.mem_some_iff] at hstep
      rw [← hstep]
  have hcq : c.q = 0 := hinv (Turing.TM0.init []) c hreach rfl
  cases c with
  | mk q T =>
    dsimp only at hcq
    subst hcq
    simp [Turing.TM0.step, M] at hnone
