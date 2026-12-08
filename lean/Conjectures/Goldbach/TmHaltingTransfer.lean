import Mathlib

theorem Conjectures.Goldbach.TmHaltingTransfer : (∀ {k k' : ℕ} [NeZero k] [NeZero k'] (M : Turing.TM0.Machine Bool (Fin k))
  (f₀ : Turing.PointedMap Bool Bool) (f₁ : Turing.PointedMap Bool Bool)
  (g₀ : Fin k → Fin k') (g₁ : Fin k' → Fin k),
  k' < k → Function.RightInverse f₀ f₁ → (∀ q : Fin k, g₁ (g₀ q) = q) →
  (∀ c : Turing.TM0.Cfg Bool (Fin k'),
      Turing.TM0.step (M.map f₀ f₁ g₀ g₁) c = none →
      ∃ d : Turing.TM0.Cfg Bool (Fin k),
        Turing.TM0.Cfg.map f₀ g₀ d = c ∧ Turing.TM0.step M d = none) →
  ((∃ c : Turing.TM0.Cfg Bool (Fin k),
      Turing.TM0.Reaches M (Turing.TM0.init []) c ∧ Turing.TM0.step M c = none) ↔
   (∃ c' : Turing.TM0.Cfg Bool (Fin k'),
      Turing.TM0.Reaches (M.map f₀ f₁ g₀ g₁) (Turing.TM0.init []) c' ∧
        Turing.TM0.step (M.map f₀ f₁ g₀ g₁) c' = none))) := by
  intro k k' _ _ M f₀ f₁ g₀ g₁ hlt _ hleft _
  have hinj : Function.Injective g₀ := Function.LeftInverse.injective hleft
  have hcard : k ≤ k' := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g₀ hinj
  exact (Nat.not_le_of_lt hlt hcard).elim
