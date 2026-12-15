import Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination
import Mathlib.Data.Finset.Powerset

theorem Conjectures.TuranHypergraphs.FonDerFlaassConditionalEliminator : by
  classical
  let FDFConj : Prop :=
    ∀ (n : ℕ) (Γ : Fin (3 * n) → Fin (3 * n) → Prop),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      (¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) →
      let FDF : Finset (Finset (Fin (3 * n))) :=
        ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      2 * FDF.card ≤ n ^ 2 * (5 * n - 3)
  let LeftGoal : Prop :=
    ∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
      (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin (3 * n)), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      2 * F.card ≤ n ^ 2 * (5 * n - 3)
  exact (LeftGoal → FDFConj) ∧
    (FDFConj → ∀ (n : ℕ) (F : Finset (Finset (Fin (3 * n)))),
      n ^ 2 * (5 * n - 3) < 2 * F.card →
      ¬ ∃ Γ : Fin (3 * n) → Fin (3 * n) → Prop,
        (∀ u, ¬ Γ u u) ∧
        (∀ u v, Γ u v → ¬ Γ v u) ∧
        (¬ ∃ a b c d : Fin (3 * n), a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          Γ a b ∧ Γ b c ∧ Γ c d ∧ Γ d a ∧ ¬ Γ a c ∧ ¬ Γ c a ∧ ¬ Γ b d ∧ ¬ Γ d b) ∧
        F = ((Finset.univ : Finset (Fin (3 * n))).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hLeft n Γ hirr hasym hnoC4 FDF
    refine hLeft n FDF ?_ ?_
    · intro e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · intro S hScard
      have h1 := Conjectures.TuranHypergraphs.FonDerFlaassTripartiteElimination.1
        (3 * n) Γ hirr hasym hnoC4 S hScard
      convert h1 using 2
  · intro hFDF n F hgt
    rintro ⟨Γ, hirr, hasym, hnoC4, rfl⟩
    have hle := hFDF n Γ hirr hasym hnoC4
    dsimp only at hle
    apply not_lt_of_ge hle
    convert hgt using 3
    ext e
    simp
