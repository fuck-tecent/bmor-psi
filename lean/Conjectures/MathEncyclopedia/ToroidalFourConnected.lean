import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part099

-- Adapter for Alex Gu's Apache-2.0 formalization in the FireflySentinel
-- wp-open-math-problem-llm-experiment repository, commit
-- 1e2125380378bbc64f20a7c2848604f490f4463f, registered as
-- PALOMAR-2026-12-16-000051 version 1. See the adjacent feasibility notes.
theorem Conjectures.MathEncyclopedia.ToroidalFourConnected : (by
  classical
  exact
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
     (4 < Fintype.card V ∧ ∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected) →
     (∃ (p : V → UnitAddTorus (Fin 2)) (a : ∀ d : G.Dart, Path (p d.fst) (p d.snd)),
      Function.Injective p ∧ (∀ d : G.Dart, a d.symm = (a d).symm) ∧ (∀ d, Function.Injective (a d)) ∧
      (∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, a d t ≠ p v) ∧
      (∀ d e : G.Dart, d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 → a d s ≠ a e t)) → G.IsHamiltonian) := by
  classical
  intro V _ _ G ⟨hcard, hconn⟩ ⟨pos, arc, hpos, hsymm, hinj, havoid, hdisj⟩
  apply GrunbaumNashWilliams.toroidal_four_connected_hamiltonian G _ _
    pos hpos arc hsymm hinj havoid hdisj
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · intro S hS
    let hfin : S.Finite := Set.toFinite S
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    have h' := hconn hfin.toFinset (by exact_mod_cast hS)
    have hEq : ((hfin.toFinset : Set V)ᶜ) = Sᶜ := congrArg Set.compl hfin.coe_toFinset
    exact Eq.rec (motive := fun T _ => (G.induce T).Connected) h' hEq
