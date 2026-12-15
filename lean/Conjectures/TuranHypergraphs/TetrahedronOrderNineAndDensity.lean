import Mathlib
import Conjectures.TuranHypergraphs.KnsAveragingMonotonicity
import Conjectures.TuranHypergraphs.TetrahedronOrderSevenExact

-- Round the bound at order eight before averaging it on nine vertices.
-- This gives the density 54 / 84 = 9 / 14 for all larger orders.

theorem Conjectures.TuranHypergraphs.TetrahedronOrderNineAndDensity : (by
  classical
  exact
    (∀ F : Finset (Finset (Fin 8)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 8), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 36) ∧
    (∀ F : Finset (Finset (Fin 9)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 9), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 54) ∧
    (∀ (N : ℕ), 9 ≤ N → ∀ F : Finset (Finset (Fin N)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) →
      14 * F.card ≤ 9 * N.choose 3)) := by
  classical
  have transfer := Conjectures.TuranHypergraphs.KnsAveragingMonotonicity.1
  have eight : ∀ F : Finset (Finset (Fin 8)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 8), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 36 := by
    intro F triples free
    have h := transfer 4 7 8 23 (by decide) (by decide)
      Conjectures.TuranHypergraphs.TetrahedronOrderSevenExact F triples free
    change 35 * F.card ≤ 56 * 23 at h
    omega
  have nine : ∀ F : Finset (Finset (Fin 9)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 9), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 54 := by
    intro F triples free
    have h := transfer 4 8 9 36 (by decide) (by decide) eight F triples free
    change 56 * F.card ≤ 84 * 36 at h
    omega
  refine ⟨eight,nine,?_⟩
  intro N hN F triples free
  have h := transfer 4 9 N 54 (by decide) hN nine F triples free
  change 84 * F.card ≤ N.choose 3 * 54 at h
  omega
