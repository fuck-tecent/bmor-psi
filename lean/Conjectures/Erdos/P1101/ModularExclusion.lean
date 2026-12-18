import Mathlib
import Conjectures.Erdos.P1101.PlaneApproximation
import Conjectures.Erdos.P1101.ContractionOpt

open scoped Classical

namespace Conjectures.Erdos.P1101

theorem contract_many_frames (p A : ℕ) (hp : 1 ≤ p) (hA : 1 ≤ A)
    (σ h : ℝ) (hσ : 0 < σ) (hh : 0 < h) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] [Fintype I] (u : I → Fin p → V)
      (S : Submodule ℝ (V →ₗ[ℝ] V)),
    (m : ℝ) ^ (1 + σ) ≤ (Fintype.card I : ℝ) →
    Module.finrank ℝ S ≤ A * m →
    (∀ i j, ‖u i j‖ ≤ (m : ℝ)) →
    (∀ i, ∃ T ∈ S, T ≠ 0 ∧ T.IsSymmetric ∧
      ∀ x, T x ∈ Submodule.span ℝ (Set.range (u i))) →
    ∃ T : V →ₗ[ℝ] V, smallMap T 1 ∧
      (m : ℝ) ^ (-(h * (m : ℝ))) ≤ |LinearMap.det T| ∧
      (m : ℝ) ^ (1 + σ / 2) ≤
        ((Finset.univ.filter (fun i => frameSq (fun j => T (u i j)) < 1)).card : ℝ) := by
  have hcluster : ClusterPrinciple := by
    intro rank den bound alpha hrank hbound hden halpha
    exact exists_cluster_of_frame_bound hrank hbound hden halpha
  exact contract_many_frames_of_cluster hcluster p A hp hA σ h hσ hh

theorem sparse_residue_planes (A r : ℕ) (c σ : ℝ) (hc : 0 < c) (hσ : 0 < σ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (L : Grid V) (f : V) (B : Finset ℕ),
    locallyFiniteGrid L → isStable L → f ∈ L →
    throughCost L f ((m : ℝ) ^ (c * (m : ℝ))) →
    ‖f‖ ≤ (m : ℝ) ^ (A * m) →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nat.Coprime a b) →
    (∀ b ∈ B, (m : ℝ) ^ ((1 : ℝ) / 2) ≤ (b : ℝ)) →
    (∀ b ∈ B, residuePlane L f r ((m : ℝ) ^ exclusionRate r) b) →
    (B.card : ℝ) < (m : ℝ) ^ (1 + σ) :=
  sparse_residue_planes_of_contract contract_many_frames A r c σ hc hσ

end Conjectures.Erdos.P1101
