import Main
import Conjectures.EmberEdisonNumberTheory.FrontierRowEnergy.Goldbach.EnergyKRow

/-
SPDX-License-Identifier: Apache-2.0
Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierRowEnergy :
    (∀ (ι : Type*) (S : Finset ι) (σ : ι → ℤ),
    let e : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * t * Complex.I)
    let diffs : ℤ → ℕ := fun h => ((S.product S).filter (fun a => σ a.1 - σ a.2 = h)).card
    let w : ℕ → ℤ → ℝ := fun L j => max 0 (1 - |(j : ℝ)| / L)
    let row : ℕ → ℕ → ℝ → ℝ := fun M N α => (Finset.Ico N (2 * N)).sum (fun n =>
      (Finset.Ico N (2 * N)).sum (fun n' =>
        (Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)).sum (fun j =>
          w (2 * M) j * (diffs (j * n') : ℝ) * (e ((j : ℝ) * n * α)).re)))
    let triples : ℕ → Finset ((ι × ι) × ℕ) := fun N =>
      ((S.product S).product (Finset.Ico N (2 * N))).filter (fun t =>
        σ t.1.1 ≠ σ t.1.2 ∧ (t.2 : ℤ) ∣ σ t.1.1 - σ t.1.2)
    let near : ℕ → ℝ → ℝ → Finset ((ι × ι) × ℕ) := fun N α u =>
      (triples N).filter (fun t =>
        let v := (((σ t.1.1 - σ t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
        |v - round v| ≤ u)
    let grid : ℕ → ℕ → ℂ := fun P k => S.sum (fun i => e ((σ i : ℝ) * k / P))
    let bilinear : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℕ → ℝ → ℂ := fun a b M N α =>
      (Finset.Ico M (2 * M)).sum (fun m => (Finset.Ico N (2 * N)).sum
        (fun n => a m * b n * e ((m : ℝ) * (n : ℝ) * α)))
    (∀ (M N : ℕ), 1 ≤ N → ∀ Λ : ℝ, 0 < Λ → ∀ α : ℝ,
      row M N α ≤ (N : ℝ) * ((N : ℝ) * (diffs 0 : ℝ) +
        (near N α (Λ / (N : ℝ))).card + ((triples N).card : ℝ) / (2 * Λ))) ∧
    (∀ (D : ℤ) (P M N : ℕ), (∀ i ∈ S, σ i ∈ Finset.Icc 0 D) →
      D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ) → 2 ≤ M → 1 ≤ N →
      ∀ E : Finset ℕ, E ⊆ Finset.range P →
      ∀ c₀ W : ℝ, 0 < c₀ → 0 ≤ W →
      (∀ k ∈ E, c₀ ≤ ‖grid P k‖) → (∀ k ∈ E, row M N ((k : ℝ) / P) ≤ W) →
      ∀ (a b : ℕ → ℂ) (Ba Bb : ℝ), (∀ m, ‖a m‖ ≤ Ba) → (∀ n, ‖b n‖ ≤ Bb) →
      E.sum (fun k => ‖bilinear a b M N ((k : ℝ) / P)‖ ^ 2) ≤
        4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * (P : ℝ) * W / c₀ ^ 2)) := by
  intro ι S σ
  dsimp only
  exact ⟨Goldbach.EnergyK.weightedRowMap_bound S σ, Goldbach.EnergyK.weighted_schur_map S σ⟩
