import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge.PrimeGapsTheory.Variational.MkApprox
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

open MeasureTheory EuclideanSpace

private theorem maynardMarginal_eq (n : ℕ) (m : Fin (n + 1))
    (f : Lp ℝ 2 (volume.restrict (scaledStdSimplex (n + 1) 1))) :
    (∫ y : EuclideanSpace ℝ (Fin n), (∫ t : EuclideanSpace ℝ (Fin 1),
      (scaledStdSimplex (n + 1) 1).indicator (fun x ↦ f x)
        (WithLp.toLp 2 (Fin.insertNth m (t 0) y.ofLp : Fin (n + 1) → ℝ))) ^ 2)
      = PrimeGaps.J m f := by
  rw [PrimeGaps.J_marginal]
  apply integral_congr_ae
  filter_upwards [] with y
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  let e := finIsolateEquivProd ℝ m
  let S := scaledStdSimplex (n + 1) 1
  have hpoint : e.symm (y, t) =
      WithLp.toLp 2 (Fin.insertNth m (t 0) y.ofLp : Fin (n + 1) → ℝ) :=
    PrimeGaps.symm_finIsolate_apply n m y t
  have hmem : (y, t) ∈ e '' S ↔ e.symm (y, t) ∈ S := by
    constructor
    · rintro ⟨x, hx, he⟩
      rw [← he, e.symm_apply_apply]
      exact hx
    · intro h
      exact ⟨_, h, e.apply_symm_apply _⟩
  change S.indicator (fun x ↦ f x)
      (WithLp.toLp 2 (Fin.insertNth m (t 0) y.ofLp : Fin (n + 1) → ℝ)) =
      (e '' S).indicator (fun z ↦ f (e.symm z)) (y, t)
  rw [← hpoint]
  by_cases h : e.symm (y, t) ∈ S
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (hmem.not.mpr h)]

theorem Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge :
    (let J : ∀ (n : ℕ), Fin (n + 1) →
          MeasureTheory.Lp ℝ 2
            (MeasureTheory.volume.restrict (EuclideanSpace.scaledStdSimplex (n + 1) 1)) → ℝ :=
        fun n m f ↦
          ∫ y : EuclideanSpace ℝ (Fin n), (∫ t : EuclideanSpace ℝ (Fin 1),
            (EuclideanSpace.scaledStdSimplex (n + 1) 1).indicator (fun x ↦ f x)
              (WithLp.toLp 2
                (Fin.insertNth m (t 0) y.ofLp : Fin (n + 1) → ℝ))) ^ 2
    let M : ℕ → ℝ := fun n ↦
      ⨆ f : MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (EuclideanSpace.scaledStdSimplex (n + 1) 1)),
        (Finset.univ.sum fun m : Fin (n + 1) ↦ J n m f) / ‖f‖ ^ 2
    (∀ n : ℕ,
      (∀ (m : Fin (n + 1))
        (f : MeasureTheory.Lp ℝ 2
          (MeasureTheory.volume.restrict (EuclideanSpace.scaledStdSimplex (n + 1) 1))),
        J n m f ≤ ‖f‖ ^ 2) ∧
      M n ≤ (n + 1 : ℝ) ∧
      0 < M n) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∀ (θ : ℝ), θ ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (ε : ℝ), 0 < ε →
      ∀ (ρ : ℝ), ρ = θ * M n / 2 - ε →
      ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
        tsupport F ⊆ EuclideanSpace.scaledStdSimplex (n + 1) 1 ∧
        ∃ hmem : MeasureTheory.MemLp F 2
            (MeasureTheory.volume.restrict (EuclideanSpace.scaledStdSimplex (n + 1) 1)),
          0 < ‖hmem.toLp F‖ ^ 2 ∧
          ∃ δ : ℝ, 0 < δ ∧ ρ * ‖hmem.toLp F‖ ^ 2 <
            (θ / 2 - δ) *
              Finset.univ.sum (fun m : Fin (n + 1) ↦ J n m (hmem.toLp F)))) := by
  dsimp only
  simp only [maynardMarginal_eq]
  constructor
  · intro n
    exact ⟨PrimeGaps.J_le_I n, PrimeGaps.M_le_k n, PrimeGaps.M_pos n⟩
  · intro n hn θ hθ ε hε ρ hρ
    exact PrimeGaps.maynard_smooth_witness_ineq (n + 1) (by omega) θ hθ ε hε ρ hρ
