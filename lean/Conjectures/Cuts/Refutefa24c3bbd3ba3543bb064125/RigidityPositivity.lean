import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Defs
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityPolynomial

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityPositivity

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem localizer_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D : Matrix ι ι ℂ) (γ : ℝ) (h : ‖D‖ ^ 2 < γ) :
    (γ • (1 : Matrix ι ι ℂ) - Dᴴ * D).PosDef := by
  have hps : (‖D‖ ^ 2 • (1 : Matrix ι ι ℂ) - Dᴴ * D).PosSemidef := by
    simpa only [Algebra.algebraMap_eq_smul_one, star_eq_conjTranspose] using
      (Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq D))
  have hp : ((γ - ‖D‖ ^ 2) • (1 : Matrix ι ι ℂ)).PosDef := by
    have heq : (γ - ‖D‖ ^ 2) • (1 : Matrix ι ι ℂ) =
        diagonal (fun _ : ι => ((γ - ‖D‖ ^ 2 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact PosDef.diagonal fun _ => by exact_mod_cast sub_pos.mpr h
  convert hp.add_posSemidef hps using 1
  module

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_mul_nonneg {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hS]
  have h := (hB.mul_mul_conjTranspose_same S).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  simpa only [star_eq_conjTranspose] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_congruence_pos {ι : Type*} [Fintype ι]
    (H Q : Matrix ι ι ℂ) (hH : H.PosDef) (hQ : Q ≠ 0) :
    0 < (Qᴴ * H * Q).trace := by
  classical
  obtain ⟨S, hS, hHS⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
  obtain ⟨T, hTS⟩ := hS.exists_left_inv
  have hSQ : S * Q ≠ 0 := by
    intro hz
    apply hQ
    calc
      Q = 1 * Q := (Matrix.one_mul _).symm
      _ = (T * S) * Q := by rw [hTS]
      _ = T * (S * Q) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hz, Matrix.mul_zero]
  rw [hHS]
  have heq : Qᴴ * (star S * S) * Q = (S * Q)ᴴ * (S * Q) := by
    simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]
  rw [heq]
  exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self (S * Q)).trace_nonneg
    (Ne.symm ((trace_conjTranspose_mul_self_eq_zero_iff).not.mpr hSQ))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def moment {ι κ : Type*} [Fintype ι] (r : ℝ)
    (H : Matrix ι ι ℂ) (W : κ → Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun i j => (r : ℂ) * ((W i)ᴴ * H * W j).trace

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem moment_posSemidef {ι κ : Type*} [Fintype ι]
    (r : ℝ) (hr : 0 ≤ r) (H : Matrix ι ι ℂ) (hH : H.PosSemidef)
    (W : κ → Matrix ι ι ℂ) : (moment r H W).PosSemidef := by
  classical
  let C : ι → Matrix ι κ ℂ := fun p i j => W j i p
  have heq : moment r H W = (r : ℂ) • ∑ p, (C p)ᴴ * H * C p := by
    ext i j
    simp only [moment, Matrix.trace, Matrix.diag, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
  rw [heq]
  apply PosSemidef.smul
  · simpa using posSemidef_sum Finset.univ (fun p _ => hH.conjTranspose_mul_mul_same (C p))
  · exact_mod_cast hr

end AimeOrbitProof.RigidityPositivity
