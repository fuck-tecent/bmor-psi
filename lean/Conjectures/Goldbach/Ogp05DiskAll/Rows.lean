import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.Ogp00ElliottAll.Trace13

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MBoundsZeroRows

open Finset Matrix

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]

noncomputable def rationalRows (B : Matrix ι ι G) (S : Finset ι) :
    (ι → ℂ) →ₗ[ℂ] (S → ℂ) :=
  LinearMap.pi (fun i : S => (LinearMap.proj i.val).comp
    (B.map (GaussianInt.toComplex)).mulVecLin)

lemma rationalRows_surjective (B : Matrix ι ι G) (hB : B.det ≠ 0) (S : Finset ι) :
    Function.Surjective (rationalRows B S) := by
  have hdet : (B.map (GaussianInt.toComplex)).det ≠ 0 := by
    change ((GaussianInt.toComplex).mapMatrix B).det ≠ 0
    rw [← (GaussianInt.toComplex).map_det]
    change (B.det : ℂ) ≠ 0
    exact mt GaussianInt.toComplex_eq_zero.mp hB
  have hu : IsUnit (B.map (GaussianInt.toComplex)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hu
  intro z
  let w : ι → ℂ := fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0
  obtain ⟨x, hx⟩ := hsurj w
  refine ⟨x, ?_⟩
  ext i
  change ((B.map (GaussianInt.toComplex)) *ᵥ x) i.val = z i
  rw [hx]
  simp [w, i.property]

omit [DecidableEq ι] in
lemma rationalRows_eq_iff (B : Matrix ι ι G) (S : Finset ι) (x y : ι → G) :
    rationalRows B S (fun i => (x i : ℂ)) = rationalRows B S (fun i => (y i : ℂ)) ↔
      ∀ i ∈ S, (B *ᵥ (x - y)) i = 0 := by
  have hi (i : ι) :
      (((B *ᵥ (x - y)) i : G) : ℂ) =
        ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (x j : ℂ))) i -
          ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (y j : ℂ))) i := by
    simp [Matrix.mulVec, dotProduct, map_sum, mul_sub, sum_sub_distrib]
  constructor
  · intro h i hiS
    have hx := congrFun h ⟨i, hiS⟩
    change ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (x j : ℂ))) i =
      ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (y j : ℂ))) i at hx
    have hz : (((B *ᵥ (x - y)) i : G) : ℂ) = 0 := by rw [hi, hx, sub_self]
    exact GaussianInt.toComplex_eq_zero.mp hz
  · intro h
    ext i
    change ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (x j : ℂ))) i.val =
      ((B.map (GaussianInt.toComplex)) *ᵥ (fun j => (y j : ℂ))) i.val
    apply sub_eq_zero.mp
    rw [← hi i.val, h i.val i.property]
    simp

theorem FiniteLaw.zero_rows_probability
    (μ : ι → FiniteLaw A) (value : A → G) (hvalue : Function.Injective value)
    (B : Matrix ι ι G) (hB : B.det ≠ 0) (S : Finset ι) (y : ι → A)
    (α : ℝ) (hα : 0 ≤ α) (hatom : ∀ i x, (μ i).weight x ≤ α) :
    (FiniteLaw.independent μ).probability (fun x =>
      ∀ i ∈ S, (B *ᵥ ((fun j => value (x j)) - (fun j => value (y j)))) i = 0) ≤
        α ^ S.card := by
  have hv : Function.Injective (fun a => (value a : ℂ)) :=
    GaussianInt.toComplex_injective.comp hvalue
  have h := FiniteLaw.probability_linear_equations μ (fun a => (value a : ℂ)) hv
    (rationalRows B S) (rationalRows_surjective B hB S)
    (rationalRows B S (fun j => (value (y j) : ℂ))) α hα hatom
  simpa only [rationalRows_eq_iff, Fintype.card_coe] using h

end MBoundsZeroRows
