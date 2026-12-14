import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightCauchyBinet
import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.CombinedFormBaseChangeAndNormProd
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.MixedLattice
section

noncomputable section

namespace NumberField.mixedEmbedding

open Module MeasureTheory Matrix NumberField.InfinitePlace
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

def mixedTrace : mixedSpace K →ₗ[ℝ] ℝ where
  toFun z := (∑ w, z.1 w) + ∑ w, (z.2 w).re
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply,
      mul_add, Finset.mul_sum]

variable {K}

omit [NumberField K] in
@[simp] theorem star_fst (z : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (star z).1 w = z.1 w := rfl

omit [NumberField K] in
@[simp] theorem star_snd (z : mixedSpace K) (w : {w : InfinitePlace K // IsComplex w}) :
    (star z).2 w = conj (z.2 w) := rfl

open scoped Classical in

theorem inner_euclidean (a b : euclidean.mixedSpace K) :
    inner ℝ a b = mixedTrace K (star (euclidean.toMixed K a) * (euclidean.toMixed K b)) := by
  rw [show (inner ℝ a b : ℝ) = inner ℝ a.ofLp.1 b.ofLp.1 + inner ℝ a.ofLp.2 b.ofLp.2 from rfl,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [mixedTrace, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
    Pi.mul_apply, star_fst, star_snd, RCLike.inner_apply, Complex.inner, conj_trivial]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_comm]; rfl

variable (K)

open scoped Classical in

abbrev mixedPi (ι : Type*) := PiLp 2 (fun _ : ι ↦ euclidean.mixedSpace K)

open scoped Classical in

def toMixedPi (ι : Type*) : (ι → mixedSpace K) ≃ₗ[ℝ] mixedPi K ι :=
  (LinearEquiv.piCongrRight fun _ ↦ (euclidean.toMixed K).symm.toLinearEquiv).trans
    (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm

open scoped Classical in

instance instBorelSpaceMixedPi (ι : Type*) [Finite ι] : BorelSpace (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

open scoped Classical in

instance instFiniteDimensionalMixedPi (ι : Type*) [Finite ι] :
    FiniteDimensional ℝ (mixedPi K ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  infer_instance

variable {K}

open scoped Classical in
@[simp] theorem toMixedPi_apply {ι : Type*} (u : ι → mixedSpace K) :
    toMixedPi K ι u = (WithLp.linearEquiv 2 ℝ (∀ _ : ι, euclidean.mixedSpace K)).symm
      (fun l ↦ (euclidean.toMixed K).symm (u l)) := rfl

open scoped Classical in

theorem inner_toMixedPi {ι : Type*} [Fintype ι] (u v : ι → mixedSpace K) :
    inner ℝ (toMixedPi K ι u) (toMixedPi K ι v) = ∑ l, mixedTrace K (star (u l) * v l) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_euclidean]
  congr 1

section Matrices

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [NumberField K] [DecidableEq κ] in

theorem sum_star_mulVec (Y : Matrix κ ι (mixedSpace K)) (u v : κ → mixedSpace K) :
    ∑ l, star ((Yᵀ *ᵥ u) l) * ((Yᵀ *ᵥ v) l) = ∑ j, star ((((Y * Yᴴ)ᵀ) *ᵥ u) j) * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun l _ ↦ by ring

open scoped Classical in

def mixedPiMap (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K ι :=
  (toMixedPi K ι).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' Yᵀ)) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in

def mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) : mixedPi K κ →ₗ[ℝ] mixedPi K κ :=
  (toMixedPi K κ).toLinearMap ∘ₗ (LinearMap.restrictScalars ℝ (Matrix.toLin' ((Y * Yᴴ)ᵀ))) ∘ₗ
    (toMixedPi K κ).symm.toLinearMap

open scoped Classical in

theorem inner_mixedPiMap (Y : Matrix κ ι (mixedSpace K)) (x y : mixedPi K κ) :
    inner ℝ (mixedPiMap Y x) (mixedPiMap Y y) = inner ℝ (mixedPiEnd Y x) y := by
  set u := (toMixedPi K κ).symm x with hu
  set v := (toMixedPi K κ).symm y with hv
  have hx : x = toMixedPi K κ u := by rw [hu]; simp
  have hy : y = toMixedPi K κ v := by rw [hv]; simp
  rw [mixedPiMap, mixedPiEnd]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, Matrix.toLin'_apply, ← hu, ← hv]
  rw [inner_toMixedPi, hy, inner_toMixedPi, ← map_sum, ← map_sum, sum_star_mulVec]

open scoped Classical in

theorem det_mixedPiEnd (Y : Matrix κ ι (mixedSpace K)) :
    LinearMap.det (mixedPiEnd Y) = Algebra.norm ℝ (Y * Yᴴ).det := by
  rw [mixedPiEnd, LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin',
    Matrix.det_transpose]

end Matrices

section Archimedean

open exteriorPower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in

theorem norm_mixedSpace (z : mixedSpace K) :
    Algebra.norm ℝ z = (∏ w, z.1 w) * ∏ w, Complex.normSq (z.2 w) := by
  rw [Algebra.norm_prod, Algebra.norm_pi, Algebra.norm_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Algebra.norm_algebraMap (R := ℝ) (S := ℝ) (z.1 w)
    rwa [Module.finrank_self, pow_one, Algebra.algebraMap_self_apply] at h
  · exact Finset.prod_congr rfl fun w _ ↦ Algebra.norm_complex_apply _

open scoped Classical in

theorem norm_det_gram (Y : Matrix (Fin m) ι K) :
    Algebra.norm ℝ ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det
      = ∏ w : InfinitePlace K,
        (∑ s : Set.powersetCard ι m, w (plucker m Y.row s) ^ 2) ^ w.mult := by
  classical
  set p : Set.powersetCard ι m → K := plucker m Y.row with hp
  set z : mixedSpace K := ∑ s, (mixedEmbedding K (p s)) * star (mixedEmbedding K (p s)) with hz
  have hdet : ((Y.map (mixedEmbedding K)) * (Y.map (mixedEmbedding K))ᴴ).det = z := by
    rw [Matrix.det_mul_conjTranspose_self_eq_sum, hz]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.plucker_row_map]
  have h1 : ∀ w : {w : InfinitePlace K // IsReal w},
      z.1 w = ∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 := by
    intro w
    rw [hz]
    simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Pi.mul_apply, star_fst]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).1 ⟨w.1, w.2⟩‖ := by
      rw [← normAtPlace_apply_of_isReal w.2, normAtPlace_apply]
    rw [hw, Real.norm_eq_abs, sq_abs, sq]
  have h2 : ∀ w : {w : InfinitePlace K // IsComplex w},
      Complex.normSq (z.2 w) = (∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2) ^ 2 := by
    intro w
    have hzw : z.2 w = ((∑ s : Set.powersetCard ι m, w.1 (p s) ^ 2 : ℝ) : ℂ) := by
      rw [hz]
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_mul, Pi.mul_apply, star_snd]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hw : w.1 (p s) = ‖(mixedEmbedding K (p s)).2 ⟨w.1, w.2⟩‖ := by
        rw [← normAtPlace_apply_of_isComplex w.2, normAtPlace_apply]
      rw [hw, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [hzw, Complex.normSq_ofReal, sq]
  rw [hdet, norm_mixedSpace, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h1 w, InfinitePlace.mult_isReal, pow_one]
  · exact Finset.prod_congr rfl fun w _ ↦ by rw [h2 w, InfinitePlace.mult_isComplex]

end Archimedean

end NumberField.mixedEmbedding

end

end
