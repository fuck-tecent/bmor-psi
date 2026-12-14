import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.IsBoundedAtImInfty
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 6 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
-/

-- Source: Erdos287/MaassPoincare/SeedGradient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff ComplexConjugate Topology

lemma seed_coordinate_contDiffAt (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    ContDiffAt ℝ ∞ (fun w => seed n φ (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  simpa only [one_smul] using seed_action_contDiffAt n hφ 1 z.im_pos

lemma coordinateDerivative_seed_one (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    coordinateDerivative (seed n φ) z 1 =
      φ z.im * (phase n z.re * ((n : ℂ) * (2 * Real.pi * Complex.I))) := by
  have hs := (seed_coordinate_contDiffAt n hφ z).differentiableAt (by simp)
  rw [coordinateDerivative, ← horizontal_deriv_eq_fderiv hs]
  change deriv (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) z.re = _
  have he : (fun x : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨x, z.im⟩)) =
      fun x => φ z.im * phase n x := funext (seed_ofComplex_horocycle n φ z.im_pos)
  rw [he]
  exact ((phase_hasDerivAt n z.re).const_mul _).deriv

lemma coordinateDerivative_seed_I (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) :
    coordinateDerivative (seed n φ) z Complex.I = deriv φ z.im * phase n z.re := by
  have hs := (seed_coordinate_contDiffAt n hφ z).differentiableAt (by simp)
  rw [coordinateDerivative, ← vertical_deriv_eq_fderiv hs]
  change deriv (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) z.im = _
  have he : (fun y : ℝ => seed n φ (UpperHalfPlane.ofComplex ⟨z.re, y⟩)) =ᶠ[𝓝 z.im]
      (fun y => φ y * phase n z.re) := by
    filter_upwards [isOpen_Ioi.mem_nhds z.im_pos] with y hy
    exact seed_ofComplex_horocycle n φ hy z.re
  rw [he.deriv_eq]
  exact ((hφ.differentiable (by simp) z.im).hasDerivAt.mul_const _).deriv

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CuspEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

lemma deriv_support_height_interval (φ : ℝ → ℂ) {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {y : ℝ}
    (hy : deriv φ y ≠ 0) : b ≤ y ∧ y ≤ B := by
  have hh : Function.support φ ⊆ Icc b B := fun t ht => hcut t ht
  exact (closure_minimal hh isClosed_Icc) (support_deriv_subset hy)

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/GradientSeries.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open scoped ContDiff Topology

lemma coordinateDerivative_congr_nhds {f h : UpperHalfPlane → ℂ} {z : UpperHalfPlane}
    (he : f =ᶠ[𝓝 z] h) : coordinateDerivative f z = coordinateDerivative h z := by
  have hc : Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
    have ht := (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) z.im_pos).continuousAt
    change Filter.Tendsto UpperHalfPlane.ofComplex (𝓝 (z : ℂ))
      (𝓝 (UpperHalfPlane.ofComplex (z : ℂ))) at ht
    simpa only [UpperHalfPlane.ofComplex_apply] using ht
  unfold coordinateDerivative
  exact (he.comp_tendsto hc).fderiv_eq

@[simp] lemma coordinateDerivative_zero (z : UpperHalfPlane) :
    coordinateDerivative (0 : UpperHalfPlane → ℂ) z = 0 := by
  simp [coordinateDerivative]

lemma coordinateDerivative_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    coordinateDerivative (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, coordinateDerivative (f i) z := by
  exact fderiv_fun_sum hf

lemma dirichletDensity_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w => f i (UpperHalfPlane.ofComplex w)) (z : ℂ)) :
    dirichletDensity (fun w => ∑ i ∈ s, f i w) F z = ∑ i ∈ s, dirichletDensity (f i) F z := by
  unfold dirichletDensity
  rw [coordinateDerivative_finset_sum s f z hf]
  simp only [sum_apply, Finset.sum_mul]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]

lemma dirichletDensity_series {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y)
    (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    dirichletDensity (series N n φ) F z =
      ∑' q : CuspCoset N, dirichletDensity (term n φ q) F z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_term_support hN n φ hb hcut).exists_finset_support z
  have he : series N n φ =ᶠ[𝓝 z] (fun w => ∑ q ∈ s, term n φ q w) := by
    filter_upwards [hs] with w hw
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (hw hn)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : dirichletDensity (term n φ q) F z = 0 := by
    have hzq : term n φ q =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
      filter_upwards [hs] with w hw
      by_contra hn
      exact hq (hw hn)
    simp only [dirichletDensity, coordinateDerivative_congr_nhds hzq, coordinateDerivative_zero,
      zero_apply, zero_mul, zero_add, smul_zero]
  have hder := coordinateDerivative_congr_nhds he
  calc
    dirichletDensity (series N n φ) F z = dirichletDensity (fun w => ∑ q ∈ s, term n φ q w) F z := by
      simp only [dirichletDensity, hder]
    _ = ∑ q ∈ s, dirichletDensity (term n φ q) F z :=
      dirichletDensity_finset_sum s (term n φ) F z
        (fun q _ => (term_coordinate_contDiffAt n hφ q z.im_pos).differentiableAt (by simp))
    _ = ∑' q : CuspCoset N, dirichletDensity (term n φ q) F z := (tsum_eq_sum hzero).symm

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/LaplacianOperator.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

noncomputable section

lemma hyperbolicLaplacian_add {f h : UpperHalfPlane → ℂ}
    (hf : CoordinateSmooth f) (hh : CoordinateSmooth h) (z : UpperHalfPlane) :
    hyperbolicLaplacian (f + h) z = hyperbolicLaplacian f z + hyperbolicLaplacian h z := by
  have hf2 := (hf z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hh2 := (hh z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  rw [hyperbolicLaplacian_eq_nAtive (hf2.add hh2), hyperbolicLaplacian_eq_nAtive hf2,
    hyperbolicLaplacian_eq_nAtive hh2]
  change (-(z.im ^ 2) : ℝ) •
    (Δ ((fun w => f (UpperHalfPlane.ofComplex w)) + (fun w => h (UpperHalfPlane.ofComplex w))))
      (z : ℂ) = _
  rw [hf2.laplacian_add hh2, smul_add]

lemma hyperbolicLaplacian_smul {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    (c : ℂ) (z : UpperHalfPlane) :
    hyperbolicLaplacian (c • f) z = c • hyperbolicLaplacian f z := by
  have hf2 := (hf z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hs : ContDiffAt ℝ 2 (fun w => (c • f) (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using contDiffAt_const.mul hf2
  rw [hyperbolicLaplacian_eq_nAtive hs, hyperbolicLaplacian_eq_nAtive hf2]
  change (-(z.im ^ 2) : ℝ) • (Δ (c • (fun w => f (UpperHalfPlane.ofComplex w)))) (z : ℂ) = _
  rw [laplacian_smul c hf2, smul_comm]

def actualLaplacianGraph (N : ℕ) : Submodule ℂ
    (Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)) where
  carrier := {p | ∃ f h : smoothL2Domain N,
    p = (smoothL2Embedding N f, smoothL2Embedding N h) ∧
      h.val = hyperbolicLaplacian f.val} ; add_mem' := by
    rintro x y ⟨f, h, rfl, he⟩ ⟨F, H, rfl, hE⟩
    refine ⟨f + F, h + H, ?_, ?_⟩
    · simp only [map_add, Prod.mk_add_mk]
    · funext z
      change h.val z + H.val z = hyperbolicLaplacian (f.val + F.val) z
      rw [hyperbolicLaplacian_add f.property.2.1 F.property.2.1, ← he, ← hE]
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_⟩
    · simp only [map_zero, Prod.zero_eq_mk]
    · funext z
      exact (hyperbolicLaplacian_zero z).symm
  smul_mem' := by
    rintro c x ⟨f, h, rfl, he⟩
    refine ⟨c • f, c • h, ?_, ?_⟩
    · simp only [map_smul, Prod.smul_mk]
    · funext z
      change c • h.val z = hyperbolicLaplacian (c • f.val) z
      rw [hyperbolicLaplacian_smul f.property.2.1, ← he]

lemma actualLaplacianGraph_functional (N : ℕ)
    (p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N))
    (hp : p ∈ actualLaplacianGraph N) (hz : p.fst = 0) : p.snd = 0 := by
  obtain ⟨f, h, rfl, he⟩ := hp
  have hf : f = 0 := smoothL2Embedding_injective N (by simpa only [map_zero] using hz)
  have hh : h = 0 := by
    apply Subtype.ext
    funext z
    rw [he, hf]
    exact hyperbolicLaplacian_zero z
  simp only [hh, map_zero]

lemma poincare_mem_actualLaplacianGraph {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (poincareL2 hN n hφ.continuous hb hcut,
      laplacianSeedL2 hN n hφ hb hcut) ∈ actualLaplacianGraph N := by
  refine ⟨poincareSmoothL2 hN n hφ hb hcut,
    poincareSmoothL2 hN n (laplacianHeight_contDiff n hφ) hb
      (fun _ hy => laplacianHeight_support n φ hcut hy), rfl, ?_⟩
  funext z
  exact (hyperbolicLaplacian_series_eq hN n hφ hb (fun _ hy => (hcut _ hy).1) z).symm

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/StripFourierDensity/Cylinder.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripFourierDensity

open Set Submodule
open scoped ComplexConjugate

noncomputable section

abbrev Cylinder (b B : ℝ) := AddCircle (1 : ℝ) × Icc b B

def monomial (b B : ℝ) (p : ℤ × ℕ) : C(Cylinder b B, ℂ) where
  toFun z := fourier p.1 z.1 * (z.2.val : ℂ) ^ p.2
  continuous_toFun := ((fourier p.1).continuous.comp continuous_fst).mul
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).pow _)

lemma monomial_zero (b B : ℝ) : monomial b B (0, 0) = 1 := by
  ext z
  simp [monomial]

lemma monomial_mul (b B : ℝ) (p q : ℤ × ℕ) :
    monomial b B p * monomial b B q = monomial b B (p.1 + q.1, p.2 + q.2) := by
  ext z
  simp only [monomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, fourier_add,
    pow_add]
  ring

lemma monomial_star (b B : ℝ) (p : ℤ × ℕ) :
    star (monomial b B p) = monomial b B (-p.1, p.2) := by
  ext z
  simp [monomial]

def cylinderAlgebra (b B : ℝ) : StarSubalgebra ℂ C(Cylinder b B, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (monomial b B))
  star_mem' := by
    change Algebra.adjoin ℂ (range (monomial b B)) ≤
      star (Algebra.adjoin ℂ (range (monomial b B)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨p, rfl⟩
    exact Algebra.subset_adjoin ⟨(-p.1, p.2), (monomial_star b B p).symm⟩

lemma cylinderAlgebra_span (b B : ℝ) :
    (cylinderAlgebra b B).toSubalgebra.toSubmodule = span ℂ (range (monomial b B)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ?_ ?_ hx
  · exact ⟨(0, 0), monomial_zero b B⟩
  · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨(p.1 + q.1, p.2 + q.2), (monomial_mul b B p q).symm⟩

lemma cylinderAlgebra_separatesPoints (b B : ℝ) : (cylinderAlgebra b B).SeparatesPoints := by
  intro x y hxy
  by_cases hfirst : x.1 = y.1
  · refine ⟨_, ⟨monomial b B (0, 1), Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    intro he
    apply hxy
    apply Prod.ext hfirst
    apply Subtype.ext
    apply Complex.ofReal_injective
    simpa [monomial, fourier_zero] using he
  · refine ⟨_, ⟨monomial b B (1, 0), Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    intro he
    apply hfirst
    have hh : AddCircle.toCircle x.1 = AddCircle.toCircle y.1 := by
      apply Subtype.ext
      simpa [monomial, fourier_one] using he
    exact AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) hh

lemma span_monomial_closure_eq_top (b B : ℝ) :
    (span ℂ (range (monomial b B))).topologicalClosure = ⊤ := by
  rw [← cylinderAlgebra_span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (cylinderAlgebra b B) (cylinderAlgebra_separatesPoints b B))

lemma exists_uniform_polynomial (b B : ℝ) (F : C(Cylinder b B, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : (ℤ × ℕ) →₀ ℂ,
      ‖F - a.sum (fun p c => c • monomial b B p)‖ < ε := by
  have hF : F ∈ (span ℂ (range (monomial b B))).topologicalClosure := by
    rw [span_monomial_closure_eq_top]
    trivial
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF ε hε
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hG
  exact ⟨a, by simpa only [dist_eq_norm, norm_sub_rev] using hFG⟩

end

end Erdos287.MaassPoincare.StripFourierDensity
end
end

-- Source: Erdos287/MaassPoincare/StripFourierDensity/Approximation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripFourierDensity

open Set MeasureTheory Finset
open scoped ContDiff

noncomputable section

lemma fourier_eq_phase (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (1 : ℝ)) = phase n x := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  ring

def cylinderPoint {b B : ℝ} (hb : 0 < b) (p : ℝ × Icc b B) : UpperHalfPlane :=
  ⟨⟨p.1, p.2.val⟩, hb.trans_le p.2.property.1⟩

lemma cylinderPoint_continuous {b B : ℝ} (hb : 0 < b) : Continuous (cylinderPoint (B := B) hb) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ × Icc b B => Complex.mk p.1 p.2.val)
  have hh : Continuous (fun p : ℝ × Icc b B =>
      (p.1 : ℂ) + (p.2.val : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
        continuous_const)
  convert hh using 1
  funext p
  apply Complex.ext <;> simp

def cylinderFunction {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) : C(Cylinder b B, ℂ) := by
  let G : C(ℝ × Icc b B, ℂ) := ⟨F ∘ cylinderPoint hb, hF.comp (cylinderPoint_continuous hb)⟩
  have hG : G.curry 0 = G.curry 1 := by
    ext y
    change F (cylinderPoint hb (0, y)) = F (cylinderPoint hb (1, y))
    have he : cylinderPoint hb (1, y) = (1 : ℝ) +ᵥ cylinderPoint hb (0, y) := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [cylinderPoint, UpperHalfPlane.coe_vadd]
    rw [he]
    simpa only [Int.cast_one] using (hper 1 (cylinderPoint hb (0, y))).symm
  exact (⟨AddCircle.liftIco (1 : ℝ) 0 G.curry,
    AddCircle.liftIco_zero_continuous hG G.curry.continuous.continuousOn⟩ :
    C(AddCircle (1 : ℝ), C(Icc b B, ℂ))).uncurry

lemma cylinderFunction_apply {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) {z : UpperHalfPlane}
    (hx : z.re ∈ Ico (0 : ℝ) 1) (hy : z.im ∈ Icc b B) :
    cylinderFunction hF hper hb ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩) = F z := by
  change (AddCircle.liftIco (1 : ℝ) 0
    (⟨F ∘ cylinderPoint hb, hF.comp (cylinderPoint_continuous hb)⟩ :
      C(ℝ × Icc b B, ℂ)).curry (z.re : AddCircle (1 : ℝ))) ⟨z.im, hy⟩ = _
  rw [AddCircle.liftIco_zero_coe_apply hx]
  congr 1

def heightPolynomial (a : (ℤ × ℕ) →₀ ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∑ p ∈ a.support.filter (fun p => p.1 = n), a p * (y : ℂ) ^ p.2

lemma heightPolynomial_contDiff (a : (ℤ × ℕ) →₀ ℂ) (n : ℤ) :
    ContDiff ℝ ∞ (heightPolynomial a n) := by
  apply ContDiff.sum
  intro p hp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow p.2)

lemma grouped_seedCombination (a : (ℤ × ℕ) →₀ ℂ) (χ : ℝ → ℂ) (z : UpperHalfPlane) :
    PoincareBound.seedCombination (a.support.image Prod.fst) (fun _ => 1)
      (fun n y => χ y * heightPolynomial a n y) z =
      χ z.im * ∑ p ∈ a.support, a p * phase p.1 z.re * (z.im : ℂ) ^ p.2 := by
  classical
  unfold PoincareBound.seedCombination
  simp only [one_mul]
  change (∑ n ∈ a.support.image Prod.fst,
    (χ z.im * heightPolynomial a n z.im) * phase n z.re) = _
  calc
    _ = ∑ n ∈ a.support.image Prod.fst, ∑ p ∈ a.support with p.1 = n,
        χ z.im * (a p * phase p.1 z.re * (z.im : ℂ) ^ p.2) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [heightPolynomial, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      rw [he]
      ring
    _ = ∑ p ∈ a.support, χ z.im * (a p * phase p.1 z.re * (z.im : ℂ) ^ p.2) :=
      Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem Prod.fst hp) _
    _ = _ := by rw [Finset.mul_sum]

lemma polynomial_sum_apply (a : (ℤ × ℕ) →₀ ℂ) {b B : ℝ} (z : UpperHalfPlane)
    (hy : z.im ∈ Icc b B) :
    (a.sum (fun p c => c • monomial b B p))
      ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩) =
      ∑ p ∈ a.support, a p * phase p.1 z.re * (z.im : ℂ) ^ p.2 := by
  simp only [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    monomial, ContinuousMap.coe_mk, smul_eq_mul, fourier_eq_phase, mul_assoc]

lemma exists_uniform_seedCombination {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hχnorm : ∀ y, ‖χ y‖ ≤ 1)
    (hχcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B)
    (hχone : ∀ z, F z ≠ 0 → χ z.im = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → ℝ → ℂ),
      (∀ n ∈ I, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) ∧
      (∀ z, PoincareBound.seedCombination I (fun _ => 1) φ z ≠ 0 →
        b ≤ z.im ∧ z.im ≤ B) ∧
      (∀ z ∈ standardStrip, ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ≤ ε) := by
  classical
  obtain ⟨a, ha⟩ := exists_uniform_polynomial b B (cylinderFunction hF hper hb) hε
  refine ⟨a.support.image Prod.fst, fun n y => χ y * heightPolynomial a n y,
    fun n _ => hχ.mul (heightPolynomial_contDiff a n), ?_, ?_, ?_⟩
  · intro n hn y hy
    apply hχcut y
    intro hzero
    exact hy (by simp [hzero])
  · apply PoincareBound.seedCombination_heightSupport
    intro n hn y hy
    apply hχcut y
    intro hzero
    exact hy (by simp [hzero])
  · intro z hz
    by_cases hy : z.im ∈ Icc b B
    · have hFn : F z = χ z.im * F z := by
        by_cases hFz : F z = 0
        · simp [hFz]
        · rw [hχone z hFz, one_mul]
      rw [grouped_seedCombination, hFn, ← mul_sub]
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_right (hχnorm z.im) (norm_nonneg _)).trans
      rw [one_mul]
      have hp := (cylinderFunction hF hper hb -
        a.sum (fun p c => c • monomial b B p)).norm_coe_le_norm
          ((z.re : AddCircle (1 : ℝ)), ⟨z.im, hy⟩)
      have he := polynomial_sum_apply a z hy
      have hf := cylinderFunction_apply hF hper hb hz hy
      simpa only [ContinuousMap.sub_apply, he, hf] using hp.trans ha.le
    · have hFz : F z = 0 := by
        by_contra hn
        have hc := hχcut z.im (by rw [hχone z hn]; exact one_ne_zero)
        exact hy hc
      have hχz : χ z.im = 0 := by
        by_contra hn
        exact hy (hχcut z.im hn)
      rw [grouped_seedCombination, hFz, hχz, zero_mul, sub_self, norm_zero]
      exact hε.le

end

end Erdos287.MaassPoincare.StripFourierDensity
end
end

-- Source: Erdos287/MaassPoincare/StripFourierDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace StripFourierDensity

lemma exists_height_cutoff {b B : ℝ} (hb : 0 < b) :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧
      (∀ y, ‖χ y‖ ≤ 1) ∧
      (∀ y, χ y ≠ 0 → b / 4 ≤ y ∧ y ≤ 2 * max B b) ∧
      (∀ y, b ≤ y → y ≤ B → χ y = 1) := by
  let C := max B b
  have hbC : b ≤ C := le_max_right _ _
  let ψ : ContDiffBump C :=
    { rIn := C - b / 2
      rOut := C - b / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨fun y => (ψ y : ℂ), Complex.ofRealCLM.contDiff.comp ψ.contDiff, ?_, ?_, ?_⟩
  · intro y
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ψ.nonneg] using
      (ψ.le_one (x := y))
  · intro y hy
    have hn : ψ y ≠ 0 := by
      intro hz
      exact hy (by simp only [hz, Complex.ofReal_zero])
    have hh : |y - C| < C - b / 4 := by
      have hh : y ∈ Function.support ψ := hn
      rw [ψ.support_eq] at hh
      simpa only [Metric.mem_ball, Real.dist_eq, ψ] using hh
    have hh' := abs_lt.mp hh
    dsimp only [C] at *
    constructor <;> linarith
  · intro y hyb hyB
    have hyC : y ≤ C := hyB.trans (le_max_left _ _)
    have hyball : y ∈ Metric.closedBall C ψ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |y - C| ≤ C - b / 2
      rw [abs_le]
      constructor <;> linarith
    simp only [ψ.one_of_mem_closedBall hyball, Complex.ofReal_one]

lemma integral_strip_error_le {F G : UpperHalfPlane → ℂ}
    {b B δ : ℝ} (hb : 0 < b)
    (hFcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (hGcut : ∀ z, G z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (herr : ∀ z ∈ standardStrip, ‖F z - G z‖ ≤ δ) :
    (∫ z in standardStrip, ‖F z - G z‖ ^ 2) ≤
      δ ^ 2 * (volume : Measure UpperHalfPlane).real (standardStrip ∩ heightBox b B) := by
  let S := standardStrip ∩ heightBox b B
  have hS : MeasurableSet S :=
    measurableSet_standardStrip.inter (isCompact_heightBox hb B).measurableSet
  have hSfin : (volume : Measure UpperHalfPlane) S ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (isCompact_heightBox hb B).measure_lt_top)
  have he : (∫ z in standardStrip, ‖F z - G z‖ ^ 2) = ∫ z in S, ‖F z - G z‖ ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_standardStrip inter_subset_left
    rintro z ⟨hzstrip, hzS⟩
    have hzbox : z ∉ heightBox b B := fun hh => hzS ⟨hzstrip, hh⟩
    have hzheight : ¬ (b ≤ z.im ∧ z.im ≤ B) := by
      intro hh
      exact hzbox ⟨⟨hzstrip.1, hzstrip.2.le⟩, hh⟩
    have hFz : F z = 0 := by
      by_contra hn
      exact hzheight (hFcut z hn)
    have hGz : G z = 0 := by
      by_contra hn
      exact hzheight (hGcut z hn)
    simp only [hFz, hGz, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  rw [he]
  calc
    _ ≤ ∫ z in S, δ ^ 2 := by
      apply setIntegral_mono_of_nonneg
      · intro z hz
        exact sq_nonneg _
      · intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (herr z hz.1) 2
      · exact integrableOn_const hSfin
    _ = _ := by rw [setIntegral_const]; simp only [smul_eq_mul, mul_comm]; rfl

end StripFourierDensity

theorem exists_smooth_finite_seed_strip_approximation {F : UpperHalfPlane → ℂ}
    (hF : Continuous F) (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ℤ) (φ : ℤ → ℝ → ℂ),
      (∀ n ∈ I, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n ∈ I, ∀ y, φ n y ≠ 0 → b / 4 ≤ y ∧ y ≤ 2 * max B b) ∧
      (∫ z in standardStrip,
        ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ^ 2) ≤ ε := by
  obtain ⟨χ, hχ, hχnorm, hχcut, hχone⟩ := StripFourierDensity.exists_height_cutoff (B := B) hb
  have hb' : 0 < b / 4 := by positivity
  let M := (volume : Measure UpperHalfPlane).real
    (standardStrip ∩ heightBox (b / 4) (2 * max B b))
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let δ := min 1 (ε / (M + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (M + 1) ≤ ε := by
    calc
      _ ≤ (ε / (M + 1)) * (M + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε := div_mul_cancel₀ _ (by linarith)
  obtain ⟨I, φ, hφ, hφcut, hGcut, herr⟩ :=
    StripFourierDensity.exists_uniform_seedCombination hF hper hb' χ hχ hχnorm hχcut
      (fun z hz => hχone z.im (hcut z hz).1 (hcut z hz).2) hδ
  refine ⟨I, φ, hφ, hφcut, ?_⟩
  have hFcut : ∀ z, F z ≠ 0 → b / 4 ≤ z.im ∧ z.im ≤ 2 * max B b := by
    intro z hz
    have hh := hcut z hz
    have hB : B ≤ max B b := le_max_left _ _
    have hbm : b ≤ max B b := le_max_right _ _
    constructor <;> linarith
  have hi := StripFourierDensity.integral_strip_error_le hb' hFcut hGcut herr
  change (∫ z in standardStrip, ‖F z - PoincareBound.seedCombination I (fun _ => 1) φ z‖ ^ 2)
    ≤ δ ^ 2 * M at hi
  apply hi.trans
  have hsq : δ ^ 2 ≤ δ := by nlinarith
  nlinarith

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/SpectralKernel/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology

def integrand (r w t : ℝ) : ℝ := exp (-w * cosh t) * cosh (r * t)

def K (r w : ℝ) : ℝ := ∫ t in Ici (0 : ℝ), integrand r w t

lemma continuous_integrand (r w : ℝ) : Continuous (integrand r w) := by
  unfold integrand
  fun_prop

lemma integrand_nonneg (r w t : ℝ) : 0 ≤ integrand r w t := by
  exact mul_nonneg (exp_pos _).le (cosh_pos _).le

lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : cosh x ≤ exp x := by
  rw [cosh_eq]
  have h := exp_le_exp.mpr (show -x ≤ x by linarith)
  linarith

lemma sq_le_four_cosh {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 4 * cosh t := by
  rw [cosh_eq]
  have h := quadratic_le_exp_of_nonneg ht
  have h' := exp_pos (-t)
  nlinarith

lemma integrand_le_gaussian (r : ℝ) {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) :
    integrand r w t ≤ exp (2 * r ^ 2 / w) * exp (-(w / 8) * t ^ 2) := by
  have hc : cosh (r * t) ≤ exp (|r| * t) := by
    rw [← cosh_abs, abs_mul, abs_of_nonneg ht]
    exact cosh_le_exp_of_nonneg (mul_nonneg (abs_nonneg _) ht)
  have hq : |r| * t ≤ w / 8 * t ^ 2 + 2 * r ^ 2 / w := by
    have h : |r| * t - w / 8 * t ^ 2 ≤ 2 * r ^ 2 / w := by
      apply (le_div_iff₀ hw).mpr
      nlinarith [sq_nonneg (w * t - 4 * |r|), sq_abs r]
    linarith
  calc
    integrand r w t ≤ exp (-w * cosh t) * exp (|r| * t) :=
      mul_le_mul_of_nonneg_left hc (exp_pos _).le
    _ = exp (-w * cosh t + |r| * t) := (exp_add _ _).symm
    _ ≤ exp (2 * r ^ 2 / w - w / 8 * t ^ 2) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_four_cosh ht) hw.le]
    _ = exp (2 * r ^ 2 / w) * exp (-(w / 8) * t ^ 2) := by rw [← exp_add]; congr 1; ring

theorem integrable_integrand (r : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (integrand r w) (Ici 0) := by
  apply Integrable.mono' ((integrable_exp_neg_mul_sq (show 0 < w / 8 by positivity)).const_mul
    (exp (2 * r ^ 2 / w))).integrableOn
    (continuous_integrand r w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg r w t)]
  exact integrand_le_gaussian r hw ht

lemma integrand_antitone_argument (r t : ℝ) {w v : ℝ} (hwv : w ≤ v) :
    integrand r v t ≤ integrand r w t := by
  apply mul_le_mul_of_nonneg_right _ (cosh_pos _).le
  apply exp_le_exp.mpr
  nlinarith [cosh_pos t]

theorem continuousOn_K (r : ℝ) {a : ℝ} (ha : 0 < a) : ContinuousOn (K r) (Ici a) := by
  intro w hw
  apply continuousWithinAt_of_dominated (bound := integrand r a)
  · exact .of_forall fun v ↦ (continuous_integrand r v).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg r v t)]
    exact integrand_antitone_argument r t hv
  · exact integrable_integrand r ha
  · exact .of_forall fun t ↦ by unfold integrand; fun_prop

end
end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/Derivatives.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def firstIntegrand (r x v : ℝ) : ℝ := -Real.cosh v * integrand r x v
def secondIntegrand (r x v : ℝ) : ℝ := Real.cosh v ^ 2 * integrand r x v
def firstDerivative (r x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), firstIntegrand r x v
def secondDerivative (r x : ℝ) : ℝ := ∫ v in Ici (0 : ℝ), secondIntegrand r x v

lemma cosh_mul_le_cosh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a * Real.cosh b ≤ Real.cosh (a + b) := by
  rw [Real.cosh_add]
  have h := mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr hb)
  linarith

lemma firstIntegrand_majorant {r a x v : ℝ} (hr : 0 ≤ r) (hax : a ≤ x) (hv : 0 ≤ v) :
    |firstIntegrand r x v| ≤ integrand (r + 1) a v := by
  have hc := cosh_mul_le_cosh_add hv (mul_nonneg hr hv)
  have he : Real.exp (-x * Real.cosh v) ≤ Real.exp (-a * Real.cosh v) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v])
  rw [firstIntegrand, abs_mul, abs_neg, abs_of_pos (Real.cosh_pos v),
    abs_of_nonneg (integrand_nonneg r x v)]
  have hm := mul_le_mul he hc (mul_nonneg (Real.cosh_pos v).le (Real.cosh_pos (r * v)).le)
    (Real.exp_pos _).le
  convert hm using 1 <;> simp only [integrand]
  · ring
  · congr 2
    ring

lemma secondIntegrand_majorant {r a x v : ℝ} (hr : 0 ≤ r) (hax : a ≤ x) (hv : 0 ≤ v) :
    |secondIntegrand r x v| ≤ integrand (r + 2) a v := by
  have hs : Real.cosh v ^ 2 ≤ Real.cosh (2 * v) := by
    rw [Real.cosh_two_mul]
    nlinarith [sq_nonneg (Real.sinh v)]
  have hc := (mul_le_mul_of_nonneg_right hs (Real.cosh_pos (r * v)).le).trans
    (cosh_mul_le_cosh_add (mul_nonneg (by norm_num) hv) (mul_nonneg hr hv))
  have he : Real.exp (-x * Real.cosh v) ≤ Real.exp (-a * Real.cosh v) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos v])
  rw [secondIntegrand, abs_mul, abs_pow, abs_of_pos (Real.cosh_pos v),
    abs_of_nonneg (integrand_nonneg r x v)]
  have hm := mul_le_mul he hc (mul_nonneg (sq_nonneg _) (Real.cosh_pos _).le)
    (Real.exp_pos _).le
  convert hm using 1 <;> simp only [integrand]
  · ring
  · congr 2
    ring

lemma integrable_firstIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (firstIntegrand r x) (Ici 0) := by
  have hc : Continuous (firstIntegrand r x) := by unfold firstIntegrand integrand; fun_prop
  apply (integrable_integrand (r + 1) hx).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  simpa only [Real.norm_eq_abs] using firstIntegrand_majorant hr le_rfl hv

lemma integrable_secondIntegrand {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    IntegrableOn (secondIntegrand r x) (Ici 0) := by
  have hc : Continuous (secondIntegrand r x) := by unfold secondIntegrand integrand; fun_prop
  apply (integrable_integrand (r + 2) hx).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  simpa only [Real.norm_eq_abs] using secondIntegrand_majorant hr le_rfl hv

lemma hasDerivAt_integrand_argument (r x v : ℝ) :
    HasDerivAt (fun x => integrand r x v) (firstIntegrand r x v) x := by
  have hd := (((hasDerivAt_id x).mul_const (Real.cosh v)).neg.exp).mul_const (Real.cosh (r * v))
  change HasDerivAt (fun x => Real.exp (-x * Real.cosh v) * Real.cosh (r * v)) _ x
  convert! hd using 1
  · funext s
    simp only [Pi.neg_apply, id_eq, neg_mul]
  · simp only [firstIntegrand, integrand, one_mul, Pi.neg_apply, id_eq, neg_mul]
    ring

lemma hasDerivAt_firstIntegrand_argument (r x v : ℝ) :
    HasDerivAt (fun x => firstIntegrand r x v) (secondIntegrand r x v) x := by
  have h := (hasDerivAt_integrand_argument r x v).const_mul (-Real.cosh v)
  change HasDerivAt (fun x => -Real.cosh v * integrand r x v) _ x
  convert! h using 1
  dsimp [firstIntegrand, secondIntegrand]
  ring

theorem hasDerivAt_K {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    HasDerivAt (K r) (firstDerivative r x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => integrand r x v)
    (F' := fun x v => firstIntegrand r x v) (bound := integrand (r + 1) (x / 2)) hn
    (Eventually.of_forall (fun s => (continuous_integrand r s).aestronglyMeasurable))
    (integrable_integrand r hx)
    (by have hc : Continuous (firstIntegrand r x) := by unfold firstIntegrand integrand; fun_prop
        exact hc.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      simpa only [Real.norm_eq_abs] using firstIntegrand_majorant hr hs.1 hv)
    (integrable_integrand (r + 1) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_integrand_argument r s v))
  exact h.2

theorem hasDerivAt_firstDerivative {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    HasDerivAt (firstDerivative r) (secondDerivative r x) x := by
  have hn : Icc (x / 2) (2 * x) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc (s : ℝ) : Continuous (firstIntegrand r s) := by unfold firstIntegrand integrand; fun_prop
  have hc2 : Continuous (secondIntegrand r x) := by unfold secondIntegrand integrand; fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ici (0 : ℝ))) (F := fun x v => firstIntegrand r x v)
    (F' := fun x v => secondIntegrand r x v) (bound := integrand (r + 2) (x / 2)) hn
    (Eventually.of_forall (fun s => (hc s).aestronglyMeasurable))
    (integrable_firstIntegrand hr hx) hc2.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv s hs
      simpa only [Real.norm_eq_abs] using secondIntegrand_majorant hr hs.1 hv)
    (integrable_integrand (r + 2) (by positivity))
    (Eventually.of_forall (fun v s _ => hasDerivAt_firstIntegrand_argument r s v))
  exact h.2

end

end Erdos287.SpectralKernel
end

-- Source: Erdos287/PoincareBound/Vertical.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set
open scoped Classical

def logMass (g : ℝ → ℂ) : ℝ := ∫ y in Ioi (0 : ℝ), ‖g y‖ ^ 2 / y

def sqrtProfile (g : ℝ → ℂ) (a y : ℝ) : ℂ := (Real.sqrt y : ℂ) * g (a * y)

theorem sqrtProfile_continuous {g : ℝ → ℂ} (hg : Continuous g) (a : ℝ) :
    Continuous (sqrtProfile g a) :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul
    (hg.comp (continuous_const.mul continuous_id))

theorem logMass_dilate (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    logMass (fun y => g (a * y)) = logMass g := by
  have hpoint {y : ℝ} (hy : 0 < y) :
      ‖g (a * y)‖ ^ 2 / y = a * (‖g (a * y)‖ ^ 2 / (a * y)) := by
    field_simp
  unfold logMass
  calc
    _ = ∫ y in Ioi (0 : ℝ), a * (‖g (a * y)‖ ^ 2 / (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hpoint hy)
    _ = a * ∫ y in Ioi (0 : ℝ), ‖g (a * y)‖ ^ 2 / (a * y) := integral_const_mul _ _
    _ = a * (a⁻¹ * ∫ y in Ioi (0 : ℝ), ‖g y‖ ^ 2 / y) := by
      rw [integral_comp_mul_left_Ioi (fun y => ‖g y‖ ^ 2 / y) 0 ha]
      simp only [mul_zero, smul_eq_mul]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem sqrtProfile_mass (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * ‖sqrtProfile g a y‖ ^ 2) = logMass g := by
  calc
    _ = logMass (fun y => g (a * y)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      simp only [sqrtProfile, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hy.le]
      field_simp
    _ = _ := logMass_dilate g ha

theorem sqrtProfile_heightSupport {g : ℝ → ℂ} {l u a : ℝ} (ha : 0 < a)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) {y : ℝ} (hy : sqrtProfile g a y ≠ 0) :
    l / a ≤ y ∧ y ≤ u / a := by
  have hg : g (a * y) ≠ 0 := by intro h; exact hy (by simp [sqrtProfile, h])
  have hc := hcut (a * y) hg
  exact ⟨(div_le_iff₀ ha).mpr (by linarith), (le_div_iff₀ ha).mpr (by linarith)⟩

theorem sqrtProfile_uniform_heightSupport {g : ℝ → ℂ} {l u a P : ℝ}
    (hl : 0 < l) (hP : 0 < P) (ha : 1 ≤ a) (haP : a ≤ 2 * P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) {y : ℝ} (hy : sqrtProfile g a y ≠ 0) :
    l / (2 * P) ≤ y ∧ y ≤ u := by
  have ha0 : 0 < a := by linarith
  have hg : g (a * y) ≠ 0 := by intro h; exact hy (by simp [sqrtProfile, h])
  have hc := hcut (a * y) hg
  have hy0 : 0 < y := by
    by_contra h
    have hmul := mul_nonpos_of_nonneg_of_nonpos ha0.le (le_of_not_gt h)
    linarith
  have hmul := mul_le_mul_of_nonneg_right haP hy0.le
  have hmul' := mul_le_mul_of_nonneg_right ha hy0.le
  exact ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * P)).mpr (by linarith), by nlinarith⟩

theorem integrableOn_vertical_mass {g : ℝ → ℂ} (hg : Continuous g) {l u : ℝ}
    (hl : 0 < l) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) :
    IntegrableOn (fun y => (1 / y ^ 2) * ‖g y‖ ^ 2) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun y => (1 / y ^ 2) * ‖g y‖ ^ 2) (Icc l u) :=
    (continuousOn_const.div (continuous_pow 2).continuousOn
      (fun y (hy : y ∈ Icc l u) => pow_ne_zero _ (ne_of_gt (hl.trans_le hy.1)))).mul (hg.norm.pow 2).continuousOn
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro y hy
  have hzero : g y = 0 := by
    by_contra h
    exact hy.2 (hcut y h)
  simp only [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]

theorem integrableOn_sqrtProfile_mass {g : ℝ → ℂ} (hg : Continuous g) {l u a : ℝ}
    (hl : 0 < l) (ha : 0 < a) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) :
    IntegrableOn (fun y => (1 / y ^ 2) * ‖sqrtProfile g a y‖ ^ 2) (Ioi (0 : ℝ)) :=
  integrableOn_vertical_mass (sqrtProfile_continuous hg a) (div_pos hl ha)
    (fun y hy => sqrtProfile_heightSupport ha hcut hy)

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/PoincareBound/ScaledSynthesis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.PoincareBound

noncomputable section

open MeasureTheory Set Finset MaassPoincare
open scoped Classical

def scaledProfile (g : ℝ → ℂ) (n : ℤ) : ℝ → ℂ := sqrtProfile g (n.natAbs : ℝ)

theorem scaledProfile_heightSupport (I : Finset ℤ) {g : ℝ → ℂ} {l u P : ℝ}
    (hl : 0 < l) (hP : 0 < P) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ∀ n ∈ I, ∀ y, scaledProfile g n y ≠ 0 → l / (2 * P) ≤ y ∧ y ≤ u := by
  intro n hn y hy
  have ha : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (hn0 n hn)
  exact sqrtProfile_uniform_heightSupport hl hP ha (hnP n hn) hcut hy

theorem scaledProfile_mass_sum (I : Finset ℤ) (a : ℤ → ℂ) {g : ℝ → ℂ} (hg : Continuous g)
    {l u : ℝ} (hl : 0 < l) (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u)
    (hn0 : ∀ n ∈ I, n ≠ 0) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖scaledProfile g n y‖ ^ 2)) =
      logMass g * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have ha (n : ℤ) (hn : n ∈ I) : (0 : ℝ) < n.natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (hn0 n hn)
  have hint (n : ℤ) (hn : n ∈ I) :
      IntegrableOn (fun y => ‖a n‖ ^ 2 * ((1 / y ^ 2) * ‖scaledProfile g n y‖ ^ 2)) (Ioi (0 : ℝ)) :=
    (integrableOn_sqrtProfile_mass hg hl (ha n hn) hcut).const_mul _
  have heq (y : ℝ) : (1 / y ^ 2) * (∑ n ∈ I, ‖a n‖ ^ 2 * ‖scaledProfile g n y‖ ^ 2) =
      ∑ n ∈ I, ‖a n‖ ^ 2 * ((1 / y ^ 2) * ‖scaledProfile g n y‖ ^ 2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  simp_rw [heq]
  rw [integral_finsetSum I hint]
  calc
    _ = ∑ n ∈ I, ‖a n‖ ^ 2 * logMass g := by
      apply sum_congr rfl
      intro n hn
      rw [integral_const_mul]
      simp only [scaledProfile]
      rw [sqrtProfile_mass g (ha n hn)]
    _ = _ := by rw [← sum_mul, mul_comm]

def scaledCombinationL2 {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) {l u P : ℝ} (hl : 0 < l) (hP : 0 < P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) : Lp ℂ 2 (quotientArea N) :=
  combinationL2 hN I a (scaledProfile g) (fun n _ => sqrtProfile_continuous hg _)
    (div_pos hl (mul_pos (by norm_num) hP)) (scaledProfile_heightSupport I hl hP hcut hn0 hnP)

theorem scaledCombinationL2_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (g : ℝ → ℂ) (hg : Continuous g) {l u P : ℝ} (hl : 0 < l) (hP : 0 < P)
    (hcut : ∀ y, g y ≠ 0 → l ≤ y ∧ y ≤ u) (hn0 : ∀ n ∈ I, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖scaledCombinationL2 hN I a g hg hl hP hcut hn0 hnP‖ ^ 2 ≤
      (1 + 2 * Real.pi * P / ((N : ℝ) * l)) * logMass g * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := combinationL2_synthesis_bound hN I a (scaledProfile g)
    (fun n _ => sqrtProfile_continuous hg _) (div_pos hl (mul_pos (by norm_num) hP))
    (scaledProfile_heightSupport I hl hP hcut hn0 hnP)
  rw [scaledProfile_mass_sum I a hg hl hcut hn0] at h
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : 1 + Real.pi / ((N : ℝ) * (l / (2 * P))) =
      1 + 2 * Real.pi * P / ((N : ℝ) * l) := by field_simp
  simpa only [scaledCombinationL2, heq, mul_assoc] using h

end

end Erdos287.PoincareBound
end
end

-- Source: Erdos287/SpectralProbe/Bump.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set
open scoped ContDiff

def bump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 49 / 100
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def raw (s : ℝ) : ℝ := bump s

theorem raw_bounds (s : ℝ) : 0 ≤ raw s ∧ raw s ≤ 1 := ⟨bump.nonneg, bump.le_one⟩

theorem raw_contDiff : ContDiff ℝ ∞ raw := bump.contDiff

theorem raw_support {s : ℝ} (hs : raw s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  have hm : s ∈ Function.support bump := hs
  rw [ContDiffBump.support_eq] at hm
  have hh : |s - 3 / 2| < 1 / 2 := by simpa only [bump, Metric.mem_ball, Real.dist_eq] using hm
  constructor <;> linarith [(abs_lt.mp hh).1, (abs_lt.mp hh).2]

theorem raw_one {s : ℝ} (hs : s ∈ Icc (101 / 100 : ℝ) (199 / 100)) : raw s = 1 := by
  apply bump.one_of_mem_closedBall
  change dist s (3 / 2 : ℝ) ≤ 49 / 100
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hs.1, hs.2]

theorem integrable_logWeight {f : ℝ → ℝ} (hf : Continuous f)
    (hcut : ∀ s, f s ≠ 0 → 1 ≤ s ∧ s ≤ 2) :
    IntegrableOn (fun s => f s / s) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun s => f s / s) (Icc (1 : ℝ) 2) :=
    hf.continuousOn.div continuousOn_id (fun s hs => ne_of_gt (by linarith [hs.1]))
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro s hs
  have hz : f s = 0 := by by_contra h; exact hs.2 (hcut s h)
  rw [hz, zero_div]

def mass : ℝ := ∫ s in Ioi (0 : ℝ), raw s / s

theorem mass_integrable : IntegrableOn (fun s => raw s / s) (Ioi (0 : ℝ)) :=
  integrable_logWeight raw_contDiff.continuous (fun _ => raw_support)

theorem plateau_log_lower : (3 / 5 : ℝ) ≤ Real.log (199 / 101) := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 199 / 200)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
  have heq : Real.log (199 / 101 : ℝ) =
      Real.log 2 + Real.log (199 / 200 : ℝ) - Real.log (101 / 100 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (199 / 200 : ℝ) ≠ 0),
      ← Real.log_div (by norm_num : (2 : ℝ) * (199 / 200) ≠ 0) (by norm_num : (101 / 100 : ℝ) ≠ 0)]
    norm_num
  rw [heq]
  norm_num at h₁ h₂ ⊢
  linarith [Real.log_two_gt_d9]

theorem mass_lower : (3 / 5 : ℝ) ≤ mass := by
  have hplateau : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) =
      Real.log (199 / 101 : ℝ) := by
    calc
      _ = ∫ s in Icc (101 / 100 : ℝ) (199 / 100), 1 / s :=
        setIntegral_congr_fun measurableSet_Icc (fun s hs => by rw [raw_one hs])
      _ = _ := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (101 / 100 : ℝ) ≤ 199 / 100),
          integral_one_div_of_pos (by norm_num) (by norm_num)]
        congr 1
        norm_num
  have hn : ∀ s : ℝ, 0 ≤ raw s / s := by
    intro s
    by_cases hs : raw s = 0
    · simp only [hs, zero_div, le_refl]
    · exact div_nonneg (raw_bounds s).1 (by linarith [(raw_support hs).1])
  have hm : (∫ s in Icc (101 / 100 : ℝ) (199 / 100), raw s / s) ≤ mass :=
    setIntegral_mono_set mass_integrable (.of_forall hn) (.of_forall (fun s hs => by
      change 0 < s
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 101 / 100) hs.1))
  rw [hplateau] at hm
  exact plateau_log_lower.trans hm

theorem mass_pos : 0 < mass := (by norm_num : (0 : ℝ) < 3 / 5).trans_le mass_lower

def probeR (s : ℝ) : ℝ := raw s / mass
def probe (s : ℝ) : ℂ := probeR s

theorem probe_contDiff : ContDiff ℝ ∞ probe :=
  Complex.ofRealCLM.contDiff.comp (raw_contDiff.div_const mass)

theorem probe_support {s : ℝ} (hs : probe s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  apply raw_support
  intro h
  exact hs (by simp only [probe, probeR, h, zero_div, Complex.ofReal_zero])

theorem probeR_nonneg (s : ℝ) : 0 ≤ probeR s := div_nonneg (raw_bounds s).1 mass_pos.le

theorem raw_square_mass_le : (∫ s in Ioi (0 : ℝ), raw s ^ 2 / s) ≤ mass := by
  have hi : IntegrableOn (fun s => raw s ^ 2 / s) (Ioi (0 : ℝ)) :=
    integrable_logWeight (raw_contDiff.continuous.pow 2)
      (fun s hs => raw_support (fun h => hs (by rw [h]; norm_num)))
  apply integral_mono_ae hi mass_integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  apply div_le_div_of_nonneg_right _ hs.le
  nlinarith [(raw_bounds s).1, (raw_bounds s).2]

theorem probe_logMass_le : PoincareBound.logMass probe ≤ 5 / 3 := by
  have heq (s : ℝ) : ‖probe s‖ ^ 2 / s = (mass⁻¹) ^ 2 * (raw s ^ 2 / s) := by
    simp only [probe, probeR, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    ring
  unfold PoincareBound.logMass
  simp_rw [heq]
  rw [integral_const_mul]
  calc
    _ ≤ (mass⁻¹) ^ 2 * mass := mul_le_mul_of_nonneg_left raw_square_mass_le (sq_nonneg _)
    _ = mass⁻¹ := by field_simp
    _ ≤ _ := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 5) mass_lower
      norm_num only [one_div] at h
      norm_num at h ⊢
      exact h

theorem probeR_mass : (∫ s in Ioi (0 : ℝ), probeR s / s) = 1 := by
  have heq (s : ℝ) : probeR s / s = mass⁻¹ * (raw s / s) := by unfold probeR; ring
  simp_rw [heq]
  rw [integral_const_mul, show (∫ s in Ioi (0 : ℝ), raw s / s) = mass from rfl,
    inv_mul_cancel₀ mass_pos.ne']

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/Dilation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set Finset PoincareBound MaassPoincare
open scoped Classical

def logIntegral (g : ℝ → ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), g y / y

theorem logIntegral_dilate (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    logIntegral (fun y => g (a * y)) = logIntegral g := by
  have heq {y : ℝ} (hy : 0 < y) : g (a * y) / y = a * (g (a * y) / (a * y)) := by field_simp
  unfold logIntegral
  calc
    _ = ∫ y in Ioi (0 : ℝ), a * (g (a * y) / (a * y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => heq hy)
    _ = a * ∫ y in Ioi (0 : ℝ), g (a * y) / (a * y) := integral_const_mul _ _
    _ = a * (a⁻¹ * ∫ y in Ioi (0 : ℝ), g y / y) := by
      rw [integral_comp_mul_left_Ioi (fun y => g y / y) 0 ha]
      simp only [mul_zero, smul_eq_mul]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

def scaledProbe (u s : ℝ) : ℂ := probe (s / u)

theorem scaledProbe_continuous (u : ℝ) : Continuous (scaledProbe u) :=
  probe_contDiff.continuous.comp (continuous_id.div_const u)

theorem scaledProbe_support {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : scaledProbe u s ≠ 0) :
    u ≤ s ∧ s ≤ 2 * u := by
  have h := probe_support hs
  exact ⟨by have hh := (le_div_iff₀ hu).mp h.1; linarith,
    (div_le_iff₀ hu).mp h.2⟩

theorem scaledProbe_mass {u : ℝ} (hu : 0 < u) :
    (∫ s in Ioi (0 : ℝ), probeR (s / u) / s) = 1 := by
  have h := logIntegral_dilate probeR (inv_pos.mpr hu)
  simpa only [logIntegral, inv_mul_eq_div] using h.trans probeR_mass

theorem scaledProbe_logMass_le {u : ℝ} (hu : 0 < u) : logMass (scaledProbe u) ≤ 5 / 3 := by
  change logMass (fun s => probe (s / u)) ≤ 5 / 3
  have h : logMass (fun s => probe (s / u)) = logMass probe := by
    simpa only [inv_mul_eq_div] using logMass_dilate probe (inv_pos.mpr hu)
  rw [h]
  exact probe_logMass_le

def probeHeight (N : ℕ) (P : ℝ) : ℝ := min (1 / 100) (P / N)

theorem probeHeight_pos {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 0 < P) : 0 < probeHeight N P := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact lt_min (by norm_num) (div_pos hP hN0)

theorem probeHeight_le (N : ℕ) (P : ℝ) : probeHeight N P ≤ 1 / 100 := min_le_left _ _

theorem geometric_constant_bound {N : ℕ} (hN : 0 < N) {P : ℝ} (hP : 0 < P) :
    1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) ≤ 960 * (1 + P / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := probeHeight_pos hN hP
  have heq : 1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) =
      1 + 2 * Real.pi * (P / N) / probeHeight N P := by field_simp <;> ring
  rw [heq]
  let q := P / (N : ℝ)
  have hq : 0 < q := div_pos hP hN0
  change 1 + 2 * Real.pi * q / min (1 / 100) q ≤ 960 * (1 + q)
  by_cases hsmall : q ≤ 1 / 100
  · rw [min_eq_right hsmall, mul_div_cancel_right₀ _ hq.ne']
    nlinarith [Real.pi_le_four]
  · rw [min_eq_left (le_of_not_ge hsmall)]
    have hprod := mul_le_mul_of_nonneg_right Real.pi_le_four hq.le
    norm_num
    nlinarith only [hprod, hq]

def fixedVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    Lp ℂ 2 (quotientArea N) :=
  scaledCombinationL2 hN I a (scaledProbe (probeHeight N P)) (scaledProbe_continuous _)
    (probeHeight_pos hN hP) hP (fun s hs => scaledProbe_support (probeHeight_pos hN hP) hs) hn0 hnP

theorem fixedVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) :
    ‖fixedVector hN I a P hP hn0 hnP‖ ^ 2 ≤
      1600 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  unfold fixedVector
  have h := scaledCombinationL2_norm_sq_le hN I a (scaledProbe (probeHeight N P))
    (scaledProbe_continuous _) (probeHeight_pos hN hP) hP
    (fun s hs => scaledProbe_support (probeHeight_pos hN hP) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := probeHeight_pos hN hP
  have hK0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * probeHeight N P) := by positivity
  have hprod := (mul_le_mul_of_nonneg_left (scaledProbe_logMass_le (probeHeight_pos hN hP)) hK0).trans
    (mul_le_mul_of_nonneg_right (geometric_constant_bound hN hP) (by norm_num : (0 : ℝ) ≤ 5 / 3))
  have htotal := mul_le_mul_of_nonneg_right hprod
    (Finset.sum_nonneg (fun n (_ : n ∈ I) => sq_nonneg ‖a n‖))
  apply h.trans
  convert htotal using 1 <;> ring

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralProbe/Pairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set MaassPoincare PoincareBound
open scoped ComplexConjugate

def continuousSurfaceFunction {N : ℕ} (F : UpperHalfPlane → ℂ)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z) : CongruenceSurface N → ℂ :=
  Quotient.lift F (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    rw [← hg]
    exact hFi g y)

lemma continuousSurfaceFunction_memLp {N : ℕ} {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) :
    MemLp (continuousSurfaceFunction F hFi) 2 (quotientArea N) := by
  have hm : Measurable (continuousSurfaceFunction F hFi) := measurable_from_quotient.mpr hFc.measurable
  exact (memLp_map_measure_iff hm.aestronglyMeasurable measurable_quotient_mk''.aemeasurable).mpr hFl

def continuousSurfaceVector {N : ℕ} {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) : Lp ℂ 2 (quotientArea N) :=
  (continuousSurfaceFunction_memLp hFc hFi hFl).toLp (continuousSurfaceFunction F hFi)

theorem continuousSurfaceVector_inner_poincare {N : ℕ} (hN : 0 < N)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hFi : ∀ (g : effectiveGamma0 N) z, F (g • z) = F z)
    (hFl : MemLp F 2 (volume.restrict (congruenceDomain N))) (n : ℤ)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    inner ℂ (continuousSurfaceVector hFc hFi hFl) (poincareL2 hN n hφ hb hcut) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient F n y)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ u : CongruenceSurface N, seriesOnSurface N n φ u * conj (continuousSurfaceFunction F hFi u)
        ∂quotientArea N := by
      apply integral_congr_ae
      filter_upwards [(continuousSurfaceFunction_memLp hFc hFi hFl).coeFn_toLp,
        (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with u hu hv
      change (continuousSurfaceVector hFc hFi hFl) u = continuousSurfaceFunction F hFi u at hu
      change (poincareL2 hN n hφ hb hcut) u = seriesOnSurface N n φ u at hv
      rw [RCLike.inner_apply, hu, hv]
    _ = ∫ z in congruenceDomain N, series N n φ z * conj (F z) := by
      have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
      have hP := measurable_seriesOnSurface hN n hφ hb (fun y hy => (hcut y hy).1)
      have hF : Measurable (continuousSurfaceFunction F hFi) := measurable_from_quotient.mpr hFc.measurable
      have hm : Measurable (fun u => seriesOnSurface N n φ u * conj (continuousSurfaceFunction F hFi u)) :=
        hP.mul (Complex.continuous_conj.measurable.comp hF)
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = ∫ z in standardStrip, seed n φ z * conj (F z) :=
      (integrable_and_unfold_series_mul hN n hφ hb hcut (Complex.continuous_conj.comp hFc)
        (fun g z => congrArg conj (invariant_gamma_of_effective hFi g z))).2
    _ = _ := integral_seed_pairing_eq_height n hφ hb hcut hFc

theorem combinationL2_eq_sum {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ)
    (φ : ℤ → ℝ → ℂ) (hφ : ∀ n ∈ I, Continuous (φ n))
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ n ∈ I, ∀ y, φ n y ≠ 0 → b ≤ y ∧ y ≤ B) :
    combinationL2 hN I a φ hφ hb hcut =
      ∑ n : I, a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property) := by
  apply Lp.ext
  have hparts : ∀ᵐ u ∂quotientArea N, ∀ n : I,
      (poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u = seriesOnSurface N n (φ n) u :=
    ae_all_iff.mpr (fun n => (memLp_seriesOnSurface hN n (hφ n n.property) hb (hcut n n.property)).coeFn_toLp)
  have hsmul : ∀ᵐ u ∂quotientArea N, ∀ n : I,
      (a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u =
        a n • (poincareL2 hN n (hφ n n.property) hb (hcut n n.property)) u :=
    ae_all_iff.mpr (fun n => Lp.coeFn_smul _ _)
  filter_upwards [(memLp_surfaceCombination hN I a φ hφ hb hcut).coeFn_toLp,
    Lp.coeFn_fun_finsetSum Finset.univ (fun n : I => a n • poincareL2 hN n (hφ n n.property) hb (hcut n n.property)),
    hparts, hsmul] with u hu hv hp hs
  change (combinationL2 hN I a φ hφ hb hcut) u = surfaceCombination N I a φ u at hu
  rw [hu, hv]
  simp_rw [hs, hp, smul_eq_mul]
  exact (Finset.sum_attach I (fun n => a n * seriesOnSurface N n (φ n) u)).symm

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/SpectralKernel/LowerBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Real

def cutoff (u : ℝ) : ℝ := log (1 / (10 * u))

lemma cutoff_nonneg {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100) : 0 ≤ cutoff u := by
  apply log_nonneg
  apply (le_div_iff₀ (by positivity : 0 < 10 * u)).mpr
  nlinarith

lemma exp_four_lt_sixty : exp (4 : ℝ) < 60 := by
  have h : exp (1 : ℝ) < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
  calc
    exp (4 : ℝ) = exp (1 : ℝ) ^ 4 := by rw [← exp_nat_mul]; norm_num
    _ < (2.72 : ℝ) ^ 4 := by gcongr
    _ < 60 := by norm_num

lemma exp_order_log_ten_le_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    exp (r * log 10) ≤ 2 := by
  have hl : log (10 : ℝ) ≤ 4 * log 2 := by
    calc
      log (10 : ℝ) ≤ log ((2 : ℝ) ^ 4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := by rw [log_pow]; norm_num
  have hl' : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  calc
    exp (r * log 10) ≤ exp (log 2) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hl hr]
    _ = 2 := exp_log (by norm_num)

lemma exp_cutoff {u : ℝ} (hu : 0 < u) : exp (cutoff u) = 1 / (10 * u) :=
  exp_log (by positivity)

lemma exp_neg_cutoff {u : ℝ} (hu : 0 < u) : exp (-cutoff u) = 10 * u := by
  rw [exp_neg, exp_cutoff hu]
  field_simp

lemma argument_mul_cosh_le_four {u s t : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    2 * π * s * cosh t ≤ 4 := by
  have he : exp t ≤ 3 / (10 * u) := by
    calc
      exp t ≤ exp (cutoff u + 1) := exp_le_exp.mpr ht.2
      _ = 1 / (10 * u) * exp 1 := by rw [exp_add, exp_cutoff hu]
      _ ≤ 1 / (10 * u) * 3 := by gcongr; exact exp_one_lt_three.le
      _ = 3 / (10 * u) := by ring
  have he' : exp (-t) ≤ 10 * u := by
    calc
      exp (-t) ≤ exp (-cutoff u) := exp_le_exp.mpr (neg_le_neg ht.1)
      _ = 10 * u := exp_neg_cutoff hu
  have hc : cosh t ≤ (3 / (10 * u) + 10 * u) / 2 := by rw [cosh_eq]; linarith
  have hp : π ≤ 22 / 7 := by linarith [pi_lt_d4]
  have hs0 : 0 ≤ s := hu.le.trans hs.1
  have hx : 0 ≤ (3 / (10 * u) + 10 * u) / 2 := by positivity
  calc
    2 * π * s * cosh t ≤ 2 * (22 / 7) * (2 * u) * ((3 / (10 * u) + 10 * u) / 2) := by
      gcongr
      exact hs.2
    _ ≤ 4 := by
      field_simp
      nlinarith [sq_nonneg u]

lemma rpow_le_two_exp_cutoff {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) : u ^ (-r) ≤ 2 * exp (r * cutoff u) := by
  have hid : u ^ (-r) = exp (r * cutoff u) * exp (r * log 10) := by
    rw [rpow_def_of_pos hu, ← exp_add]
    congr 1
    unfold cutoff
    rw [log_div (by norm_num) (by positivity), log_one, log_mul (by norm_num) hu.ne']
    ring
  rw [hid]
  nlinarith [exp_order_log_ten_le_two hr hr', exp_pos (r * cutoff u)]

theorem integrand_lower_bound {r u s t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u))
    (ht : t ∈ Icc (cutoff u) (cutoff u + 1)) :
    u ^ (-r) / 250 ≤ integrand r (2 * π * s) t := by
  have he : (1 : ℝ) / 60 ≤ exp (-(2 * π * s) * cosh t) := by
    have h := argument_mul_cosh_le_four hu hu' hs ht
    have h' : exp (-4 : ℝ) ≤ exp (-(2 * π * s) * cosh t) := exp_le_exp.mpr (by linarith)
    have h60 : (1 : ℝ) / 60 ≤ exp (-4 : ℝ) := by
      rw [exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) exp_four_lt_sixty.le
    exact h60.trans h'
  have hc : u ^ (-r) / 4 ≤ cosh (r * t) := by
    have hx := rpow_le_two_exp_cutoff hr hr' hu
    have hx' : exp (r * cutoff u) ≤ exp (r * t) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1 hr)
    rw [cosh_eq]
    nlinarith [exp_pos (-(r * t))]
  have hp : 0 ≤ u ^ (-r) := rpow_nonneg hu.le _
  unfold integrand
  have hh := mul_le_mul he hc (by positivity : 0 ≤ u ^ (-r) / 4) (exp_pos _).le
  nlinarith

theorem truncated_integral_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤
      ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
  calc
    u ^ (-r) / 250 = ∫ _t in cutoff u..cutoff u + 1, u ^ (-r) / 250 := by simp
    _ ≤ ∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((continuous_integrand _ _).intervalIntegrable _ _)
      exact fun t ht ↦ integrand_lower_bound hr hr' hu hu' hs ht

theorem truncated_integral_le_K {r u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1 / 100)
    (hs : s ∈ Icc u (2 * u)) :
    (∫ t in cutoff u..cutoff u + 1, integrand r (2 * π * s) t) ≤ K r (2 * π * s) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set
    (integrable_integrand r (mul_pos (mul_pos (by norm_num) pi_pos) (hu.trans_le hs.1)))
    (.of_forall fun t ↦ integrand_nonneg _ _ t)
  exact .of_forall fun t ht ↦ (cutoff_nonneg hu hu').trans ht.1

theorem K_lower_bound {r u s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) (hs : s ∈ Icc u (2 * u)) :
    u ^ (-r) / 250 ≤ K r (2 * π * s) :=
  (truncated_integral_lower_bound hr hr' hu hu' hs).trans (truncated_integral_le_K hu hu' hs)

end
end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel/Average.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralKernel

noncomputable section

open MeasureTheory Set Real

def logAverage (r u : ℝ) : ℝ := ∫ s in u..2 * u, K r (2 * π * s) / (s * log 2)

lemma continuousOn_scaled_K (r : ℝ) {u : ℝ} (hu : 0 < u) :
    ContinuousOn (fun s ↦ K r (2 * π * s)) (Icc u (2 * u)) := by
  apply (continuousOn_K r (a := 2 * π * u) (mul_pos (mul_pos (by norm_num) pi_pos) hu)).comp
    (by fun_prop)
  intro s hs
  exact mul_le_mul_of_nonneg_left hs.1 (by positivity)

end
end Erdos287.SpectralKernel
end

-- Source: Erdos287/SpectralKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section

end

-- Source: Erdos287/SpectralProbe/Bessel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set

theorem probeR_support {s : ℝ} (hs : probeR s ≠ 0) : 1 ≤ s ∧ s ≤ 2 := by
  apply raw_support
  intro h
  exact hs (by simp only [probeR, h, zero_div])

theorem probeR_scaled_support {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : probeR (s / u) ≠ 0) :
    u ≤ s ∧ s ≤ 2 * u := by
  have hh := probeR_support hs
  exact ⟨by have h := (le_div_iff₀ hu).mp hh.1; linarith, (div_le_iff₀ hu).mp hh.2⟩

theorem integrable_probe_times {u : ℝ} (hu : 0 < u) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc u (2 * u))) :
    IntegrableOn (fun s => probeR (s / u) * F s / s) (Ioi (0 : ℝ)) := by
  have hp : Continuous (fun s => probeR (s / u)) :=
    (raw_contDiff.continuous.div_const mass).comp (continuous_id.div_const u)
  have hc : ContinuousOn (fun s => probeR (s / u) * F s / s) (Icc u (2 * u)) :=
    (hp.continuousOn.mul hF).div continuousOn_id (fun s hs => (hu.trans_le hs.1).ne')
  apply (hc.integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro s hs
  have hz : probeR (s / u) = 0 := by
    by_contra h
    exact hs.2 (probeR_scaled_support hu h)
  simp only [hz, zero_mul, zero_div]

def besselAverage (r u : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) / s

theorem integrable_besselAverage (r : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => probeR (s / u) * SpectralKernel.K r (2 * Real.pi * s) / s) (Ioi (0 : ℝ)) :=
  integrable_probe_times hu (SpectralKernel.continuousOn_scaled_K r hu)

theorem besselAverage_lower {r u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 7 / 64)
    (hu : 0 < u) (hu' : u ≤ 1 / 100) : u ^ (-r) / 250 ≤ besselAverage r u := by
  have hmass : (∫ s in Ioi (0 : ℝ), probeR (s / u) * (u ^ (-r) / 250) / s) = u ^ (-r) / 250 := by
    have heq (s : ℝ) : probeR (s / u) * (u ^ (-r) / 250) / s =
        (u ^ (-r) / 250) * (probeR (s / u) / s) := by ring
    simp_rw [heq]
    rw [integral_const_mul, scaledProbe_mass hu, mul_one]
  rw [← hmass]
  apply integral_mono_ae (integrable_probe_times hu continuousOn_const) (integrable_besselAverage r hu)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases hz : probeR (s / u) = 0
  · simp only [hz, zero_mul, zero_div, le_refl]
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (SpectralKernel.K_lower_bound hr hr' hu hu'
        (probeR_scaled_support hu hz)) (probeR_nonneg _)) hs.le

theorem weighted_besselAverage_lower {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ r / 250 ≤ besselAverage r (probeHeight N P) := by
  let u := probeHeight N P
  have hu : 0 < u := probeHeight_pos hN hP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hu1 : u ≤ 1 := (probeHeight_le N P).trans (by norm_num)
  have hone : (1 : ℝ) ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr (by simpa using hu1)
  have hprod := mul_le_mul_of_nonneg_left (min_le_right (1 / 100 : ℝ) (P / N))
    (div_pos hN0 hP).le
  have hcancel : ((N : ℝ) / P) * (P / N) = 1 := by field_simp
  rw [hcancel] at hprod
  have hratio : (N : ℝ) / P ≤ u⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu).mpr hprod
  have hpow := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left (1 : ℝ) ((N : ℝ) / P)))
    (max_le hone hratio) hr
  rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hpow
  exact (div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 250)).trans
    (besselAverage_lower hr hr' hu (probeHeight_le N P))

theorem besselAverage_pos {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) : 0 < besselAverage r (probeHeight N P) :=
  (div_pos (Real.rpow_pos_of_pos (probeHeight_pos hN hP) _) (by norm_num)).trans_le
    (besselAverage_lower hr hr' (probeHeight_pos hN hP) (probeHeight_le N P))

theorem weighted_besselAverage_square {N : ℕ} (hN : 0 < N) {P r : ℝ} (hP : 0 < P)
    (hr : 0 ≤ r) (hr' : r ≤ 7 / 64) :
    (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) ≤ 62500 * besselAverage r (probeHeight N P) ^ 2 := by
  have h := weighted_besselAverage_lower hN hP hr hr'
  have hm : (max (1 : ℝ) ((N : ℝ) / P)) ^ r ≤ 250 * besselAverage r (probeHeight N P) :=
    by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 250)).mp h
  have hs := pow_le_pow_left₀ (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hm 2
  have heq : (max (1 : ℝ) ((N : ℝ) / P)) ^ (2 * r) =
      ((max (1 : ℝ) ((N : ℝ) / P)) ^ r) ^ 2 := by
    rw [← Real.rpow_mul_natCast (le_trans zero_le_one (le_max_left _ _))]
    congr 1
    push_cast
    ring
  rw [heq]
  nlinarith only [hs]

end

end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/Chirped.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped Topology

def multiplicativePhase (t s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log s : ℂ))

lemma norm_multiplicativePhase (t s : ℝ) : ‖multiplicativePhase t s‖ = 1 := by
  simp [multiplicativePhase, Complex.norm_exp]

def chirpedProbe (t u s : ℝ) : ℂ := scaledProbe u s * multiplicativePhase t (s / u)

lemma norm_chirpedProbe (t u s : ℝ) : ‖chirpedProbe t u s‖ = ‖scaledProbe u s‖ := by
  rw [chirpedProbe, norm_mul, norm_multiplicativePhase, mul_one]

lemma chirpedProbe_support (t : ℝ) {u : ℝ} (hu : 0 < u) {s : ℝ} (hs : chirpedProbe t u s ≠ 0) :
    u ≤ s ∧ s ≤ 2 * u :=
  scaledProbe_support hu (left_ne_zero_of_mul hs)

lemma chirpedProbe_continuous (t : ℝ) {u : ℝ} (hu : 0 < u) : Continuous (chirpedProbe t u) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : u ≤ s
  · have hs0 : 0 < s / u := div_pos (hu.trans_le hs) hu
    have hlog : ContinuousAt (fun s : ℝ => Real.log (s / u)) s :=
      (continuous_id.div_const u).continuousAt.log hs0.ne'
    have hphase : ContinuousAt (fun s : ℝ => multiplicativePhase t (s / u)) s := by
      unfold multiplicativePhase
      exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hlog)).cexp
    exact (scaledProbe_continuous u).continuousAt.mul hphase
  · have hsu : s < u := lt_of_not_ge hs
    have heq : chirpedProbe t u =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hsu] with x hx
      have hz : scaledProbe u x = 0 := by
        by_contra hn
        exact (not_le_of_gt hx) (scaledProbe_support hu hn).1
      simp only [chirpedProbe, hz, zero_mul, Pi.zero_apply]
    exact continuousAt_const.congr_of_eventuallyEq heq

lemma chirpedProbe_logMass_le (t : ℝ) {u : ℝ} (hu : 0 < u) : logMass (chirpedProbe t u) ≤ 5 / 3 := by
  unfold logMass
  simp_rw [norm_chirpedProbe]
  exact scaledProbe_logMass_le hu

def chirpedVector {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ) (hP : 0 < P)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    Lp ℂ 2 (quotientArea N) :=
  scaledCombinationL2 hN I a (chirpedProbe t (1 / 1000)) (chirpedProbe_continuous t (by norm_num))
    (by norm_num) hP (fun s hs => chirpedProbe_support t (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP

theorem chirpedVector_norm_sq_le {N : ℕ} (hN : 0 < N) (I : Finset ℤ) (a : ℤ → ℂ) (P : ℝ)
    (hP : 0 < P) (hn0 : ∀ n ∈ I, n ≠ 0) (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P) (t : ℝ) :
    ‖chirpedVector hN I a P hP hn0 hnP t‖ ^ 2 ≤
      14000 * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h := scaledCombinationL2_norm_sq_le hN I a (chirpedProbe t (1 / 1000))
    (chirpedProbe_continuous t (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 1000) hP
    (fun s hs => chirpedProbe_support t (by norm_num : (0 : ℝ) < 1 / 1000) hs) hn0 hnP
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK0 : 0 ≤ 1 + 2 * Real.pi * P / ((N : ℝ) * (1 / 1000)) := by positivity
  have hprod := mul_le_mul_of_nonneg_left (chirpedProbe_logMass_le t (by norm_num : (0 : ℝ) < 1 / 1000)) hK0
  have hconst : (1 + 2 * Real.pi * P / ((N : ℝ) * (1 / 1000))) * (5 / 3) ≤ 14000 * (1 + P / N) := by
    have hpi := mul_le_mul_of_nonneg_right Real.pi_le_four (div_pos hP hN0).le
    have heq : 2 * Real.pi * P / ((N : ℝ) * (1 / 1000)) = 2000 * Real.pi * (P / N) := by field_simp; ring
    rw [heq]
    nlinarith [div_pos hP hN0]
  exact h.trans (mul_le_mul_of_nonneg_right (hprod.trans hconst)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/CuspNormalizer/Cusp.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups OnePoint

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/CuspNormalizer/Width.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.CuspNormalizer

open scoped MatrixGroups

def translation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

namespace Data

variable {u v : ℕ}

end Data

end Erdos287.CuspNormalizer
end
end

-- Source: Erdos287/CuspNormalizer.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin

end

-- Source: Erdos287/SpectralGap/CongruenceTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped Pointwise ENNReal

noncomputable section

def congruenceCosetRightMul (N : ℕ) (g : effectiveModular) : CongruenceCoset N ≃ CongruenceCoset N where
  toFun := Quotient.map (fun a => a * g) (fun a b hab => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using QuotientGroup.rightRel_apply.mp hab)
  invFun := Quotient.map (fun a => a * g⁻¹) (fun a b hab => by
    apply QuotientGroup.rightRel_apply.mpr
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using QuotientGroup.rightRel_apply.mp hab)
  left_inv q := by
    induction q using Quotient.inductionOn with | h a =>
      change congruenceClass (a * g * g⁻¹) = congruenceClass a
      rw [mul_inv_cancel_right]
  right_inv q := by
    induction q using Quotient.inductionOn with | h a =>
      change congruenceClass (a * g⁻¹ * g) = congruenceClass a
      rw [inv_mul_cancel_right]

lemma invariant_value_of_congruenceClass_eq {N : ℕ} {F : UpperHalfPlane → ℝ≥0∞}
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    {a b : effectiveModular} (he : congruenceClass (N := N) a = congruenceClass b) (z : UpperHalfPlane) :
    F (a • z) = F (b • z) := by
  have hm : b * a⁻¹ ∈ effectiveGamma0 N := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  have hh := hinv ⟨b * a⁻¹, hm⟩ (a • z)
  simpa only [Subgroup.mk_smul, mul_smul, inv_smul_smul] using hh.symm

def congruenceTrace (N : ℕ) (F : UpperHalfPlane → ℝ≥0∞) (z : UpperHalfPlane) : ℝ≥0∞ :=
  ∑' q : CongruenceCoset N, F (q.out • z)

theorem congruenceTrace_invariant {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞)
    (hinv : ∀ (h : effectiveGamma0 N) z, F (h • z) = F z)
    (g : effectiveModular) (z : UpperHalfPlane) : congruenceTrace N F (g • z) = congruenceTrace N F z := by
  have hterm (q : CongruenceCoset N) :
      F (q.out • (g • z)) = F ((congruenceCosetRightMul N g q).out • z) := by
    rw [← mul_smul]
    apply invariant_value_of_congruenceClass_eq hinv
    calc
      congruenceClass (q.out * g) = congruenceCosetRightMul N g (congruenceClass q.out) := rfl
      _ = congruenceCosetRightMul N g q := congrArg _ (Quotient.out_eq q)
      _ = congruenceClass (congruenceCosetRightMul N g q).out := (Quotient.out_eq _).symm
  unfold congruenceTrace
  simp_rw [hterm]
  exact (congruenceCosetRightMul N g).tsum_eq (fun q => F (q.out • z))

theorem congruenceTrace_measurable {N : ℕ} {F : UpperHalfPlane → ℝ≥0∞} (hF : Measurable F) :
    Measurable (congruenceTrace N F) :=
  Measurable.tsum (fun q => hF.comp (measurable_const_smul q.out))

lemma congruenceDomain_cells_pairwise (N : ℕ) :
    Pairwise (fun p q : CongruenceCoset N => Disjoint (p.out • ModularGroup.fdo) (q.out • ModularGroup.fdo)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  change q.out • y = p.out • x at he
  have hact : (q.out⁻¹ * p.out) • x = y := by
    rw [mul_smul, ← he, inv_smul_smul]
  have hg := effective_fdo_unique (q.out⁻¹ * p.out) x hx (by rw [hact]; exact hy)
  have hpqout : p.out = q.out := by
    have hh := congrArg (q.out * ·) hg
    simpa only [mul_assoc, mul_inv_cancel_left, mul_one] using hh
  apply hpq
  calc
    p = congruenceClass p.out := (Quotient.out_eq p).symm
    _ = congruenceClass q.out := congrArg congruenceClass hpqout
    _ = q := Quotient.out_eq q

theorem lintegral_congruenceTrace {N : ℕ} (F : UpperHalfPlane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in ModularGroup.fdo, congruenceTrace N F z) =
      ∫⁻ z in congruenceDomain N, F z := by
  unfold congruenceTrace
  have hm (q : CongruenceCoset N) : AEMeasurable (fun z : UpperHalfPlane => F (q.out • z))
      (volume.restrict ModularGroup.fdo) := (hF.comp (measurable_const_smul q.out)).aemeasurable
  rw [lintegral_tsum hm]
  calc
    _ = ∑' q : CongruenceCoset N, ∫⁻ z in q.out • ModularGroup.fdo, F z := by
      apply tsum_congr
      intro q
      have hh := (effective_measurePreserving q.out).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) F ModularGroup.fdo
      rwa [Set.image_smul] at hh
    _ = _ := (lintegral_iUnion (fun q : CongruenceCoset N => (ModularGroup.isOpen_fdo.smul q.out).measurableSet)
      (congruenceDomain_cells_pairwise N) F).symm

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/RectangleCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def rectangle (J Y : Set ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ J ∧ z.im ∈ Y}

lemma measurableSet_rectangle {J Y : Set ℝ} (hJ : MeasurableSet J) (hY : MeasurableSet Y) :
    MeasurableSet (rectangle J Y) :=
  (UpperHalfPlane.continuous_re.measurable hJ).inter
    (UpperHalfPlane.continuous_im.measurable hY)

def planarAreaIntegrand (f : UpperHalfPlane → E) (w : ℂ) : E :=
  (1 / w.im ^ 2 : ℝ) • f (UpperHalfPlane.ofComplex w)

def productAreaIntegrand (f : UpperHalfPlane → E) (p : ℝ × ℝ) : E :=
  planarAreaIntegrand f (Complex.measurableEquivRealProd.symm p)

lemma planarAreaIntegrand_coe (f : UpperHalfPlane → E) (z : UpperHalfPlane) :
    planarAreaIntegrand f z = hyperbolicDensity z • f z := by
  rw [planarAreaIntegrand, UpperHalfPlane.ofComplex_apply, NNReal.smul_def,
    hyperbolicDensity_coe, UpperHalfPlane.coe_im]

lemma integral_hyperbolic_eq_planar (f : UpperHalfPlane → E) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    (∫ z in D, f z) = ∫ w in ((↑) : UpperHalfPlane → ℂ) '' D, planarAreaIntegrand f w := by
  rw [UpperHalfPlane.volume_def]
  change (∫ z in D, f z ∂(volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))) = _
  rw [setIntegral_withDensity_eq_setIntegral_smul measurable_hyperbolicDensity f hD]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      planarAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) :=
    funext (fun z => (planarAreaIntegrand_coe f z).symm)
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integral_comp UpperHalfPlane.measurableEmbedding_coe _

lemma integrable_hyperbolic_iff_planar (f : UpperHalfPlane → E) (D : Set UpperHalfPlane)
    (hD : MeasurableSet D) :
    IntegrableOn f D ↔ IntegrableOn (planarAreaIntegrand f) (((↑) : UpperHalfPlane → ℂ) '' D) := by
  change Integrable f (volume.restrict D) ↔
    Integrable (planarAreaIntegrand f) (volume.restrict (UpperHalfPlane.coe '' D))
  rw [UpperHalfPlane.volume_def]
  change Integrable f (((volume.comap UpperHalfPlane.coe).withDensity
    (fun z => (hyperbolicDensity z : ℝ≥0∞))).restrict D) ↔ _
  rw [restrict_withDensity hD, integrable_withDensity_iff_integrable_smul measurable_hyperbolicDensity]
  have he : (fun z : UpperHalfPlane => hyperbolicDensity z • f z) =
      planarAreaIntegrand f ∘ ((↑) : UpperHalfPlane → ℂ) :=
    funext (fun z => (planarAreaIntegrand_coe f z).symm)
  rw [he]
  exact (coe_restrict_base_measurePreserving D).integrable_comp_emb UpperHalfPlane.measurableEmbedding_coe

lemma coe_rectangle {J Y : Set ℝ} (hY : Y ⊆ Ioi (0 : ℝ)) :
    ((↑) : UpperHalfPlane → ℂ) '' rectangle J Y =
      Complex.measurableEquivRealProd ⁻¹' (J ×ˢ Y) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨⟨w, hY hw.2⟩, hw, rfl⟩

lemma integrable_rectangle_iff_product {J Y : Set ℝ} (hJ : MeasurableSet J)
    (hY : MeasurableSet Y) (hYpos : Y ⊆ Ioi (0 : ℝ)) (f : UpperHalfPlane → E) :
    IntegrableOn f (rectangle J Y) ↔
      Integrable (productAreaIntegrand f) ((volume.restrict J).prod (volume.restrict Y)) := by
  rw [integrable_hyperbolic_iff_planar f _ (measurableSet_rectangle hJ hY), coe_rectangle hYpos]
  have he : productAreaIntegrand f ∘ Complex.measurableEquivRealProd = planarAreaIntegrand f := by
    funext w
    simp only [productAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  have hh := Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding (s := J ×ˢ Y) (f := productAreaIntegrand f)
  simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hh

lemma integral_rectangle_eq_product {J Y : Set ℝ} (hJ : MeasurableSet J)
    (hY : MeasurableSet Y) (hYpos : Y ⊆ Ioi (0 : ℝ)) (f : UpperHalfPlane → E) :
    (∫ z in rectangle J Y, f z) =
      ∫ p : ℝ × ℝ, productAreaIntegrand f p ∂(volume.restrict J).prod (volume.restrict Y) := by
  rw [integral_hyperbolic_eq_planar f _ (measurableSet_rectangle hJ hY), coe_rectangle hYpos]
  have he : productAreaIntegrand f ∘ Complex.measurableEquivRealProd = planarAreaIntegrand f := by
    funext w
    simp only [productAreaIntegrand, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [← he]
  simp only [Function.comp_apply]
  rw [Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding]
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/TauCetiPort/Hecke/FourierIntegral.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

open MeasureTheory MaassPoincare

noncomputable section

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/HolomorphicPoincare/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Complex
open scoped MatrixGroups ModularForm

def seed (n : ℕ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * (z : ℂ))

lemma seed_eq_maass (n : ℕ) (z : UpperHalfPlane) :
    seed n z = MaassPoincare.seed n
      (fun y => (Real.exp (-2 * Real.pi * n * y) : ℂ)) z := by
  unfold seed MaassPoincare.seed
  dsimp only
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring_nf
  simp

lemma norm_seed (n : ℕ) (z : UpperHalfPlane) :
    ‖seed n z‖ = Real.exp (-2 * Real.pi * n * z.im) := by
  rw [seed_eq_maass, MaassPoincare.norm_seed, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_seed_le_one (n : ℕ) (z : UpperHalfPlane) : ‖seed n z‖ ≤ 1 := by
  rw [norm_seed, Real.exp_le_one_iff]
  have := Real.pi_pos
  have := z.im_pos
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)) z.im_pos.le]

lemma seed_eq_of_cosetRow_eq (n : ℕ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) (z : UpperHalfPlane) :
    seed n (g • z) = seed n (h • z) := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_eq_of_cosetRow_eq n _ he z

lemma denom_even_pow_eq_cosetRow (w : ℕ) (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    denom g z ^ (2 * w) =
      ((cosetRow g).1 * (z : ℂ) + (cosetRow g).2) ^ (2 * w) := by
  classical
  unfold cosetRow positiveRepresentative
  split_ifs
  · rfl
  · simp only [CuspMultiplicity.modularBottomRow, Int.cast_neg]
    have he : (-(g 1 0 : ℂ) * (z : ℂ) + -(g 1 1 : ℂ)) = -denom g z := by
      change -(g 1 0 : ℂ) * (z : ℂ) + -(g 1 1 : ℂ) = -((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ))
      ring
    rw [he, Even.neg_pow (even_two_mul w)]

lemma slash_seed_eq_of_cosetRow_eq (w n : ℕ) {g h : SL(2, ℤ)}
    (he : cosetRow g = cosetRow h) :
    seed n ∣[((2 * w : ℕ) : ℤ)] g = seed n ∣[((2 * w : ℕ) : ℤ)] h := by
  funext z
  simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast]
  rw [seed_eq_of_cosetRow_eq n he, denom_even_pow_eq_cosetRow,
    denom_even_pow_eq_cosetRow, he]

def term {N : ℕ} (w n : ℕ) (q : CuspCoset N) : UpperHalfPlane → ℂ :=
  Quotient.lift (fun g : CongruenceSubgroup.Gamma0 N => seed n ∣[((2 * w : ℕ) : ℤ)] g.val)
    (fun _ _ he => slash_seed_eq_of_cosetRow_eq w n he) q

@[simp] lemma term_mk {N : ℕ} (w n : ℕ) (g : CongruenceSubgroup.Gamma0 N) :
    term w n (mkCoset g) = seed n ∣[((2 * w : ℕ) : ℤ)] g.val := rfl

lemma term_slash {N : ℕ} (w n : ℕ) (a : CongruenceSubgroup.Gamma0 N)
    (q : CuspCoset N) :
    term w n q ∣[((2 * w : ℕ) : ℤ)] a.val = term w n (rightEquiv a q) := by
  induction q using Quotient.inductionOn with | h g =>
    change (seed n ∣[((2 * w : ℕ) : ℤ)] g.val) ∣[((2 * w : ℕ) : ℤ)] a.val =
      seed n ∣[((2 * w : ℕ) : ℤ)] (g.val * a.val)
    exact (SlashAction.slash_mul _ _ _ _).symm

def series (N w n : ℕ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, term w n q z

lemma series_slash_invariant {N : ℕ} (w n : ℕ) (a : CongruenceSubgroup.Gamma0 N) :
    series N w n ∣[((2 * w : ℕ) : ℤ)] a.val = series N w n := by
  funext z
  simp only [ModularForm.SL_slash_apply, series, ← tsum_mul_right]
  have hterm (q : CuspCoset N) :
      term w n q (a.val • z) * denom a.val z ^ (-(2 * w : ℕ) : ℤ) =
        term w n (rightEquiv a q) z := by
    simpa only [ModularForm.SL_slash_apply] using congrFun (term_slash w n a q) z
  simp_rw [hterm]
  exact (rightEquiv a).tsum_eq (fun q : CuspCoset N => term w n q z)

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/Convergence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare EisensteinSeries Set
open scoped MatrixGroups ModularForm

def rowVector {N : ℕ} (q : CuspCoset N) : Fin 2 → ℤ := ![(row q).1, (row q).2]

lemma rowVector_injective {N : ℕ} : Function.Injective (rowVector (N := N)) := by
  intro q r he
  apply row_injective
  exact Prod.ext (congrFun he 0) (congrFun he 1)

lemma norm_term_le_eisSummand {N : ℕ} (w n : ℕ) (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖term w n q z‖ ≤ ‖eisSummand (2 * w : ℕ) (rowVector q) z‖ := by
  induction q using Quotient.inductionOn with | h g =>
    change ‖(seed n ∣[((2 * w : ℕ) : ℤ)] g.val) z‖ ≤ _
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast]
    rw [denom_even_pow_eq_cosetRow]
    simp only [eisSummand, rowVector, row_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_natCast, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_seed_le_one n _)

theorem summable_norm_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => ‖term w n q z‖) := by
  have hk : (3 : ℤ) ≤ (2 * w : ℕ) := by omega
  have hh := (summable_norm_eisSummand hk z).comp_injective (rowVector_injective (N := N))
  exact hh.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_term_le_eisSummand w n q z)

theorem summable_term {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) (z : UpperHalfPlane) :
    Summable (fun q : CuspCoset N => term w n q z) :=
  (summable_norm_term hw n z).of_norm

lemma norm_term_le_verticalStrip {N : ℕ} (w n : ℕ) (q : CuspCoset N)
    {A B : ℝ} (hB : 0 < B) {z : UpperHalfPlane} (hz : z ∈ verticalStrip A B) :
    ‖term w n q z‖ ≤
      r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * w : ℕ) : ℝ) * ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ) := by
  apply (norm_term_le_eisSummand w n q z).trans
  simpa only [eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
    Int.cast_natCast] using
      summand_bound_of_mem_verticalStrip (by positivity : (0 : ℝ) ≤ (2 * w : ℕ))
        (rowVector q) hB hz

theorem series_tendstoLocallyUniformly {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    TendstoLocallyUniformly
      (fun s : Finset (CuspCoset N) => fun z => ∑ q ∈ s, term w n q z)
      (series N w n) Filter.atTop := by
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hs : Summable (fun q : CuspCoset N => ‖rowVector q‖ ^ (-(2 * w : ℕ) : ℝ)) := by
    exact (summable_one_div_norm_rpow hk).comp_injective rowVector_injective
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hKAB⟩ := subset_verticalStrip_of_isCompact hK
  exact (tendstoUniformlyOn_tsum
    (hu := hs.mul_left (r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * w : ℕ) : ℝ)))
    (fun q z hz => norm_term_le_verticalStrip w n q hB hz)).mono hKAB

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/Holomorphic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Set Filter
open scoped MatrixGroups ModularForm Manifold

lemma seed_mdifferentiable (n : ℕ) : MDiff (seed n) := by
  have hf : Differentiable ℂ (fun z : ℂ =>
      Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I) * z)) := by fun_prop
  exact hf.mdifferentiable.comp mdifferentiable_coe

lemma term_mdifferentiable {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    MDiff (term w n q) := by
  induction q using Quotient.inductionOn with | h g =>
    exact (seed_mdifferentiable n).slash ((2 * w : ℕ) : ℤ) g.val

lemma series_tendstoLocallyUniformlyOn {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (CuspCoset N) => ↑ₕ(fun z => ∑ q ∈ s, term w n q z))
      (↑ₕ(series N w n)) Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
    (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact series_tendstoLocallyUniformly hw n
  · exact fun _ _ => Set.mem_univ _

theorem series_mdifferentiable {N w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    MDiff (series N w n) := by
  rw [mdifferentiable_iff]
  apply (series_tendstoLocallyUniformlyOn hw n).differentiableOn _ isOpen_upperHalfPlaneSet
  apply Eventually.of_forall
  intro s
  apply DifferentiableOn.fun_sum
  intro q hq
  exact mdifferentiable_iff.mp (term_mdifferentiable w n q)

def slashInvariantForm (N w n : ℕ) :
    SlashInvariantForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) (2 * w : ℕ) where
  toFun := series N w n
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact series_slash_invariant w n ⟨g, hg⟩

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/CuspDecay.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set Matrix EisensteinSeries
open scoped MatrixGroups ModularForm Topology

lemma seed_isZeroAtImInfty {n : ℕ} (hn : 0 < n) : IsZeroAtImInfty (seed n) := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_seed]
  have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
  simpa only [neg_mul, Function.comp_def, atImInfty] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_comap.const_mul_atTop hc)

lemma denom_norm_tendsto_atTop (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) :
    Tendsto (fun z : UpperHalfPlane => ‖denom g z‖) atImInfty atTop := by
  have hh : Tendsto (fun z : UpperHalfPlane => |(g 1 0 : ℝ)| * z.im) atImInfty atTop :=
    tendsto_comap.const_mul_atTop (abs_pos.mpr (by exact_mod_cast hc))
  apply tendsto_atTop_mono _ hh
  intro z
  have he : |(denom g z).im| = |(g 1 0 : ℝ)| * z.im := by
    rw [ModularGroup.denom_apply]
    simp [Complex.mul_im, abs_mul, abs_of_pos z.im_pos]
  rw [← he]
  exact Complex.abs_im_le_norm _

lemma slash_seed_isZeroAtImInfty {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (g : SL(2, ℤ)) :
    IsZeroAtImInfty (seed n ∣[((2 * w : ℕ) : ℤ)] g) := by
  by_cases hc : g 1 0 = 0
  · exact (seed_isZeroAtImInfty hn).slash _ (by change ((g 1 0 : ℤ) : ℝ) = 0; exact_mod_cast hc)
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have hh := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : 2 * w ≠ 0)).comp (denom_norm_tendsto_atTop g hc))
  apply squeeze_zero (fun _ => norm_nonneg _) _ hh
  intro z
  have hzn : ∀ (x : ℂ) (k : ℤ), x ^ (-k) = (x ^ k)⁻¹ := fun x k => zpow_neg x k
  simp only [ModularForm.SL_slash_apply, hzn, zpow_natCast, norm_mul, norm_inv, norm_pow]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
    (norm_seed_le_one n _)

def matrix {N : ℕ} (q : CuspCoset N) : CongruenceSubgroup.Gamma0 N :=
  matrixOfRow (primitiveRowEquiv N q)

lemma matrix_bottomRow {N : ℕ} (q : CuspCoset N) :
    CuspMultiplicity.modularBottomRow (matrix q).val = row q :=
  matrixOfRow_bottomRow _

lemma term_eq_slash_matrix {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    term w n q = seed n ∣[((2 * w : ℕ) : ℤ)] (matrix q).val := by
  have he : mkCoset (matrix q) = q := (primitiveRowEquiv N).left_inv q
  calc
    _ = term w n (mkCoset (matrix q)) := congrArg (term w n) he.symm
    _ = _ := rfl

def translatedRowVector {N : ℕ} (a : SL(2, ℤ)) (q : CuspCoset N) : Fin 2 → ℤ :=
  rowVector q ᵥ* a.val

lemma translatedRowVector_injective {N : ℕ} (a : SL(2, ℤ)) :
    Function.Injective (translatedRowVector (N := N) a) := by
  intro q r he
  apply rowVector_injective
  have hh := congrArg (fun v => v ᵥ* a⁻¹.val) he
  simpa only [translatedRowVector, vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, vecMul_one] using hh

lemma translatedRowVector_eq {N : ℕ} (a : SL(2, ℤ)) (q : CuspCoset N) :
    translatedRowVector a q = fun j => ((matrix q).val * a) 1 j := by
  have hf := congrArg Prod.fst (matrix_bottomRow q)
  have hs := congrArg Prod.snd (matrix_bottomRow q)
  funext j
  simp only [translatedRowVector, rowVector, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply]
  change (row q).1 * a 0 j + (row q).2 * a 1 j = _
  change (matrix q).val 1 0 = (row q).1 at hf
  change (matrix q).val 1 1 = (row q).2 at hs
  rw [← hf, ← hs]

lemma norm_term_slash_le_eisSummand {N : ℕ} (w n : ℕ) (a : SL(2, ℤ))
    (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖(term w n q ∣[((2 * w : ℕ) : ℤ)] a) z‖ ≤
      ‖eisSummand (2 * w : ℕ) (translatedRowVector a q) z‖ := by
  rw [term_eq_slash_matrix, ← SlashAction.slash_mul, translatedRowVector_eq]
  have hzn : ∀ (x : ℂ) (k : ℤ), x ^ (-k) = (x ^ k)⁻¹ := fun x k => zpow_neg x k
  simp only [ModularForm.SL_slash_apply, eisSummand, hzn, zpow_natCast, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_seed_le_one n _)

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/CuspForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set Matrix EisensteinSeries
open scoped MatrixGroups ModularForm Topology

lemma series_slash_eq_tsum {N : ℕ} (w n : ℕ) (a : SL(2, ℤ)) (z : UpperHalfPlane) :
    (series N w n ∣[((2 * w : ℕ) : ℤ)] a) z =
      ∑' q : CuspCoset N, (term w n q ∣[((2 * w : ℕ) : ℤ)] a) z := by
  simp only [ModularForm.SL_slash_apply, series, ← tsum_mul_right]

def principalTranslatedForm (N w n : ℕ) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) (2 * w : ℕ) where
  toFun := series N w n ∣[((2 * w : ℕ) : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change (series N w n ∣[((2 * w : ℕ) : ℤ)] a) ∣[((2 * w : ℕ) : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun f => f ∣[((2 * w : ℕ) : ℤ)] a)
      (series_slash_invariant w n ⟨a * g * a⁻¹, hlevel⟩)

lemma series_slash_tendsto_verticalStrip {N w n : ℕ} (hw : 2 ≤ w) (hn : 0 < n)
    (a : SL(2, ℤ)) (A : ℝ) :
    Tendsto (series N w n ∣[((2 * w : ℕ) : ℤ)] a)
      (atImInfty ⊓ 𝓟 (verticalStrip A 2)) (𝓝 0) := by
  let majorant : CuspCoset N → ℝ := fun q =>
    r ⟨⟨A, 2⟩, by norm_num⟩ ^ (-(2 * w : ℕ) : ℝ) *
      ‖translatedRowVector a q‖ ^ (-(2 * w : ℕ) : ℝ)
  have hk : (2 : ℝ) < (2 * w : ℕ) := by exact_mod_cast (by omega : 2 < 2 * w)
  have hsum : Summable majorant :=
    ((summable_one_div_norm_rpow hk).comp_injective
      (translatedRowVector_injective (N := N) a)).mul_left _
  have hlim (q : CuspCoset N) :
      Tendsto (fun z => (term w n q ∣[((2 * w : ℕ) : ℤ)] a) z)
        (atImInfty ⊓ 𝓟 (verticalStrip A 2)) (𝓝 (0 : ℂ)) := by
    rw [term_eq_slash_matrix, ← SlashAction.slash_mul]
    exact (slash_seed_isZeroAtImInfty (by omega) hn _).mono_left inf_le_left
  have hbound : ∀ᶠ z in atImInfty ⊓ 𝓟 (verticalStrip A 2),
      ∀ q : CuspCoset N, ‖(term w n q ∣[((2 * w : ℕ) : ℤ)] a) z‖ ≤ majorant q := by
    apply Filter.mem_inf_of_right
    rw [Filter.mem_principal]
    intro z hz q
    apply (norm_term_slash_le_eisSummand w n a q z).trans
    simpa only [majorant, eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg,
      Int.cast_natCast] using
      summand_bound_of_mem_verticalStrip (by positivity : (0 : ℝ) ≤ (2 * w : ℕ))
        (translatedRowVector a q) (by norm_num : (0 : ℝ) < 2) hz
  have hh := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  simpa only [tsum_zero, ← series_slash_eq_tsum] using hh

theorem series_slash_isZeroAtImInfty {N w n : ℕ} (hN : 0 < N) (hw : 2 ≤ w)
    (hn : 0 < n) (a : SL(2, ℤ)) :
    IsZeroAtImInfty (series N w n ∣[((2 * w : ℕ) : ℤ)] a) := by
  have hh := series_slash_tendsto_verticalStrip (N := N) hw hn a (N : ℝ)
  rw [Metric.tendsto_nhds] at hh
  rw [IsZeroAtImInfty, ZeroAtFilter, Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_inf_principal.mp (hh ε hε)
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hev
  apply (atImInfty_mem _).mpr
  refine ⟨max B 2, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ModularGroup_T_zpow_mem_verticalStrip z hN
  have him : (ModularGroup.T ^ ((N : ℤ) * m) • z).im = z.im := by
    rw [modular_T_zpow_smul, vadd_im]
  have hBm : B ≤ (ModularGroup.T ^ ((N : ℤ) * m) • z).im := by
    rw [him]
    exact (le_max_left B 2).trans hz
  have hmem : ModularGroup.T ^ ((N : ℤ) * m) • z ∈ verticalStrip (N : ℝ) 2 :=
    ⟨hm.1, by rw [him]; exact (le_max_right B 2).trans hz⟩
  have hvalue := hB _ hBm hmem
  have hperiod := SlashInvariantForm.T_zpow_width_invariant N ((2 * w : ℕ) : ℤ) m
    (principalTranslatedForm N w n a) z
  change (series N w n ∣[((2 * w : ℕ) : ℤ)] a)
    (ModularGroup.T ^ ((N : ℤ) * m) • z) = _ at hperiod
  rwa [hperiod] at hvalue

def cuspForm {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n) :
    HolomorphicSieve.Forms N (2 * w) where
  __ := slashInvariantForm N w n
  holo' := series_mdifferentiable hw n
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun a _ => series_slash_isZeroAtImInfty (NeZero.pos N) hw hn a

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianRegularization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter
open scoped MatrixGroups ModularForm Topology

lemma height_smul {N : ℕ} (a : CongruenceSubgroup.Gamma0 N) (q : CuspCoset N)
    (z : UpperHalfPlane) : height q (a.val • z) = height (rightEquiv a q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change height (mkCoset g) (a.val • z) = height (rightEquiv a (mkCoset g)) z
    simp only [height_mk, rightEquiv_mk, Subgroup.coe_mul, mul_smul]

lemma height_pos {N : ℕ} (q : CuspCoset N) (z : UpperHalfPlane) : 0 < height q z := by
  induction q using Quotient.inductionOn with | h g =>
    change 0 < height (mkCoset g) z
    rw [height_mk]
    exact (g.val • z).im_pos

lemma height_continuous {N : ℕ} (q : CuspCoset N) : Continuous (height q) := by
  induction q using Quotient.inductionOn with | h g =>
    change Continuous (height (mkCoset g))
    have he : height (mkCoset g) = fun z => (g.val • z).im := funext (height_mk g)
    rw [he]
    change Continuous (fun z : UpperHalfPlane => ((g.val : GL (Fin 2) ℝ) • z).im)
    exact continuous_im.comp (continuous_const_smul _)

lemma exp_neg_div_le {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    Real.exp (-ε / h) ≤ h / ε := by
  have ht : ε / h ≤ Real.exp (ε / h) := by linarith [Real.add_one_le_exp (ε / h)]
  have hi := one_div_le_one_div_of_le (div_pos hε hh) ht
  simpa only [Real.exp_neg, one_div, neg_div, inv_div] using hi

def gaussianTerm {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) (z : UpperHalfPlane) : ℂ :=
  term 1 n q z * (Real.exp (-ε / height q z) : ℂ)

lemma gaussianTerm_slash {N : ℕ} (n : ℕ) (ε : ℝ) (a : CongruenceSubgroup.Gamma0 N)
    (q : CuspCoset N) :
    gaussianTerm n ε q ∣[(2 : ℤ)] a.val = gaussianTerm n ε (rightEquiv a q) := by
  funext z
  have hh := congrFun (term_slash 1 n a q) z
  simp only [Nat.reduceMul, Nat.cast_ofNat, ModularForm.SL_slash_apply] at hh
  simp only [ModularForm.SL_slash_apply, gaussianTerm, height_smul]
  calc
    _ = (term 1 n q (a.val • z) * denom a.val z ^ (-(2 : ℤ))) *
        (Real.exp (-ε / height (rightEquiv a q) z) : ℂ) := by ring
    _ = _ := by rw [hh]

lemma norm_gaussianTerm_le_weightFour {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    ‖gaussianTerm n ε q z‖ ≤ (z.im / ε) * ‖term 2 n q z‖ := by
  rw [gaussianTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (exp_neg_div_le hε (height_pos q z))
    (norm_nonneg (term 1 n q z))
  apply hh.trans_eq
  induction q using Quotient.inductionOn with | h g =>
    change ‖term 1 n (mkCoset g) z‖ * (height (mkCoset g) z / ε) =
      (z.im / ε) * ‖term 2 n (mkCoset g) z‖
    rw [height_mk, term_mk, term_mk]
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast, norm_mul,
      norm_inv, norm_pow]
    field_simp
    ring

theorem summable_norm_gaussianTerm {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : Summable (fun q : CuspCoset N => ‖gaussianTerm n ε q z‖) := by
  apply ((summable_norm_term (w := 2) (by decide) n z).mul_left (z.im / ε)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  exact fun q => norm_gaussianTerm_le_weightFour n hε q z

theorem summable_gaussianTerm {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : Summable (fun q : CuspCoset N => gaussianTerm n ε q z) :=
  (summable_norm_gaussianTerm n hε z).of_norm

def gaussianSeries (N n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : CuspCoset N, gaussianTerm n ε q z

theorem gaussianSeries_slash_invariant {N : ℕ} (n : ℕ) (ε : ℝ)
    (a : CongruenceSubgroup.Gamma0 N) :
    gaussianSeries N n ε ∣[(2 : ℤ)] a.val = gaussianSeries N n ε := by
  funext z
  simp only [ModularForm.SL_slash_apply, gaussianSeries, ← tsum_mul_right]
  have hh (q : CuspCoset N) : gaussianTerm n ε q (a.val • z) *
      denom a.val z ^ (-(2 : ℤ)) = gaussianTerm n ε (rightEquiv a q) z := by
    simpa only [ModularForm.SL_slash_apply] using congrFun (gaussianTerm_slash n ε a q) z
  simp_rw [hh]
  exact (rightEquiv a).tsum_eq (fun q : CuspCoset N => gaussianTerm n ε q z)

lemma gaussianTerm_continuous {N : ℕ} (n : ℕ) (ε : ℝ) (q : CuspCoset N) :
    Continuous (gaussianTerm n ε q) := by
  exact (term_mdifferentiable 1 n q).continuous.mul
    (Complex.continuous_ofReal.comp
      ((continuous_const.div (height_continuous q) (fun z => (height_pos q z).ne')).rexp))

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianConvergence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open Set Filter UpperHalfPlane MaassPoincare EisensteinSeries
open scoped Topology

theorem gaussianSeries_tendstoLocallyUniformly {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    TendstoLocallyUniformly
      (fun s : Finset (CuspCoset N) => fun z => ∑ q ∈ s, gaussianTerm n ε q z)
      (gaussianSeries N n ε) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_im.continuousOn
  have hs : Summable (fun q : CuspCoset N => ‖rowVector q‖ ^ (-(4 : ℝ))) :=
    (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 4)).comp_injective rowVector_injective
  apply tendstoUniformlyOn_tsum (hu := hs.mul_left
    ((max B 0 / ε) * r ⟨⟨A, b⟩, hb⟩ ^ (-(4 : ℝ))))
  intro q z hz
  have hZ : z.im ≤ max B 0 :=
    ((le_abs_self z.im).trans (hB z hz)).trans (le_max_left B 0)
  calc
    _ ≤ (z.im / ε) * ‖term 2 n q z‖ := norm_gaussianTerm_le_weightFour n hε q z
    _ ≤ (max B 0 / ε) * ‖term 2 n q z‖ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hZ hε.le) (norm_nonneg _)
    _ ≤ (max B 0 / ε) *
        (r ⟨⟨A, b⟩, hb⟩ ^ (-(4 : ℝ)) * ‖rowVector q‖ ^ (-(4 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_term_le_verticalStrip 2 n q hb (hKb hz)
    _ = _ := by ring

theorem gaussianSeries_continuous {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (gaussianSeries N n ε) := by
  apply (gaussianSeries_tendstoLocallyUniformly (N := N) n hε).continuous
  apply Filter.Frequently.of_forall
  intro s
  exact continuous_finsetSum s (fun q _ => gaussianTerm_continuous n ε q)

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/SubquadraticCusp.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped MatrixGroups ModularForm Topology

def cuspDenominatorConstant (a : SL(2, ℤ)) (A : ℝ) : ℝ :=
  |(a 1 0 : ℝ)| * (A + 1) + |(a 1 1 : ℝ)|

lemma denom_verticalStrip_bounds (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0)
    {A : ℝ} (hA : 0 ≤ A) (z : UpperHalfPlane) (hx : |z.re| ≤ A) (hy : 1 ≤ z.im) :
    z.im ≤ ‖denom a z‖ ∧ ‖denom a z‖ ≤ cuspDenominatorConstant a A * z.im := by
  have hc1 : (1 : ℝ) ≤ |(a 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hlo : |(a 1 0 : ℝ)| * z.im ≤ ‖denom a z‖ := by
    have he : |(denom a z).im| = |(a 1 0 : ℝ)| * z.im := by
      rw [ModularGroup.denom_apply]
      simp [Complex.mul_im, abs_mul, abs_of_pos z.im_pos]
    rw [← he]
    exact Complex.abs_im_le_norm _
  refine ⟨(by nlinarith [z.im_pos]), ?_⟩
  have hz : ‖(z : ℂ)‖ ≤ (A + 1) * z.im := by
    have hh := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
    change ‖(z : ℂ)‖ ≤ |z.re| + |z.im| at hh
    rw [abs_of_pos z.im_pos] at hh
    nlinarith
  rw [ModularGroup.denom_apply]
  have hnc : ‖(a 1 0 : ℂ)‖ = |(a 1 0 : ℝ)| := by simp
  have hnd : ‖(a 1 1 : ℂ)‖ = |(a 1 1 : ℝ)| := by simp
  have hh0 := norm_add_le ((a 1 0 : ℂ) * z) (a 1 1 : ℂ)
  rw [norm_mul, hnc, hnd] at hh0
  have hh := hh0.trans
    (add_le_add (mul_le_mul_of_nonneg_left hz (abs_nonneg (a 1 0 : ℝ)))
      (show |(a 1 1 : ℝ)| ≤ |(a 1 1 : ℝ)| * z.im by nlinarith [abs_nonneg (a 1 1 : ℝ)]))
  simpa only [norm_mul, Complex.norm_intCast, ← Int.cast_abs, cuspDenominatorConstant,
    (add_mul), mul_assoc] using hh

lemma subquadratic_slash_bound {f : UpperHalfPlane → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z, z.im ≤ 1 → ‖f z‖ ≤ C * z.im ^ (-15 / 8 : ℝ))
    (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0) {A : ℝ} (hA : 0 ≤ A)
    (z : UpperHalfPlane) (hx : |z.re| ≤ A) (hy : 1 ≤ z.im) :
    ‖(f ∣[(2 : ℤ)] a) z‖ ≤
      (C * (cuspDenominatorConstant a A) ^ (7 / 4 : ℝ)) * z.im ^ (-1 / 8 : ℝ) := by
  let D : ℝ := ‖denom a z‖
  obtain ⟨hlo, hup⟩ := denom_verticalStrip_bounds a hc hA z hx hy
  have hD : 0 < D := lt_of_lt_of_le z.im_pos hlo
  have hB : 0 < cuspDenominatorConstant a A := by
    have hcR : (a 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold cuspDenominatorConstant
    positivity
  have him : (a • z).im = z.im / D ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have him1 : (a • z).im ≤ 1 := by
    rw [him]
    apply (div_le_one (sq_pos_of_pos hD)).mpr
    nlinarith
  have he : (z.im / D ^ 2) ^ (-15 / 8 : ℝ) * (D ^ 2)⁻¹ =
      z.im ^ (-15 / 8 : ℝ) * D ^ (7 / 4 : ℝ) := by
    have hpow : (D ^ 2) ^ (-15 / 8 : ℝ) = D ^ (-15 / 4 : ℝ) := by
      rw [← Real.rpow_natCast D 2, ← Real.rpow_mul hD.le]
      norm_num
    have hinv : (D ^ 2)⁻¹ = D ^ (-2 : ℝ) := by rw [Real.rpow_neg hD.le, Real.rpow_two]
    rw [Real.div_rpow z.im_pos.le (sq_nonneg D), hpow, hinv,
      div_eq_mul_inv, ← Real.rpow_neg hD.le]
    rw [mul_assoc, ← Real.rpow_add hD]
    norm_num
  have hb := Real.rpow_le_rpow (norm_nonneg (denom a z)) hup (by norm_num : (0 : ℝ) ≤ 7 / 4)
  simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, norm_mul, norm_inv, norm_pow]
  apply (mul_le_mul_of_nonneg_right (hf (a • z) him1) (by positivity : 0 ≤ (D ^ 2)⁻¹)).trans
  rw [him, mul_assoc, he]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hC (Real.rpow_nonneg z.im_pos.le _))).trans_eq
  rw [Real.mul_rpow hB.le z.im_pos.le]
  have hp : z.im ^ (-15 / 8 : ℝ) * z.im ^ (7 / 4 : ℝ) = z.im ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_add z.im_pos]
    norm_num
  calc
    _ = C * cuspDenominatorConstant a A ^ (7 / 4 : ℝ) *
        (z.im ^ (-15 / 8 : ℝ) * z.im ^ (7 / 4 : ℝ)) := by ring
    _ = _ := by rw [hp]

end

end Erdos287.HolomorphicPoincare
end
end

