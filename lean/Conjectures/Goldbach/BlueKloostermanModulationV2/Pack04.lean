import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 4 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright the PrimeNumberTheoremAnd contributors.
  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Copyright (c) 2026 Axiom Math. All rights reserved.

Text of Erdos287/TauCetiPort/Hecke/NOTICE (erdos-287-lean):
TauCeti Hecke material
Source revision: eae3d0281f10c1d28b98a69ddeecec5e0144efb2
License: Apache-2.0 (LICENSE.TauCeti)

TauCeti/NumberTheory/HeckeRing/Basic.lean
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Authors: Chris Birkbeck

TauCeti/NumberTheory/HeckeRing/GL2/Gamma0/Diagonal/PrimeCosets.lean
TauCeti/NumberTheory/HeckeRing/GL2/Gamma0/UpperTriFactorization.lean
TauCeti/NumberTheory/ModularForms/HeckeSlash/Independence.lean
TauCeti/NumberTheory/ModularForms/HeckeSlash/Composition.lean
TauCeti/Data/ZMod/FinEquiv.lean
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors

TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/CoprimeCosets.lean
TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/UpperTriCosets.lean
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Authors: Chris Birkbeck, Claude

Adaptation: toolchain 4.35 and the original Erdős 287 determinant-one real groups,
effective congruence quotients, quotientArea traces and nAtive L² correspondences.
Header reproduced with characters removed that this platform's file guard forbids.
-/

-- Source: Erdos287/HolomorphicPoincare/SeparableSubmoduleBasis.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open TopologicalSpace Submodule Set InnerProductSpace

theorem exists_hilbertBasis_mem_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    (V : Submodule ℂ E) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ V.topologicalClosure),
      ∀ i, ((b i : V.topologicalClosure) : E) ∈ V := by
  let R := V.topologicalClosure
  let j : V →ₗᵢ[ℂ] R :=
    { toLinearMap := Submodule.inclusion V.le_topologicalClosure
      norm_map' := fun _ => rfl }
  have hdj : DenseRange j := by
    change DenseRange (Set.inclusion (show (V : Set E) ⊆ (R : Set E) from V.le_topologicalClosure))
    apply (denseRange_inclusion_iff _).mpr
    exact (show (V.topologicalClosure : Set E) ⊆ closure (V : Set E) from le_rfl)
  let f : ℕ → R := j ∘ denseSeq V
  have hdf : DenseRange f := hdj.comp (denseRange_denseSeq V) j.continuous
  let g : ℕ → R := gramSchmidtNormed ℂ f
  let I := {i : ℕ // g i ≠ 0}
  have hg : Orthonormal ℂ (fun i : I => g i.val) := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) f
  have hspan : span ℂ (range (fun i : I => g i.val)) = span ℂ (range f) := by
    calc
      _ = span ℂ (range g) := by
        apply le_antisymm
        · apply span_mono
          rintro _ ⟨i, rfl⟩
          exact ⟨i.val, rfl⟩
        · apply span_le.mpr
          rintro _ ⟨i, rfl⟩
          by_cases hi : g i = 0
          · rw [hi]; exact zero_mem _
          · exact subset_span ⟨⟨i, hi⟩, rfl⟩
      _ = _ := (span_gramSchmidtNormed_range (𝕜 := ℂ) f).trans (span_gramSchmidt ℂ f)
  have htotal : ⊤ ≤ (span ℂ (range (fun i : I => g i.val))).topologicalClosure := by
    rw [hspan]
    intro x hx
    have hsub : range f ⊆ (span ℂ (range f) : Set R) := subset_span
    exact (closure_mono hsub) (hdf x)
  let b : HilbertBasis I ℂ R := HilbertBasis.mk hg htotal
  refine ⟨I, inferInstance, b, fun i => ?_⟩
  have hbf : b i = g i.val := congrFun (HilbertBasis.coe_mk hg htotal) i
  rw [hbf]
  let W : Submodule ℂ R := V.comap R.subtype
  have hfW : span ℂ (range f) ≤ W := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (denseSeq V i).property
  have hgi : g i.val ∈ span ℂ (range f) := by
    rw [← hspan]
    exact subset_span ⟨i, rfl⟩
  exact hfW hgi

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/Perron/Contour.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright the PrimeNumberTheoremAnd contributors.
Released under Apache 2.0 license; see LICENSE in this directory.
Adapted from AxiomMath/PrimeNumberTheoremAnd, commit
 d71f7b41560c1487cc6b9fbbe6914b55fd8aac13,
PrimeNumberTheoremAnd/PerronFormula.lean and ResidueCalcOnRectangles.lean.
Changes: only the no-pole contour shift, local namespace, direct mathlib imports.
-/
section
open Complex Topology Filter Real MeasureTheory Set
open scoped Interval

namespace Erdos287.Perron

noncomputable def HIntegral (f : ℂ → ℂ) (x₁ x₂ y : ℝ) : ℂ :=
  ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → ℂ) (x y₁ y₂ : ℝ) : ℂ :=
  I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable def VerticalIntegral (f : ℂ → ℂ) (σ : ℝ) : ℂ :=
  I • ∫ t : ℝ, f (σ + t * I)

lemma zeroTendstoDiff (L₁ L₂ : ℂ) (f : ℝ → ℂ) (h : ∀ᶠ T in atTop, f T = 0)
    (h' : Tendsto f atTop (𝓝 (L₂ - L₁))) : L₁ = L₂ := by
  rw [← zero_add L₁, ← @eq_sub_iff_add_eq]
  exact tendsto_nhds_unique (EventuallyEq.tendsto h) h'

lemma RectangleIntegral_tendsTo_VerticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    Tendsto (fun (T : ℝ) ↦ RectangleIntegral f (σ - I * T) (σ' + I * T)) atTop
      (𝓝 (VerticalIntegral f σ' - VerticalIntegral f σ)) := by
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub,
    (add_im)]
  apply Tendsto.sub
  · rewrite [← zero_add (VerticalIntegral _ _), ← zero_sub_zero]
    apply Tendsto.add <| Tendsto.sub (hbot.comp tendsto_neg_atTop_atBot) htop
    exact (intervalIntegral_tendsto_integral hright tendsto_neg_atTop_atBot tendsto_id).const_smul I
  · exact (intervalIntegral_tendsto_integral hleft tendsto_neg_atTop_atBot tendsto_id).const_smul I

lemma verticalIntegral_eq_verticalIntegral {σ σ' : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ([[σ, σ']] ×ℂ univ))
    (hbot : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atBot (𝓝 0))
    (htop : Tendsto (fun (y : ℝ) ↦ ∫ (x : ℝ) in σ..σ', f (x + y * I)) atTop (𝓝 0))
    (hleft : Integrable (fun (y : ℝ) ↦ f (σ + y * I)))
    (hright : Integrable (fun (y : ℝ) ↦ f (σ' + y * I))) :
    VerticalIntegral f σ = VerticalIntegral f σ' := by
  refine zeroTendstoDiff _ _ _ (univ_mem' fun _ ↦ ?_)
    (RectangleIntegral_tendsTo_VerticalIntegral hbot htop hleft hright)
  exact integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    (hf.mono fun z hrect ↦ ⟨by simpa using hrect.1, trivial⟩)

end Erdos287.Perron
end

-- Source: Erdos287/KuznetsovRadial/FourierJets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

theorem fourier_two_jet_bound {f f1 f2 : ℝ → ℂ}
    (hf : Integrable f) (hf1 : Integrable f1) (hf2 : Integrable f2)
    (hD : ∀ s, HasDerivAt f (f1 s) s) (hD1 : ∀ s, HasDerivAt f1 (f2 s) s) (t : ℝ) :
    (1 + t ^ 2) * ‖𝓕 f t‖ ≤ (∫ s : ℝ, ‖f s‖) +
      (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖f2 s‖ := by
  have hd : deriv f = f1 := funext (fun s => (hD s).deriv)
  have hd1 : deriv f1 = f2 := funext (fun s => (hD1 s).deriv)
  have hF1 : 𝓕 f1 = fun t : ℝ => (2 * Real.pi * Complex.I * t) • 𝓕 f t := by
    simpa only [hd] using Real.fourier_deriv hf (fun s => (hD s).differentiableAt) (hd ▸ hf1)
  have hF2 : 𝓕 f2 = fun t : ℝ => (2 * Real.pi * Complex.I * t) • 𝓕 f1 t := by
    simpa only [hd1] using Real.fourier_deriv hf1 (fun s => (hD1 s).differentiableAt) (hd1 ▸ hf2)
  have h0 := Real.norm_fourier_le_integral_norm f t
  have h2 := Real.norm_fourier_le_integral_norm f2 t
  rw [hF2, hF1] at h2
  simp only [norm_smul] at h2
  have hn : ‖(2 * Real.pi * Complex.I * t : ℂ)‖ = 2 * Real.pi * |t| := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    norm_num
  rw [hn] at h2
  have ht : t ^ 2 * ‖𝓕 f t‖ ≤ (4 * Real.pi ^ 2)⁻¹ * ∫ s : ℝ, ‖f2 s‖ := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * Real.pi ^ 2)).mpr
    convert h2 using 1
    rw [← sq_abs t]
    ring
  nlinarith

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/AngularFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def angularFourierDensity (χ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • 𝓕 χ (s / (2 * Real.pi))

theorem continuous_angularFourierDensity {χ : ℝ → ℂ} (hχ : Integrable χ) :
    Continuous (angularFourierDensity χ) := by
  have hF : Continuous (𝓕 χ) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hχ
  exact (continuous_const : Continuous (fun _ : ℝ => (1 / (2 * Real.pi) : ℝ))).smul
    (hF.comp (continuous_id.div_const (2 * Real.pi)))

theorem angularFourierDensity_eq_integral (χ : ℝ → ℂ) (s : ℝ) :
    angularFourierDensity χ s = (1 / (2 * Real.pi) : ℝ) •
      ∫ d : ℝ, χ d * Complex.exp (-Complex.I * (s : ℂ) * (d : ℂ)) := by
  rw [angularFourierDensity, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro d
  dsimp only
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  have he : (((-2 * Real.pi * ((s / (2 * Real.pi)) * d) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (s : ℂ) * (d : ℂ) := by
    push_cast
    field_simp
  rw [he]
  exact mul_comm _ _

theorem angularFourierDensity_integrable {χ : ℝ → ℂ} (hF : Integrable (𝓕 χ)) :
    Integrable (angularFourierDensity χ) := by
  have hi := (hF.comp_mul_right' (show (2 * Real.pi : ℝ)⁻¹ ≠ 0 by positivity)).smul
    (1 / (2 * Real.pi) : ℝ)
  apply hi.congr
  apply Eventually.of_forall
  intro s
  simp only [angularFourierDensity, Pi.smul_apply, div_eq_mul_inv]

theorem angularFourierDensity_mass {χ : ℝ → ℂ} (hχ : Integrable χ) (hF : Integrable (𝓕 χ))
    (hc : ContinuousAt χ 0) : (∫ s : ℝ, angularFourierDensity χ s) = χ 0 := by
  have hinv := hχ.fourierInv_fourier_eq hF hc
  have hzero : (∫ w : ℝ, 𝓕 χ w) = χ 0 := by
    simpa only [Real.fourierInv_eq', RCLike.inner_apply, zero_mul, mul_zero, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_smul] using hinv
  change (∫ s : ℝ, (1 / (2 * Real.pi) : ℝ) • 𝓕 χ (s / (2 * Real.pi))) = _
  simp only [div_eq_mul_inv]
  rw [integral_smul, show (fun s : ℝ => 𝓕 χ (s * (2 * Real.pi)⁻¹)) =
      (fun s : ℝ => 𝓕 χ ((2 * Real.pi)⁻¹ * s)) by ext s; rw [mul_comm],
    Measure.integral_comp_mul_left, inv_inv, abs_of_pos (show 0 < 2 * Real.pi by positivity),
    smul_smul, show (1 * (2 * Real.pi)⁻¹) * (2 * Real.pi) = 1 by field_simp, one_smul]
  exact hzero

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/WatsonCutoff.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

def watsonCutoffBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def watsonCutoff (d : ℝ) : ℂ := (watsonCutoffBump d : ℂ)

theorem watsonCutoff_contDiff : ContDiff ℝ ∞ watsonCutoff :=
  Complex.ofRealCLM.contDiff.comp watsonCutoffBump.contDiff

theorem watsonCutoff_support {d : ℝ} (hd : watsonCutoff d ≠ 0) : -2 ≤ d ∧ d ≤ 2 := by
  have hb : watsonCutoffBump d ≠ 0 := by
    intro h
    exact hd (by simp only [watsonCutoff, h, Complex.ofReal_zero])
  have hmem : d ∈ Function.support watsonCutoffBump := hb
  rw [ContDiffBump.support_eq] at hmem
  have hh : |d| < 2 := by simpa only [watsonCutoffBump, Metric.mem_ball, Real.dist_eq, sub_zero] using hmem
  exact ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩

theorem watsonCutoff_hasCompactSupport : HasCompactSupport watsonCutoff :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => watsonCutoff_support)

theorem watsonCutoff_norm_le_one (d : ℝ) : ‖watsonCutoff d‖ ≤ 1 := by
  rw [watsonCutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg watsonCutoffBump.nonneg]
  exact watsonCutoffBump.le_one

theorem watsonCutoff_zero : watsonCutoff 0 = 1 := by
  have h : watsonCutoffBump (0 : ℝ) = 1 := watsonCutoffBump.one_of_mem_closedBall (by simp [watsonCutoffBump])
  simp only [watsonCutoff, h, Complex.ofReal_one]

lemma watsonCutoff_iteratedDeriv_compact (j : ℕ) : HasCompactSupport (iteratedDeriv j watsonCutoff) := by
  induction j with
  | zero => exact watsonCutoff_hasCompactSupport
  | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem watsonCutoff_iteratedDeriv_integrable (j : ℕ) : Integrable (iteratedDeriv j watsonCutoff) :=
  (ContDiff.continuous_iteratedDeriv j watsonCutoff_contDiff (by simp)).integrable_of_hasCompactSupport
    (watsonCutoff_iteratedDeriv_compact j)

theorem watsonCutoff_integrable : Integrable watsonCutoff :=
  watsonCutoff_contDiff.continuous.integrable_of_hasCompactSupport watsonCutoff_hasCompactSupport

theorem watsonCutoff_fourier_integrable : Integrable (𝓕 watsonCutoff) := by
  let C := (∫ d : ℝ, ‖watsonCutoff d‖) + (4 * Real.pi ^ 2)⁻¹ *
    ∫ d : ℝ, ‖iteratedDeriv 2 watsonCutoff d‖
  have hc : Continuous (𝓕 watsonCutoff) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ watsonCutoff_integrable
  apply (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr
  simpa only [C, mul_comm] using Real.one_add_sq_mul_norm_fourier_le
    (watsonCutoff_contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
    (fun j _ => watsonCutoff_iteratedDeriv_integrable j) t

def watsonCutoffDensity : ℝ → ℂ := angularFourierDensity watsonCutoff

theorem watsonCutoffDensity_integrable : Integrable watsonCutoffDensity :=
  angularFourierDensity_integrable watsonCutoff_fourier_integrable

theorem watsonCutoffDensity_mass : (∫ s : ℝ, watsonCutoffDensity s) = 1 := by
  rw [watsonCutoffDensity, angularFourierDensity_mass watsonCutoff_integrable
    watsonCutoff_fourier_integrable watsonCutoff_contDiff.continuous.continuousAt, watsonCutoff_zero]

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/KuznetsovRadial/WatsonCutoffMoment.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform

def watsonCutoffFourierBudget (n : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * (1 + (2 * Real.pi) ^ n) *
    ((∫ d : ℝ, ‖watsonCutoff d‖) + ((2 * Real.pi) ^ n)⁻¹ *
      ∫ d : ℝ, ‖iteratedDeriv n watsonCutoff d‖)

theorem watsonCutoffDensity_weighted_bound (n : ℕ) (s : ℝ) :
    (1 + |s| ^ n) * ‖watsonCutoffDensity s‖ ≤ watsonCutoffFourierBudget n := by
  let c : ℝ := 2 * Real.pi
  have hc : 0 < c := by unfold c; positivity
  have hfreq := Real.one_add_pow_mul_norm_fourier_le
    (watsonCutoff_contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞))
    (fun j _ => watsonCutoff_iteratedDeriv_integrable j) (s / c)
  have habs : |s| ^ n = c ^ n * |s / c| ^ n := by
    rw [abs_div, abs_of_pos hc, div_pow]
    field_simp
  have hpoly : 1 + |s| ^ n ≤ (1 + c ^ n) * (1 + |s / c| ^ n) := by
    rw [habs]
    nlinarith [pow_nonneg hc.le n, pow_nonneg (abs_nonneg (s / c)) n]
  change (1 + |s| ^ n) * ‖(1 / c : ℝ) • 𝓕 watsonCutoff (s / c)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
  calc
    _ ≤ ((1 + c ^ n) * (1 + |s / c| ^ n)) * ((1 / c) * ‖𝓕 watsonCutoff (s / c)‖) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = ((1 / c) * (1 + c ^ n)) * ((1 + |s / c| ^ n) * ‖𝓕 watsonCutoff (s / c)‖) := by ring
    _ ≤ ((1 / c) * (1 + c ^ n)) *
        ((∫ d : ℝ, ‖watsonCutoff d‖) + (c ^ n)⁻¹ * ∫ d : ℝ, ‖iteratedDeriv n watsonCutoff d‖) :=
      mul_le_mul_of_nonneg_left hfreq (by positivity)
    _ = _ := rfl

theorem watsonCutoffDensity_polynomial_integrable (r : ℕ) :
    Integrable (fun s : ℝ => (1 + |s|) ^ r * ‖watsonCutoffDensity s‖) := by
  have hc : Continuous watsonCutoffDensity := continuous_angularFourierDensity watsonCutoff_integrable
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ (r + 1) * watsonCutoffFourierBudget (r + 2))).mono'
    (by fun_prop)
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + s ^ 2)).mpr
  have hsq : 1 + s ^ 2 ≤ (1 + |s|) ^ 2 := by nlinarith [abs_nonneg s, sq_abs s]
  have hpow : (1 + |s|) ^ (r + 2) ≤ (2 : ℝ) ^ (r + 1) * (1 + |s| ^ (r + 2)) := by
    have h := add_pow_le zero_le_one (abs_nonneg s) (r + 2)
    simpa only [one_pow, show r + 2 - 1 = r + 1 by omega] using h
  calc
    _ ≤ (1 + |s|) ^ (r + 2) * ‖watsonCutoffDensity s‖ := by
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (pow_nonneg (by positivity : 0 ≤ 1 + |s|) r) (norm_nonneg (watsonCutoffDensity s)))]
    _ ≤ ((2 : ℝ) ^ (r + 1) * (1 + |s| ^ (r + 2))) * ‖watsonCutoffDensity s‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (watsonCutoffDensity_weighted_bound (r + 2) s) (by positivity)

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Erdos287/TauCetiPort/Smooth/ODEBootstrap.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open Set
open scoped ContDiff

theorem contDiffOn_of_secondDeriv_eq_mul {s : Set ℝ} (hs : IsOpen s) {f V : ℝ → ℂ}
    (hf : ContDiffOn ℝ 2 f s) (hV : ContDiffOn ℝ ∞ V s)
    (hode : ∀ x ∈ s, iteratedDeriv 2 f x = V x * f x) :
    ContDiffOn ℝ ∞ f s := by
  have hdf : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen hs (by norm_num)
  have hd0 := hf.differentiableOn (by norm_num)
  have hd1 := hdf.differentiableOn (by norm_num)
  have hnat : ∀ n : ℕ, ContDiffOn ℝ n f s := by
    intro n
    induction n with
    | zero => exact hf.of_le (by norm_num)
    | succ n ih =>
      have hdd : ContDiffOn ℝ n (deriv (deriv f)) s := by
        apply ((hV.of_le (by simp)).mul ih).congr
        intro x hx
        simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
          iteratedDeriv_one, iteratedDeriv_zero] using hode x hx
      have hd : ContDiffOn ℝ (n + 1) (deriv f) s := by
        apply (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr
        exact ⟨hd1, by simp, hdd⟩
      have hh : ContDiffOn ℝ ((n + 1 : ℕ) + 1) f s := by
        apply (contDiffOn_succ_iff_deriv_of_isOpen hs).mpr
        exact ⟨hd0, by simp, hd⟩
      exact hh.of_le (by exact_mod_cast Nat.le_succ (n + 1))
  exact contDiffOn_infty.mpr hnat

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Smooth/Exponential.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors

Adapted for toolchain 4.35.0 / mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Source: TauCeti eae3d0281f10c1d28b98a69ddeecec5e0144efb2,
TauCeti/Analysis/SpecialFunctions/Exp/Deriv.lean.
Header reproduced with characters removed that this platform's file guard forbids.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

theorem norm_iteratedFDeriv_real_cexp (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← ((Complex.contDiff_exp (𝕜 := ℂ) (n := n)).contDiffAt).restrictScalars_iteratedFDeriv
      (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]

theorem norm_iteratedFDeriv_cexp_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x‖ ≤ ‖Complex.exp (L x)‖ * ‖L‖ ^ n := by
  have h := L.iteratedFDeriv_comp_right ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ) x
    (i := n) (mod_cast le_top)
  rw [Function.comp_def] at h
  rw [h, ← norm_iteratedFDeriv_real_cexp n (L x)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Smooth/Phase.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open scoped ContDiff

noncomputable section

def decayPhase (n : ℤ) (v : ℝ) : ℂ →L[ℝ] ℂ :=
  (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp Complex.reCLM) -
    (((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v : ℝ) : ℂ)) •
      (Complex.ofRealCLM.comp Complex.imCLM)

lemma decayPhase_apply (n : ℤ) (v : ℝ) (z : ℂ) :
    decayPhase n v z =
      (((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I) -
        ((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ) := by
  simp only [decayPhase, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

lemma norm_exp_decayPhase (n : ℤ) (v : ℝ) (z : ℂ) :
    ‖Complex.exp (decayPhase n v z)‖ =
      Real.exp (-(2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im)) := by
  rw [Complex.norm_exp, decayPhase_apply]
  congr 1
  simp

lemma decayPhase_norm_le (n : ℤ) (v : ℝ) :
    ‖decayPhase n v‖ ≤ 4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v := by
  have ha : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) := by positivity
  have hc : 0 ≤ 2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v := by positivity
  apply (decayPhase n v).opNorm_le_bound (by positivity)
  intro z
  rw [decayPhase_apply]
  calc
    _ ≤ ‖(((2 * Real.pi * (n : ℝ) * z.re : ℝ) : ℂ) * Complex.I)‖ +
        ‖((2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v * z.im : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ = (2 * Real.pi * (n.natAbs : ℝ)) * |z.re| +
        (2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * |z.im| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_mul, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.cosh_pos v).le, Nat.cast_natAbs, Int.cast_abs, abs_abs]
    _ ≤ (2 * Real.pi * (n.natAbs : ℝ)) * ‖z‖ +
        (2 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * ‖z‖ := by
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    _ ≤ (4 * Real.pi * (n.natAbs : ℝ) * Real.cosh v) * ‖z‖ := by
      have h := mul_le_mul_of_nonneg_left (Real.one_le_cosh v) ha
      nlinarith [norm_nonneg z]

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Smooth/ProductJets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

open scoped ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f)
    (p : P) (x : E) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => f (p, y)) x =
      (iteratedFDeriv ℝ k f (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  let g := ContinuousLinearMap.inr ℝ P E
  have hshift : ContDiff ℝ ∞ (fun z : P × E => f ((p, 0) + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := g.iteratedFDeriv_comp_right hshift x (i := k) (by exact_mod_cast le_top)
  simpa [g, Function.comp_def, iteratedFDeriv_comp_add_left] using h

theorem continuous_iteratedFDeriv_slice {f : P × E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Continuous (fun z : P × E => iteratedFDeriv ℝ k (fun y => f (z.1, y)) z.2) := by
  have he : (fun z : P × E => iteratedFDeriv ℝ k (fun y => f (z.1, y)) z.2) =
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin k => ContinuousLinearMap.inr ℝ P E)) ∘ iteratedFDeriv ℝ k f := by
    funext z
    exact iteratedFDeriv_slice hf z.1 z.2 k
  rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/TauCetiPort/Hecke/DoubleCoset.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.Basic at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2 for toolchain 4.35.
Header reproduced with characters removed that this platform's file guard forbids.
-/
section
section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset
open scoped Pointwise

variable {G : Type*} [Group G]

abbrev RightIndex (H K : Subgroup G) (g : G) :=
  K ⧸ (ConjAct.toConjAct g⁻¹ • H).subgroupOf K

lemma conjugate_mem_of_mk_eq (H K : Subgroup G) (g : G) {u v : K}
    (h : (QuotientGroup.mk u : RightIndex H K g) = QuotientGroup.mk v) :
    g * ((u : G)⁻¹ * v) * g⁻¹ ∈ H := by
  have hm := QuotientGroup.eq.mp h
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def] at hm
  simpa [ConjAct.ofConjAct_toConjAct] using hm

noncomputable def rightRep (H K : Subgroup G) (g : G) (q : RightIndex H K g) : G :=
  g * (q.out : G)⁻¹

theorem doubleCoset_eq_iUnion (H K : Subgroup G) (g : G) :
    doubleCoset g H K =
      ⋃ q : RightIndex H K g, MulOpposite.op (rightRep H K g q) • (H : Set G) := by
  rw [← doubleCoset_union_rightCoset]
  refine le_antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.iUnion_subset fun q ↦ ?_)
  · refine Set.subset_iUnion_of_subset (QuotientGroup.mk t⁻¹) (le_of_eq ?_)
    refine (rightCoset_eq_iff H).mpr ?_
    have h := conjugate_mem_of_mk_eq H K g (Quotient.out_eq (QuotientGroup.mk t⁻¹))
    simpa [rightRep, mul_assoc] using h
  · exact Set.subset_iUnion_of_subset ((q.out)⁻¹) (le_of_eq (by simp [rightRep]))

theorem rightRep_coset_injective (H K : Subgroup G) (g : G) :
    Function.Injective fun q : RightIndex H K g ↦
      MulOpposite.op (rightRep H K g q) • (H : Set G) := by
  intro q r hqr
  have h := (rightCoset_eq_iff H).mp hqr.symm
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def]
  simpa [rightRep, ConjAct.ofConjAct_toConjAct, mul_assoc] using h

lemma rightRep_mem (H K : Subgroup G) (g : G) (q : RightIndex H K g) :
    rightRep H K g q ∈ doubleCoset g H K := by
  exact mem_doubleCoset.mpr ⟨1, H.one_mem, (q.out : G)⁻¹,
    K.inv_mem q.out.property, by simp [rightRep]⟩

theorem exists_bijective_coset_eq (H K : Subgroup G) (g : G)
    {ι : Type*} (a : ι → G)
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G)) :
    ∃ φ : ι → RightIndex H K g, Function.Bijective φ ∧
      ∀ i, MulOpposite.op (a i) • (H : Set G) =
        MulOpposite.op (rightRep H K g (φ i)) • (H : Set G) := by
  classical
  have hself (x : G) : x ∈ MulOpposite.op x • (H : Set G) :=
    mem_own_rightCoset H.toSubmonoid x
  have hex (x : G) (hx : x ∈ doubleCoset g H K) :
      ∃ q, MulOpposite.op x • (H : Set G) =
        MulOpposite.op (rightRep H K g q) • (H : Set G) := by
    rw [doubleCoset_eq_iUnion] at hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hx
    exact ⟨q, (rightCoset_eq_iff H).mpr
      (by simpa using H.inv_mem ((mem_rightCoset_iff _).mp hq))⟩
  choose φ hφ using fun i ↦ hex (a i) (hcover ▸ Set.mem_iUnion_of_mem i (hself (a i)))
  have hφinj : Function.Injective φ := by
    intro i j hij
    apply hinj
    change MulOpposite.op (a i) • (H : Set G) = MulOpposite.op (a j) • (H : Set G)
    rw [hφ i, hφ j, hij]
  refine ⟨φ, ⟨hφinj, fun q ↦ ?_⟩, hφ⟩
  have hmem := rightRep_mem H K g q
  rw [hcover] at hmem
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
  have he : MulOpposite.op (rightRep H K g q) • (H : Set G) =
      MulOpposite.op (a i) • (H : Set G) :=
    (rightCoset_eq_iff H).mpr
      (by simpa using H.inv_mem ((mem_rightCoset_iff _).mp hi))
  exact ⟨i, (rightRep_coset_injective H K g (he.trans (hφ i))).symm⟩

lemma invariant_eq_of_coset_eq {A : Type*} (H : Subgroup G) (F : G → A)
    (hF : ∀ h ∈ H, ∀ x, F (h * x) = F x) {a b : G}
    (h : MulOpposite.op a • (H : Set G) = MulOpposite.op b • (H : Set G)) :
    F a = F b := by
  have hm : b * a⁻¹ ∈ H := (rightCoset_eq_iff H).mp h
  simpa using (hF (b * a⁻¹) hm a).symm

theorem sum_eq_of_rightCosets {A : Type*} [AddCommMonoid A]
    (H K : Subgroup G) (g : G) [Fintype (RightIndex H K g)]
    {ι : Type*} [Fintype ι] (a : ι → G)
    (hcover : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G))
    (F : G → A) (hF : ∀ h ∈ H, ∀ x, F (h * x) = F x) :
    ∑ q, F (rightRep H K g q) = ∑ i, F (a i) := by
  obtain ⟨φ, hbij, hφ⟩ := exists_bijective_coset_eq H K g a hcover hinj
  exact (Fintype.sum_bijective φ hbij _ _ fun i ↦
    invariant_eq_of_coset_eq H F hF (hφ i)).symm

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/Factorization.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Hecke

variable {G : Type*} [Group G]

noncomputable section

end

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/TauCetiPort/Hecke/Composition.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCeti.NumberTheory.HeckeRing.Basic and
TauCeti.NumberTheory.ModularForms.HeckeSlash.Composition at
eae3d0281f10c1d28b98a69ddeecec5e0144efb2, retaining only weight zero.
-/
section
section

namespace Erdos287.TauCetiPort.Hecke

open DoubleCoset
open scoped Pointwise

variable {G X A : Type*} [Group G] [MulAction G X] [AddCommMonoid A]

def weightZeroSum {ι : Type*} [Fintype ι] (a : ι → G) (f : X → A) (x : X) : A :=
  ∑ i, f (a i • x)

theorem weightZeroSum_eq_of_rightCosets (H K : Subgroup G) (g : G)
    [Fintype (RightIndex H K g)]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → G) (b : κ → G)
    (ha : doubleCoset g H K = ⋃ i, MulOpposite.op (a i) • (H : Set G))
    (hia : Function.Injective fun i ↦ MulOpposite.op (a i) • (H : Set G))
    (hb : doubleCoset g H K = ⋃ i, MulOpposite.op (b i) • (H : Set G))
    (hib : Function.Injective fun i ↦ MulOpposite.op (b i) • (H : Set G))
    (f : X → A) (hf : ∀ h ∈ H, ∀ x, f (h • x) = f x) :
    weightZeroSum a f = weightZeroSum b f := by
  funext x
  have hinv : ∀ h ∈ H, ∀ a : G, f ((h * a) • x) = f (a • x) := by
    intro h hh a
    simpa only [mul_smul] using hf h hh (a • x)
  exact (sum_eq_of_rightCosets H K g a ha hia (fun a => f (a • x)) hinv).symm.trans
    (sum_eq_of_rightCosets H K g b hb hib (fun a => f (a • x)) hinv)

end Erdos287.TauCetiPort.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/FirstIndexArithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
section

namespace Erdos287.SpectralGap.Hecke

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/SpectralGap/Hecke/SharpTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

noncomputable section

lemma adjoint_eq_of_sharp_leftInverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (B : F →L[ℂ] E) (d : ℝ) (hd : 0 ≤ d)
    (hA : ∀ x, ‖A x‖ ^ 2 = d * ‖x‖ ^ 2)
    (hB : ‖B‖ ≤ Real.sqrt d) (hBA : ∀ x, B (A x) = (d : ℂ) • x) :
    B.adjoint = A := by
  ext x
  have hi : (inner ℂ (B.adjoint x) (A x)).re = d * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hBA, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change ((d : ℂ) * (‖x‖ : ℂ) ^ 2).re = d * ‖x‖ ^ 2
    simp [pow_two, Complex.mul_re]
  have hn : ‖B.adjoint x‖ ≤ Real.sqrt d * ‖x‖ := by
    apply (B.adjoint.le_opNorm x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    exact (ContinuousLinearMap.adjoint.norm_map B).le.trans hB
  have hs : ‖B.adjoint x‖ ^ 2 ≤ d * ‖x‖ ^ 2 := by
    calc
      _ ≤ (Real.sqrt d * ‖x‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg x))).mpr hn
      _ = _ := by rw [mul_pow, Real.sq_sqrt hd]
  have he := norm_sub_sq (𝕜 := ℂ) (B.adjoint x) (A x)
  change ‖B.adjoint x - A x‖ ^ 2 = ‖B.adjoint x‖ ^ 2 -
    2 * (inner ℂ (B.adjoint x) (A x)).re + ‖A x‖ ^ 2 at he
  have hz : ‖B.adjoint x - A x‖ = 0 := by
    rw [hi, hA] at he
    nlinarith [norm_nonneg (B.adjoint x - A x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/HolomorphicPoincare/Sampling.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter

lemma norm_sub_le_integral_derivative {f f' : ℝ → ℂ}
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ ≤ ∫ t in a..b, ‖f' t‖ := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hf'.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_integral_norm hab

lemma norm_le_unitInterval_integral {f f' : ℝ → ℂ} (hf : Integrable f)
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) (a : ℝ) :
    ‖f a‖ ≤ ∫ t in a..a + 1, ‖f t‖ + ‖f' t‖ := by
  have hab : a ≤ a + 1 := by linarith
  have hp (s : ℝ) (hs : s ∈ Icc a (a + 1)) :
      ‖f a‖ ≤ ‖f s‖ + ∫ t in a..a + 1, ‖f' t‖ := by
    have hh : ‖f a‖ ≤ ‖f s‖ + ‖f s - f a‖ := by
      convert norm_sub_le (f s) (f s - f a) using 1 <;> abel
    apply hh.trans
    apply add_le_add le_rfl
    exact (norm_sub_le_integral_derivative hf' hd hs.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hf'.norm.intervalIntegrable)
  have hh := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hf.norm.intervalIntegrable.add intervalIntegrable_const) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hf.norm.intervalIntegrable
    intervalIntegrable_const, intervalIntegral.integral_const] at hh
  rw [intervalIntegral.integral_add hf.norm.intervalIntegrable hf'.norm.intervalIntegrable]
  simpa only [add_sub_cancel_left, smul_eq_mul, one_mul] using hh

theorem sampling_norm_summable_and_tsum_le {f f' : ℝ → ℂ} (hf : Integrable f)
    (hf' : Integrable f') (hd : ∀ t, HasDerivAt f (f' t) t) (a : ℝ) :
    Summable (fun k : ℤ => ‖f (a + k)‖) ∧
      (∑' k : ℤ, ‖f (a + k)‖) ≤ (∫ t : ℝ, ‖f t‖) + ∫ t : ℝ, ‖f' t‖ := by
  have hsum := ((hf.norm.add hf'.norm).hasSum_intervalIntegral a)
  simp only [Pi.add_apply] at hsum
  have hs : Summable (fun k : ℤ => ‖f (a + k)‖) :=
    hsum.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_le_unitInterval_integral hf hf' hd (a + k))
  refine ⟨hs, ?_⟩
  have hh := hs.tsum_le_tsum (fun k : ℤ => norm_le_unitInterval_integral hf hf' hd (a + (k : ℝ)))
    hsum.summable
  rw [hsum.tsum_eq, integral_add hf.norm hf'.norm] at hh
  exact hh

theorem finite_variation_le_integral {f f' : ℝ → ℂ} (hf' : Integrable f')
    (hd : ∀ t, HasDerivAt f (f' t) t) {q : ℕ} (hq : 0 < q) (a : ℝ) :
    (∑ j ∈ Finset.range (q - 1), ‖f (a + (j + 1 : ℕ) / q) - f (a + (j : ℝ) / q)‖) ≤
      ∫ t in a..a + 1, ‖f' t‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ ∑ j ∈ Finset.range (q - 1),
        ∫ t in (a + (j : ℝ) / q)..(a + (j + 1 : ℕ) / q), ‖f' t‖ := by
      apply Finset.sum_le_sum
      intro j hj
      apply norm_sub_le_integral_derivative hf' hd
      have hcast : (j : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.le_succ j
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hcast hqR.le)
    _ = ∫ t in a..a + ((q - 1 : ℕ) : ℝ) / q, ‖f' t‖ := by
      have hh := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ => a + (j : ℝ) / q) (n := q - 1)
        (fun j _ => hf'.norm.intervalIntegrable)
      simpa only [Nat.cast_zero, zero_div, add_zero] using hh
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl
        (by have := div_nonneg (Nat.cast_nonneg (q - 1)) hqR.le; linarith)
        (by have hh : ((q - 1 : ℕ) : ℝ) / q ≤ 1 := by
              rw [div_le_one hqR]
              exact_mod_cast Nat.sub_le q 1
            linarith)
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hf'.norm.intervalIntegrable

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ArithmeticFunction/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

open Nat Finset

namespace ArithmeticFunction

end ArithmeticFunction
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ForMathlib/Algebra/BigOperators/Finsupp/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

namespace Finsupp
variable {α M N : Type*} [Zero M] [CommMonoid N] {a : α} {b : M} {h : α → M → N}

end Finsupp
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ArithmeticFunction/ProdPrimePower.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

open Nat

namespace ArithmeticFunction
variable {R : Type*} [CommMonoidWithZero R]

variable {f : ℕ → ℕ → R}

end ArithmeticFunction
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ArithmeticFunction/Totient.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

namespace ArithmeticFunction

def totient : ArithmeticFunction ℕ where
  toFun := Nat.totient
  map_zero' := by simp

open zeta

end ArithmeticFunction
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ForMathlib/Data/Nat/Squarefree.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

open Finset

namespace Nat

end Nat
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ForMathlib/IsMultiplicativeOn.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

open Nat Set

namespace ArithmeticFunction

variable {R : Type*}

section IsMultiplicativeOn

structure IsMultiplicativeOn [MonoidWithZero R] (f : ArithmeticFunction R) (s : Set ℕ) : Prop where
  map_one : f 1 = 1
  map_mul_of_coprime : ∀ {m n : ℕ}, m ∈ s → n ∈ s → m.Coprime n → f (m * n) = f m * f n

end IsMultiplicativeOn

section IsTotallyMultiplicative

structure IsTotallyMultiplicative
    {R : Type*} [MonoidWithZero R] (f : ArithmeticFunction R) : Prop where
  map_one : f 1 = 1
  map_mul : ∀ {m n : ℕ}, f (m * n) = f m * f n

lemma IsTotallyMultiplicative.map_list_prod [MonoidWithZero R] {f : ArithmeticFunction R}
    (hf : f.IsTotallyMultiplicative) (l : List ℕ) : f l.prod = (l.map f).prod := by
  induction l <;> simp [hf.map_one, hf.map_mul, *]

lemma IsTotallyMultiplicative.map_prod [CommMonoidWithZero R] {f : ArithmeticFunction R}
    (hf : f.IsTotallyMultiplicative) {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.cons_induction <;> simp [hf.map_one, hf.map_mul, *]

end IsTotallyMultiplicative

section toMultiplicative

variable [MonoidWithZero R] {f : ArithmeticFunction R} {s : Set ℕ}

end toMultiplicative

section onSquarefree

section monoid
variable [MonoidWithZero R] {f : ArithmeticFunction R}

end monoid

section comm_monoid
variable [CommMonoidWithZero R] {f : ArithmeticFunction R}

end comm_monoid

end onSquarefree

section IsSubmultiplicative

def IsSubmultiplicativeOn [Mul R] [Zero R] [Preorder R]
    (f : ArithmeticFunction R) (s : Set ℕ) : Prop :=
  ∀ m ∈ s, ∀ n ∈ s, f (m * n) ≤ f m * f n

def IsSubmultiplicative [Mul R] [Zero R] [Preorder R] (f : ArithmeticFunction R) : Prop :=
  ∀ m n : ℕ, f (m * n) ≤ f m * f n

section Basic

lemma IsSubmultiplicative.isSubmultiplicativeOn
    [Mul R] [Zero R] [Preorder R] {f : ArithmeticFunction R}
    (hf : f.IsSubmultiplicative) (s : Set ℕ) : f.IsSubmultiplicativeOn s :=
  fun m _ n _ ↦ hf m n

lemma IsSubmultiplicativeOn.mono [Mul R] [Zero R] [Preorder R]
    {f : ArithmeticFunction R} {s t : Set ℕ} (hf : f.IsSubmultiplicativeOn s) (hts : t ⊆ s) :
    f.IsSubmultiplicativeOn t :=
  fun m hm n hn ↦ hf m (hts hm) n (hts hn)

open Finset in

lemma IsSubmultiplicative.mul [CommSemiring R] [PartialOrder R] [CanonicallyOrderedAdd R]
    [IsOrderedMonoid R] {f g : ArithmeticFunction R}
    (hf : f.IsSubmultiplicative) (hg : g.IsSubmultiplicative) :
    (f * g).IsSubmultiplicative := by
  have conv : ∀ n : ℕ, (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := fun n ↦ by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b)]
  intro M N
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  rcases eq_or_ne N 0 with rfl | hN
  · positivity
  set S := M.divisors ×ˢ N.divisors with hS
  set π : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2 with hπ
  calc (f * g) (M * N)
      = ∑ d ∈ S.image π, f d * g (M * N / d) := by
        rw [conv, Nat.divisors_mul, Finset.mul_def]
    _ ≤ ∑ x ∈ S, f (π x) * g (M * N / π x) := by
        refine le_trans ?_ (le_of_eq (Finset.sum_fiberwise_of_maps_to
          (fun x hx ↦ mem_image_of_mem π hx) (fun x ↦ f (π x) * g (M * N / π x))))
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hj
        exact single_le_sum (f := fun i ↦ f (π i) * g (M * N / π i)) (fun _ _ ↦ zero_le)
          (mem_filter.mpr ⟨hx₀, rfl⟩)
    _ ≤ ∑ x ∈ S, (f x.1 * g (M / x.1)) * (f x.2 * g (N / x.2)) := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        obtain ⟨a, b⟩ := x
        simp only [hS, mem_product, Nat.mem_divisors] at hx
        calc f (π (a, b)) * g (M * N / π (a, b))
            = f (a * b) * g (M / a * (N / b)) := by
              rw [hπ, Nat.div_mul_div_comm hx.1.1 hx.2.1]
          _ ≤ (f a * f b) * (g (M / a) * g (N / b)) := mul_le_mul' (hf a b) (hg _ _)
          _ = (f a * g (M / a)) * (f b * g (N / b)) := by ring
    _ = (f * g) M * (f * g) N := by
        rw [conv M, conv N, sum_mul_sum, ← Finset.sum_product', hS]

theorem IsSubmultiplicative.pow [CommSemiring R] [PartialOrder R] [CanonicallyOrderedAdd R]
    [IsOrderedMonoid R] {f : ArithmeticFunction R}
    (hf : f.IsSubmultiplicative) {k : ℕ} : IsSubmultiplicative (f ^ k) := by
  induction k with
  | zero =>
    intro a b
    simp only [pow_zero, ArithmeticFunction.one_apply, mul_eq_one, mul_ite, mul_one, mul_zero]
    grind
  | succ k hk => exact pow_succ f k ▸ hk.mul hf

end Basic

section Prod

variable [CommMonoidWithZero R] [Preorder R] [IsOrderedMonoid R] {f : ArithmeticFunction R}

lemma IsSubmultiplicativeOn.map_list_prod {s : Submonoid ℕ}
    (hf : f.IsSubmultiplicativeOn (s : Set ℕ)) (hf1 : f 1 ≤ 1) {l : List ℕ}
    (hl : ∀ a ∈ l, a ∈ s) : f l.prod ≤ (l.map f).prod := by
  induction l with
  | nil => simpa using hf1
  | cons a l ih =>
    have hl' : ∀ b ∈ l, b ∈ s := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (hf a (hl a List.mem_cons_self) _ (s.list_prod_mem hl')).trans
      (mul_le_mul_right (ih hl') _)

lemma IsSubmultiplicativeOn.map_prod {s : Submonoid ℕ}
    (hf : f.IsSubmultiplicativeOn (s : Set ℕ)) (hf1 : f 1 ≤ 1) {ι : Type*} {t : Finset ι}
    {g : ι → ℕ} (hg : ∀ i ∈ t, g i ∈ s) : f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using hf1
  | cons a t ha ih =>
    have hg' : ∀ i ∈ t, g i ∈ s := fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (hf _ (hg a (Finset.mem_cons_self _ _)) _ (s.prod_mem hg')).trans
      (mul_le_mul_right (ih hg') _)

lemma IsSubmultiplicative.map_list_prod (hf : f.IsSubmultiplicative) (hf1 : f 1 ≤ 1) (l : List ℕ) :
    f l.prod ≤ (l.map f).prod :=
  (hf.isSubmultiplicativeOn ((⊤ : Submonoid ℕ) : Set ℕ)).map_list_prod hf1
    (fun a _ ↦ Submonoid.mem_top a)

lemma IsSubmultiplicative.map_prod (hf : f.IsSubmultiplicative) (hf1 : f 1 ≤ 1) {ι : Type*}
    (t : Finset ι) (g : ι → ℕ) : f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i) :=
  (hf.isSubmultiplicativeOn ((⊤ : Submonoid ℕ) : Set ℕ)).map_prod hf1
    (fun i _ ↦ Submonoid.mem_top (g i))

end Prod

end IsSubmultiplicative

end ArithmeticFunction

section toTotallyMultiplicative

open ArithmeticFunction

namespace Function

def toTotallyMultiplicative {R : Type*} [CommMonoidWithZero R] (f : ℕ → R) : ArithmeticFunction R :=
  toArithmeticFunction <| fun n ↦ n.factorization.prod (fun p k ↦ (f p) ^ k)

variable {R : Type*} [CommMonoidWithZero R] (f : ℕ → R)

end Function

section
variable {R : Type*} [CommMonoidWithZero R]

end

namespace Function

variable {R : Type*} [CommMonoidWithZero R] (f : ℕ → R)

end Function

end toTotallyMultiplicative
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ArithmeticFunction/FunctionG.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

open Nat Finset
open ArithmeticFunction zeta Moebius

namespace ArithmeticFunction

variable {R : Type*} [CommRing R]

end ArithmeticFunction
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ForMathlib/NumberTheory/Divisors.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

open Finset

namespace Nat

end Nat
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/ForMathlib/NumberTheory/ArithmeticFunction/Moebius.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section


open Nat Finset

namespace ArithmeticFunction

open Moebius

end ArithmeticFunction
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/Discrete/FinMulAntidiag.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
section

open Finset Nat

namespace Nat

def finMulAntidiagLE (ι : Type*) [Fintype ι] [DecidableEq ι] (R : ℕ) : Finset (ι → ℕ) :=
  {r ∈ Fintype.piFinset fun _ : ι ↦ Icc 1 R | ∏ i, r i ≤ R}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℕ} {r : ι → ℕ}

@[simp] theorem mem_finMulAntidiagLE_iff :
    r ∈ finMulAntidiagLE ι R ↔ ∏ i, r i ≤ R ∧ ∀ i, r i ≠ 0 := by
  simp only [finMulAntidiagLE, mem_filter, Fintype.mem_piFinset, mem_Icc, one_le_iff_ne_zero]
  refine ⟨by grind, fun H ↦ ⟨fun i ↦ ⟨H.2 i, ?_⟩, H.1⟩⟩
  refine (le_of_dvd ?_ (dvd_prod_of_mem _ (mem_univ i))).trans H.1
  simp [prod_eq_zero_iff, pos_iff_ne_zero, H.2]

end Nat
end
end

-- Source: Erdos287/SieveWeights/PrimeGapsTheory/Sieve/PermissibleSupport/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math

Modified for Erdős 287: local imports and explicit mathlib dependencies.
-/
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

open Nat Finset

variable {k : ℕ} (R W : ℕ) (d : Fin k → ℕ)

section Conditions

namespace Finset

variable (k) in

noncomputable def permissibleSupport : Finset (Fin k → ℕ) :=
  { d ∈ finMulAntidiagLE (Fin k) R | (∏ i, d i).Coprime W ∧ Squarefree (∏ i, d i) }

variable {R W d}

theorem mem_permissibleSupport_iff : d ∈ permissibleSupport k R W ↔
    ∏ i, d i ≤ R ∧ (∏ i, d i).Coprime W ∧ Squarefree (∏ i, d i) := by
  simp_rw [permissibleSupport, mem_filter, mem_finMulAntidiagLE_iff]
  refine and_congr_left fun ⟨h₂, h₃⟩ ↦ ?_
  grind [prod_ne_zero_iff.mp h₃.ne_zero]

theorem mem_permissibleSupport_iff' : d ∈ permissibleSupport k R W ↔
    (∀ i, d i ≠ 0) ∧ ∏ i, d i ≤ R ∧ (∏ i, d i).Coprime W ∧ Squarefree (∏ i, d i) := by
  simp_rw [mem_permissibleSupport_iff]
  refine .symm <| and_iff_right_of_imp fun ⟨h₁, h₂, h₃⟩ ↦ ?_
  grind [prod_ne_zero_iff.mp h₃.ne_zero]

theorem mem_permissibleSupport_of_dvd {r : Fin k → ℕ} (hr : r ∈ permissibleSupport k R W)
    (hdvd : ∀ i, d i ∣ r i) : d ∈ permissibleSupport k R W := by
  rw [mem_permissibleSupport_iff'] at hr
  rw [mem_permissibleSupport_iff]
  have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ (by grind)
  grw [le_of_dvd (prod_pos (by grind)) hdr]
  exact ⟨hr.2.1, hr.2.2.1.of_dvd_left hdr, hr.2.2.2.squarefree_of_dvd hdr⟩

theorem squarefree_of_mem_permissibleSupport {r : Fin k → ℕ} (hr : r ∈ permissibleSupport k R W)
    (i : Fin k) : Squarefree (r i) := by
  rw [mem_permissibleSupport_iff] at hr
  exact hr.2.2.squarefree_of_dvd <| dvd_prod_of_mem _ <| by simp

end Finset

end Conditions

section HasPermissibleSupport

variable (l : (Fin k → ℕ) →₀ ℝ)

def Finsupp.HasPermissibleSupport : Prop := l.support ⊆ permissibleSupport k R W

variable {R W} {l}

namespace Finsupp

lemma hasPermissibleSupport_iff_forall : l.HasPermissibleSupport R W ↔ ∀ d, l d ≠ 0 →
      ∏ i, d i ≤ R ∧ (∏ i, d i).Coprime W ∧ Squarefree (∏ i, d i) := by
  simp [HasPermissibleSupport, mem_permissibleSupport_iff, Finset.subset_iff]

lemma HasPermissibleSupport.of_forall
    (h : ∀ d, l d ≠ 0 → ∏ i, d i ≤ R ∧ (∏ i, d i).Coprime W ∧ Squarefree (∏ i, d i)) :
    l.HasPermissibleSupport R W := hasPermissibleSupport_iff_forall.mpr h

namespace HasPermissibleSupport

lemma squarefree_of_ne_zero (hl : l.HasPermissibleSupport R W) {d : Fin k → ℕ}
    (hd : l d ≠ 0) (i : Fin k) : Squarefree (d i) :=
  squarefree_of_mem_permissibleSupport (hl <| by simpa) _

end Finsupp.HasPermissibleSupport
end HasPermissibleSupport
end
end

-- Source: Erdos287/DivisorTuples.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287

end Erdos287
end

-- Source: Erdos287/EulerFactors.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.EulerFactors

open scoped BigOperators

noncomputable section

lemma log_one_sub_remainder {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z) + z‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le
    (show ‖-z‖ < 1 by rw [norm_neg]; linarith)
  simp only [norm_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
  apply h.trans
  rw [← div_eq_mul_inv, div_div]
  apply (div_le_iff₀ (by linarith : 0 < (1 - ‖z‖) * 2)).mpr
  nlinarith [sq_nonneg ‖z‖]

def coordinateLog (x : ℝ) (a b c : ℂ) : ℂ :=
  Complex.log (1 - x * a) + Complex.log (1 - x * b) - Complex.log (1 - x * c)

end

end Erdos287.EulerFactors
end

-- Source: Erdos287/EulerFactors/Infinite.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.EulerFactors

noncomputable section

open Filter Topology

end

end Erdos287.EulerFactors
end

-- Source: Erdos287/SmallConductor/Bounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
/-
Released under Apache 2.0 license; see LICENSE in this directory.
Adapted from lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean.
Changes: local namespace, direct mathlib imports, restricted to nonprincipal
characters and the bounded Abel transform.
-/
section
noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
open scoped Classical

namespace Erdos287.SmallConductor

section Transform

variable {r : ℝ → ℂ} {C : ℝ} {s : ℂ}

lemma norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) {t : ℝ} (ht : 1 < t) :
    ‖r t * t ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht), neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)

lemma integrableOn_mul_cpow_of_bounded (hr : Measurable r) (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C)
    (hs : 0 < s.re) : IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(s + 1))) (Ioi 1) := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  exact ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

lemma norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(s + 1))‖ ≤ C / s.re := by
  have h_exp : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt h_exp one_pos).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h_exp one_pos, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}

end Erdos287.SmallConductor
end
end

-- Source: Erdos287/ZetaApprox.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ZetaApprox

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Asymptotics

def floorRemainder (t : ℝ) : ℂ := (⌊t⌋₊ : ℂ) - t

lemma floorRemainder_measurable : Measurable floorRemainder := by
  unfold floorRemainder
  fun_prop

lemma norm_floorRemainder (t : ℝ) (ht : 1 < t) : ‖floorRemainder t‖ ≤ 1 := by
  have hfloor := Nat.floor_le (show 0 ≤ t by linarith)
  have hfloor' := Nat.lt_floor_add_one t
  have heq : floorRemainder t = (((⌊t⌋₊ : ℝ) - t : ℝ) : ℂ) := by
    simp [floorRemainder]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

def remainderIntegral (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), floorRemainder t * (t : ℂ) ^ (-(s + 1))

lemma norm_remainderIntegral {s : ℂ} (hs : 0 < s.re) :
    ‖remainderIntegral s‖ ≤ 1 / s.re :=
  SmallConductor.norm_integral_mul_cpow_le norm_floorRemainder hs

lemma zeta_integral_identity {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * (remainderIntegral s + 1 / (s - 1)) := by
  have hO : (fun M : ℕ => ∑ _n ∈ Finset.Icc 1 M, ‖(1 : ℂ)‖) =O[atTop]
      (fun M : ℕ => (M : ℝ) ^ (1 : ℝ)) := by
    refine isBigO_of_le _ (fun M => ?_)
    simp [Real.rpow_one]
  have hseries := LSeries_eq_mul_integral' (fun _ : ℕ => (1 : ℂ)) zero_le_one hs hO
  have hmain : 1 / (s - 1) = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs : (-s).re < -1) one_pos,
      ofReal_one, one_cpow, neg_add_eq_sub, ← neg_sub s, neg_div_neg_eq]
  have hint : IntegrableOn (fun t : ℝ => floorRemainder t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    SmallConductor.integrableOn_mul_cpow_of_bounded floorRemainder_measurable
      norm_floorRemainder (by linarith)
  have hmainint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs : (-s).re < -1) one_pos
  rw [← LSeries_one_eq_riemannZeta hs]
  change LSeries (fun _ : ℕ => (1 : ℂ)) s = _
  rw [hseries, remainderIntegral, hmain, ← integral_add hint hmainint]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 1 < t at ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith : t ≠ 0)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [floorRemainder, neg_add, cpow_add _ _ ht0, cpow_neg_one]
  field

theorem norm_zeta_sub_pole {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - 1 / (s - 1)‖ ≤ 1 + ‖s‖ / s.re := by
  have hs0 : s - 1 ≠ 0 := by
    apply ne_zero_of_re_pos
    simpa using hs
  have heq : riemannZeta s - 1 / (s - 1) = 1 + s * remainderIntegral s := by
    rw [zeta_integral_identity hs]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖s * remainderIntegral s‖ := norm_add_le (1 : ℂ) (s * remainderIntegral s)
    _ ≤ 1 + ‖s‖ * (1 / s.re) := by
      rw [norm_one, norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (norm_remainderIntegral (s := s) (by linarith)) (norm_nonneg s))
    _ = _ := by ring

end

end Erdos287.ZetaApprox
end

-- Source: Erdos287/DoubleHeight/FourierTensor.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set FourierTransform
open scoped FourierTransform RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def logProbe (χ : ℝ → ℝ) (t u : ℝ) : ℂ :=
  (χ u : ℂ) * Complex.exp (((2 * Real.pi * t * u : ℝ) : ℂ) * Complex.I)

def tensorCharacter (ξ : Plane) (u v : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (ξ 0 * u + ξ 1 * v) : ℝ) : ℂ) * Complex.I)

lemma logProbe_norm (χ : ℝ → ℝ) (t u : ℝ) : ‖logProbe χ t u‖ = |χ u| := by
  simp only [logProbe, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma star_logProbe (χ : ℝ → ℝ) (t u : ℝ) : star (logProbe χ t u) = logProbe χ (-t) u := by
  simp only [logProbe, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma logProbe_tensor (χ ψ : ℝ → ℝ) (ξ : Plane) (u v : ℝ) :
    logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v) =
      ((χ u * ψ v : ℝ) : ℂ) * tensorCharacter ξ u v := by
  rw [star_logProbe, neg_neg]
  let z := (((2 * Real.pi * ξ 0 * u : ℝ) : ℂ) * Complex.I)
  let w := (((2 * Real.pi * ξ 1 * v : ℝ) : ℂ) * Complex.I)
  change (χ u : ℂ) * Complex.exp z * ((ψ v : ℂ) * Complex.exp w) = _
  calc
    _ = ((χ u * ψ v : ℝ) : ℂ) * (Complex.exp z * Complex.exp w) := by push_cast; ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      unfold tensorCharacter
      congr 1
      dsimp only [z, w]
      push_cast
      ring

lemma fourier_inverse_tensor (B : SchwartzMap Plane ℂ) (u v : ℝ) :
    (∫ ξ : Plane, tensorCharacter ξ u v * (𝓕 B) ξ) = B !₂[u, v] := by
  have hi0 : (𝓕⁻ (𝓕 B : SchwartzMap Plane ℂ) : SchwartzMap Plane ℂ) = B := fourierInv_fourier_eq B
  have hi := congrArg (fun f : SchwartzMap Plane ℂ => f !₂[u, v]) hi0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  have hinner (ξ : Plane) : inner ℝ ξ !₂[u, v] = ξ 0 * u + ξ 1 * v := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.inner_apply]
  simpa only [hinner, smul_eq_mul, tensorCharacter] using hi

theorem fourier_tensor_decomposition (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχ : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψ : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1) (u v : ℝ) :
    B !₂[u, v] = ∫ ξ : Plane, (𝓕 B) ξ * (logProbe χ (ξ 0) u * star (logProbe ψ (-ξ 1) v)) := by
  calc
    _ = ((χ u * ψ v : ℝ) : ℂ) * B !₂[u, v] := by
      by_cases hz : B !₂[u, v] = 0
      · simp only [hz, mul_zero]
      · rw [hχ u v hz, hψ u v hz, one_mul, Complex.ofReal_one, one_mul]
    _ = ((χ u * ψ v : ℝ) : ℂ) * ∫ ξ : Plane, tensorCharacter ξ u v * (𝓕 B) ξ := by
      rw [fourier_inverse_tensor]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun ξ => by dsimp only; rw [logProbe_tensor]; ring)

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/BilinearTensor.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [CompleteSpace G]

def logKernelAverage (χ : ℝ → ℝ) (K : ℝ → E) (t : ℝ) : E := ∫ u : ℝ, logProbe χ t u • K u

lemma integrable_logProbe_kernel {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : ℝ → E} (hK : Continuous K) (t : ℝ) : Integrable (fun u : ℝ => logProbe χ t u • K u) := by
  have hc : Continuous (fun u : ℝ => logProbe χ t u • K u) := by unfold logProbe; fun_prop
  have hs : HasCompactSupport (fun u : ℝ => logProbe χ t u • K u) := by
    apply HasCompactSupport.of_support_subset_isCompact hcχ.isCompact
    intro u hu
    apply subset_tsupport
    intro hzero
    exact hu (by simp only [logProbe, hzero, Complex.ofReal_zero, zero_mul, zero_smul])
  exact hc.integrable_of_hasCompactSupport hs

lemma integrable_cutoff_kernel_norm {χ : ℝ → ℝ} (hχ : Continuous χ) (hcχ : HasCompactSupport χ)
    {K : ℝ → E} (hK : Continuous K) : Integrable (fun u : ℝ => |χ u| * ‖K u‖) := by
  have hi := (integrable_logProbe_kernel hχ hcχ hK 0).norm
  simpa only [norm_smul, logProbe_norm] using hi

lemma integrable_fourier_bilinear_tensor (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    Integrable (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 •
      M (logProbe χ (p.1 0) p.2.1 • K p.2.1) (logProbe ψ (p.1 1) p.2.2 • L p.2.2))
      ((volume : Measure Plane).prod ((volume : Measure ℝ).prod volume)) := by
  have hiK := integrable_cutoff_kernel_norm hχ hcχ hK
  have hiL := integrable_cutoff_kernel_norm hψ hcψ hL
  have hF : Integrable (fun ξ : Plane => ‖(𝓕 B) ξ‖) (volume : Measure Plane) := (𝓕 B).integrable.norm
  have hprod := hF.mul_prod ((hiK.mul_prod hiL).const_mul ‖M‖)
  have hcont : Continuous (fun p : Plane × (ℝ × ℝ) => (𝓕 B) p.1 •
      M (logProbe χ (p.1 0) p.2.1 • K p.2.1) (logProbe ψ (p.1 1) p.2.2 • L p.2.2)) := by
    unfold logProbe
    fun_prop
  apply hprod.mono' hcont.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  rw [norm_smul]
  have hh := M.le_opNorm₂ (logProbe χ (p.1 0) p.2.1 • K p.2.1)
    (logProbe ψ (p.1 1) p.2.2 • L p.2.2)
  simp only [norm_smul, logProbe_norm] at hh
  have hm := mul_le_mul_of_nonneg_left hh (norm_nonneg ((𝓕 B) p.1))
  convert hm using 1 <;> ring

theorem fourier_bilinear_tensor (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    (hχone : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψone : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    (∫ p : ℝ × ℝ, B !₂[p.1, p.2] • M (K p.1) (L p.2)) =
      ∫ ξ : Plane, (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1)) := by
  have hi := integrable_fourier_bilinear_tensor B hχ hψ hcχ hcψ hK hL M
  have hpoint (p : ℝ × ℝ) : B !₂[p.1, p.2] • M (K p.1) (L p.2) =
      ∫ ξ : Plane, (𝓕 B) ξ • M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) := by
    have he := fourier_tensor_decomposition B χ ψ hχone hψone p.1 p.2
    rw [he, ← integral_smul_const]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ξ
    dsimp only
    rw [star_logProbe, neg_neg]
    simp only [map_smul, smul_apply, smul_smul]
    exact congrArg (fun c : ℂ => c • M (K p.1) (L p.2)) (by ring)
  have hsep (ξ : Plane) : (∫ p : ℝ × ℝ, (𝓕 B) ξ •
      M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1)) := by
    rw [integral_smul]
    exact congrArg ((𝓕 B) ξ • ·)
      (integral_prod_bilin M (integrable_logProbe_kernel hχ hcχ hK _) (integrable_logProbe_kernel hψ hcψ hL _))
  have h1 : (∫ p : ℝ × ℝ, B !₂[p.1, p.2] • M (K p.1) (L p.2)) =
      ∫ p : ℝ × ℝ, ∫ ξ : Plane, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have h2 : (∫ p : ℝ × ℝ, ∫ ξ : Plane, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      ∫ ξ : Plane, ∫ p : ℝ × ℝ, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2) :=
    (integral_integral_swap (μ := (volume : Measure Plane)) (ν := (volume : Measure (ℝ × ℝ)))
      (f := fun (ξ : Plane) (p : ℝ × ℝ) => ((𝓕 B : SchwartzMap Plane ℂ) ξ : ℂ) •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) hi).symm
  have h3 : (∫ ξ : Plane, ∫ p : ℝ × ℝ, (𝓕 B) ξ •
        M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      ∫ ξ : Plane, (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1)) :=
    integral_congr_ae (Filter.Eventually.of_forall hsep)
  exact h1.trans (h2.trans h3)
end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/BilinearAverages.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set
open scoped FourierTransform

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [CompleteSpace G]

lemma integrable_fourier_kernel_averages (B : SchwartzMap Plane ℂ)
    {χ ψ : ℝ → ℝ} (hχ : Continuous χ) (hψ : Continuous ψ) (hcχ : HasCompactSupport χ) (hcψ : HasCompactSupport ψ)
    {K : ℝ → E} {L : ℝ → F} (hK : Continuous K) (hL : Continuous L) (M : E →L[ℂ] F →L[ℂ] G) :
    Integrable (fun ξ : Plane => (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1))) := by
  have hi := (integrable_fourier_bilinear_tensor B hχ hψ hcχ hcψ hK hL M).integral_prod_left
  change Integrable (fun ξ : Plane => ∫ p : ℝ × ℝ, (𝓕 B) ξ •
    M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) at hi
  have he : (fun ξ : Plane => ∫ p : ℝ × ℝ, (𝓕 B) ξ •
      M (logProbe χ (ξ 0) p.1 • K p.1) (logProbe ψ (ξ 1) p.2 • L p.2)) =
      (fun ξ : Plane => (𝓕 B) ξ • M (logKernelAverage χ K (ξ 0)) (logKernelAverage ψ L (ξ 1))) := by
    funext ξ
    rw [integral_smul]
    congr 1
    exact integral_prod_bilin M (integrable_logProbe_kernel hχ hcχ hK _) (integrable_logProbe_kernel hψ hcψ hL _)
  rw [he] at hi
  exact hi

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/PositiveProbes.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter
open scoped Topology FourierTransform

def positiveProbe (χ : ℝ → ℝ) (t a : ℝ) : ℂ :=
  if 0 < a then logProbe χ t (Real.log a) else 0

lemma positiveProbe_support {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {a : ℝ} (ha : positiveProbe χ t a ≠ 0) :
    Real.exp A ≤ a ∧ a ≤ Real.exp B := by
  have hap : 0 < a := by by_contra h; exact ha (by simp only [positiveProbe, ite_eq_right h])
  have hχa : χ (Real.log a) ≠ 0 := by
    intro hz
    exact ha (by simp only [positiveProbe, ite_eq_left hap, logProbe, hz, Complex.ofReal_zero, zero_mul])
  have hs := hχ _ hχa
  constructor
  · simpa only [Real.exp_log hap] using Real.exp_le_exp.mpr hs.1
  · simpa only [Real.exp_log hap] using Real.exp_le_exp.mpr hs.2

lemma positiveProbe_zero_below {χ : ℝ → ℝ} {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) {a : ℝ} (ha : a < Real.exp A) :
    positiveProbe χ t a = 0 := by
  by_contra h
  exact (not_lt_of_ge (positiveProbe_support hχ t h).1) ha

lemma positiveProbe_continuous {χ : ℝ → ℝ} (hc : Continuous χ) {A B : ℝ}
    (hχ : ∀ u, χ u ≠ 0 → A ≤ u ∧ u ≤ B) (t : ℝ) : Continuous (positiveProbe χ t) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : 0 < a
  · have hlog : ContinuousAt Real.log a := Real.continuousAt_log ha.ne'
    have hχlog := (Complex.continuous_ofReal.comp hc).continuousAt.comp (f := Real.log) (x := a) hlog
    have hphase : ContinuousAt (fun a : ℝ =>
        Complex.exp (((2 * Real.pi * t * Real.log a : ℝ) : ℂ) * Complex.I)) a := by fun_prop
    apply (hχlog.mul hphase).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ha] with b hb
    simp only [positiveProbe, ite_eq_left hb, logProbe, Function.comp_apply, Pi.mul_apply]
  · have hb : a < Real.exp A := lt_of_le_of_lt (le_of_not_gt ha) (Real.exp_pos A)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hb] with b hb
    exact positiveProbe_zero_below hχ t hb

lemma positiveProbe_norm (χ : ℝ → ℝ) (t a : ℝ) :
    ‖positiveProbe χ t a‖ = if 0 < a then |χ (Real.log a)| else 0 := by
  by_cases ha : 0 < a <;> simp only [positiveProbe, ha, ↓reduceIte, logProbe_norm, norm_zero]

lemma physical_fourier_tensor_decomposition (B : SchwartzMap Plane ℂ) (χ ψ : ℝ → ℝ)
    (hχ : ∀ u v, B !₂[u, v] ≠ 0 → χ u = 1) (hψ : ∀ u v, B !₂[u, v] ≠ 0 → ψ v = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    B !₂[Real.log a, Real.log b] =
      ∫ ξ : Plane, (𝓕 B) ξ * (positiveProbe χ (ξ 0) a * star (positiveProbe ψ (-ξ 1) b)) := by
  simpa only [positiveProbe, ite_eq_left ha, ite_eq_left hb] using fourier_tensor_decomposition B χ ψ hχ hψ (Real.log a) (Real.log b)

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/LogWindow.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open Set
open scoped Topology ContDiff

def logWindowRadius (A C : ℝ) : ℝ := |A| + |C| + 1

def logWindowBump (A C : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := logWindowRadius A C
  rOut := logWindowRadius A C + 1
  rIn_pos := by unfold logWindowRadius; positivity
  rIn_lt_rOut := by linarith

def logWindow (A C : ℝ) : ℝ → ℝ := logWindowBump A C

theorem logWindow_contDiff (A C : ℝ) : ContDiff ℝ ∞ (logWindow A C) := (logWindowBump A C).contDiff

theorem logWindow_hasCompactSupport (A C : ℝ) : HasCompactSupport (logWindow A C) :=
  (logWindowBump A C).hasCompactSupport

theorem logWindow_eq_one {A C x : ℝ} (hA : A ≤ x) (hC : x ≤ C) : logWindow A C x = 1 := by
  apply (logWindowBump A C).one_of_mem_closedBall
  change dist x 0 ≤ logWindowRadius A C
  rw [Real.dist_eq, sub_zero]
  apply abs_le.mpr
  unfold logWindowRadius
  constructor <;> linarith [le_abs_self C, neg_abs_le A, abs_nonneg A, abs_nonneg C]

theorem logWindow_support {A C x : ℝ} (hx : logWindow A C x ≠ 0) :
    -(logWindowRadius A C + 1) ≤ x ∧ x ≤ logWindowRadius A C + 1 := by
  have hh : x ∈ Function.support (logWindowBump A C) := hx
  rw [ContDiffBump.support_eq] at hh
  have ha : |x| < logWindowRadius A C + 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, logWindowBump] using hh
  exact ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/WatsonCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

def logSumDifference (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.1 - p.2)

theorem logSumDifference_map :
    Measure.map logSumDifference volume = (1 / 2 : ℝ≥0∞) • volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hA : A.det = -2 := by norm_num [A, Matrix.det_fin_two]
  have he : (logSumDifference ∘ MeasurableEquiv.finTwoArrow) =
      MeasurableEquiv.finTwoArrow ∘ Matrix.toLin' A := by
    ext p <;> simp [logSumDifference, A, Matrix.toLin'_apply, Matrix.mulVec,
      sub_eq_add_neg, MeasurableEquiv.finTwoArrow, Matrix.vecHead, Matrix.vecTail]
  have h := congrArg (Measure.map MeasurableEquiv.finTwoArrow)
    (Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hA]; norm_num))
  rw [Measure.map_smul _ MeasurableEquiv.finTwoArrow.measurable.aemeasurable] at h
  rw [Measure.map_map MeasurableEquiv.finTwoArrow.measurable (by fun_prop), ← he,
    ← Measure.map_map (by unfold logSumDifference; fun_prop)
      MeasurableEquiv.finTwoArrow.measurable,
    (volume_preserving_finTwoArrow ℝ).map_eq, hA] at h
  norm_num at h ⊢
  have hs : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hs] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_logSumDifference {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ p, f (logSumDifference p)) = (1 / 2 : ℝ) • ∫ p, f p := by
  rw [← integral_map (by unfold logSumDifference; fun_prop) hf.aestronglyMeasurable,
    logSumDifference_map, integral_smul_measure]
  norm_num

theorem integrable_logSumDifference {f : ℝ × ℝ → E} (hf : Integrable f) :
    Integrable (fun p => f (logSumDifference p)) := by
  have hi : Integrable f (Measure.map logSumDifference volume) := by
    rw [logSumDifference_map]
    exact hf.smul_measure (by norm_num)
  exact hi.comp_measurable (by unfold logSumDifference; fun_prop)

theorem integral_scaled_sinh (f : ℝ → E) {P : ℝ} (hP : 0 < P) :
    (∫ t : ℝ, (P * Real.cosh t) • f (P * Real.sinh t)) = ∫ d : ℝ, f d := by
  have him : (fun t : ℝ => P * Real.sinh t) '' univ = univ := by
    apply Set.eq_univ_of_forall
    intro d
    obtain ⟨t, ht⟩ := Real.sinh_surjective (d / P)
    exact ⟨t, mem_univ _, by dsimp only; rw [ht]; field_simp⟩
  have hinj : Function.Injective (fun t : ℝ => P * Real.sinh t) :=
    (mul_right_injective₀ hP.ne').comp Real.sinh_injective
  have hd (t : ℝ) := (Real.hasDerivAt_sinh t).const_mul P
  have hi := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (mul_pos hP (Real.cosh_pos _))] using hi.symm

theorem integral_scaled_exp (f : ℝ → E) :
    (∫ q : ℝ, (2 * Real.exp q) • f (2 * Real.exp q)) = ∫ P in Ioi (0 : ℝ), f P := by
  have him : (fun q : ℝ => 2 * Real.exp q) '' univ = Ioi (0 : ℝ) := by
    ext P
    constructor
    · rintro ⟨q, _, rfl⟩
      exact mul_pos (by norm_num) (Real.exp_pos _)
    · intro hP
      refine ⟨Real.log (P / 2), mem_univ _, ?_⟩
      dsimp only
      rw [Real.exp_log (by exact div_pos hP (by norm_num))]
      ring
  have hinj : Function.Injective (fun q : ℝ => 2 * Real.exp q) :=
    (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0)).comp Real.exp_injective
  have hi := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun q _ => ((Real.hasDerivAt_exp q).const_mul 2).hasDerivWithinAt) hinj.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _))] using hi.symm

def watsonLogP (p : ℝ × ℝ) : ℝ := 2 * Real.exp ((p.1 + p.2) / 2)
def watsonLogD (p : ℝ × ℝ) : ℝ := Real.exp p.1 - Real.exp p.2
def watsonLogJacobian (p : ℝ × ℝ) : ℝ :=
  watsonLogP p * (Real.exp p.1 + Real.exp p.2) / 2

lemma watsonLogP_sumDifference (q t : ℝ) :
    watsonLogP (logSumDifference (q, t)) = 2 * Real.exp q := by
  simp only [watsonLogP, logSumDifference]
  congr 2
  ring

lemma watsonLogD_sumDifference (q t : ℝ) :
    watsonLogD (logSumDifference (q, t)) = 2 * Real.exp q * Real.sinh t := by
  simp only [watsonLogD, logSumDifference, Real.exp_add, Real.exp_sub, Real.sinh_eq]
  rw [div_eq_mul_inv, ← Real.exp_neg]
  ring

lemma watsonLogJacobian_sumDifference (q t : ℝ) :
    watsonLogJacobian (logSumDifference (q, t)) =
      (1 / 2 : ℝ) * ((2 * Real.exp q) * ((2 * Real.exp q) * Real.cosh t)) := by
  rw [watsonLogJacobian, watsonLogP_sumDifference]
  simp only [logSumDifference, Real.exp_add, Real.exp_sub, Real.cosh_eq]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  ring

theorem integral_watson_log_coordinates (F : ℝ × ℝ → E)
    (hc : Continuous (fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p)))
    (hi : Integrable (fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p))) :
    (∫ p : ℝ × ℝ, watsonLogJacobian p • F (watsonLogP p, watsonLogD p)) =
      ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, F (P, d) := by
  let f : ℝ × ℝ → E := fun p => watsonLogJacobian p • F (watsonLogP p, watsonLogD p)
  have hs := integral_logSumDifference hc
  have his := integrable_logSumDifference hi
  have hprod := integral_prod (f := fun p : ℝ × ℝ => f (logSumDifference p)) his
  rw [← Measure.volume_eq_prod] at hprod
  have he : (∫ p, f (logSumDifference p)) =
      (1 / 2 : ℝ) • ∫ P in Ioi (0 : ℝ), ∫ d : ℝ, F (P, d) := by
    rw [hprod, ← integral_scaled_exp (fun P => ∫ d : ℝ, F (P, d)), ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only
    rw [← integral_scaled_sinh (fun d => F (2 * Real.exp q, d))
        (P := 2 * Real.exp q) (by positivity),
      ← integral_smul, ← integral_smul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    dsimp only [f]
    rw [watsonLogP_sumDifference, watsonLogD_sumDifference,
      watsonLogJacobian_sumDifference, smul_smul, smul_smul]
    congr 1
    ring
  rw [he] at hs
  exact (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hs.symm

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/DoubleHeight/WatsonTest.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial
open scoped Topology ContDiff

def cutoffWatsonLogKernel (φ : ℝ → ℂ) (D : ℝ) (z : Plane) : ℂ :=
  (((Real.exp (z 0) + Real.exp (z 1)) / Real.pi ^ 2 : ℝ) : ℂ) *
    φ (watsonLogP (z 0, z 1)) * watsonCutoff (watsonLogD (z 0, z 1) / D)

theorem cutoffWatsonLogKernel_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (D : ℝ) :
    ContDiff ℝ ∞ (cutoffWatsonLogKernel φ D) := by
  have hp : ContDiff ℝ ∞ (fun z : Plane => watsonLogP (z 0, z 1)) := by
    unfold watsonLogP
    fun_prop
  have hd : ContDiff ℝ ∞ (fun z : Plane => watsonLogD (z 0, z 1) / D) := by
    unfold watsonLogD
    fun_prop
  have hsum : ContDiff ℝ ∞ (fun z : Plane => (Real.exp (z 0) + Real.exp (z 1)) / Real.pi ^ 2) :=
    (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => Real.exp (z 0) + Real.exp (z 1))).div_const _
  exact ((Complex.ofRealCLM.contDiff.comp hsum).mul (hφ.comp hp)).mul
    (watsonCutoff_contDiff.comp hd)

lemma watsonLogP_sq (u v : ℝ) :
    watsonLogP (u, v) ^ 2 = 4 * Real.exp u * Real.exp v := by
  have he : Real.exp ((u + v) / 2) ^ 2 = Real.exp u * Real.exp v := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [watsonLogP]
  nlinarith

lemma watson_positive_height_bounds {a b P l U D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (hD : 0 ≤ D) (hPl : l ≤ P) (hPU : P ≤ U)
    (hP : P ^ 2 = 4 * a * b) (hd : |a - b| ≤ 2 * D) :
    l ^ 2 / (4 * (U + 2 * D + 1)) ≤ a ∧ a ≤ U + 2 * D + 1 ∧
      l ^ 2 / (4 * (U + 2 * D + 1)) ≤ b ∧ b ≤ U + 2 * D + 1 := by
  have hU : 0 < U := lt_of_lt_of_le (lt_of_lt_of_le hl hPl) hPU
  have hH : 0 < U + 2 * D + 1 := by positivity
  have hds : (a - b) ^ 2 ≤ (2 * D) ^ 2 := by
    have hs := (sq_le_sq₀ (abs_nonneg (a - b)) (by positivity : 0 ≤ 2 * D)).mpr hd
    simpa only [sq_abs] using hs
  have hpU : P ^ 2 ≤ U ^ 2 := (sq_le_sq₀ (by linarith : 0 ≤ P) hU.le).mpr hPU
  have hsum : a + b ≤ U + 2 * D := by nlinarith [mul_nonneg hU.le hD]
  have haH : a ≤ U + 2 * D + 1 := by linarith
  have hbH : b ≤ U + 2 * D + 1 := by linarith
  have hlP : l ^ 2 ≤ P ^ 2 := (sq_le_sq₀ hl.le (by linarith : 0 ≤ P)).mpr hPl
  refine ⟨(div_le_iff₀ (by positivity : 0 < 4 * (U + 2 * D + 1))).mpr ?_, haH,
    (div_le_iff₀ (by positivity : 0 < 4 * (U + 2 * D + 1))).mpr ?_, hbH⟩
  · nlinarith [mul_le_mul_of_nonneg_left hbH ha.le]
  · nlinarith [mul_le_mul_of_nonneg_left haH hb.le]

theorem cutoffWatsonLogKernel_support {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) {z : Plane}
    (hz : cutoffWatsonLogKernel φ D z ≠ 0) :
    Real.log (l ^ 2 / (4 * (U + 2 * D + 1))) ≤ z 0 ∧ z 0 ≤ Real.log (U + 2 * D + 1) ∧
      Real.log (l ^ 2 / (4 * (U + 2 * D + 1))) ≤ z 1 ∧ z 1 ≤ Real.log (U + 2 * D + 1) := by
  have hφ : φ (watsonLogP (z 0, z 1)) ≠ 0 := by
    intro hh
    exact hz (by simp only [cutoffWatsonLogKernel, hh, mul_zero, zero_mul])
  have hχ : watsonCutoff (watsonLogD (z 0, z 1) / D) ≠ 0 := by
    intro hh
    exact hz (by simp only [cutoffWatsonLogKernel, hh, mul_zero])
  obtain ⟨hPl, hPU⟩ := hcut _ hφ
  have hU : 0 < U := lt_of_lt_of_le (lt_of_lt_of_le hl hPl) hPU
  have hδ : 0 < l ^ 2 / (4 * (U + 2 * D + 1)) := by positivity
  obtain ⟨hχl, hχu⟩ := watsonCutoff_support hχ
  have hd : |Real.exp (z 0) - Real.exp (z 1)| ≤ 2 * D := by
    apply abs_le.mpr
    constructor
    · have hh := (le_div_iff₀ hD).mp hχl
      dsimp only [watsonLogD] at hh
      linarith
    · exact (div_le_iff₀ hD).mp hχu
  obtain ⟨ha, haH, hb, hbH⟩ := watson_positive_height_bounds
    (Real.exp_pos (z 0)) (Real.exp_pos (z 1)) hl hD.le hPl hPU (watsonLogP_sq _ _) hd
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log hδ ha,
    by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (z 0)) haH,
    by simpa only [Real.log_exp] using Real.log_le_log hδ hb,
    by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (z 1)) hbH⟩

theorem cutoffWatsonLogKernel_hasCompactSupport {φ : ℝ → ℂ} {l U D : ℝ} (hl : 0 < l) (hD : 0 < D)
    (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : HasCompactSupport (cutoffWatsonLogKernel φ D) := by
  let A := Real.log (l ^ 2 / (4 * (U + 2 * D + 1)))
  let C := Real.log (U + 2 * D + 1)
  have hc : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Plane)) := by fun_prop
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc.prod isCompact_Icc).image hc)
  intro z hz
  obtain ⟨ha, hb, hc, hd⟩ := cutoffWatsonLogKernel_support hl hD hcut hz
  refine ⟨(z 0, z 1), ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

def cutoffWatsonSchwartz {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U D : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) : SchwartzMap Plane ℂ :=
  (cutoffWatsonLogKernel_hasCompactSupport hl hD hcut).toSchwartzMap (cutoffWatsonLogKernel_contDiff hφ D)

@[simp] theorem cutoffWatsonSchwartz_apply {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {l U D : ℝ}
    (hl : 0 < l) (hD : 0 < D) (hcut : ∀ P, φ P ≠ 0 → l ≤ P ∧ P ≤ U) (z : Plane) :
    cutoffWatsonSchwartz hφ hl hD hcut z = cutoffWatsonLogKernel φ D z := rfl

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignMellinJets.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff


set_option maxHeartbeats 700000 in
def mellinEulerStep (F : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  F + SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ F)

set_option maxHeartbeats 700000 in
def mellinEulerJet (F : SchwartzMap ℝ ℂ) : ℕ → SchwartzMap ℝ ℂ
  | 0 => F
  | j + 1 => mellinEulerStep (mellinEulerJet F j)

set_option maxHeartbeats 700000 in
def mellinLogSource (F : SchwartzMap ℝ ℂ) (u : ℝ) : ℂ :=
  (Real.exp u : ℂ) * F (Real.exp u)

set_option maxHeartbeats 700000 in
lemma mellinEulerStep_apply (F : SchwartzMap ℝ ℂ) (x : ℝ) :
    mellinEulerStep F x = F x + (x : ℂ) * deriv F x := by
  have ht : Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.hasTemperateGrowth
  simp only [mellinEulerStep, SchwartzMap.add_apply, SchwartzMap.smulLeftCLM_apply ht,
    SchwartzMap.derivCLM_apply, smul_eq_mul]

set_option maxHeartbeats 700000 in
lemma mellinLogSource_contDiff (F : SchwartzMap ℝ ℂ) : ContDiff ℝ ∞ (mellinLogSource F) := by
  convert! Real.contDiff_exp.smul ((F.smooth ⊤).comp Real.contDiff_exp) using 1

set_option maxHeartbeats 700000 in
lemma hasDerivAt_mellinLogSource (F : SchwartzMap ℝ ℂ) (u : ℝ) :
    HasDerivAt (mellinLogSource F) (mellinLogSource (mellinEulerStep F) u) u := by
  have hF := ((F.smooth ⊤).differentiable (by simp) (Real.exp u)).hasDerivAt
  have hh := (Real.hasDerivAt_exp u).ofReal_comp.mul (hF.scomp u (Real.hasDerivAt_exp u))
  convert hh using 1
  · rfl
  · rw [mellinLogSource, mellinEulerStep_apply]
    simp only [Complex.real_smul, Function.comp_apply]
    ring

set_option maxHeartbeats 700000 in
lemma iteratedDeriv_mellinLogSource (F : SchwartzMap ℝ ℂ) (j : ℕ) :
    iteratedDeriv j (mellinLogSource F) = mellinLogSource (mellinEulerJet F j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun u => (hasDerivAt_mellinLogSource (mellinEulerJet F j) u).deriv)

set_option maxHeartbeats 700000 in
def mellinMomentIntegrand (F : SchwartzMap ℝ ℂ) (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (((m : ℝ) - 1 / 2) * u) * ‖mellinLogSource F u‖

set_option maxHeartbeats 700000 in
lemma mellinMomentIntegrand_eq (F : SchwartzMap ℝ ℂ) (m : ℕ) (u : ℝ) :
    mellinMomentIntegrand F m u = Real.exp (((m : ℝ) + 1 / 2) * u) * ‖F (Real.exp u)‖ := by
  rw [mellinMomentIntegrand, mellinLogSource, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

set_option maxHeartbeats 700000 in
lemma mellinMomentIntegrand_nonpos_le (F : SchwartzMap ℝ ℂ) (m : ℕ) {u : ℝ} (hu : u ≤ 0) :
    mellinMomentIntegrand F m u ≤ SchwartzMap.seminorm ℂ 0 0 F * Real.exp ((1 / 2 : ℝ) * u) := by
  rw [mellinMomentIntegrand_eq]
  have he : Real.exp (((m : ℝ) + 1 / 2) * u) ≤ Real.exp ((1 / 2 : ℝ) * u) := by
    apply Real.exp_le_exp.mpr
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hu]
  exact (mul_le_mul he (SchwartzMap.norm_le_seminorm ℂ F _) (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

set_option maxHeartbeats 700000 in
lemma mellinMomentIntegrand_nonneg_le (F : SchwartzMap ℝ ℂ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mellinMomentIntegrand F m u ≤ SchwartzMap.seminorm ℂ (m + 2) 0 F * Real.exp (-u) := by
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℂ F (m + 2) (Real.exp u)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hs
  have he : Real.exp (((m : ℝ) + 1 / 2) * u) =
      (Real.exp u) ^ (m + 2) * Real.exp (-(3 / 2 : ℝ) * u) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [mellinMomentIntegrand_eq, he]
  calc
    _ = ((Real.exp u) ^ (m + 2) * ‖F (Real.exp u)‖) * Real.exp (-(3 / 2 : ℝ) * u) := by ring
    _ ≤ SchwartzMap.seminorm ℂ (m + 2) 0 F * Real.exp (-(3 / 2 : ℝ) * u) :=
      mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (apply_nonneg _ _)

set_option maxHeartbeats 700000 in
theorem integrable_mellinMomentIntegrand (F : SchwartzMap ℝ ℂ) (m : ℕ) :
    Integrable (mellinMomentIntegrand F m) := by
  have hc : Continuous (mellinMomentIntegrand F m) := by
    exact ((Real.continuous_exp.comp (by fun_prop)).mul (mellinLogSource_contDiff F).continuous.norm)
  have hm : IntegrableOn (mellinMomentIntegrand F m) (Iic 0) := by
    apply ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul
      (SchwartzMap.seminorm ℂ 0 0 F)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mellinMomentIntegrand; positivity)]
    exact mellinMomentIntegrand_nonpos_le F m hu
  have hp : IntegrableOn (mellinMomentIntegrand F m) (Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul
      (SchwartzMap.seminorm ℂ (m + 2) 0 F)).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mellinMomentIntegrand; positivity)]
    simpa only [neg_one_mul] using mellinMomentIntegrand_nonneg_le F m hu.le
  simpa only [Iic_union_Ioi, integrableOn_univ] using hm.union hp

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignMellinCutoff.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators


set_option maxHeartbeats 900000 in
def mellinCutoffSchwartz : SchwartzMap ℝ ℂ :=
  watsonCutoff_hasCompactSupport.toSchwartzMap watsonCutoff_contDiff

set_option maxHeartbeats 900000 in
def mellinCutoffDerivativeBudget (j : ℕ) : ℝ := SchwartzMap.seminorm ℂ 0 j mellinCutoffSchwartz

set_option maxHeartbeats 900000 in
lemma norm_watsonCutoff_derivative_le (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j watsonCutoff u‖ ≤ mellinCutoffDerivativeBudget j := by
  have hh := SchwartzMap.le_seminorm' ℂ 0 j mellinCutoffSchwartz u
  have he : (mellinCutoffSchwartz : ℝ → ℂ) = watsonCutoff := rfl
  rw [he] at hh
  simpa only [pow_zero, one_mul, mellinCutoffDerivativeBudget] using hh

set_option maxHeartbeats 900000 in
lemma norm_scaled_watsonCutoff_derivative_le {R : ℝ} (hR : 1 ≤ R) (j : ℕ) (u : ℝ) :
    ‖iteratedDeriv j (fun v : ℝ => watsonCutoff (v / R)) u‖ ≤ mellinCutoffDerivativeBudget j := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hfun : (fun v : ℝ => watsonCutoff (v / R)) = fun v : ℝ => watsonCutoff (R⁻¹ * v) := by
    funext v
    rw [div_eq_mul_inv, mul_comm v]
  have hs := congrFun (iteratedDeriv_comp_const_smul (n := j)
    (watsonCutoff_contDiff.of_le (by simp)) R⁻¹) u
  rw [hfun, hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (R⁻¹) ^ j)]
  have hi : R⁻¹ ≤ 1 := by simpa only [one_div, inv_one] using
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hp : (R⁻¹) ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR0.le) hi
  exact (mul_le_mul hp (norm_watsonCutoff_derivative_le j _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

set_option maxHeartbeats 900000 in
def cutoffMellinSource (F : SchwartzMap ℝ ℂ) (R u : ℝ) : ℂ :=
  watsonCutoff (u / R) * mellinLogSource F u

set_option maxHeartbeats 900000 in
lemma cutoffMellinSource_contDiff (F : SchwartzMap ℝ ℂ) (R : ℝ) :
    ContDiff ℝ ∞ (cutoffMellinSource F R) := by
  convert! (watsonCutoff_contDiff.comp (contDiff_id.div_const R)).mul (mellinLogSource_contDiff F) using 1

set_option maxHeartbeats 900000 in
lemma cutoffMellinSource_hasCompactSupport (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCompactSupport (cutoffMellinSource F R) := by
  have hh := watsonCutoff_hasCompactSupport.comp_smul (inv_ne_zero hR)
  have hs : HasCompactSupport (fun u : ℝ => watsonCutoff (u / R)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hh
  exact hs.mul_right

set_option maxHeartbeats 900000 in
def cutoffMellinMajorant (F : SchwartzMap ℝ ℂ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * mellinCutoffDerivativeBudget j *
    ‖mellinLogSource (mellinEulerJet F (n - j)) u‖

set_option maxHeartbeats 900000 in
lemma cutoffMellinMajorant_nonneg (F : SchwartzMap ℝ ℂ) (n : ℕ) (u : ℝ) :
    0 ≤ cutoffMellinMajorant F n u := by
  unfold cutoffMellinMajorant mellinCutoffDerivativeBudget
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (norm_nonneg _))

set_option maxHeartbeats 900000 in
theorem norm_iteratedDeriv_cutoffMellinSource_le (F : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 1 ≤ R)
    (n : ℕ) (u : ℝ) : ‖iteratedDeriv n (cutoffMellinSource F R) u‖ ≤ cutoffMellinMajorant F n u := by
  have hχ : ContDiff ℝ ∞ (fun v : ℝ => watsonCutoff (v / R)) :=
    watsonCutoff_contDiff.comp (contDiff_id.div_const R)
  have hF := mellinLogSource_contDiff F
  change ‖iteratedDeriv n ((fun v : ℝ => watsonCutoff (v / R)) * mellinLogSource F) u‖ ≤ _
  rw [iteratedDeriv_mul (hχ.of_le (by simp)).contDiffAt (hF.of_le (by simp)).contDiffAt]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_mul, Complex.norm_natCast, iteratedDeriv_mellinLogSource]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_scaled_watsonCutoff_derivative_le hR j u) (Nat.cast_nonneg _)) (norm_nonneg _)

set_option maxHeartbeats 900000 in
theorem integrable_weighted_cutoffMellinMajorant (F : SchwartzMap ℝ ℂ) (m n : ℕ) :
    Integrable (fun u : ℝ => Real.exp (((m : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F n u) := by
  have he (u : ℝ) : Real.exp (((m : ℝ) - 1 / 2) * u) * cutoffMellinMajorant F n u =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * mellinCutoffDerivativeBudget j) *
        mellinMomentIntegrand (mellinEulerJet F (n - j)) m u := by
    rw [cutoffMellinMajorant, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold mellinMomentIntegrand
    ring
  simp_rw [he]
  exact integrable_finsetSum _ (fun j _ => (integrable_mellinMomentIntegrand (mellinEulerJet F (n - j)) m).const_mul _)

end

end Erdos287.KuznetsovRadial
end

