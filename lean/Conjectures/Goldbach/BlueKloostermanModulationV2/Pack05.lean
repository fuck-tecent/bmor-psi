import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 5 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/HilbertResolvent.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace


namespace Erdos287.HilbertResolvent

variable (H V : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

structure EnergyEmbedding where
  j : V →L[ℂ] H
  injective : Function.Injective j
  denseRange : DenseRange j
  norm_le : ∀ v, ‖j v‖ ≤ ‖v‖

variable {H V}

namespace EnergyEmbedding

variable (D : EnergyEmbedding H V)

def resolvent : H →L[ℂ] H := D.j.comp D.j.adjoint

@[simp] theorem resolvent_adjoint : D.resolvent.adjoint = D.resolvent := by
  simp [resolvent]

theorem resolvent_isPositive : D.resolvent.IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint D.j

theorem resolvent_isSelfAdjoint : IsSelfAdjoint D.resolvent :=
  D.resolvent_isPositive.isSelfAdjoint

theorem adjoint_injective : Function.Injective D.j.adjoint := by
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro h hh
  apply D.denseRange.eq_zero_of_inner_left ℂ
  intro v
  change D.j.adjoint h = 0 at hh
  rw [← D.j.adjoint_inner_left, hh, inner_zero_left]

theorem resolvent_injective : Function.Injective D.resolvent :=
  D.injective.comp D.adjoint_injective

theorem resolvent_denseRange : DenseRange D.resolvent := by
  have hk : D.resolvent.ker = ⊥ := LinearMap.ker_eq_bot.mpr D.resolvent_injective
  have ho := D.resolvent.orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, D.resolvent_adjoint] at ho
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr ho.symm

theorem norm_j_le_one : ‖D.j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using D.norm_le v

theorem norm_adjoint_le_one : ‖D.j.adjoint‖ ≤ 1 := by
  simpa only [LinearIsometryEquiv.norm_map] using D.norm_j_le_one

theorem adjoint_norm_le (h : H) : ‖D.j.adjoint h‖ ≤ ‖h‖ := by
  simpa using D.j.adjoint.le_of_opNorm_le D.norm_adjoint_le_one h

theorem resolvent_norm_le (h : H) : ‖D.resolvent h‖ ≤ ‖h‖ :=
  (D.norm_le _).trans (D.adjoint_norm_le h)

theorem norm_resolvent_le_one : ‖D.resolvent‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by
    simpa using D.resolvent_norm_le h

def rangeEquiv : H ≃ₗ[ℂ] D.resolvent.range :=
  LinearEquiv.ofInjective D.resolvent.toLinearMap D.resolvent_injective

def operator : H →ₗ.[ℂ] H where
  domain := D.resolvent.range
  toFun := D.rangeEquiv.symm.toLinearMap - D.resolvent.range.subtype

@[simp] theorem operator_resolvent (h : H) :
    D.operator ⟨D.resolvent h, ⟨h, rfl⟩⟩ = h - D.resolvent h := by
  change D.rangeEquiv.symm (D.rangeEquiv h) - D.resolvent h = _
  rw [LinearEquiv.symm_apply_apply]

theorem operator_dense_domain : Dense (D.operator.domain : Set H) :=
  D.resolvent_denseRange

theorem operator_apply (x : D.operator.domain) :
    D.operator x = D.rangeEquiv.symm x - (x : H) := rfl

theorem resolvent_inverse (x : D.operator.domain) :
    D.resolvent (D.rangeEquiv.symm x) = (x : H) :=
  congrArg Subtype.val (D.rangeEquiv.apply_symm_apply x)

theorem operator_coordinates (x : D.operator.domain) :
    D.resolvent (D.operator x + (x : H)) = x := by
  rw [D.operator_apply, sub_add_cancel]
  exact D.resolvent_inverse x

theorem operator_isFormalAdjoint : D.operator.IsFormalAdjoint D.operator := by
  intro x y
  rw [D.operator_apply, D.operator_apply, inner_sub_left, inner_sub_right]
  congr 1
  rw [← D.resolvent_inverse x, ← D.resolvent_inverse y]
  simpa only [D.resolvent_adjoint] using
    D.resolvent.adjoint_inner_right (D.rangeEquiv.symm x) (D.rangeEquiv.symm y)

theorem adjoint_domain_le : D.operator.adjoint.domain ≤ D.operator.domain := by
  intro y hy
  let z := D.operator.adjoint ⟨y, hy⟩
  have hf := LinearPMap.adjoint_isFormalAdjoint D.operator_dense_domain
  have heq : D.resolvent (y + z) = y := by
    apply ext_inner_right ℂ
    intro h
    have hi := hf ⟨y, hy⟩ ⟨D.resolvent h, ⟨h, rfl⟩⟩
    rw [D.operator_resolvent, inner_sub_right] at hi
    rw [← D.resolvent_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ (y + z) (D.resolvent h) = inner ℂ y h
    rw [inner_add_left]
    change inner ℂ z (D.resolvent h) = _ at hi
    rw [hi]
    ring
  exact ⟨y + z, heq⟩

theorem operator_isSelfAdjoint : IsSelfAdjoint D.operator := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨D.adjoint_domain_le, ?_⟩
    intro x y hxy
    have hle := D.operator_isFormalAdjoint.le_adjoint D.operator_dense_domain
    exact (hle.2 hxy.symm).symm
  · exact D.operator_isFormalAdjoint.le_adjoint D.operator_dense_domain

theorem operator_nonnegative (x : D.operator.domain) : 0 ≤ (inner ℂ (D.operator x) x).re := by
  let h := D.rangeEquiv.symm x
  have hx : D.resolvent h = (x : H) := D.resolvent_inverse x
  rw [D.operator_apply, ← hx, inner_sub_left, Complex.sub_re]
  change 0 ≤ (inner ℂ h (D.j (D.j.adjoint h))).re -
    (inner ℂ (D.resolvent h) (D.resolvent h)).re
  rw [← D.j.adjoint_inner_left]
  have h₁ : (inner ℂ (D.j.adjoint h) (D.j.adjoint h)).re = ‖D.j.adjoint h‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (inner ℂ (D.resolvent h) (D.resolvent h)).re = ‖D.resolvent h‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h₁, h₂]
  have hn := D.norm_le (D.j.adjoint h)
  change ‖D.resolvent h‖ ≤ ‖D.j.adjoint h‖ at hn
  nlinarith [norm_nonneg (D.j.adjoint h), norm_nonneg (D.resolvent h)]

end EnergyEmbedding
end Erdos287.HilbertResolvent
end
end
end

-- Source: Erdos287/HilbertResolvent/CoreCompletion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace


namespace Erdos287.HilbertResolvent

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure PositiveCore where
  operator : H →ₗ.[ℂ] H
  dense_domain : Dense (operator.domain : Set H)
  hermitian : operator.IsFormalAdjoint operator
  nonnegative : ∀ x : operator.domain, 0 ≤ (inner ℂ (operator x) (x : H)).re

variable {H}

namespace PositiveCore

variable (C : PositiveCore H)

def FormCore : Type _ := C.operator.domain

instance : AddCommGroup C.FormCore := inferInstanceAs (AddCommGroup C.operator.domain)
instance : Module ℂ C.FormCore := inferInstanceAs (Module ℂ C.operator.domain)

def coreInclusion : C.FormCore →ₗ[ℂ] H := C.operator.domain.subtype

def coreOperator : C.FormCore →ₗ[ℂ] H := C.operator.toFun

def formInner (x y : C.FormCore) : ℂ :=
  inner ℂ (C.coreInclusion x) (C.coreInclusion y) +
    inner ℂ (C.coreOperator x) (C.coreInclusion y)

theorem formInner_re_nonnegative (x : C.FormCore) : 0 ≤ (C.formInner x x).re := by
  have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
  have hn : (inner ℂ (C.coreInclusion x) (C.coreInclusion x)).re = ‖C.coreInclusion x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  change 0 ≤ (inner ℂ (C.coreInclusion x) (C.coreInclusion x) +
    inner ℂ (C.coreOperator x) (C.coreInclusion x)).re
  rw [Complex.add_re, hn]
  linarith [sq_nonneg ‖C.coreInclusion x‖]

def formInnerCore : InnerProductSpace.Core ℂ C.FormCore where
  inner := C.formInner
  conj_inner_symm x y := by
    rw [formInner, formInner, map_add, inner_conj_symm, inner_conj_symm]
    congr 1
    exact (C.hermitian x y).symm
  re_inner_nonneg := C.formInner_re_nonnegative; add_left x y z := by
    simp only [formInner, map_add, inner_add_left]
    ring
  smul_left x y a := by
    simp only [formInner, map_smul, inner_smul_left]
    ring
  definite x hx := by
    have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
    have hn : (inner ℂ (C.coreInclusion x) (C.coreInclusion x)).re = ‖C.coreInclusion x‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    have he := congrArg Complex.re hx
    change (inner ℂ (C.coreInclusion x) (C.coreInclusion x) +
      inner ℂ (C.coreOperator x) (C.coreInclusion x)).re = 0 at he
    rw [Complex.add_re, hn] at he
    have hz : C.coreInclusion x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (C.coreInclusion x)])
    exact Subtype.ext hz

instance : NormedAddCommGroup C.FormCore :=
  letI : InnerProductSpace.Core ℂ C.FormCore := C.formInnerCore
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ C.FormCore :=
  letI : InnerProductSpace.Core ℂ C.FormCore := C.formInnerCore
  InnerProductSpace.ofCore C.formInnerCore.toCore

@[simp] theorem formCore_inner (x y : C.FormCore) : inner ℂ x y = C.formInner x y := rfl

theorem coreInclusion_norm_le (x : C.FormCore) : ‖C.coreInclusion x‖ ≤ ‖x‖ := by
  have hn : ‖x‖ ^ 2 = ‖C.coreInclusion x‖ ^ 2 +
      (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), formCore_inner]
    change (C.formInner x x).re = _
    rw [formInner, Complex.add_re]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hp : 0 ≤ (inner ℂ (C.coreOperator x) (C.coreInclusion x)).re := C.nonnegative x
  nlinarith [norm_nonneg x, norm_nonneg (C.coreInclusion x)]

def coreInclusionL : C.FormCore →L[ℂ] H :=
  C.coreInclusion.mkContinuous 1 (fun x => by simpa using C.coreInclusion_norm_le x)

abbrev FormDomain := UniformSpace.Completion C.FormCore

def inclusion : C.FormDomain →L[ℂ] H := C.coreInclusionL.fromCompletion

@[simp] theorem inclusion_coe (x : C.FormCore) :
    C.inclusion (x : UniformSpace.Completion C.FormCore) = C.coreInclusion x :=
  ContinuousLinearMap.fromCompletion_apply_coe _ x

theorem inclusion_inner_core (v : C.FormDomain) (w : C.FormCore) :
    inner ℂ v (w : UniformSpace.Completion C.FormCore) =
      inner ℂ (C.inclusion v) (C.coreInclusion w + C.coreOperator w) := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (C.inclusion.continuous.inner continuous_const)
  · intro x
    rw [UniformSpace.Completion.inner_coe, inclusion_coe, formCore_inner, formInner, inner_add_right]
    congr 1
    exact C.hermitian x w

theorem inclusion_norm_le (v : C.FormDomain) : ‖C.inclusion v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le (C.inclusion.continuous.norm) continuous_norm
  · intro x
    rw [inclusion_coe, UniformSpace.Completion.norm_coe]
    exact C.coreInclusion_norm_le x

theorem inclusion_injective : Function.Injective C.inclusion := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hz : C.inclusion v = 0 := hv
  apply UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_left ℂ
  intro w
  rw [C.inclusion_inner_core, hz, inner_zero_left]

theorem inclusion_denseRange : DenseRange C.inclusion := by
  apply C.dense_domain.mono
  intro h hh
  let x : C.FormCore := ⟨h, hh⟩
  refine ⟨(x : UniformSpace.Completion C.FormCore), ?_⟩
  exact C.inclusion_coe x

def energyEmbedding : EnergyEmbedding H C.FormDomain where
  j := C.inclusion
  injective := C.inclusion_injective
  denseRange := C.inclusion_denseRange
  norm_le := C.inclusion_norm_le

def friedrichsExtension : H →ₗ.[ℂ] H := C.energyEmbedding.operator

theorem friedrichsExtension_nonnegative (x : C.friedrichsExtension.domain) :
    0 ≤ (inner ℂ (C.friedrichsExtension x) (x : H)).re :=
  C.energyEmbedding.operator_nonnegative x

theorem inclusion_adjoint_core (x : C.FormCore) :
    C.inclusion.adjoint (C.coreInclusion x + C.coreOperator x) =
      (x : UniformSpace.Completion C.FormCore) := by
  apply ext_inner_left ℂ
  intro v
  rw [C.inclusion.adjoint_inner_right, C.inclusion_inner_core]

theorem resolvent_core (x : C.FormCore) :
    C.energyEmbedding.resolvent (C.coreInclusion x + C.coreOperator x) = C.coreInclusion x := by
  change C.inclusion (C.inclusion.adjoint (C.coreInclusion x + C.coreOperator x)) = _
  rw [C.inclusion_adjoint_core, C.inclusion_coe]

theorem core_mem_friedrichs_domain (x : C.FormCore) :
    C.coreInclusion x ∈ C.friedrichsExtension.domain :=
  ⟨C.coreInclusion x + C.coreOperator x, C.resolvent_core x⟩

theorem friedrichsExtension_core (x : C.FormCore) :
    C.friedrichsExtension ⟨C.coreInclusion x, C.core_mem_friedrichs_domain x⟩ = C.coreOperator x := by
  have hx : (⟨C.coreInclusion x, C.core_mem_friedrichs_domain x⟩ : C.energyEmbedding.operator.domain) =
      ⟨C.energyEmbedding.resolvent (C.coreInclusion x + C.coreOperator x),
        ⟨C.coreInclusion x + C.coreOperator x, rfl⟩⟩ :=
    Subtype.ext (C.resolvent_core x).symm
  have key : C.energyEmbedding.operator ⟨C.energyEmbedding.resolvent (C.coreInclusion x + C.coreOperator x),
      ⟨C.coreInclusion x + C.coreOperator x, rfl⟩⟩ = C.coreOperator x := by
    rw [C.energyEmbedding.operator_resolvent, C.resolvent_core]
    abel
  exact (congrArg C.energyEmbedding.operator hx).trans key

theorem operator_le_friedrichsExtension : C.operator ≤ C.friedrichsExtension := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact C.core_mem_friedrichs_domain (show C.FormCore from ⟨x, hx⟩)
  · intro x y hxy
    have hy : y = ⟨C.coreInclusion (show C.FormCore from x),
        C.core_mem_friedrichs_domain (show C.FormCore from x)⟩ := Subtype.ext hxy.symm
    rw [hy]
    exact (C.friedrichsExtension_core (show C.FormCore from x)).symm

end PositiveCore
end Erdos287.HilbertResolvent
end
end
end

-- Source: Erdos287/SpectralResolution.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def scalarFunctional (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    C_c(spectrum ℝ R, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (inner ℂ u (cfcHom hR f.toContinuousMap u)).re
  map_add' f g := by
    change (inner ℂ u (cfcHom hR (f.toContinuousMap + g.toContinuousMap) u)).re = _
    simp only [map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' a f := by
    change (inner ℂ u (cfcHom hR (a • f.toContinuousMap) u)).re = _
    rw [map_smul]
    change (inner ℂ u ((a : ℂ) • cfcHom hR f.toContinuousMap u)).re = _
    rw [inner_smul_right]
    simp [Complex.mul_re]
  monotone' f g hfg := by
    have hp : (cfcHom hR g.toContinuousMap - cfcHom hR f.toContinuousMap).IsPositive :=
      (ContinuousLinearMap.le_def).mp (cfcHom_mono hR hfg)
    have hh := hp.re_inner_nonneg_right u
    change 0 ≤ (inner ℂ u (cfcHom hR g.toContinuousMap u -
      cfcHom hR f.toContinuousMap u)).re at hh
    simpa only [inner_sub_right, Complex.sub_re, sub_nonneg] using hh

def scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    Measure (spectrum ℝ R) := RealRMK.rieszMeasure (scalarFunctional R hR u)

instance scalarMeasure_isFiniteMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    IsFiniteMeasure (scalarMeasure R hR u) := inferInstanceAs
      (IsFiniteMeasure (RealRMK.rieszMeasure (scalarFunctional R hR u)))

instance scalarMeasure_regular (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    (scalarMeasure R hR u).Regular := inferInstanceAs
      (RealRMK.rieszMeasure (scalarFunctional R hR u)).Regular

theorem integral_scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ∫ t, f t ∂scalarMeasure R hR u = (inner ℂ u (cfcHom hR f u)).re := by
  let fc : C_c(spectrum ℝ R, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (scalarFunctional R hR u) fc

theorem integral_scalarMeasure_compact (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C_c(spectrum ℝ R, ℝ)) :
    ∫ t, f t ∂scalarMeasure R hR u = (inner ℂ u (cfcHom hR f.toContinuousMap u)).re :=
  RealRMK.integral_rieszMeasure (scalarFunctional R hR u) f

theorem scalarMeasure_mass (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    (scalarMeasure R hR u).real Set.univ = ‖u‖ ^ 2 := by
  have hm := integral_scalarMeasure R hR u (1 : C(spectrum ℝ R, ℝ))
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, map_one,
    one_apply_eq_self, measureReal_def] at hm
  exact hm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) u)

def realScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) : Measure ℝ :=
  (scalarMeasure R hR u).map Subtype.val

instance realScalarMeasure_isFiniteMeasure (R : H →L[ℂ] H)
    (hR : IsSelfAdjoint R) (u : H) : IsFiniteMeasure (realScalarMeasure R hR u) :=
  inferInstanceAs (IsFiniteMeasure ((scalarMeasure R hR u).map Subtype.val))

theorem realScalarMeasure_compl_spectrum (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    realScalarMeasure R hR u (spectrum ℝ R)ᶜ = 0 := by
  rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (spectrum.isClosed R).measurableSet.compl]
  simp

theorem integral_realScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ t, f t ∂realScalarMeasure R hR u = (inner ℂ u (cfc f R u)).re := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable measurable_subtype_coe hf.stronglyMeasurable]
  rw [cfc_apply f R hR hf.continuousOn]
  exact integral_scalarMeasure R hR u ⟨_, hf.continuousOn.domRestrict⟩

theorem resolvent_spectrum_subset {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : HilbertResolvent.EnergyEmbedding H V) : spectrum ℝ D.resolvent ⊆ Set.Icc 0 1 := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr D.resolvent_isPositive) ht, ?_⟩
  have hn := spectrum.norm_le_norm_mul_of_mem ht
  have hi : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := mul_le_mul D.norm_resolvent_le_one hi (norm_nonneg _) zero_le_one
  have ht' : t ≤ ‖t‖ := le_abs_self t
  exact ht'.trans (hn.trans (by simpa using hb))

theorem resolvent_scalarMeasure_support {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (D : HilbertResolvent.EnergyEmbedding H V) (u : H) :
    realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u (Set.Icc 0 1)ᶜ = 0 := by
  apply measure_mono_null (Set.compl_subset_compl.mpr (resolvent_spectrum_subset D))
  exact realScalarMeasure_compl_spectrum D.resolvent D.resolvent_isSelfAdjoint u

theorem quadratic_parallelogram (T : H →L[ℂ] H) (u v : H) :
    (inner ℂ (u + v) (T (u + v))).re + (inner ℂ (u - v) (T (u - v))).re =
      2 * ((inner ℂ u (T u)).re + (inner ℂ v (T v)).re) := by
  simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

theorem scalarMeasure_parallelogram (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H) :
    scalarMeasure R hR (u + v) + scalarMeasure R hR (u - v) =
      (2 : ℝ≥0) • (scalarMeasure R hR u + scalarMeasure R hR v) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_add_measure f.integrable f.integrable, integral_smul_nnreal_measure,
    integral_add_measure f.integrable f.integrable]
  simp only [NNReal.smul_def, NNReal.coe_ofNat, smul_eq_mul]
  rw [integral_scalarMeasure_compact R hR (u + v) f,
    integral_scalarMeasure_compact R hR (u - v) f,
    integral_scalarMeasure_compact R hR u f,
    integral_scalarMeasure_compact R hR v f]
  exact quadratic_parallelogram _ u v

theorem quadratic_smul (T : H →L[ℂ] H) (a : ℂ) (u : H) :
    (inner ℂ (a • u) (T (a • u))).re = ‖a‖ ^ 2 * (inner ℂ u (T u)).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem scalarMeasure_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (a : ℂ) (u : H) :
    scalarMeasure R hR (a • u) = (‖a‖₊ ^ 2) • scalarMeasure R hR u := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [integral_smul_nnreal_measure]
  change (∫ t, f t ∂scalarMeasure R hR (a • u)) =
    ‖a‖ ^ 2 * ∫ t, f t ∂scalarMeasure R hR u
  rw [integral_scalarMeasure_compact R hR (a • u) f,
    integral_scalarMeasure_compact R hR u f]
  exact quadratic_smul _ a u

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Cyclic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuousOrbit (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    C(spectrum ℝ R, ℝ) →ₗ[ℝ] H where
  toFun f := cfcHom hR f u
  map_add' f g := by simp only [map_add, add_apply]
  map_smul' a f := by simp only [map_smul, smul_apply, RingHom.id_apply]

theorem real_cfcHom_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℝ)) : IsSelfAdjoint (cfcHom hR f) := by
  change star (cfcHom hR f) = cfcHom hR f
  rw [← map_star, star_trivial]

theorem continuousOrbit_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖continuousOrbit R hR u f‖ ^ 2 = ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  have hi := integral_scalarMeasure R hR u (f * f)
  have hs := real_cfcHom_isSelfAdjoint R hR f
  have hn := (cfcHom hR f).apply_norm_sq_eq_inner_adjoint_right u
  change ‖continuousOrbit R hR u f‖ ^ 2 =
    (inner ℂ u ((cfcHom hR f).adjoint (cfcHom hR f u))).re at hn
  rw [hs.adjoint_eq] at hn
  rw [hn]
  simpa only [map_mul, ContinuousMap.mul_apply, mul_apply_eq_comp, pow_two] using hi.symm

theorem continuous_toLp_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f‖ ^ 2 =
      ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) f] with t ht
  rw [ht, Real.inner_apply, pow_two]

theorem continuousOrbit_norm (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    ‖continuousOrbit R hR u f‖ = ‖ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [continuousOrbit_norm_sq, continuous_toLp_norm_sq]

def cyclicIsometry (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H) :
    Lp ℝ 2 (scalarMeasure R hR u) →ₗᵢ[ℝ] H :=
  (continuousOrbit R hR u).extendOfIsometry
    (e := (ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ).toLinearMap)
    (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (by norm_num)) (continuousOrbit_norm R hR u)

@[simp] theorem cyclicIsometry_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : C(spectrum ℝ R, ℝ)) :
    cyclicIsometry R hR u (ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f) =
      cfcHom hR f u :=
  LinearMap.extendOfIsometry_eq _ _ _ f

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Borel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal
open MeasureTheory


namespace Erdos287.SpectralResolution

section MeasureInclusion
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompactSpace K] {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def measureInclusion (hμν : μ ≤ ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by norm_num) (by simpa using hμν)

theorem measureInclusion_coeFn (hμν : μ ≤ ν) (f : Lp ℝ 2 ν) :
    measureInclusion hμν f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

@[simp] theorem measureInclusion_continuous (hμν : μ ≤ ν) (f : C(K, ℝ)) :
    measureInclusion hμν (ContinuousMap.toLp 2 ν ℝ f) = ContinuousMap.toLp 2 μ ℝ f := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans <|
    ((ContinuousMap.coeFn_toLp ν f).filter_mono (ae_mono hμν)).trans
      (ContinuousMap.coeFn_toLp μ f).symm

@[simp] theorem measureInclusion_indicator (hμν : μ ≤ ν) (s : Set K) (hs : MeasurableSet s) :
    measureInclusion hμν (indicatorConstLp (μ := ν) 2 hs (measure_ne_top _ _) (1 : ℝ)) =
      indicatorConstLp (μ := μ) 2 hs (measure_ne_top _ _) (1 : ℝ) := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans <|
    (indicatorConstLp_coeFn.filter_mono (ae_mono hμν)).trans indicatorConstLp_coeFn.symm

end MeasureInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def dominatingOrbit (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] H :=
  (cyclicIsometry R hR u).toContinuousLinearMap.comp (measureInclusion hu)

@[simp] theorem dominatingOrbit_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν)
    (f : C(spectrum ℝ R, ℝ)) :
    dominatingOrbit R hR u hu (ContinuousMap.toLp 2 ν ℝ f) = cfcHom hR f u := by
  simp [dominatingOrbit]

def spectralValue (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) : H :=
  cyclicIsometry R hR u (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ))

@[simp] theorem dominatingOrbit_indicator (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    dominatingOrbit R hR u hu (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)) =
      spectralValue R hR s hs u := by
  simp [dominatingOrbit, spectralValue]

theorem dominatingOrbit_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hv : scalarMeasure R hR v ≤ ν)
    (huv : scalarMeasure R hR (u + v) ≤ ν) :
    dominatingOrbit R hR (u + v) huv = dominatingOrbit R hR u hu + dominatingOrbit R hR v hv := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (u + v) huv : Lp ℝ 2 ν → H) =
      (dominatingOrbit R hR u hu + dominatingOrbit R hR v hv : Lp ℝ 2 ν → H) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (u + v) huv).continuous
    · exact (dominatingOrbit R hR u hu + dominatingOrbit R hR v hv).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous, Pi.add_apply, map_add]
  exact congrFun heq

theorem spectralValue_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u v : H) :
    spectralValue R hR s hs (u + v) = spectralValue R hR s hs u + spectralValue R hR s hs v := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR v + scalarMeasure R hR (u + v)
  have hu : scalarMeasure R hR u ≤ ν := le_trans (le_add_of_nonneg_right (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have hv : scalarMeasure R hR v ≤ ν := le_trans (le_add_of_nonneg_left (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have huv : scalarMeasure R hR (u + v) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H =>
    T (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)))
    (dominatingOrbit_add R hR u v hu hv huv)
  simpa only [dominatingOrbit_indicator, add_apply] using he

theorem dominatingOrbit_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (a : ℂ) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hau : scalarMeasure R hR (a • u) ≤ ν) :
    dominatingOrbit R hR (a • u) hau = a • dominatingOrbit R hR u hu := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (a • u) hau : Lp ℝ 2 ν → H) =
      (a • dominatingOrbit R hR u hu : Lp ℝ 2 ν → H) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (a • u) hau).continuous
    · exact (a • dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous, Pi.smul_apply, map_smul]
  exact congrFun heq

theorem spectralValue_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (a : ℂ) (u : H) :
    spectralValue R hR s hs (a • u) = a • spectralValue R hR s hs u := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (a • u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hau : scalarMeasure R hR (a • u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H =>
    T (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ)))
    (dominatingOrbit_smul R hR a u hu hau)
  simpa only [dominatingOrbit_indicator, smul_apply] using he

theorem spectralValue_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ‖spectralValue R hR s hs u‖ ^ 2 = (scalarMeasure R hR u).real s := by
  rw [spectralValue, LinearIsometry.norm_map, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  rw [show (1 / (2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (measureReal_nonneg)]

theorem spectralValue_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ‖spectralValue R hR s hs u‖ ≤ ‖u‖ := by
  have hm := measureReal_mono (μ := scalarMeasure R hR u) (Set.subset_univ s)
  rw [scalarMeasure_mass, ← spectralValue_norm_sq R hR s hs u] at hm
  nlinarith [norm_nonneg (spectralValue R hR s hs u), norm_nonneg u]

def spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := spectralValue R hR s hs
      map_add' := spectralValue_add R hR s hs
      map_smul' := spectralValue_smul R hR s hs }
    1 (fun u => by simpa using spectralValue_norm_le R hR s hs u)

theorem dominatingOrbit_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u v : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hv : scalarMeasure R hR v ≤ ν) (f : Lp ℝ 2 ν) :
    inner ℂ (dominatingOrbit R hR u hu f) v = inner ℂ u (dominatingOrbit R hR v hv f) := by
  have heq : (fun f : Lp ℝ 2 ν => inner ℂ (dominatingOrbit R hR u hu f) v) =
      (fun f : Lp ℝ 2 ν => inner ℂ u (dominatingOrbit R hR v hv f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR u hu).continuous.inner continuous_const
    · exact continuous_const.inner (dominatingOrbit R hR v hv).continuous
    · funext g
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      exact (real_cfcHom_isSelfAdjoint R hR g).isSymmetric u v
  exact congrFun heq f

theorem spectralProjection_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsSelfAdjoint (spectralProjection R hR s hs) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let ν := scalarMeasure R hR u + scalarMeasure R hR v
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hv : scalarMeasure R hR v ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have hi := dominatingOrbit_inner R hR u v hu hv
    (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℝ))
  change inner ℂ (spectralValue R hR s hs u) v = inner ℂ u (spectralValue R hR s hs v)
  simpa only [dominatingOrbit_indicator] using hi

theorem spectralProjection_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    (inner ℂ u (spectralProjection R hR s hs u)).re = (scalarMeasure R hR u).real s := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let e := cyclicIsometry R hR u
  let oneLp := ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ))
  let indLp := indicatorConstLp (μ := scalarMeasure R hR u) 2 hs (measure_ne_top _ _) (1 : ℝ)
  have h1 : e oneLp = u := by simp [e, oneLp]
  have hi := e.inner_map_map oneLp indLp
  rw [h1, real_inner_eq_re_inner] at hi
  change (inner ℂ u (spectralProjection R hR s hs u)).re = inner ℝ oneLp indLp at hi
  rw [hi, L2.inner_def]
  calc
    (∫ t, inner ℝ (oneLp t) (indLp t) ∂scalarMeasure R hR u) =
        ∫ t, s.indicator (fun _ => (1 : ℝ)) t ∂scalarMeasure R hR u := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u)
        (1 : C(spectrum ℝ R, ℝ)),
        (indicatorConstLp_coeFn (μ := scalarMeasure R hR u) (p := 2)
          (hs := hs) (hμs := measure_ne_top _ _) (c := (1 : ℝ)))] with t ht1 hti
      simp only [Real.inner_apply]
      rw [show oneLp t = 1 from ht1, show indLp t = s.indicator (fun _ => (1 : ℝ)) t from hti,
        one_mul]
    _ = _ := integral_indicator_one hs

theorem spectralProjection_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    inner ℂ u (spectralProjection R hR s hs u) = ((scalarMeasure R hR u).real s : ℂ) := by
  apply Complex.ext
  · exact spectralProjection_re_inner R hR s hs u
  · exact (spectralProjection_isSelfAdjoint R hR s hs).isSymmetric.im_inner_self_apply u

theorem spectralProjection_isIdempotent (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsIdempotentElem (spectralProjection R hR s hs) := by
  let P := spectralProjection R hR s hs
  have hP := spectralProjection_isSelfAdjoint R hR s hs
  change P * P = P
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  change inner ℂ (P (P u)) u = inner ℂ (P u) u
  have h₁ : inner ℂ (P (P u)) u = inner ℂ (P u) (P u) := hP.isSymmetric (P u) u
  have h₂ : inner ℂ (P u) u = inner ℂ u (P u) := hP.isSymmetric u u
  rw [h₁, h₂]
  rw [spectralProjection_inner R hR s hs u]
  have hn := spectralValue_norm_sq R hR s hs u
  change ‖P u‖ ^ 2 = (scalarMeasure R hR u).real s at hn
  rw [inner_self_eq_norm_sq_to_K]
  change (‖P u‖ : ℂ) ^ 2 = _
  exact_mod_cast hn

theorem spectralProjection_isStarProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    IsStarProjection (spectralProjection R hR s hs) :=
  ⟨spectralProjection_isIdempotent R hR s hs, spectralProjection_isSelfAdjoint R hR s hs⟩

theorem spectralProjection_univ (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    spectralProjection R hR Set.univ MeasurableSet.univ = 1 := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro u
  change inner ℂ (spectralProjection R hR Set.univ MeasurableSet.univ u) u = inner ℂ u u
  have hsym : inner ℂ (spectralProjection R hR Set.univ MeasurableSet.univ u) u =
      inner ℂ u (spectralProjection R hR Set.univ MeasurableSet.univ u) :=
    (spectralProjection_isSelfAdjoint R hR Set.univ MeasurableSet.univ).isSymmetric u u
  rw [hsym, spectralProjection_inner, scalarMeasure_mass, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem spectralProjection_disjoint_union (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    spectralProjection R hR (s ∪ t) (hs.union ht) =
      spectralProjection R hR s hs + spectralProjection R hR t ht := by
  ext u
  change cyclicIsometry R hR u (indicatorConstLp 2 (hs.union ht) _ (1 : ℝ)) =
    cyclicIsometry R hR u (indicatorConstLp 2 hs _ (1 : ℝ)) +
      cyclicIsometry R hR u (indicatorConstLp 2 ht _ (1 : ℝ))
  rw [indicatorConstLp_disjoint_union hs ht (measure_ne_top _ _) (measure_ne_top _ _) hst,
    map_add]

theorem spectralProjection_re_inner_left (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    (inner ℂ (spectralProjection R hR s hs u) u).re = (scalarMeasure R hR u).real s :=
  (congrArg Complex.re ((spectralProjection_isSelfAdjoint R hR s hs).isSymmetric u u)).trans
    (spectralProjection_re_inner R hR s hs u)

theorem spectralProjection_mono (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) : spectralProjection R hR s hs ≤ spectralProjection R hR t ht := by
  apply ContinuousLinearMap.le_def.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨(spectralProjection_isSelfAdjoint R hR t ht).sub
    (spectralProjection_isSelfAdjoint R hR s hs), ?_⟩
  intro u
  change 0 ≤ (inner ℂ (spectralProjection R hR t ht u - spectralProjection R hR s hs u) u).re
  rw [inner_sub_left, Complex.sub_re,
    spectralProjection_re_inner_left, spectralProjection_re_inner_left, sub_nonneg]
  exact measureReal_mono hst

theorem spectralProjection_mul_of_subset (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) :
    spectralProjection R hR s hs * spectralProjection R hR t ht = spectralProjection R hR s hs :=
  ((spectralProjection_isStarProjection R hR s hs).le_iff_mul_eq_left
    (spectralProjection_isStarProjection R hR t ht)).mp (spectralProjection_mono R hR s t hs ht hst)

theorem spectralProjection_mul_of_disjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) :
    spectralProjection R hR s hs * spectralProjection R hR t ht = 0 := by
  have hc : spectralProjection R hR t ht + spectralProjection R hR tᶜ ht.compl = 1 := by
    have he := spectralProjection_disjoint_union R hR t tᶜ ht ht.compl disjoint_compl_right
    simpa only [Set.union_compl_self, spectralProjection_univ] using he.symm
  have hsub : s ⊆ tᶜ := Set.disjoint_left.mp hst
  have hm := spectralProjection_mul_of_subset R hR s tᶜ hs ht.compl hsub
  have hi := congrArg (fun T : H →L[ℂ] H => spectralProjection R hR s hs * T) hc
  rw [mul_add, hm, mul_one] at hi
  exact add_right_cancel (hi.trans (zero_add _).symm)

theorem spectralProjection_inter (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s t : Set (spectrum ℝ R)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    spectralProjection R hR (s ∩ t) (hs.inter ht) =
      spectralProjection R hR s hs * spectralProjection R hR t ht := by
  have hu : spectralProjection R hR s hs =
      spectralProjection R hR (s ∩ t) (hs.inter ht) +
        spectralProjection R hR (s \ t) (hs.diff ht) := by
    have he := spectralProjection_disjoint_union R hR (s ∩ t) (s \ t) (hs.inter ht) (hs.diff ht)
      (Set.disjoint_left.mpr (by intro x hx hxt; exact hxt.2 hx.2))
    simpa only [Set.inter_union_sdiff] using he
  rw [hu, add_mul, spectralProjection_mul_of_subset R hR (s ∩ t) t
    (hs.inter ht) ht Set.inter_subset_right,
    spectralProjection_mul_of_disjoint R hR (s \ t) t (hs.diff ht) ht
      (Set.disjoint_left.mpr (by intro x hx hxt; exact hx.2 hxt)), add_zero]

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/PVM.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology symmDiff
open MeasureTheory Filter Set


namespace Erdos287.SpectralResolution

section IndicatorConvergence
variable {K : Type*} [MeasurableSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  (s : ℕ → Set K) (hs : ∀ n, MeasurableSet (s n))

end IndicatorConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def realProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  spectralProjection R hR (Subtype.val ⁻¹' B) (hB.preimage measurable_subtype_coe)

theorem realProjection_isStarProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (realProjection R hR B hB) :=
  spectralProjection_isStarProjection R hR _ _

theorem realProjection_inter (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    realProjection R hR (B ∩ C) (hB.inter hC) =
      realProjection R hR B hB * realProjection R hR C hC := by
  unfold realProjection
  convert spectralProjection_inter R hR (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) (hB.preimage measurable_subtype_coe)
    (hC.preimage measurable_subtype_coe) using 2
  exact Set.preimage_inter

theorem realProjection_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    inner ℂ u (realProjection R hR B hB u) = ((realScalarMeasure R hR u).real B : ℂ) := by
  rw [realScalarMeasure, measureReal_def, Measure.map_apply measurable_subtype_coe hB]
  exact spectralProjection_inner R hR _ _ u

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Multiplier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

section Multiplier
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

def continuousMultiplier (g : C(K, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 (ContinuousMap.toLp ∞ μ ℝ g)

theorem continuousMultiplier_coeFn (g : C(K, ℝ)) (f : Lp ℝ 2 μ) :
    continuousMultiplier μ g f =ᵐ[μ] fun t => g t * f t := by
  have hh := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp ∞ μ ℝ g) f
  filter_upwards [hh, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℝ) μ g] with t ht hg
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (ContinuousMap.toLp ∞ μ ℝ g) f) t = _
  simpa only [hg, ContinuousLinearMap.mul_apply'] using ht

@[simp] theorem continuousMultiplier_continuous (g f : C(K, ℝ)) :
    continuousMultiplier μ g (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ (g * f) := by
  apply Lp.ext
  filter_upwards [continuousMultiplier_coeFn μ g (ContinuousMap.toLp 2 μ ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (g * f)] with t ht hf hgf
  simpa only [hf, hgf, ContinuousMap.mul_apply] using ht

end Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cyclicIsometry_multiplier (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) (f : Lp ℝ 2 (scalarMeasure R hR u)) :
    cyclicIsometry R hR u (continuousMultiplier (scalarMeasure R hR u) g f) =
      cfcHom hR g (cyclicIsometry R hR u f) := by
  have heq : (fun f : Lp ℝ 2 (scalarMeasure R hR u) =>
      cyclicIsometry R hR u (continuousMultiplier (scalarMeasure R hR u) g f)) =
      (fun f => cfcHom hR g (cyclicIsometry R hR u f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (p := 2) (by norm_num)).equalizer
    · exact (cyclicIsometry R hR u).continuous.comp (continuousMultiplier _ g).continuous
    · exact (cfcHom hR g).continuous.comp (cyclicIsometry R hR u).continuous
    · funext f
      simp only [Function.comp_apply, continuousMultiplier_continuous, cyclicIsometry_continuous,
        map_mul, mul_apply_eq_comp]
  exact congrFun heq f

theorem realProjection_singleton_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) : realProjection R hR {0} (measurableSet_singleton 0) = 0 := by
  ext u
  apply hinj
  rw [zero_apply, map_zero]
  let s : Set (spectrum ℝ R) := Subtype.val ⁻¹' {0}
  have hs : MeasurableSet s := (measurableSet_singleton 0).preimage measurable_subtype_coe
  let indLp := indicatorConstLp (μ := scalarMeasure R hR u) 2 hs (measure_ne_top _ _) (1 : ℝ)
  let g : C(spectrum ℝ R, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ R)
  have hm : continuousMultiplier (scalarMeasure R hR u) g indLp = 0 := by
    apply Lp.ext
    filter_upwards [continuousMultiplier_coeFn (scalarMeasure R hR u) g indLp,
      (indicatorConstLp_coeFn (μ := scalarMeasure R hR u) (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℝ))),
      (Lp.coeFn_zero ℝ 2 (scalarMeasure R hR u))] with t ht hti hz
    rw [ht, hz]
    change (t : ℝ) * indLp t = _
    rw [show indLp t = s.indicator (fun _ => (1 : ℝ)) t from hti]
    by_cases ht0 : (t : ℝ) = 0
    · simp [ht0]
    · simp [Set.indicator_of_notMem (show t ∉ s from ht0)]
  have hi := cyclicIsometry_multiplier R hR u g indLp
  rw [hm, map_zero] at hi
  have hg : cfcHom hR g = R := cfcHom_id hR
  rw [hg] at hi
  exact hi.symm

theorem realScalarMeasure_singleton_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H) : realScalarMeasure R hR u {0} = 0 := by
  apply (measureReal_eq_zero_iff).mp
  have hi := congrArg Complex.re (realProjection_inner R hR {0} (measurableSet_singleton 0) u)
  simpa only [realProjection_singleton_zero R hR hinj, zero_apply, inner_zero_right,
    Complex.zero_re, Complex.ofReal_re] using hi.symm

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Weighted.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def weightedScalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) : Measure (spectrum ℝ R) :=
  (scalarMeasure R hR u).withDensity (fun t => ENNReal.ofReal ((g t) ^ 2))

instance weightedScalarMeasure_isFiniteMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) : IsFiniteMeasure (weightedScalarMeasure R hR u g) := by
  apply isFiniteMeasure_withDensity
  apply (lintegral_ofReal_ne_top_iff_integrable
    (g.continuous.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
  let gc : C_c(spectrum ℝ R, ℝ) :=
    ⟨⟨fun t => (g t) ^ 2, g.continuous.pow 2⟩, HasCompactSupport.of_compactSpace _⟩
  exact gc.integrable

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Unbounded.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

def operatorParameter (t : ℝ) : ℝ := t⁻¹ - 1

theorem operatorParameter_measurable : Measurable operatorParameter :=
  measurable_inv.sub_const 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarMeasure_ae_ne_zero (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hinj : Function.Injective R) (u : H) :
    ∀ᵐ t : spectrum ℝ R ∂scalarMeasure R hR u, (t : ℝ) ≠ 0 := by
  have hz := realScalarMeasure_singleton_zero R hR hinj u
  rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)] at hz
  rw [ae_iff]
  simpa only [not_not, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def operatorScalarMeasure (D : HilbertResolvent.EnergyEmbedding H V) (u : H) : Measure ℝ :=
  (realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u).map operatorParameter

instance operatorScalarMeasure_isFinite (D : HilbertResolvent.EnergyEmbedding H V) (u : H) :
    IsFiniteMeasure (operatorScalarMeasure D u) :=
  inferInstanceAs (IsFiniteMeasure ((realScalarMeasure D.resolvent D.resolvent_isSelfAdjoint u).map
    operatorParameter))

def operatorProjection (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) : H →L[ℂ] H :=
  realProjection D.resolvent D.resolvent_isSelfAdjoint (operatorParameter ⁻¹' B)
    (hB.preimage operatorParameter_measurable)

theorem operatorProjection_isStarProjection (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) : IsStarProjection (operatorProjection D B hB) :=
  realProjection_isStarProjection _ _ _ _

theorem operatorProjection_inter (D : HilbertResolvent.EnergyEmbedding H V)
    (B C : Set ℝ) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    operatorProjection D (B ∩ C) (hB.inter hC) = operatorProjection D B hB * operatorProjection D C hC := by
  unfold operatorProjection
  convert realProjection_inter D.resolvent D.resolvent_isSelfAdjoint (operatorParameter ⁻¹' B)
    (operatorParameter ⁻¹' C) (hB.preimage operatorParameter_measurable)
    (hC.preimage operatorParameter_measurable) using 2
  exact Set.preimage_inter

theorem operatorProjection_inner (D : HilbertResolvent.EnergyEmbedding H V)
    (B : Set ℝ) (hB : MeasurableSet B) (u : H) :
    inner ℂ u (operatorProjection D B hB u) = ((operatorScalarMeasure D u).real B : ℂ) := by
  rw [operatorScalarMeasure, measureReal_def,
    Measure.map_apply operatorParameter_measurable hB]
  exact realProjection_inner _ _ _ _ u

theorem cyclicIsometry_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : spectrum ℝ R → ℝ) (hf : MemLp f 2 (scalarMeasure R hR u)) :
    ‖cyclicIsometry R hR u (hf.toLp f)‖ ^ 2 = ∫ t, (f t) ^ 2 ∂scalarMeasure R hR u := by
  rw [LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.inner_apply, pow_two]

theorem cyclicIsometry_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : Lp ℝ 2 (scalarMeasure R hR u)) :
    (inner ℂ u (cyclicIsometry R hR u f)).re = ∫ t, f t ∂scalarMeasure R hR u := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let e := cyclicIsometry R hR u
  let oneLp := ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ (1 : C(spectrum ℝ R, ℝ))
  have h1 : e oneLp = u := by simp [e, oneLp]
  have hi := e.inner_map_map oneLp f
  rw [h1, real_inner_eq_re_inner] at hi
  change (inner ℂ u (cyclicIsometry R hR u f)).re = inner ℝ oneLp f at hi
  rw [hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u)
    (1 : C(spectrum ℝ R, ℝ))] with t ht
  rw [Real.inner_apply, show oneLp t = 1 from ht, one_mul]

theorem operatorScalarMeasure_nonnegative_support (D : HilbertResolvent.EnergyEmbedding H V)
    (u : H) : operatorScalarMeasure D u (Set.Iio 0) = 0 := by
  rw [operatorScalarMeasure, Measure.map_apply operatorParameter_measurable measurableSet_Iio]
  have hsub : operatorParameter ⁻¹' Set.Iio 0 ⊆ (Set.Icc 0 1)ᶜ ∪ {0} := by
    intro t ht
    by_cases hunit : t ∈ Set.Icc 0 1
    · right
      change t = 0
      by_contra ht0
      have hpos : 0 < t := lt_of_le_of_ne hunit.1 (Ne.symm ht0)
      have hneg : t * (t⁻¹ - 1) < 0 := mul_neg_of_pos_of_neg hpos ht
      have he : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht0]
      rw [he] at hneg
      linarith [hunit.2]
    · exact Or.inl hunit
  apply measure_mono_null hsub
  exact measure_union_null (resolvent_scalarMeasure_support D u)
    (realScalarMeasure_singleton_zero _ _ D.resolvent_injective u)

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Bounded.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

structure BoundedBorelFunction (K : Type*) [MeasurableSpace K] where
  toFun : K → ℝ
  measurable : Measurable toFun
  bound : ℝ≥0
  norm_le : ∀ t, ‖toFun t‖ ≤ bound

namespace BoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]
instance : CoeFun (BoundedBorelFunction K) (fun _ => K → ℝ) := ⟨toFun⟩

theorem memLp (f : BoundedBorelFunction K) (μ : Measure K) [IsFiniteMeasure μ] : MemLp f 2 μ :=
  (memLp_top_of_bound f.measurable.aestronglyMeasurable f.bound
    (Filter.Eventually.of_forall f.norm_le)).mono_exponent (by simp)

end BoundedBorelFunction

section Inclusion
variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem measureInclusion_toLp (hμν : μ ≤ ν) (f : K → ℝ) (hfμ : MemLp f 2 μ) (hfν : MemLp f 2 ν) :
    measureInclusion hμν (hfν.toLp f) = hfμ.toLp f := by
  apply Lp.ext
  exact (measureInclusion_coeFn hμν _).trans
    ((hfν.coeFn_toLp.filter_mono (ae_mono hμν)).trans hfμ.coeFn_toLp.symm)

end Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def boundedBorelValue (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) : H :=
  cyclicIsometry R hR u ((f.memLp (scalarMeasure R hR u)).toLp f)

theorem dominatingOrbit_bounded (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H)
    {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν] (hu : scalarMeasure R hR u ≤ ν) :
    dominatingOrbit R hR u hu ((f.memLp ν).toLp f) = boundedBorelValue R hR f u := by
  unfold dominatingOrbit boundedBorelValue
  rw [ContinuousLinearMap.comp_apply, measureInclusion_toLp hu f (f.memLp _) (f.memLp _)]
  rfl

theorem boundedBorelValue_add (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u v : H) :
    boundedBorelValue R hR f (u + v) = boundedBorelValue R hR f u + boundedBorelValue R hR f v := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR v + scalarMeasure R hR (u + v)
  have hu : scalarMeasure R hR u ≤ ν := le_trans (le_add_of_nonneg_right (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have hv : scalarMeasure R hR v ≤ ν := le_trans (le_add_of_nonneg_left (by exact bot_le))
    (le_add_of_nonneg_right (by exact bot_le))
  have huv : scalarMeasure R hR (u + v) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_add R hR u v hu hv huv)
  simpa only [dominatingOrbit_bounded, add_apply] using he

theorem boundedBorelValue_smul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (a : ℂ) (u : H) :
    boundedBorelValue R hR f (a • u) = a • boundedBorelValue R hR f u := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (a • u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hau : scalarMeasure R hR (a • u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_smul R hR a u hu hau)
  simpa only [dominatingOrbit_bounded, smul_apply] using he

theorem boundedBorelValue_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖boundedBorelValue R hR f u‖ ≤ (f.bound : ℝ) * ‖u‖ := by
  have hn := cyclicIsometry_norm_sq R hR u f (f.memLp (scalarMeasure R hR u))
  have hi : (∫ t, f t ^ 2 ∂scalarMeasure R hR u) ≤
      ∫ _ : spectrum ℝ R, (f.bound : ℝ) ^ 2 ∂scalarMeasure R hR u := by
    apply integral_mono (f.memLp _).integrable_sq (integrable_const _)
    intro t
    have hb := f.norm_le t
    have hb0 : (0 : ℝ) ≤ f.bound := f.bound.property
    rw [Real.norm_eq_abs] at hb
    calc
      (f t) ^ 2 = |f t| ^ 2 := (sq_abs _).symm
      _ ≤ (f.bound : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hb0).mpr hb
  rw [integral_const, smul_eq_mul, scalarMeasure_mass] at hi
  change ‖boundedBorelValue R hR f u‖ ^ 2 = _ at hn
  have hb0 : (0 : ℝ) ≤ f.bound := f.bound.property
  nlinarith [norm_nonneg (boundedBorelValue R hR f u), norm_nonneg u,
    mul_nonneg hb0 (norm_nonneg u)]

def boundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := boundedBorelValue R hR f
      map_add' := boundedBorelValue_add R hR f
      map_smul' := boundedBorelValue_smul R hR f }
    f.bound (boundedBorelValue_norm_le R hR f)

@[simp] theorem boundedBorelCalculus_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    boundedBorelCalculus R hR f u = boundedBorelValue R hR f u := rfl

theorem boundedBorelCalculus_isSelfAdjoint (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : IsSelfAdjoint (boundedBorelCalculus R hR f) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  let ν := scalarMeasure R hR u + scalarMeasure R hR v
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hv : scalarMeasure R hR v ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have hi := dominatingOrbit_inner R hR u v hu hv ((f.memLp ν).toLp f)
  change inner ℂ (boundedBorelValue R hR f u) v = inner ℂ u (boundedBorelValue R hR f v)
  simpa only [dominatingOrbit_bounded] using hi

theorem boundedBorelCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    (inner ℂ u (boundedBorelCalculus R hR f u)).re = ∫ t, f t ∂scalarMeasure R hR u := by
  change (inner ℂ u (cyclicIsometry R hR u ((f.memLp _).toLp f))).re = _
  rw [cyclicIsometry_re_inner]
  exact integral_congr_ae (f.memLp _).coeFn_toLp

theorem boundedBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖boundedBorelCalculus R hR f u‖ ^ 2 = ∫ t, f t ^ 2 ∂scalarMeasure R hR u :=
  cyclicIsometry_norm_sq R hR u f (f.memLp _)

namespace BoundedBorelFunction

def ofContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : C(K, ℝ)) : BoundedBorelFunction K where
  toFun := f
  measurable := f.continuous.measurable
  bound := ‖f‖₊
  norm_le := f.norm_coe_le_norm

def indicator {K : Type*} [MeasurableSpace K] (s : Set K) (hs : MeasurableSet s) :
    BoundedBorelFunction K where
  toFun := s.indicator (fun _ => 1)
  measurable := measurable_const.indicator hs
  bound := 1
  norm_le t := by
    by_cases ht : t ∈ s <;> simp [Set.indicator, ht]

end BoundedBorelFunction

theorem boundedBorelCalculus_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℝ)) :
    boundedBorelCalculus R hR (.ofContinuous f) = cfcHom hR f := by
  ext u
  have he : ((BoundedBorelFunction.ofContinuous f).memLp (scalarMeasure R hR u)).toLp
      (BoundedBorelFunction.ofContinuous f) = ContinuousMap.toLp 2 (scalarMeasure R hR u) ℝ f := by
    apply Lp.ext
    exact ((BoundedBorelFunction.ofContinuous f).memLp _).coeFn_toLp.trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (scalarMeasure R hR u) f).symm
  change cyclicIsometry R hR u _ = _
  rw [he, cyclicIsometry_continuous]

theorem boundedBorelCalculus_indicator (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) :
    boundedBorelCalculus R hR (.indicator s hs) = spectralProjection R hR s hs := by
  ext u
  rfl

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Algebra.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

namespace BoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]

def mul (f g : BoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := f t * g t
  measurable := f.measurable.mul g.measurable
  bound := f.bound * g.bound
  norm_le t := by
    rw [norm_mul, NNReal.coe_mul]
    exact mul_le_mul (f.norm_le t) (g.norm_le t) (norm_nonneg _) f.bound.property

theorem memLp_top (f : BoundedBorelFunction K) (μ : Measure K) : MemLp f ∞ μ :=
  memLp_top_of_bound f.measurable.aestronglyMeasurable f.bound
    (Filter.Eventually.of_forall f.norm_le)

end BoundedBorelFunction

section Multiplier
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

def boundedMultiplier (f : BoundedBorelFunction K) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 ((f.memLp_top μ).toLp f)

theorem boundedMultiplier_coeFn (f : BoundedBorelFunction K) (g : Lp ℝ 2 μ) :
    boundedMultiplier μ f g =ᵐ[μ] fun t => f t * g t := by
  have hh := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
    ((f.memLp_top μ).toLp f) g
  filter_upwards [hh, (f.memLp_top μ).coeFn_toLp] with t ht hf
  change ((ContinuousLinearMap.mul ℝ ℝ).holder 2 ((f.memLp_top μ).toLp f) g) t = _
  simpa only [hf, ContinuousLinearMap.mul_apply'] using ht

theorem boundedMultiplier_continuous (f : BoundedBorelFunction K) (g : C(K, ℝ)) :
    boundedMultiplier μ f (ContinuousMap.toLp 2 μ ℝ g) =
      continuousMultiplier μ g ((f.memLp μ).toLp f) := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ f (ContinuousMap.toLp 2 μ ℝ g),
    continuousMultiplier_coeFn μ g ((f.memLp μ).toLp f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g,
    (f.memLp μ).coeFn_toLp] with t ht hg hgc hfc
  rw [ht, hg, hgc, hfc, mul_comm]

theorem boundedMultiplier_toLp (f g : BoundedBorelFunction K) :
    boundedMultiplier μ f ((g.memLp μ).toLp g) = ((f.mul g).memLp μ).toLp (f.mul g) := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_coeFn μ f ((g.memLp μ).toLp g),
    (g.memLp μ).coeFn_toLp, ((f.mul g).memLp μ).coeFn_toLp] with t ht hg hfg
  rw [ht, hg, hfg]
  rfl

end Multiplier

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dominatingOrbit_cfc (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (g : C(spectrum ℝ R, ℝ)) {ν : Measure (spectrum ℝ R)} [IsFiniteMeasure ν]
    (hu : scalarMeasure R hR u ≤ ν) (hgu : scalarMeasure R hR (cfcHom hR g u) ≤ ν) :
    dominatingOrbit R hR (cfcHom hR g u) hgu =
      ((cfcHom hR g).restrictScalars ℝ).comp (dominatingOrbit R hR u hu) := by
  apply DFunLike.ext
  have heq : (dominatingOrbit R hR (cfcHom hR g u) hgu : Lp ℝ 2 ν → H) =
      (fun f => cfcHom hR g (dominatingOrbit R hR u hu f)) := by
    apply (ContinuousMap.toLp_denseRange ℝ ν ℝ (p := 2) (by norm_num)).equalizer
    · exact (dominatingOrbit R hR (cfcHom hR g u) hgu).continuous
    · exact (cfcHom hR g).continuous.comp (dominatingOrbit R hR u hu).continuous
    · funext f
      simp only [Function.comp_apply, dominatingOrbit_continuous]
      have hm : cfcHom hR f * cfcHom hR g = cfcHom hR g * cfcHom hR f := by
        rw [← map_mul, ← map_mul, mul_comm]
      exact congrArg (fun T : H →L[ℂ] H => T u) hm
  exact congrFun heq

theorem boundedBorelCalculus_cfc_apply (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (g : C(spectrum ℝ R, ℝ)) (u : H) :
    boundedBorelCalculus R hR f (cfcHom hR g u) =
      cfcHom hR g (boundedBorelCalculus R hR f u) := by
  let ν := scalarMeasure R hR u + scalarMeasure R hR (cfcHom hR g u)
  have hu : scalarMeasure R hR u ≤ ν := le_add_of_nonneg_right (by exact bot_le)
  have hgu : scalarMeasure R hR (cfcHom hR g u) ≤ ν := le_add_of_nonneg_left (by exact bot_le)
  have he := congrArg (fun T : Lp ℝ 2 ν →L[ℝ] H => T ((f.memLp ν).toLp f))
    (dominatingOrbit_cfc R hR u g hu hgu)
  simp only [ContinuousLinearMap.comp_apply, dominatingOrbit_bounded] at he
  exact he

theorem cyclicIsometry_boundedMultiplier (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (u : H)
    (f : BoundedBorelFunction (spectrum ℝ R)) (g : Lp ℝ 2 (scalarMeasure R hR u)) :
    cyclicIsometry R hR u (boundedMultiplier (scalarMeasure R hR u) f g) =
      boundedBorelCalculus R hR f (cyclicIsometry R hR u g) := by
  have heq : (fun g : Lp ℝ 2 (scalarMeasure R hR u) =>
      cyclicIsometry R hR u (boundedMultiplier (scalarMeasure R hR u) f g)) =
      (fun g => boundedBorelCalculus R hR f (cyclicIsometry R hR u g)) := by
    apply (ContinuousMap.toLp_denseRange ℝ (scalarMeasure R hR u) ℝ (p := 2) (by norm_num)).equalizer
    · exact (cyclicIsometry R hR u).continuous.comp (boundedMultiplier _ f).continuous
    · exact (boundedBorelCalculus R hR f).continuous.comp (cyclicIsometry R hR u).continuous
    · funext g
      simp only [Function.comp_apply, boundedMultiplier_continuous,
        cyclicIsometry_multiplier, cyclicIsometry_continuous]
      exact (boundedBorelCalculus_cfc_apply R hR f g u).symm
  exact congrFun heq g

theorem boundedBorelCalculus_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) :
    boundedBorelCalculus R hR (f.mul g) = boundedBorelCalculus R hR f * boundedBorelCalculus R hR g := by
  ext u
  have hi := cyclicIsometry_boundedMultiplier R hR u f ((g.memLp _).toLp g)
  rw [boundedMultiplier_toLp] at hi
  exact hi

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/MatrixMeasure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace Classical
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Pairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def polarizedValue (q : H → ℝ) (u v : H) : ℂ :=
  ((q (u + v) : ℂ) - q (u - v) - Complex.I * q (u + Complex.I • v) +
    Complex.I * q (u - Complex.I • v)) / 4

theorem selfAdjoint_pairing_polarization (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (u v : H) :
    inner ℂ u (T v) = polarizedValue (fun w => (inner ℂ w (T w)).re) u v := by
  have hd (w : H) : inner ℂ (T w) w = ((inner ℂ w (T w)).re : ℂ) := by
    apply Complex.ext
    · change (inner ℂ (T w) w).re = (inner ℂ w (T w)).re
      exact congrArg Complex.re (hT.isSymmetric w w)
    · change (inner ℂ (T w) w).im = 0
      exact hT.isSymmetric.im_inner_apply_self w
  have hi := inner_map_polarization' (T : H →ₗ[ℂ] H) u v
  change inner ℂ (T u) v =
    (inner ℂ (T (u + v)) (u + v) - inner ℂ (T (u - v)) (u - v) -
      Complex.I * inner ℂ (T (u + Complex.I • v)) (u + Complex.I • v) +
      Complex.I * inner ℂ (T (u - Complex.I • v)) (u - Complex.I • v)) / 4 at hi
  have hsym : inner ℂ (T u) v = inner ℂ u (T v) := hT.isSymmetric u v
  rw [hsym] at hi
  simp only [hd] at hi
  exact hi

namespace BoundedBorelFunction

def restrictSpectrum (R : H →L[ℂ] H) (f : BoundedBorelFunction ℝ) :
    BoundedBorelFunction (spectrum ℝ R) where
  toFun t := f t
  measurable := f.measurable.comp measurable_subtype_coe
  bound := f.bound
  norm_le t := f.norm_le t

end BoundedBorelFunction

def realBoundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) : H →L[ℂ] H :=
  boundedBorelCalculus R hR (f.restrictSpectrum R)

theorem realBoundedBorelCalculus_re_inner (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) (u : H) :
    (inner ℂ u (realBoundedBorelCalculus R hR f u)).re = ∫ t, f t ∂realScalarMeasure R hR u := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := f)
    measurable_subtype_coe f.measurable.stronglyMeasurable]
  exact boundedBorelCalculus_re_inner R hR (f.restrictSpectrum R) u

theorem realBoundedBorelCalculus_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction ℝ) :
    realBoundedBorelCalculus R hR (f.mul g) =
      realBoundedBorelCalculus R hR f * realBoundedBorelCalculus R hR g :=
  boundedBorelCalculus_mul R hR (f.restrictSpectrum R) (g.restrictSpectrum R)

structure ComplexBoundedBorelFunction (K : Type*) [MeasurableSpace K] where
  toFun : K → ℂ
  measurable : Measurable toFun
  bound : ℝ≥0
  norm_le : ∀ t, ‖toFun t‖ ≤ bound

namespace ComplexBoundedBorelFunction
variable {K : Type*} [MeasurableSpace K]
instance : CoeFun (ComplexBoundedBorelFunction K) (fun _ => K → ℂ) := ⟨toFun⟩

def re (f : ComplexBoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := (f t).re
  measurable := Complex.continuous_re.measurable.comp f.measurable
  bound := f.bound
  norm_le t := (Complex.abs_re_le_norm (f t)).trans (f.norm_le t)

def im (f : ComplexBoundedBorelFunction K) : BoundedBorelFunction K where
  toFun t := (f t).im
  measurable := Complex.continuous_im.measurable.comp f.measurable
  bound := f.bound
  norm_le t := (Complex.abs_im_le_norm (f t)).trans (f.norm_le t)

end ComplexBoundedBorelFunction

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/All.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin

end

-- Source: Erdos287/SpectralResolution/ComplexNorm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realBoundedBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction ℝ) (u : H) :
    ‖realBoundedBorelCalculus R hR f u‖ ^ 2 = ∫ t, f t ^ 2 ∂realScalarMeasure R hR u := by
  rw [realScalarMeasure, integral_map_of_stronglyMeasurable (f := fun t => f t ^ 2)
    measurable_subtype_coe (f.measurable.pow_const 2).stronglyMeasurable]
  exact boundedBorelCalculus_norm_sq R hR (f.restrictSpectrum R) u

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/SpectrumComplex.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

namespace ComplexBoundedBorelFunction

def ofContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : C(K, ℂ)) : ComplexBoundedBorelFunction K where
  toFun := f
  measurable := f.continuous.measurable
  bound := ‖f‖₊
  norm_le := f.norm_coe_le_norm

end ComplexBoundedBorelFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_congr (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (he : ∀ t, f t = g t) :
    boundedBorelCalculus R hR f = boundedBorelCalculus R hR g := by
  ext u
  change cyclicIsometry R hR u ((f.memLp _).toLp f) = cyclicIsometry R hR u ((g.memLp _).toLp g)
  congr 1
  apply Lp.ext
  filter_upwards [(f.memLp (scalarMeasure R hR u)).coeFn_toLp,
    (g.memLp (scalarMeasure R hR u)).coeFn_toLp] with t hf hg
  rw [hf, hg, he]

def spectrumComplexBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) : H →L[ℂ] H :=
  boundedBorelCalculus R hR f.re + Complex.I • boundedBorelCalculus R hR f.im

theorem spectrumComplexBorelCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) (u : H) :
    ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂scalarMeasure R hR u := by
  let F := boundedBorelCalculus R hR f.re
  let G := boundedBorelCalculus R hR f.im
  have hF : IsSelfAdjoint F := boundedBorelCalculus_isSelfAdjoint R hR _
  have hFG : (inner ℂ (F u) (G u)).im = 0 := by
    have hh : inner ℂ (F u) (G u) = inner ℂ u (F (G u)) := hF.isSymmetric u (G u)
    rw [hh]
    change (inner ℂ u ((F * G) u)).im = 0
    rw [show F * G = boundedBorelCalculus R hR (f.re.mul f.im) from
      (boundedBorelCalculus_mul R hR f.re f.im).symm]
    exact (boundedBorelCalculus_isSelfAdjoint R hR _).isSymmetric.im_inner_self_apply u
  have hnorm : ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 = ‖F u‖ ^ 2 + ‖G u‖ ^ 2 := by
    change ‖F u + Complex.I • G u‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_I, one_mul]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, hFG,
      sub_zero, mul_zero, add_zero]
  rw [hnorm, boundedBorelCalculus_norm_sq, boundedBorelCalculus_norm_sq,
    ← integral_add (f.re.memLp _).integrable_sq (f.im.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [] with t
  change (f t).re ^ 2 + (f t).im ^ 2 = ‖f t‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem spectrumComplexBorelCalculus_weighted_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : ComplexBoundedBorelFunction (spectrum ℝ R)) (w : BoundedBorelFunction (spectrum ℝ R))
    (u : H) {C : ℝ} (hpoint : ∀ᵐ t ∂scalarMeasure R hR u, w t ≤ C * ‖f t‖ ^ 2) :
    (∫ t, w t ∂scalarMeasure R hR u) ≤ C * ‖spectrumComplexBorelCalculus R hR f u‖ ^ 2 := by
  rw [spectrumComplexBorelCalculus_norm_sq, ← integral_const_mul]
  have hfn : Integrable (fun t => ‖f t‖ ^ 2) (scalarMeasure R hR u) := by
    have hre := (f.re.memLp (scalarMeasure R hR u)).integrable_sq
    have him := (f.im.memLp (scalarMeasure R hR u)).integrable_sq
    convert hre.add him using 1
    funext t
    change ‖f t‖ ^ 2 = (f t).re ^ 2 + (f t).im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  exact integral_mono_ae ((w.memLp _).integrable (by norm_num)) (hfn.const_mul C) hpoint

def continuousRealPart {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) : C(K, ℝ) :=
  ⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩

def continuousImaginaryPart {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) : C(K, ℝ) :=
  ⟨fun t => (f t).im, Complex.continuous_im.comp f.continuous⟩

def complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) : H →L[ℂ] H :=
  cfcHom hR (continuousRealPart f) + Complex.I • cfcHom hR (continuousImaginaryPart f)

lemma spectrumComplexBorelCalculus_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) :
    spectrumComplexBorelCalculus R hR (.ofContinuous f) = complexContinuousCalculus R hR f := by
  have hre : boundedBorelCalculus R hR (ComplexBoundedBorelFunction.ofContinuous f).re =
      cfcHom hR (continuousRealPart f) := by
    rw [← boundedBorelCalculus_continuous]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  have him : boundedBorelCalculus R hR (ComplexBoundedBorelFunction.ofContinuous f).im =
      cfcHom hR (continuousImaginaryPart f) := by
    rw [← boundedBorelCalculus_continuous]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  simp only [spectrumComplexBorelCalculus, complexContinuousCalculus, hre, him]

theorem complexContinuousCalculus_norm_sq (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u : H) :
    ‖complexContinuousCalculus R hR f u‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂scalarMeasure R hR u := by
  rw [← spectrumComplexBorelCalculus_continuous, spectrumComplexBorelCalculus_norm_sq]
  rfl

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/BorelAlgebra.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_linear (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g h : BoundedBorelFunction (spectrum ℝ R)) (a b : ℝ)
    (he : ∀ t, h t = a * f t + b * g t) :
    boundedBorelCalculus R hR h = a • boundedBorelCalculus R hR f + b • boundedBorelCalculus R hR g := by
  ext u
  let F := (f.memLp (scalarMeasure R hR u)).toLp f
  let G := (g.memLp (scalarMeasure R hR u)).toLp g
  let Q := (h.memLp (scalarMeasure R hR u)).toLp h
  have hq : Q = a • F + b • G := by
    apply Lp.ext
    filter_upwards [(h.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (f.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (g.memLp (scalarMeasure R hR u)).coeFn_toLp,
      Lp.coeFn_add (a • F) (b • G), Lp.coeFn_smul a F, Lp.coeFn_smul b G] with t hq hf hg hab ha hb
    change Q t = h t at hq
    change F t = f t at hf
    change G t = g t at hg
    rw [hq, hab]
    simp only [Pi.add_apply, ha, hb, Pi.smul_apply, hf, hg, smul_eq_mul, he]
  change cyclicIsometry R hR u Q = a • cyclicIsometry R hR u F + b • cyclicIsometry R hR u G
  rw [hq, map_add, map_smul, map_smul]

theorem boundedBorelCalculus_const (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (c : ℝ) (he : ∀ t, f t = c) :
    boundedBorelCalculus R hR f = c • (1 : H →L[ℂ] H) := by
  have hh : boundedBorelCalculus R hR f =
      boundedBorelCalculus R hR (.ofContinuous (ContinuousMap.const (spectrum ℝ R) c)) :=
    boundedBorelCalculus_congr R hR _ _ he
  rw [hh, boundedBorelCalculus_continuous]
  change cfcHom hR (algebraMap ℝ C(spectrum ℝ R, ℝ) c) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]

theorem boundedBorelCalculus_operator_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    ‖boundedBorelCalculus R hR f‖ ≤ f.bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ f.bound.property
  intro u
  exact boundedBorelValue_norm_le R hR f u

namespace BoundedBorelFunction

def pullbackContinuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (f : BoundedBorelFunction K)
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) : BoundedBorelFunction K where
  toFun t := g ⟨f t, by
    have hh := f.norm_le t
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh⟩
  measurable := g.continuous.measurable.comp f.measurable.subtype_mk
  bound := ‖g‖₊
  norm_le t := g.norm_coe_le_norm _

end BoundedBorelFunction

def borelContinuousHom (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun g := boundedBorelCalculus R hR (f.pullbackContinuous g)
  map_zero' := by
    simpa only [zero_smul] using boundedBorelCalculus_const R hR (f.pullbackContinuous 0) 0 (fun _ => rfl)
  map_one' := by
    simpa only [one_smul] using boundedBorelCalculus_const R hR (f.pullbackContinuous 1) 1 (fun _ => rfl)
  map_add' g h := by
    simpa only [one_smul] using boundedBorelCalculus_linear R hR
      (f.pullbackContinuous g) (f.pullbackContinuous h) (f.pullbackContinuous (g + h)) 1 1
        (fun _ => by simp only [BoundedBorelFunction.pullbackContinuous, ContinuousMap.add_apply, one_mul])
  map_mul' g h := by
    rw [← boundedBorelCalculus_mul]
    exact boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact boundedBorelCalculus_const R hR _ c (fun _ => by
      simp only [BoundedBorelFunction.pullbackContinuous, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one])
  map_star' g := by
    rw [star_trivial]
    exact (boundedBorelCalculus_isSelfAdjoint R hR _).star_eq.symm

theorem borelContinuousHom_norm_le (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R))
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) : ‖borelContinuousHom R hR f g‖ ≤ ‖g‖ :=
  boundedBorelCalculus_operator_norm_le R hR (f.pullbackContinuous g)

theorem borelContinuousHom_continuous (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) : Continuous (borelContinuousHom R hR f) := by
  have hh : ∀ g, ‖(borelContinuousHom R hR f).toLinearMap g‖ ≤ 1 * ‖g‖ := by
    intro g
    change ‖borelContinuousHom R hR f g‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using borelContinuousHom_norm_le R hR f g
  exact ((borelContinuousHom R hR f).toLinearMap.mkContinuous 1 hh).continuous

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Composition.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedBorelCalculus_spectrum_bound (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) {r : ℝ}
    (hr : r ∈ spectrum ℝ (boundedBorelCalculus R hR f)) : |r| ≤ f.bound := by
  have hh := spectrum.norm_le_norm_mul_of_mem hr
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hn := boundedBorelCalculus_operator_norm_le R hR f
  rw [Real.norm_eq_abs] at hh
  have hmul := mul_le_mul_of_nonneg_left h1 (norm_nonneg (boundedBorelCalculus R hR f))
  nlinarith

def borelSpectrumInclusion (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    C(spectrum ℝ (boundedBorelCalculus R hR f), Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)) where
  toFun r := ⟨r.val, abs_le.mp (boundedBorelCalculus_spectrum_bound R hR f r.property)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem borelContinuousHom_eq_cfc (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) :
    borelContinuousHom R hR f =
      (cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)).comp
        (ContinuousMap.compStarAlgHom' ℝ ℝ (borelSpectrumInclusion R hR f)) := by
  apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id
  · exact borelContinuousHom_continuous R hR f
  · exact (cfcHom_continuous (boundedBorelCalculus_isSelfAdjoint R hR f)).comp
      (borelSpectrumInclusion R hR f).continuous_precomp
  · change boundedBorelCalculus R hR
      (f.pullbackContinuous ((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) =
        cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)
          (((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ))).comp
            (borelSpectrumInclusion R hR f))
    have he : boundedBorelCalculus R hR
        (f.pullbackContinuous ((ContinuousMap.id ℝ).restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ)))) =
          boundedBorelCalculus R hR f := boundedBorelCalculus_congr R hR _ _ (fun _ => rfl)
    rw [he]
    change boundedBorelCalculus R hR f = cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f)
      ((ContinuousMap.id ℝ).restrict (spectrum ℝ (boundedBorelCalculus R hR f)))
    exact (cfcHom_id _).symm

theorem boundedBorelCalculus_continuous_comp (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R))
    (g : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ)) :
    boundedBorelCalculus R hR (f.pullbackContinuous g) =
      cfcHom (boundedBorelCalculus_isSelfAdjoint R hR f) (g.comp (borelSpectrumInclusion R hR f)) := by
  exact congrArg (fun φ => φ g) (borelContinuousHom_eq_cfc R hR f)

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/BorelMeasure.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realScalarMeasure_boundedBorelCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : BoundedBorelFunction (spectrum ℝ R)) (u : H) :
    realScalarMeasure (boundedBorelCalculus R hR f) (boundedBorelCalculus_isSelfAdjoint R hR f) u =
      (scalarMeasure R hR u).map f := by
  let M := boundedBorelCalculus R hR f
  let hM := boundedBorelCalculus_isSelfAdjoint R hR f
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let gI : C(Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ), ℝ) :=
    g.toContinuousMap.restrict (Set.Icc (-(f.bound : ℝ)) (f.bound : ℝ))
  have hcfc : cfc g M = boundedBorelCalculus R hR (f.pullbackContinuous gI) := by
    rw [cfc_apply g M hM g.continuous.continuousOn]
    change cfcHom hM (gI.comp (borelSpectrumInclusion R hR f)) = _
    exact (boundedBorelCalculus_continuous_comp R hR f gI).symm
  rw [integral_realScalarMeasure _ _ u g g.continuous, hcfc,
    integral_map_of_stronglyMeasurable (f := g) f.measurable g.continuous.stronglyMeasurable]
  exact boundedBorelCalculus_re_inner R hR (f.pullbackContinuous gI) u

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/Restriction.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarMeasure_spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    scalarMeasure R hR (spectralProjection R hR s hs u) = (scalarMeasure R hR u).restrict s := by
  apply Measure.ext
  intro t ht
  rw [Measure.restrict_apply ht]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (scalarMeasure R hR (spectralProjection R hR s hs u)).real t =
    (scalarMeasure R hR u).real (t ∩ s)
  rw [← spectralValue_norm_sq R hR t ht, ← spectralValue_norm_sq R hR (t ∩ s) (ht.inter hs)]
  change ‖spectralProjection R hR t ht (spectralProjection R hR s hs u)‖ ^ 2 =
    ‖spectralProjection R hR (t ∩ s) (ht.inter hs) u‖ ^ 2
  have he := congrArg (fun T : H →L[ℂ] H => T u) (spectralProjection_inter R hR t s ht hs)
  exact congrArg (fun x : H => ‖x‖ ^ 2) he.symm

theorem scalarMeasure_spectralProjection_ae_mem (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) :
    ∀ᵐ r ∂scalarMeasure R hR (spectralProjection R hR s hs u), r ∈ s := by
  rw [scalarMeasure_spectralProjection]
  exact ae_restrict_mem hs

theorem integral_scalarMeasure_spectralProjection (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (u : H) (w : spectrum ℝ R → ℝ) :
    (∫ r, w r ∂scalarMeasure R hR (spectralProjection R hR s hs u)) =
      ∫ r in s, w r ∂scalarMeasure R hR u := by
  rw [scalarMeasure_spectralProjection]

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/ContinuousCongruence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_sub (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (f - g) = complexContinuousCalculus R hR f - complexContinuousCalculus R hR g := by
  have hre : continuousRealPart (f - g) = continuousRealPart f - continuousRealPart g := by
    ext t
    exact Complex.sub_re (f t) (g t)
  have him : continuousImaginaryPart (f - g) = continuousImaginaryPart f - continuousImaginaryPart g := by
    ext t
    exact Complex.sub_im (f t) (g t)
  simp only [complexContinuousCalculus, hre, him, map_sub, smul_sub]
  abel

theorem complexContinuousCalculus_congr_ae (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : C(spectrum ℝ R, ℂ)) (u : H)
    (he : f =ᵐ[scalarMeasure R hR u] g) :
    complexContinuousCalculus R hR f u = complexContinuousCalculus R hR g u := by
  have hh : ‖complexContinuousCalculus R hR f u - complexContinuousCalculus R hR g u‖ ^ 2 = 0 := by
    rw [← sub_apply, ← complexContinuousCalculus_sub, complexContinuousCalculus_norm_sq]
    calc
      _ = ∫ _r : spectrum ℝ R, (0 : ℝ) ∂scalarMeasure R hR u := by
        apply integral_congr_ae
        filter_upwards [he] with r hr
        simp only [ContinuousMap.sub_apply, hr, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = 0 := integral_zero _ _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/ContinuousProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralProjection_complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : Set (spectrum ℝ R)) (hs : MeasurableSet s) (f : C(spectrum ℝ R, ℂ)) (u : H) :
    spectralProjection R hR s hs (complexContinuousCalculus R hR f u) =
      complexContinuousCalculus R hR f (spectralProjection R hR s hs u) := by
  have hcomm (g : C(spectrum ℝ R, ℝ)) :
      spectralProjection R hR s hs (cfcHom hR g u) = cfcHom hR g (spectralProjection R hR s hs u) := by
    have hh := boundedBorelCalculus_cfc_apply R hR (.indicator s hs) g u
    rwa [boundedBorelCalculus_indicator] at hh
  simp only [complexContinuousCalculus, add_apply, smul_apply, map_add, map_smul, hcomm]

theorem realProjection_complexContinuousCalculus (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (B : Set ℝ) (hB : MeasurableSet B) (f : C(spectrum ℝ R, ℂ)) (u : H) :
    realProjection R hR B hB (complexContinuousCalculus R hR f u) =
      complexContinuousCalculus R hR f (realProjection R hR B hB u) :=
  spectralProjection_complexContinuousCalculus R hR _ _ f u

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/CauchySchwarz.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos287.SpectralResolution

def normalizedSquareRoot (z : ℂ) : ℂ := z / (Real.sqrt ‖z‖ : ℂ)

lemma normalizedSquareRoot_zero : normalizedSquareRoot 0 = 0 := by simp [normalizedSquareRoot]

lemma norm_normalizedSquareRoot (z : ℂ) : ‖normalizedSquareRoot z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp only [hz, normalizedSquareRoot_zero, norm_zero, Real.sqrt_zero]
  · have hs : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
    rw [normalizedSquareRoot, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
      div_eq_iff hs.ne']
    simpa only [pow_two] using (Real.sq_sqrt (norm_nonneg z)).symm

lemma normalizedSquareRoot_continuous : Continuous normalizedSquareRoot := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto normalizedSquareRoot (𝓝 0) (𝓝 (normalizedSquareRoot 0))
    rw [normalizedSquareRoot_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_normalizedSquareRoot]
    have hh := (Real.continuous_sqrt.comp (continuous_norm : Continuous (fun z : ℂ => ‖z‖))).tendsto (0 : ℂ)
    change Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝 (0 : ℂ)) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) at hh
    rw [norm_zero, Real.sqrt_zero] at hh
    exact hh
  · have hs : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)))
    exact continuousAt_id.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).continuousAt hs

lemma sqrt_norm_mul_normalizedSquareRoot (z : ℂ) :
    (Real.sqrt ‖z‖ : ℂ) * normalizedSquareRoot z = z := by
  by_cases hz : z = 0
  · simp only [hz, normalizedSquareRoot_zero, mul_zero]
  · have hs : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)))
    unfold normalizedSquareRoot
    field_simp

def realComplexProduct {K : Type*} [TopologicalSpace K] (s : C(K, ℝ)) (f : C(K, ℂ)) : C(K, ℂ) :=
  ⟨fun t => (s t : ℂ) * f t, (Complex.continuous_ofReal.comp s.continuous).mul f.continuous⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_real_mul (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (s : C(spectrum ℝ R, ℝ)) (f : C(spectrum ℝ R, ℂ)) :
    complexContinuousCalculus R hR (realComplexProduct s f) =
      cfcHom hR s * complexContinuousCalculus R hR f := by
  have hre : continuousRealPart (realComplexProduct s f) = s * continuousRealPart f := by
    ext t
    simp only [continuousRealPart, realComplexProduct, ContinuousMap.coe_mk, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ContinuousMap.mul_apply]
  have him : continuousImaginaryPart (realComplexProduct s f) = s * continuousImaginaryPart f := by
    ext t
    simp only [continuousImaginaryPart, realComplexProduct, ContinuousMap.coe_mk, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ContinuousMap.mul_apply]
  simp only [complexContinuousCalculus, hre, him, map_mul, mul_add, mul_smul_comm]

theorem complexContinuousCalculus_cauchy_schwarz (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (u v : H) :
    ‖inner ℂ u (complexContinuousCalculus R hR f v)‖ ^ 2 ≤
      (∫ t, ‖f t‖ ∂scalarMeasure R hR u) * ∫ t, ‖f t‖ ∂scalarMeasure R hR v := by
  let s : C(spectrum ℝ R, ℝ) := ⟨fun t => Real.sqrt ‖f t‖, Real.continuous_sqrt.comp f.continuous.norm⟩
  let q : C(spectrum ℝ R, ℂ) := ⟨fun t => normalizedSquareRoot (f t), normalizedSquareRoot_continuous.comp f.continuous⟩
  have hfactor : f = realComplexProduct s q := by
    ext t
    exact (sqrt_norm_mul_normalizedSquareRoot (f t)).symm
  have hmove : inner ℂ u (complexContinuousCalculus R hR f v) =
      inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v) := by
    rw [hfactor, complexContinuousCalculus_real_mul]
    exact ((real_cfcHom_isSelfAdjoint R hR s).isSymmetric u (complexContinuousCalculus R hR q v)).symm
  have hsnorm : ‖cfcHom hR s u‖ ^ 2 = ∫ t, ‖f t‖ ∂scalarMeasure R hR u := by
    have hh := continuousOrbit_norm_sq R hR u s
    change ‖cfcHom hR s u‖ ^ 2 = ∫ t, s t ^ 2 ∂scalarMeasure R hR u at hh
    rw [hh]
    apply integral_congr_ae
    filter_upwards [] with t
    exact Real.sq_sqrt (norm_nonneg (f t))
  have hqnorm : ‖complexContinuousCalculus R hR q v‖ ^ 2 = ∫ t, ‖f t‖ ∂scalarMeasure R hR v := by
    rw [complexContinuousCalculus_norm_sq]
    apply integral_congr_ae
    filter_upwards [] with t
    change ‖normalizedSquareRoot (f t)‖ ^ 2 = ‖f t‖
    rw [norm_normalizedSquareRoot, Real.sq_sqrt (norm_nonneg _)]
  rw [hmove]
  have hcs : ‖inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v)‖ ≤
      ‖cfcHom hR s u‖ * ‖complexContinuousCalculus R hR q v‖ := norm_inner_le_norm _ _
  have hh := pow_le_pow_left₀ (norm_nonneg (inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v))) hcs 2
  simpa only [mul_pow, hsnorm, hqnorm] using hh

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/ScalarMeasureQuadratic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace NNReal ENNReal
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def polarizationVectors (u v : H) : Set H :=
  {u + v, u - v, u + Complex.I • v, u - Complex.I • v}

theorem scalarMeasure_add_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H) :
    scalarMeasure M hM (u + v) ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  rw [← scalarMeasure_parallelogram M hM u v]
  exact le_add_of_nonneg_right bot_le

theorem scalarMeasure_sub_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H) :
    scalarMeasure M hM (u - v) ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  rw [← scalarMeasure_parallelogram M hM u v]
  exact le_add_of_nonneg_left bot_le

theorem scalarMeasure_polarization_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v w : H)
    (hw : w ∈ polarizationVectors u v) :
    scalarMeasure M hM w ≤ (2 : ℝ≥0) • (scalarMeasure M hM u + scalarMeasure M hM v) := by
  have hI : scalarMeasure M hM (Complex.I • v) = scalarMeasure M hM v := by
    simp [scalarMeasure_smul, Complex.nnnorm_I]
  rcases hw with rfl | rfl | rfl | rfl
  · exact scalarMeasure_add_le M hM u v
  · exact scalarMeasure_sub_le M hM u v
  · simpa only [hI] using scalarMeasure_add_le M hM u (Complex.I • v)
  · simpa only [hI] using scalarMeasure_sub_le M hM u (Complex.I • v)

theorem realScalarMeasure_polarization_le (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v w : H)
    (hw : w ∈ polarizationVectors u v) :
    realScalarMeasure M hM w ≤
      (2 : ℝ≥0) • (realScalarMeasure M hM u + realScalarMeasure M hM v) := by
  have hh := Measure.map_mono (scalarMeasure_polarization_le M hM u v w hw) measurable_subtype_coe
  simpa only [Measure.map_smul _ (measurable_subtype_coe.aemeasurable),
    Measure.map_add _ _ measurable_subtype_coe, realScalarMeasure] using hh

theorem integrable_scalarMeasure_polarization {E : Type*} [NormedAddCommGroup E]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : spectrum ℝ M → E) (hu : Integrable f (scalarMeasure M hM u))
    (hv : Integrable f (scalarMeasure M hM v)) (w : H) (hw : w ∈ polarizationVectors u v) :
    Integrable f (scalarMeasure M hM w) :=
  (hu.add_measure hv).smul_measure_nnreal.mono_measure (scalarMeasure_polarization_le M hM u v w hw)

theorem ae_scalarMeasure_polarization (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (P : spectrum ℝ M → Prop) (hu : ∀ᵐ t ∂scalarMeasure M hM u, P t)
    (hv : ∀ᵐ t ∂scalarMeasure M hM v, P t) (w : H) (hw : w ∈ polarizationVectors u v) :
    ∀ᵐ t ∂scalarMeasure M hM w, P t := by
  have hh := Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hu, hv⟩) (2 : ℝ≥0)
  exact hh.filter_mono (ae_mono (scalarMeasure_polarization_le M hM u v w hw))

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/MatrixDominatedLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spectrumMatrixSpectralIntegral (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (F : spectrum ℝ M → ℂ) (u v : H) : ℂ :=
  polarizedValue (fun w => ∫ t, (F t).re ∂scalarMeasure M hM w) u v +
    Complex.I * polarizedValue (fun w => ∫ t, (F t).im ∂scalarMeasure M hM w) u v

theorem cfcHom_pairing_spectrum (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℝ)) (u v : H) :
    inner ℂ u (cfcHom hM f v) =
      polarizedValue (fun w => ∫ t, f t ∂scalarMeasure M hM w) u v := by
  rw [selfAdjoint_pairing_polarization _ (real_cfcHom_isSelfAdjoint M hM f)]
  congr 1
  funext w
  exact (integral_scalarMeasure M hM w f).symm

theorem complexContinuousCalculus_pairing_spectrum (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (f : C(spectrum ℝ M, ℂ)) (u v : H) :
    inner ℂ u (complexContinuousCalculus M hM f v) = spectrumMatrixSpectralIntegral M hM f u v := by
  rw [complexContinuousCalculus, add_apply, smul_apply, inner_add_right, inner_smul_right,
    cfcHom_pairing_spectrum, cfcHom_pairing_spectrum]
  rfl

theorem polarizedValue_tendsto {ι : Type*} {l : Filter ι} (u v : H)
    (q : ι → H → ℝ) (Q : H → ℝ)
    (hq : ∀ w ∈ polarizationVectors u v, Tendsto (fun j => q j w) l (𝓝 (Q w))) :
    Tendsto (fun j => polarizedValue (q j) u v) l (𝓝 (polarizedValue Q u v)) := by
  have h₁ := (hq (u + v) (by simp [polarizationVectors])).ofReal
  have h₂ := (hq (u - v) (by simp [polarizationVectors])).ofReal
  have h₃ := (hq (u + Complex.I • v) (by simp [polarizationVectors])).ofReal
  have h₄ := (hq (u - Complex.I • v) (by simp [polarizationVectors])).ofReal
  exact ((h₁.sub h₂).sub (tendsto_const_nhds.mul h₃) |>.add
    (tendsto_const_nhds.mul h₄)).div_const 4

theorem tendsto_complexContinuousCalculus_pairing_of_dominated
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ι → C(spectrum ℝ M, ℂ)) (F : spectrum ℝ M → ℂ)
    (bound : H → spectrum ℝ M → ℝ)
    (hbound : ∀ w ∈ polarizationVectors u v, Integrable (bound w) (scalarMeasure M hM w))
    (hdom : ∀ w ∈ polarizationVectors u v,
      ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM w, ‖f j t‖ ≤ bound w t)
    (hlim : ∀ w ∈ polarizationVectors u v,
      ∀ᵐ t ∂scalarMeasure M hM w, Tendsto (fun j => f j t) l (𝓝 (F t))) :
    Tendsto (fun j => inner ℂ u (complexContinuousCalculus M hM (f j) v)) l
      (𝓝 (spectrumMatrixSpectralIntegral M hM F u v)) := by
  have hre (w : H) (hw : w ∈ polarizationVectors u v) :
      Tendsto (fun j => ∫ t, (f j t).re ∂scalarMeasure M hM w) l
        (𝓝 (∫ t, (F t).re ∂scalarMeasure M hM w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound w)
    · exact .of_forall fun j => (continuousRealPart (f j)).continuous.aestronglyMeasurable
    · filter_upwards [hdom w hw] with j hj
      filter_upwards [hj] with t ht
      exact (Complex.abs_re_le_norm _).trans ht
    · exact hbound w hw
    · filter_upwards [hlim w hw] with t ht
      exact Complex.continuous_re.continuousAt.tendsto.comp ht
  have him (w : H) (hw : w ∈ polarizationVectors u v) :
      Tendsto (fun j => ∫ t, (f j t).im ∂scalarMeasure M hM w) l
        (𝓝 (∫ t, (F t).im ∂scalarMeasure M hM w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound w)
    · exact .of_forall fun j => (continuousImaginaryPart (f j)).continuous.aestronglyMeasurable
    · filter_upwards [hdom w hw] with j hj
      filter_upwards [hj] with t ht
      exact (Complex.abs_im_le_norm _).trans ht
    · exact hbound w hw
    · filter_upwards [hlim w hw] with t ht
      exact Complex.continuous_im.continuousAt.tendsto.comp ht
  simp_rw [complexContinuousCalculus_pairing_spectrum]
  exact (polarizedValue_tendsto u v _ _ hre).add
    (tendsto_const_nhds.mul (polarizedValue_tendsto u v _ _ him))

theorem tendsto_complexContinuousCalculus_pairing_of_dominated_pair
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (u v : H)
    (f : ι → C(spectrum ℝ M, ℂ)) (F : spectrum ℝ M → ℂ)
    (bound : spectrum ℝ M → ℝ)
    (hu : Integrable bound (scalarMeasure M hM u))
    (hv : Integrable bound (scalarMeasure M hM v))
    (hdomu : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM u, ‖f j t‖ ≤ bound t)
    (hdomv : ∀ᶠ j in l, ∀ᵐ t ∂scalarMeasure M hM v, ‖f j t‖ ≤ bound t)
    (hlimu : ∀ᵐ t ∂scalarMeasure M hM u, Tendsto (fun j => f j t) l (𝓝 (F t)))
    (hlimv : ∀ᵐ t ∂scalarMeasure M hM v, Tendsto (fun j => f j t) l (𝓝 (F t))) :
    Tendsto (fun j => inner ℂ u (complexContinuousCalculus M hM (f j) v)) l
      (𝓝 (spectrumMatrixSpectralIntegral M hM F u v)) := by
  apply tendsto_complexContinuousCalculus_pairing_of_dominated M hM u v f F (fun _ => bound)
  · exact integrable_scalarMeasure_polarization M hM u v bound hu hv
  · intro w hw
    filter_upwards [hdomu, hdomv] with j hju hjv
    exact ae_scalarMeasure_polarization M hM u v _ hju hjv w hw
  · exact ae_scalarMeasure_polarization M hM u v _ hlimu hlimv

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/WeightedCauchy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory

namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem complexContinuousCalculus_weighted_cauchy (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f : C(spectrum ℝ R, ℂ)) (s t : C(spectrum ℝ R, ℝ))
    (hs : ∀ r, 0 < s r) (u v : H) {K : ℝ}
    (hpoint : ∀ᵐ r ∂scalarMeasure R hR v, ‖f r‖ ≤ K * s r * t r) :
    ‖inner ℂ u (complexContinuousCalculus R hR f v)‖ ^ 2 ≤
      K ^ 2 * (∫ r, s r ^ 2 ∂scalarMeasure R hR u) * ∫ r, t r ^ 2 ∂scalarMeasure R hR v := by
  let q : C(spectrum ℝ R, ℂ) :=
    ⟨fun r => f r / (s r : ℂ), f.continuous.div (Complex.continuous_ofReal.comp s.continuous)
      (fun r => Complex.ofReal_ne_zero.mpr (hs r).ne')⟩
  have hfactor : f = realComplexProduct s q := by
    ext r
    change f r = (s r : ℂ) * (f r / (s r : ℂ))
    field_simp [Complex.ofReal_ne_zero.mpr (hs r).ne']
  have hmove : inner ℂ u (complexContinuousCalculus R hR f v) =
      inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v) := by
    rw [hfactor, complexContinuousCalculus_real_mul]
    exact ((real_cfcHom_isSelfAdjoint R hR s).isSymmetric u (complexContinuousCalculus R hR q v)).symm
  have hq : ∀ᵐ r ∂scalarMeasure R hR v, ‖q r‖ ^ 2 ≤ K ^ 2 * t r ^ 2 := by
    filter_upwards [hpoint] with r hr
    have hdiv : ‖q r‖ ≤ K * t r := by
      change ‖f r / (s r : ℂ)‖ ≤ K * t r
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hs r).le]
      apply (div_le_iff₀ (hs r)).mpr
      convert hr using 1; ring
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (q r)) hdiv 2
  have hqNorm : ‖complexContinuousCalculus R hR q v‖ ^ 2 ≤
      K ^ 2 * ∫ r, t r ^ 2 ∂scalarMeasure R hR v := by
    rw [complexContinuousCalculus_norm_sq, ← integral_const_mul]
    let F : C(spectrum ℝ R, ℝ) := ⟨fun r => ‖q r‖ ^ 2, q.continuous.norm.pow 2⟩
    exact integral_mono_ae (((BoundedBorelFunction.ofContinuous F).memLp _).integrable (by norm_num))
      (((BoundedBorelFunction.ofContinuous t).memLp _).integrable_sq.const_mul _) hq
  have hsNorm : ‖cfcHom hR s u‖ ^ 2 = ∫ r, s r ^ 2 ∂scalarMeasure R hR u :=
    continuousOrbit_norm_sq R hR u s
  rw [hmove]
  have hcs : ‖inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v)‖ ≤
      ‖cfcHom hR s u‖ * ‖complexContinuousCalculus R hR q v‖ := norm_inner_le_norm _ _
  have hcsSq := pow_le_pow_left₀
    (norm_nonneg (inner ℂ (cfcHom hR s u) (complexContinuousCalculus R hR q v))) hcs 2
  rw [mul_pow, hsNorm] at hcsSq
  apply hcsSq.trans
  have hsPos : 0 ≤ ∫ r, s r ^ 2 ∂scalarMeasure R hR u := integral_nonneg (fun r => sq_nonneg (s r))
  have hh := mul_le_mul_of_nonneg_left hqNorm hsPos
  convert hh using 1; ring

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/InverseMoment/Regularization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def inverseRegularizer (M : H →L[ℂ] H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    C(spectrum ℝ M, ℝ) :=
  ⟨fun t => (ε + (t : ℝ))⁻¹,
    (continuous_const.add continuous_subtype_val).inv₀ fun t =>
      ne_of_gt (add_pos_of_pos_of_nonneg hε (hpos t t.prop))⟩

theorem continuous_multiplier_energy (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (g : H) (f : C(spectrum ℝ M, ℝ)) :
    (inner ℂ (cfcHom hM f g) (M (cfcHom hM f g))).re =
      ∫ t, (t : ℝ) * f t ^ 2 ∂scalarMeasure M hM g := by
  let idf : C(spectrum ℝ M, ℝ) := (ContinuousMap.id ℝ).restrict (spectrum ℝ M)
  have hi := integral_scalarMeasure M hM g (f * (idf * f))
  rw [map_mul, map_mul, show cfcHom hM idf = M from cfcHom_id hM] at hi
  simp only [mul_apply_eq_comp] at hi
  have hadj := (cfcHom hM f).adjoint_inner_right g (M (cfcHom hM f g))
  rw [(real_cfcHom_isSelfAdjoint M hM f).adjoint_eq] at hadj
  rw [hadj] at hi
  rw [← hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    change f t * ((t : ℝ) * f t) = (t : ℝ) * f t ^ 2
    ring

theorem integral_inverseRegularizer_le_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t) (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re)
    (ε : ℝ) (hε : 0 < ε) :
    (∫ t, inverseRegularizer M hpos ε hε t ∂scalarMeasure M hM g) ≤ C := by
  let f := inverseRegularizer M hpos ε hε
  let μ := scalarMeasure M hM g
  let x := cfcHom hM f g
  let I := ∫ t, f t ∂μ
  have hf : Integrable f μ :=
    (show C_c(spectrum ℝ M, ℝ) from ⟨f, HasCompactSupport.of_compactSpace f⟩).integrable
  have henergy : Integrable (fun t : spectrum ℝ M => (t : ℝ) * f t ^ 2) μ :=
    (show C_c(spectrum ℝ M, ℝ) from
      ⟨⟨_, continuous_subtype_val.mul (f.continuous.pow 2)⟩,
        HasCompactSupport.of_compactSpace _⟩).integrable
  have hf0 (t : spectrum ℝ M) : 0 ≤ f t :=
    inv_nonneg.mpr (le_of_lt (add_pos_of_pos_of_nonneg hε (hpos t t.prop)))
  have hI0 : 0 ≤ I := integral_nonneg hf0
  have hpoint (t : spectrum ℝ M) : (t : ℝ) * f t ^ 2 ≤ f t := by
    have hp : 0 < ε + (t : ℝ) := add_pos_of_pos_of_nonneg hε (hpos t t.prop)
    change (t : ℝ) * ((ε + (t : ℝ))⁻¹) ^ 2 ≤ (ε + (t : ℝ))⁻¹
    field_simp
    nlinarith
  have hE : (inner ℂ x (M x)).re ≤ I := by
    rw [show x = cfcHom hM f g from rfl, continuous_multiplier_energy]
    exact integral_mono henergy hf hpoint
  have hI : I = (inner ℂ x g).re := by
    change (∫ t, f t ∂scalarMeasure M hM g) = _
    rw [integral_scalarMeasure]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hb := Complex.re_le_norm (inner ℂ x g)
  rw [← hI] at hb
  have hd := hdual x
  have hc := mul_le_mul_of_nonneg_left hE hC
  change I ≤ C
  nlinarith [norm_nonneg (inner ℂ x g)]

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/InverseMoment/Limit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open scoped InnerProductSpace CompactlySupported NNReal ENNReal Topology
open MeasureTheory Filter


namespace Erdos287.SpectralResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inverse_moment_scalarMeasure_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t)
    (hzero : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM g, (t : ℝ) ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re) :
    Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) (scalarMeasure M hM g) ∧
      (∫ t : spectrum ℝ M, (t : ℝ)⁻¹ ∂scalarMeasure M hM g) ≤ C := by
  let μ := scalarMeasure M hM g
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let f (n : ℕ) := inverseRegularizer M hpos (ε n) (hε n)
  have hfi (n : ℕ) : Integrable (f n) μ :=
    (show C_c(spectrum ℝ M, ℝ) from
      ⟨f n, HasCompactSupport.of_compactSpace _⟩).integrable
  have hf0 (n : ℕ) (t : spectrum ℝ M) : 0 ≤ f n t := by
    exact inv_nonneg.mpr (le_of_lt (add_pos_of_pos_of_nonneg (hε n) (hpos t t.prop)))
  have hbound (n : ℕ) : (∫⁻ t, ‖f n t‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hfi n)]
    have hnorm : (fun t => ‖f n t‖) = fun t => f n t := by
      funext t
      exact Real.norm_of_nonneg (hf0 n t)
    rw [hnorm]
    exact ENNReal.ofReal_le_ofReal
      (integral_inverseRegularizer_le_of_energy_bound M hM g hpos C hC hdual (ε n) (hε n))
  have hlim : ∀ᵐ t : spectrum ℝ M ∂μ,
      Tendsto (fun n => f n t) atTop (𝓝 ((t : ℝ)⁻¹)) := by
    filter_upwards [hzero] with t ht
    have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := (heps.add_const (t : ℝ)).inv₀ (by simpa using ht)
    simpa only [f, inverseRegularizer, ContinuousMap.coe_mk, zero_add] using hh
  have hfat : (∫⁻ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    have heq : (∫⁻ t : spectrum ℝ M, liminf (fun n => ‖f n t‖ₑ) atTop ∂μ) =
        ∫⁻ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ₑ ∂μ :=
      lintegral_congr_ae (by filter_upwards [hlim] with t ht using ht.enorm.liminf_eq)
    rw [← heq]
    exact (lintegral_liminf_le' fun n => (hfi n).aestronglyMeasurable.enorm).trans
      (liminf_le_of_frequently_le' (.of_forall hbound))
  have hi : Integrable (fun t : spectrum ℝ M => (t : ℝ)⁻¹) μ :=
    ⟨(measurable_inv.comp measurable_subtype_coe).aestronglyMeasurable,
      lt_of_le_of_lt hfat ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  have hb : (∫ t : spectrum ℝ M, ‖(t : ℝ)⁻¹‖ ∂μ) ≤ C := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi] at hfat
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfat
  exact (integral_mono hi hi.norm (fun t => le_abs_self _)).trans hb

theorem inverse_moment_realScalarMeasure_of_energy_bound
    (M : H →L[ℂ] H) (hM : IsSelfAdjoint M) (g : H)
    (hpos : ∀ t ∈ spectrum ℝ M, 0 ≤ t)
    (hzero : realScalarMeasure M hM g {0} = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hdual : ∀ x : H, ‖inner ℂ x g‖ ^ 2 ≤ C * (inner ℂ x (M x)).re) :
    Integrable (fun t : ℝ => t⁻¹) (realScalarMeasure M hM g) ∧
      (∫ t : ℝ, t⁻¹ ∂realScalarMeasure M hM g) ≤ C := by
  have hz : ∀ᵐ t : spectrum ℝ M ∂scalarMeasure M hM g, (t : ℝ) ≠ 0 := by
    rw [realScalarMeasure, Measure.map_apply measurable_subtype_coe (measurableSet_singleton 0)] at hzero
    rw [ae_iff]
    simpa only [not_not, Set.preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] using hzero
  obtain ⟨hi, hb⟩ := inverse_moment_scalarMeasure_of_energy_bound M hM g hpos hz C hC hdual
  constructor
  · rw [realScalarMeasure, integrable_map_measure measurable_inv.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable]
    exact hi
  · rw [realScalarMeasure, integral_map_of_stronglyMeasurable measurable_subtype_coe
      measurable_inv.stronglyMeasurable]
    exact hb

end Erdos287.SpectralResolution
end
end
end

-- Source: Erdos287/SpectralResolution/InverseMoment.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin

end

-- Source: Erdos287/SpectralGap/BorelScale.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory SpectralResolution

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedBorelCalculus_real_scale (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (f g : BoundedBorelFunction (spectrum ℝ R)) (c : ℝ) (hfg : ∀ t, g t = c * f t)
    (u : H) : boundedBorelCalculus R hR g u = (c : ℂ) • boundedBorelCalculus R hR f u := by
  have hLp : (g.memLp (scalarMeasure R hR u)).toLp g =
      c • (f.memLp (scalarMeasure R hR u)).toLp f := by
    apply Lp.ext
    filter_upwards [(g.memLp (scalarMeasure R hR u)).coeFn_toLp,
      (f.memLp (scalarMeasure R hR u)).coeFn_toLp,
      Lp.coeFn_smul c ((f.memLp (scalarMeasure R hR u)).toLp f)] with t htG htF htS
    simp only [Pi.smul_apply, smul_eq_mul] at htS
    rw [htG, htS, htF]
    exact hfg t
  change cyclicIsometry R hR u ((g.memLp _).toLp g) =
    (c : ℂ) • cyclicIsometry R hR u ((f.memLp _).toLp f)
  rw [hLp, map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ c _).symm

end

end Erdos287.SpectralGap
end
end

