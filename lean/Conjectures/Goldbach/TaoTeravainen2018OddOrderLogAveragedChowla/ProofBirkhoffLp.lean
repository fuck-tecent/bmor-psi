import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofConditionalCoordinates
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.Function.LpSpace.Basic

section

namespace OddLogChowla

open MeasureTheory Set Filter

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

def StationaryIntAction.shiftMeasurableEquiv (T : StationaryIntAction X μ) (k : ℤ) : X ≃ᵐ X where
  toFun := T.shift k
  invFun := T.shift (-k)
  left_inv _ := by simp [←T.shift_add,T.shift_zero]
  right_inv _ := by simp [←T.shift_add,T.shift_zero]
  measurable_toFun := (T.preserves k).measurable
  measurable_invFun := (T.preserves (-k)).measurable

variable [IsProbabilityMeasure μ]

/-- Conditional means commute with every time shift that preserves the base
field in both time directions. -/
theorem StationaryIntAction.condExp_shift (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (hT : ∀ k, @Measurable X X m m (T.shift k)) (k : ℤ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : Integrable f μ) :
    μ[f ∘ T.shift k | m] =ᵐ[μ] μ[f | m] ∘ T.shift k := by
  let e := T.shiftMeasurableEquiv k
  let q := μ[f | m]
  have he : MeasurePreserving e μ μ := T.preserves k
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (he.integrable_comp_of_integrable hf)
    (fun _ _ _ => (he.integrable_comp_of_integrable (integrable_condExp (f := f) (m := m))).integrableOn)
  · intro s hs _
    have him : MeasurableSet[m] (e '' s) := by
      rw [e.image_eq_preimage_symm]
      exact hT (-k) hs
    calc
      _ = ∫ x in e '' s, q x ∂μ := (he.setIntegral_image_emb e.measurableEmbedding q s).symm
      _ = ∫ x in e '' s, f x ∂μ := setIntegral_condExp hm hf him
      _ = _ := he.setIntegral_image_emb e.measurableEmbedding f s
  · exact (stronglyMeasurable_condExp.comp_measurable (hT k)).aestronglyMeasurable

theorem StationaryIntAction.condInner_shift (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (hT : ∀ k, @Measurable X X m m (T.shift k)) (k : ℤ) (u v : Lp ℂ 2 μ) :
    condInner μ m (pullComplex (T.preserves k) u) (pullComplex (T.preserves k) v) =ᵐ[μ]
      condInner μ m u v ∘ T.shift k := by
  have h : (fun x => inner ℂ ((pullComplex (T.preserves k) u) x) ((pullComplex (T.preserves k) v) x)) =ᵐ[μ]
      (fun x => inner ℂ (u x) (v x)) ∘ T.shift k := by
    filter_upwards [pullComplex_apply (T.preserves k) u,pullComplex_apply (T.preserves k) v] with x hu hv
    exact congrArg₂ (inner ℂ) hu hv
  exact (condExp_congr_ae h).trans (T.condExp_shift hm hT k (L2.integrable_inner (𝕜 := ℂ) u v))

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory MeasurableSpace Set Filter

noncomputable section

variable {Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y]

/-- Finite intersections of the canonical countable sequence of generators. -/
def lawTest (Y : Type*) [MeasurableSpace Y] [CountablyGenerated Y] (s : Finset ℕ) : Set Y :=
  ⋂ i ∈ s, natGeneratingSequence Y i

theorem measurableSet_lawTest (s : Finset ℕ) : MeasurableSet (lawTest Y s) :=
  MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_natGeneratingSequence i

theorem generateFrom_lawTest : mY = generateFrom (range (lawTest Y)) := by
  apply le_antisymm
  · apply (generateFrom_natGeneratingSequence Y).symm.le.trans
    apply generateFrom_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨{i},by simp [lawTest]⟩
  · apply generateFrom_le
    rintro _ ⟨s,rfl⟩
    exact measurableSet_lawTest s

theorem isPiSystem_lawTest : IsPiSystem (range (lawTest Y)) := by
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
  refine ⟨s ∪ t,?_⟩
  ext y
  simp only [lawTest,mem_iInter,Finset.mem_union,mem_inter_iff]
  aesop

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ProbabilityTheory MeasureTheory

noncomputable section

/-- A countable family of finite intersections of generators determines a
probability law. The exceptional set can therefore be chosen for whole laws. -/
theorem ae_eq_probability_laws {A Y : Type*} [MeasurableSpace A] {μ : Measure A}
    [mY : MeasurableSpace Y] [CountablyGenerated Y] (p q : A → Measure Y)
    [∀ a, IsProbabilityMeasure (p a)] [∀ a, IsProbabilityMeasure (q a)]
    (h : ∀ s, MeasurableSet s → ∀ᵐ a ∂μ, p a s = q a s) : ∀ᵐ a ∂μ, p a = q a := by
  filter_upwards [ae_all_iff.mpr (fun s => h (lawTest Y s) (measurableSet_lawTest s))] with a ha
  apply ext_of_generate_finite _ generateFrom_lawTest isPiSystem_lawTest _ (by simp)
  rintro _ ⟨s,rfl⟩
  exact ha s

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The actual regular conditional law on X transforms by pushforward at
each signed time, for every shift-invariant sub-σ-algebra. -/
theorem StationaryIntAction.condExpKernel_shift (T : StationaryIntAction X μ) (hm : m ≤ mX)
    (hT : ∀ k, @Measurable X X m m (T.shift k)) (k : ℤ) :
    ∀ᵐ x ∂μ, condExpKernel μ m (T.shift k x) = (condExpKernel μ m x).map (T.shift k) := by
  have hmeas := (T.preserves k).measurable
  let (x : X) : IsProbabilityMeasure (condExpKernel μ m (T.shift k x)) := inferInstance
  let (x : X) : IsProbabilityMeasure ((condExpKernel μ m x).map (T.shift k)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply ae_eq_probability_laws (fun x => condExpKernel μ m (T.shift k x))
    (fun x => (condExpKernel μ m x).map (T.shift k))
  intro s hs
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator hs
  have hcomp : (T.shift k ⁻¹' s).indicator (fun _ => (1:ℝ)) = f ∘ T.shift k := by
    funext x
    by_cases hx : T.shift k x ∈ s <;> simp [f,hx]
  have hleft := (T.preserves k).quasiMeasurePreserving.ae_eq_comp (condExpKernel_ae_eq_condExp hm (μ := μ) hs)
  have hright := condExpKernel_ae_eq_condExp hm (μ := μ) (hmeas hs)
  have hcond := T.condExp_shift hm hT k hf
  filter_upwards [hleft,hright,hcond] with x hl hr hc
  rw [Measure.map_apply hmeas hs,← measureReal_eq_measureReal_iff]
  change (condExpKernel μ m (T.shift k x)).real s = μ[f | m] (T.shift k x) at hl
  change (condExpKernel μ m x).real (T.shift k ⁻¹' s) = μ[(T.shift k ⁻¹' s).indicator (fun _ => (1:ℝ)) | m] x at hr
  rw [hcomp] at hr
  exact hl.trans (hc.symm.trans hr.symm)

end

end OddLogChowla

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/MeasureTheory/Function/Lp/CompMeasurePreservingEquiv.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open scoped ENNReal

namespace MeasureTheory
namespace Lp

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {μb : Measure β} {p : ℝ≥0∞} [NormedAddCommGroup E] {f : α → β} {g : β → α}

/-- If `f` and `g` are measure-preserving and `f ∘ g` is the identity almost everywhere, then
precomposition by `g` is a left inverse of precomposition by `f` on `Lp`. -/
theorem leftInverse_compMeasurePreserving (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) :
    Function.LeftInverse (compMeasurePreserving (E := E) (p := p) g hg)
      (compMeasurePreserving f hf) := fun x ↦ by
  rw [← compMeasurePreserving_comp_apply x hf hg]
  refine Subtype.ext ?_
  rw [compMeasurePreserving_val, AEEqFun.compMeasurePreserving_congr _ _ measurable_id hfg,
    AEEqFun.compMeasurePreserving_id]

/-- For ordered values, precomposition by a measure-preserving map is monotone on `Lp`. -/
theorem compMeasurePreserving_monotone [PartialOrder E] (hf : MeasurePreserving f μ μb) :
    Monotone (compMeasurePreserving (E := E) (p := p) f hf) := by
  intro g h hgh
  rw [← coeFn_le] at hgh ⊢
  filter_upwards [hf.quasiMeasurePreserving.tendsto_ae hgh, coeFn_compMeasurePreserving g hf,
    coeFn_compMeasurePreserving h hf] with x hx hg hh
  rw [hg, hh]
  exact hx

/-- For ordered values, precomposition by a measure-preserving map sends nonnegative `Lp`
classes to nonnegative ones. -/
theorem compMeasurePreserving_nonneg [PartialOrder E] (hf : MeasurePreserving f μ μb)
    {g : Lp E p μb} (hg : 0 ≤ g) : 0 ≤ compMeasurePreserving f hf g := by
  simpa only [map_zero] using compMeasurePreserving_monotone hf hg

variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]

@[simp]
theorem compMeasurePreservingₗᵢ_apply (hf : MeasurePreserving f μ μb) (x : Lp E p μb) :
    compMeasurePreservingₗᵢ 𝕜 f hf x = compMeasurePreserving f hf x :=
  rfl

/-- The map underlying `MeasureTheory.Lp.compMeasurePreservingₗᵢ` is
`MeasureTheory.Lp.compMeasurePreserving`: the unapplied form of
`MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply`, for statements about the map itself, such as
its monotonicity or its fixed points. Together with Mathlib's simp lemma
`LinearIsometry.coe_toContinuousLinearMap` it also normalizes the continuous linear map the
isometry induces. -/
@[simp]
theorem coe_compMeasurePreservingₗᵢ (hf : MeasurePreserving f μ μb) :
    ⇑(compMeasurePreservingₗᵢ 𝕜 f hf : Lp E p μb →ₗᵢ[𝕜] Lp E p μ) = compMeasurePreserving f hf :=
  funext (compMeasurePreservingₗᵢ_apply 𝕜 hf)

section CompleteSpace

variable [CompleteSpace E]

/-- Every `Lp` function strongly measurable for the sigma algebra generated by a
measure-preserving map lies in the range of its pullback. -/
theorem exists_compMeasurePreservingₗᵢ_eq_of_stronglyMeasurable_comap
    (hf : MeasurePreserving f μ μb) {u : α → E}
    (hu : StronglyMeasurable[MeasurableSpace.comap f inferInstance] u) (huLp : MemLp u p μ) :
    ∃ v : Lp E p μb, compMeasurePreservingₗᵢ 𝕜 f hf v = huLp.toLp u := by
  obtain ⟨v, hv, huv⟩ := hu.exists_eq_measurable_comp
  have hvLp : MemLp v p μb := by
    rw [← hf.map_eq]
    exact (memLp_map_measure_iff hv.aestronglyMeasurable hf.aemeasurable).2
      (huv ▸ huLp)
  refine ⟨hvLp.toLp v, ?_⟩
  apply Lp.ext
  filter_upwards [coeFn_compMeasurePreserving (hvLp.toLp v) hf,
    hf.quasiMeasurePreserving.ae_eq_comp hvLp.coeFn_toLp,
    huLp.coeFn_toLp] with x h₁ h₂ h₃
  exact h₁.trans (h₂.trans ((congrFun huv x).symm.trans h₃.symm))

/-- The range of a measure-preserving pullback consists exactly of the `Lp` classes with
an almost-everywhere strongly measurable representative for the comap sigma algebra. -/
theorem mem_range_compMeasurePreservingₗᵢ_iff (hf : MeasurePreserving f μ μb) (u : Lp E p μ) :
    u ∈ LinearMap.range (compMeasurePreservingₗᵢ 𝕜 f hf).toLinearMap ↔
      AEStronglyMeasurable[MeasurableSpace.comap f inferInstance] u μ := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(Lp.aestronglyMeasurable v).mk v ∘ f,
      (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.comp_measurable
        (measurable_iff_comap_le.mpr le_rfl), ?_⟩
    exact (coeFn_compMeasurePreserving v hf).trans
      (hf.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable v).ae_eq_mk)
  · intro hu
    have huLp := (Lp.memLp u).ae_eq hu.ae_eq_mk
    obtain ⟨v, hv⟩ := exists_compMeasurePreservingₗᵢ_eq_of_stronglyMeasurable_comap 𝕜 hf
      hu.stronglyMeasurable_mk huLp
    refine ⟨v, hv.trans ?_⟩
    exact (MemLp.toLp_congr huLp (Lp.memLp u) hu.ae_eq_mk.symm).trans (Lp.toLp_coeFn u _)

end CompleteSpace

/-- **The `L^p` isometric equivalence induced by an almost-everywhere inverse pair of
measure-preserving maps.**

`f` and `g` are each measure-preserving and `f ∘ g` is the identity almost everywhere;
precomposition by `f` is then an isometric isomorphism `Lp E p μb ≃ₗᵢ[𝕜] Lp E p μ`, with inverse
precomposition by `g`.

The symmetric hypothesis `g ∘ f =ᵐ[μ] id` is not required: precomposition by `g` is injective,
so a one-sided inverse of it is already two-sided.

The almost-everywhere hypothesis is what makes this usable for a change of variables: `Real.cos`
and `Real.arccos` satisfy it without forming a `MeasurableEquiv`. -/
noncomputable def compMeasurePreservingₗᵢEquiv (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) : Lp E p μb ≃ₗᵢ[𝕜] Lp E p μ :=
  have h := leftInverse_compMeasurePreserving (E := E) (p := p) hf hg hfg
  LinearIsometryEquiv.ofLinearIsometry (compMeasurePreservingₗᵢ 𝕜 f hf)
    (compMeasurePreservingₗ 𝕜 g hg)
    (LinearMap.ext (h.rightInverse_of_injective (isometry_compMeasurePreserving hg).injective))
    (LinearMap.ext h)

@[simp]
theorem compMeasurePreservingₗᵢEquiv_apply (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μb) :
    compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg x = compMeasurePreserving f hf x := by
  rw [compMeasurePreservingₗᵢEquiv, LinearIsometryEquiv.coe_ofLinearIsometry,
    compMeasurePreservingₗᵢ_apply]

@[simp]
theorem compMeasurePreservingₗᵢEquiv_symm_apply (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μ) :
    (compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg).symm x = compMeasurePreserving g hg x := by
  rw [compMeasurePreservingₗᵢEquiv, LinearIsometryEquiv.coe_ofLinearIsometry_symm]
  rfl

/-- The equivalence is almost everywhere precomposition by `f`. -/
theorem coeFn_compMeasurePreservingₗᵢEquiv (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μb) :
    ⇑(compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg x) =ᵐ[μ] ⇑x ∘ f := by
  rw [compMeasurePreservingₗᵢEquiv_apply]
  exact coeFn_compMeasurePreserving x hf

/-- The inverse equivalence is almost everywhere precomposition by `g`. -/
theorem coeFn_compMeasurePreservingₗᵢEquiv_symm (hf : MeasurePreserving f μ μb)
    (hg : MeasurePreserving g μb μ) (hfg : f ∘ g =ᵐ[μb] id) (x : Lp E p μ) :
    ⇑((compMeasurePreservingₗᵢEquiv 𝕜 hf hg hfg).symm x) =ᵐ[μb] ⇑x ∘ g := by
  rw [compMeasurePreservingₗᵢEquiv_symm_apply]
  exact coeFn_compMeasurePreserving x hg

section ContinuousMap

variable [TopologicalSpace α] [CompactSpace α] [BorelSpace α] [TopologicalSpace β]
  [CompactSpace β] [BorelSpace β] [SecondCountableTopologyEither α E]
  [SecondCountableTopologyEither β E] [IsFiniteMeasure μ] [IsFiniteMeasure μb]

/-- Precomposition of the `Lp` class of a continuous function by a measure-preserving continuous
map is the `Lp` class of the composite continuous function. -/
@[simp]
theorem compMeasurePreserving_toLp (F : C(β, E)) (φ : C(α, β)) (hφ : MeasurePreserving φ μ μb) :
    compMeasurePreserving φ hφ (ContinuousMap.toLp p μb 𝕜 F) =
      ContinuousMap.toLp p μ 𝕜 (F.comp φ) := by
  refine Lp.ext ((coeFn_compMeasurePreserving _ hφ).trans ?_)
  exact (hφ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μb F)).trans
      (ContinuousMap.coeFn_toLp (𝕜 := 𝕜) (p := p) μ (F.comp φ)).symm

end ContinuousMap

end Lp
end MeasureTheory

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Ergodic/FixedSpace.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

section Generic

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [NormedRing 𝕜] [NormedAddCommGroup E]
  [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
variable {p : ℝ≥0∞} {μ : Measure Ω}

/-- The submodule of `Lᵖ` observables fixed by composition with a measure-preserving
transformation. -/
def fixedSpace (T : Ω → Ω) (hT : MeasurePreserving T μ μ) : Submodule 𝕜 (Lp E p μ) :=
  (Lp.compMeasurePreservingₗ 𝕜 T hT).fixedSubmodule

/-- Membership in the fixed space means being fixed by the composition operator. -/
@[simp]
theorem mem_fixedSpace_iff {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (g : Lp E p μ) :
    g ∈ fixedSpace (𝕜 := 𝕜) T hT ↔ Lp.compMeasurePreserving T hT g = g := by
  simp only [fixedSpace, LinearMap.mem_fixedSubmodule_iff, Lp.compMeasurePreservingₗ_apply,
    ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe]

/-- Characterization of fixed points of the `Lᵖ` composition isometry using representatives. -/
@[simp]
theorem compMeasurePreserving_eq_self_iff {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (g : Lp E p μ) :
    Lp.compMeasurePreserving T hT g = g ↔ (g : Ω → E) ∘ T =ᵐ[μ] g := by
  constructor
  · intro hg
    simpa only [hg] using (Lp.coeFn_compMeasurePreserving g hT).symm
  · intro hg
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving g hT).trans hg

/-- The fixed space of the identity transformation is all of `Lᵖ`. -/
@[simp]
theorem fixedSpace_id :
    fixedSpace (μ := μ) (𝕜 := 𝕜) (E := E) (p := p) id (MeasurePreserving.id μ) = ⊤ := by
  ext g
  simp

/-- Every observable fixed by `T` is fixed by every iterate of `T`. -/
theorem mem_fixedSpace_iterate {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Lp E p μ} (hg : g ∈ fixedSpace (𝕜 := 𝕜) T hT) (n : ℕ) :
    g ∈ fixedSpace (𝕜 := 𝕜) (T^[n]) (hT.iterate n) := by
  rw [mem_fixedSpace_iff] at hg ⊢
  rw [← Lp.compMeasurePreserving_iterate]
  exact IsFixedPt.iterate hg n

end Generic

section Complete

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure Ω}

/-- The fixed space is the equalizer of the continuous `Lᵖ` composition operator and the
identity. -/
theorem fixedSpace_eq_eqLocus (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    fixedSpace (𝕜 := 𝕜) (E := E) (p := p) T hT =
      (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap.toLinearMap.eqLocus
        (1 : Lp E p μ →L[𝕜] Lp E p μ).toLinearMap := by
  ext g
  rw [mem_fixedSpace_iff, LinearMap.mem_eqLocus]
  simp only [ContinuousLinearMap.coe_coe, LinearIsometry.coe_toContinuousLinearMap,
    Lp.coe_compMeasurePreservingₗᵢ, one_apply_eq_self]

/-- The fixed space is closed in `Lᵖ`. -/
theorem isClosed_fixedSpace (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    IsClosed (fixedSpace (𝕜 := 𝕜) (E := E) (p := p) T hT : Set (Lp E p μ)) := by
  rw [fixedSpace_eq_eqLocus]
  exact (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap.isClosed_eqLocus
    (1 : Lp E p μ →L[𝕜] Lp E p μ)

variable [CompleteSpace (Lp E p μ)]

instance fixedSpace.completeSpace (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    CompleteSpace (fixedSpace (𝕜 := 𝕜) (E := E) (p := p) T hT) := by
  rw [fixedSpace_eq_eqLocus]
  infer_instance

end Complete

end TauCeti.Probability

end
end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Ergodic/InvariantSigma.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A canonical pointwise invariant candidate obtained by taking the limsup along forward
orbits. -/
private def invariantRepresentative (T : Ω → Ω) (g : Ω → ℝ) : Ω → ℝ :=
  fun ω => (limsup (fun n : ℕ => (g ((T^[n]) ω) : EReal)) atTop).toReal

private theorem measurable_invariantRepresentative {T : Ω → Ω} (hT : Measurable T)
    {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (invariantRepresentative T g) := by
  apply measurable_ereal_toReal.comp
  apply Measurable.limsup
  intro n
  exact measurable_coe_real_ereal.comp (hg.comp (hT.iterate n))

omit [MeasurableSpace Ω] in
private theorem invariantRepresentative_comp (T : Ω → Ω) (g : Ω → ℝ) :
    invariantRepresentative T g ∘ T = invariantRepresentative T g := by
  funext ω
  apply congrArg EReal.toReal
  simpa only [invariantRepresentative, comp_apply, Function.iterate_succ_apply,
    Nat.succ_eq_add_one] using
    limsup_nat_add (fun n : ℕ => (g ((T^[n]) ω) : EReal)) 1

private theorem iterate_comp_ae_eq_of_comp_ae_eq {T : Ω → Ω}
    (hT : QuasiMeasurePreserving T μ μ) {g : Ω → ℝ} (hg : g ∘ T =ᵐ[μ] g) :
    ∀ n : ℕ, g ∘ T^[n] =ᵐ[μ] g := by
  intro n
  induction n with
  | zero => simp
  | succ n hn =>
      rw [Function.iterate_succ]
      exact (hT.ae_eq_comp hn).trans hg

private theorem invariantRepresentative_ae_eq {T : Ω → Ω}
    (hT : QuasiMeasurePreserving T μ μ) {g : Ω → ℝ} (hg : g ∘ T =ᵐ[μ] g) :
    invariantRepresentative T g =ᵐ[μ] g := by
  have hiter : ∀ᵐ ω ∂μ, ∀ n : ℕ, g ((T^[n]) ω) = g ω := by
    rw [ae_all_iff]
    exact fun n => iterate_comp_ae_eq_of_comp_ae_eq hT hg n
  filter_upwards [hiter] with ω hω
  have hconst :
      (fun n : ℕ => (g ((T^[n]) ω) : EReal)) = fun _ => (g ω : EReal) := by
    funext n
    exact congrArg (fun x : ℝ => (x : EReal)) (hω n)
  simp only [invariantRepresentative, hconst, limsup_const, EReal.toReal_coe]

/-- An ambient-almost-everywhere strongly measurable, almost-everywhere invariant real-valued
function has a representative measurable for Mathlib's invariant σ-algebra.

The nonsingular endomorphism is arbitrary: path-space shift is the specialization used by the
Koopman route to de Finetti's theorem. -/
theorem aestronglyMeasurable_invariants_of_comp_ae_eq {T : Ω → Ω} (hTm : Measurable T)
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hfix : f ∘ T =ᵐ[μ] f) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f μ := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hg_eq : g =ᵐ[μ] f := hf.ae_eq_mk.symm
  have hg_fix : g ∘ T =ᵐ[μ] g :=
    (hT.ae_eq_comp hg_eq).trans (hfix.trans hg_eq.symm)
  let g' := invariantRepresentative T g
  have hg'_meas : Measurable g' := measurable_invariantRepresentative hTm hg_meas
  have hg'_inv : g' ∘ T = g' := invariantRepresentative_comp T g
  have hg'_meas_inv : Measurable[MeasurableSpace.invariants T] g' :=
    (MeasurableSpace.measurable_invariants_dom.mpr
      ⟨hg'_meas, fun s _ => congrArg (fun q : Ω → ℝ => q ⁻¹' s) hg'_inv⟩)
  exact hg'_meas_inv.aestronglyMeasurable.congr
    ((invariantRepresentative_ae_eq hT hg_fix).trans hg_eq)

/-- A function almost-everywhere strongly measurable for the invariant σ-algebra is almost
everywhere fixed by composition. -/
theorem AEStronglyMeasurable.comp_ae_eq_of_invariants {T : Ω → Ω}
    {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass E]
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → E}
    (hf : AEStronglyMeasurable[MeasurableSpace.invariants T] f μ) :
    f ∘ T =ᵐ[μ] f := by
  let g := hf.mk f
  have hg_meas : Measurable[MeasurableSpace.invariants T] g :=
    hf.stronglyMeasurable_mk.measurable
  have hg_eq : g =ᵐ[μ] f := hf.ae_eq_mk.symm
  exact (hT.ae_eq_comp hg_eq.symm).trans
    ((EventuallyEq.of_eq (MeasurableSpace.comp_eq_of_measurable_invariants hg_meas)).trans hg_eq)

/-- Within the ambient-almost-everywhere strongly measurable real-valued functions,
almost-everywhere strong measurability for the invariant σ-algebra is equivalent to
almost-everywhere invariance under composition. -/
@[simp]
theorem aestronglyMeasurable_invariants_iff_comp_ae_eq {T : Ω → Ω} (hTm : Measurable T)
    (hT : QuasiMeasurePreserving T μ μ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable[MeasurableSpace.invariants T] f μ ↔ f ∘ T =ᵐ[μ] f :=
  ⟨fun h => AEStronglyMeasurable.comp_ae_eq_of_invariants hT h,
    aestronglyMeasurable_invariants_of_comp_ae_eq hTm hT hf⟩

variable {p : ℝ≥0∞}

/-- Membership in the `Lᵖ` fixed space is equivalent to almost-everywhere strong measurability for
the invariant σ-algebra. -/
theorem mem_fixedSpace_iff_aestronglyMeasurable_invariants {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (f : Lp ℝ p μ) :
    f ∈ fixedSpace (𝕜 := ℝ) T hT ↔
      AEStronglyMeasurable[MeasurableSpace.invariants T] f μ := by
  rw [mem_fixedSpace_iff, compMeasurePreserving_eq_self_iff]
  exact
    (aestronglyMeasurable_invariants_iff_comp_ae_eq hT.measurable hT.quasiMeasurePreserving
      (Lp.aestronglyMeasurable f)).symm

/-- The `Lᵖ` fixed space of a measure-preserving endomorphism is the subspace of functions
almost-everywhere strongly measurable for its invariant σ-algebra. -/
theorem fixedSpace_eq_lpMeas_invariants (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    fixedSpace (𝕜 := ℝ) (E := ℝ) (p := p) T hT =
      lpMeas ℝ ℝ (MeasurableSpace.invariants T) p μ := by
  ext f
  rw [mem_fixedSpace_iff_aestronglyMeasurable_invariants hT,
    mem_lpMeas_iff_aestronglyMeasurable]

end Probability

end TauCeti

end
end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Ergodic/MeanErgodic.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

noncomputable section

open Function MeasureTheory Filter
open scoped ENNReal Topology

namespace TauCeti

namespace Probability

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω}

/-- The mean-ergodic projection onto the `L²` observables fixed by composition with `T`. -/
def metProjection (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    Lp E 2 μ →L[𝕜] Lp E 2 μ :=
  (fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT).starProjection

/-- The mean-ergodic projection takes values in the fixed space. -/
theorem metProjection_mem_fixedSpace (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    metProjection (𝕜 := 𝕜) T hT g ∈ fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.starProjection_apply_mem _ _

/-- The mean-ergodic projection fixes exactly the invariant `L²` observables. -/
@[simp]
theorem metProjection_eq_self_iff (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    metProjection (𝕜 := 𝕜) T hT g = g ↔
      g ∈ fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.starProjection_eq_self_iff

/-- The range of the mean-ergodic projection is the fixed space. -/
@[simp]
theorem range_metProjection (T : Ω → Ω) (hT : MeasurePreserving T μ μ) :
    (metProjection (𝕜 := 𝕜) (E := E) T hT).range =
      fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
  rw [metProjection]
  exact Submodule.range_starProjection _

/-- The error after mean-ergodic projection is orthogonal to the fixed space. -/
@[simp]
theorem sub_metProjection_mem_orthogonal (T : Ω → Ω) (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    g - metProjection (𝕜 := 𝕜) T hT g ∈
      (fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT)ᗮ := by
  rw [metProjection]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- The mean-ergodic projection for the identity transformation is the identity operator. -/
@[simp]
theorem metProjection_id :
    metProjection (μ := μ) (𝕜 := 𝕜) (E := E) id (MeasurePreserving.id μ) =
      ContinuousLinearMap.id 𝕜 (Lp E 2 μ) := by
  apply ContinuousLinearMap.ext
  intro g
  rw [metProjection]
  exact Submodule.starProjection_eq_self_iff.mpr
    ((mem_fixedSpace_iff (𝕜 := 𝕜) (E := E) (p := 2) (MeasurePreserving.id μ) g).2
      (Lp.compMeasurePreserving_id_apply g))

/-- The Birkhoff averages of the `L²` composition operator converge to the mean-ergodic
projection onto its fixed space. -/
theorem birkhoffAverage_tendsto_metProjection (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ) (g : Lp E 2 μ) :
    Tendsto
      (birkhoffAverage 𝕜
        (Lp.compMeasurePreservingₗᵢ 𝕜 T hT).toContinuousLinearMap id · g)
      atTop (𝓝 (metProjection (𝕜 := 𝕜) T hT g)) := by
  let Uᵢ : Lp E 2 μ →ₗᵢ[𝕜] Lp E 2 μ := Lp.compMeasurePreservingₗᵢ 𝕜 T hT
  let U : Lp E 2 μ →L[𝕜] Lp E 2 μ := Uᵢ.toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 := Uᵢ.norm_toContinuousLinearMap_le
  have hU := U.tendsto_birkhoffAverage_orthogonalProjection hU_norm g
  have hspace :
      U.eqLocus (1 : Lp E 2 μ →L[𝕜] Lp E 2 μ) =
        fixedSpace (𝕜 := 𝕜) (E := E) (p := 2) T hT := by
    simpa only [U, Uᵢ] using
      (fixedSpace_eq_eqLocus (𝕜 := 𝕜) (E := E) (p := 2) T hT).symm
  simpa only [U, Uᵢ, metProjection, hspace,
    Submodule.coe_orthogonalProjectionOnto_apply] using hU

end Probability

end TauCeti

end
end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Authors: The Tau Ceti contributors
Source: https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Ergodic/BirkhoffLp.lean
SPDX-License-Identifier: Apache-2.0
The full license is in LICENSE at the root of this repository.
Adapted for this proof bundle by combining modules and making local declarations explicit.
-/
section

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

open scoped ENNReal

namespace MeasureTheory.Lp

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0∞}
  {T : Ω → Ω}

/-- Iterating the `Lᵖ` composition operator composes with the iterated transformation. -/
theorem coeFn_iterate_compMeasurePreserving (g : Lp E p μ) (hT : MeasurePreserving T μ μ)
    (n : ℕ) : ⇑((compMeasurePreserving T hT)^[n] g) =ᵐ[μ] ⇑g ∘ T^[n] := by
  rw [compMeasurePreserving_iterate hT n]
  exact coeFn_compMeasurePreserving g (hT.iterate n)

/-- The Birkhoff sums of the `Lᵖ` composition operator are represented by the pointwise Birkhoff
sums of the coercion of `g`. -/
theorem coeFn_birkhoffSum_compMeasurePreserving (g : Lp E p μ) (hT : MeasurePreserving T μ μ)
    (n : ℕ) : ⇑(birkhoffSum (compMeasurePreserving T hT) id n g) =ᵐ[μ] birkhoffSum T (⇑g) n := by
  have hsum : birkhoffSum T (⇑g) n = ∑ k ∈ Finset.range n, ⇑g ∘ T^[k] := by
    ext ω
    simp [birkhoffSum]
  rw [hsum, birkhoffSum]
  exact (coeFn_finsetSum _ _).trans
    (eventuallyEq_sum fun k _ => coeFn_iterate_compMeasurePreserving g hT k)

/-- The Birkhoff averages of the `Lᵖ` composition operator are represented by the pointwise
Birkhoff averages of the coercion of `g`. -/
theorem coeFn_birkhoffAverage_compMeasurePreserving (𝕜 : Type*) [NormedDivisionRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (g : Lp E p μ) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    ⇑(birkhoffAverage 𝕜 (compMeasurePreserving T hT) id n g) =ᵐ[μ] birkhoffAverage 𝕜 T (⇑g) n := by
  filter_upwards [coeFn_birkhoffSum_compMeasurePreserving g hT n,
    coeFn_smul ((n : 𝕜)⁻¹) (birkhoffSum (compMeasurePreserving T hT) id n g)] with ω hsum hsmul
  rw [birkhoffAverage, hsmul, Pi.smul_apply, hsum, birkhoffAverage]

end MeasureTheory.Lp

end
