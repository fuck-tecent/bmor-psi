import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Partition.Finpartition
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.UnitInterval

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.
-- Graphon portions copyright (c) 2026 Cameron Freer. Apache-2.0. Adapted.

-- Basic
section
open MeasureTheory Set Filter unitInterval
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
lemma ae_prod_swap [SFinite μ] {P : α × α → Prop} (hP : ∀ᵐ p ∂(μ.prod μ), P p) :
    ∀ᵐ p ∂(μ.prod μ), P p.swap :=
  (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hP
structure SymmKernel (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  toAEEqFun : (α × α) →ₘ[μ.prod μ] ℝ
  symm' : ∀ᵐ p ∂(μ.prod μ), toAEEqFun p.swap = toAEEqFun p
structure Graphon (α : Type*) [MeasurableSpace α] (μ : Measure α)
    extends SymmKernel α μ where
  ae_mem_Icc : ∀ᵐ p ∂(μ.prod μ), toAEEqFun p ∈ Icc 0 1
structure SignedGraphon (α : Type*) [MeasurableSpace α] (μ : Measure α)
    extends SymmKernel α μ where
  ae_abs_le_one : ∀ᵐ p ∂(μ.prod μ), |toAEEqFun p| ≤ 1
abbrev GraphonI := Graphon I (volume : Measure I)
namespace SymmKernel
instance : CoeFun (SymmKernel α μ) (fun _ => (α × α) →ₘ[μ.prod μ] ℝ) :=
  ⟨toAEEqFun⟩
theorem ext {W₁ W₂ : SymmKernel α μ} (h : W₁.toAEEqFun = W₂.toAEEqFun) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only [mk.injEq]; exact h
theorem symm_ae (W : SymmKernel α μ) : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p.swap = W.toAEEqFun p :=
  W.symm'
end SymmKernel
namespace Graphon
instance : CoeFun (Graphon α μ) (fun _ => (α × α) →ₘ[μ.prod μ] ℝ) :=
  ⟨fun W => W.toSymmKernel.toAEEqFun⟩
instance : Coe (Graphon α μ) (SymmKernel α μ) :=
  ⟨toSymmKernel⟩
theorem ext {W₁ W₂ : Graphon α μ} (h : W₁.toSymmKernel = W₂.toSymmKernel) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only [mk.injEq]; exact h
theorem ae_nonneg (W : Graphon α μ) : ∀ᵐ p ∂(μ.prod μ), 0 ≤ W.toAEEqFun p :=
  W.ae_mem_Icc.mono fun _ h => h.1
theorem ae_le_one (W : Graphon α μ) : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p ≤ 1 :=
  W.ae_mem_Icc.mono fun _ h => h.2
theorem symm_ae (W : Graphon α μ) : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun p.swap = W.toAEEqFun p :=
  W.toSymmKernel.symm_ae
variable [IsProbabilityMeasure μ]
noncomputable def zero : Graphon α μ where
  toAEEqFun := AEEqFun.const (α × α) 0
  symm' := by
    have h1 : ∀ᵐ p ∂(μ.prod μ), (AEEqFun.const (α × α) (0 : ℝ) : (α × α) →ₘ[μ.prod μ] ℝ) p = 0 :=
      (AEEqFun.coeFn_const (α × α) (0 : ℝ)).mono fun p hp => hp
    have h2 := ae_prod_swap h1
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_const (α × α) (0 : ℝ)] with p hp
    simp only [Function.const_apply, mem_Icc] at hp ⊢
    rw [hp]
    exact ⟨le_refl 0, zero_le_one⟩
noncomputable def one : Graphon α μ where
  toAEEqFun := AEEqFun.const (α × α) 1
  symm' := by
    have h1 : ∀ᵐ p ∂(μ.prod μ), (AEEqFun.const (α × α) (1 : ℝ) : (α × α) →ₘ[μ.prod μ] ℝ) p = 1 :=
      (AEEqFun.coeFn_const (α × α) (1 : ℝ)).mono fun p hp => hp
    have h2 := ae_prod_swap h1
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_const (α × α) (1 : ℝ)] with p hp
    simp only [Function.const_apply, mem_Icc] at hp ⊢
    rw [hp]
    exact ⟨zero_le_one, le_refl 1⟩
noncomputable def constGraphon (p : Set.Icc (0 : ℝ) 1) : Graphon α μ where
  toAEEqFun := AEEqFun.const (α × α) (p : ℝ)
  symm' := by
    filter_upwards [AEEqFun.coeFn_const (α × α) (p : ℝ),
      ae_prod_swap (AEEqFun.coeFn_const (α × α) (p : ℝ))] with z hz hzswap
    rw [hz, hzswap]
    rfl
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_const (α × α) (p : ℝ)] with z hz
    rw [hz]
    exact p.property
theorem constGraphon_toAEEqFun (p : Set.Icc (0 : ℝ) 1) :
    (constGraphon p : Graphon α μ).toAEEqFun = AEEqFun.const (α × α) (p : ℝ) := rfl
instance : Nonempty (Graphon α μ) := ⟨constGraphon 0⟩
@[simp] theorem constGraphon_zero : (constGraphon 0 : Graphon α μ) = zero := by
  apply Graphon.ext
  rfl
@[simp] theorem constGraphon_one : (constGraphon 1 : Graphon α μ) = one := by
  apply Graphon.ext
  rfl
theorem zero_toAEEqFun : (zero : Graphon α μ).toAEEqFun = AEEqFun.const (α × α) 0 := rfl
theorem one_toAEEqFun : (one : Graphon α μ).toAEEqFun = AEEqFun.const (α × α) 1 := rfl
noncomputable def compl (W : Graphon α μ) : Graphon α μ where
  toAEEqFun := AEEqFun.const (α × α) 1 - W.toAEEqFun
  symm' := by
    have hsub_ae : ∀ᵐ p ∂(μ.prod μ),
        (AEEqFun.const (α × α) 1 - W.toAEEqFun : (α × α) →ₘ[μ.prod μ] ℝ) p =
        (AEEqFun.const (α × α) (1 : ℝ) : (α × α) →ₘ[μ.prod μ] ℝ) p - W.toAEEqFun p :=
      AEEqFun.coeFn_sub (AEEqFun.const (α × α) 1) W.toAEEqFun
    have hsub_swap := ae_prod_swap hsub_ae
    have hconst_ae : ∀ᵐ p ∂(μ.prod μ),
        (AEEqFun.const (α × α) (1 : ℝ) : (α × α) →ₘ[μ.prod μ] ℝ) p = 1 :=
      (AEEqFun.coeFn_const (α × α) (1 : ℝ)).mono fun p hp => hp
    have hconst_swap := ae_prod_swap hconst_ae
    filter_upwards [W.symm_ae, hsub_ae, hsub_swap, hconst_ae, hconst_swap]
      with p hW hsub hsub_s hc hc_s
    rw [hsub_s, hsub, hc_s, hc, hW]
  ae_mem_Icc := by
    filter_upwards [W.ae_mem_Icc,
      AEEqFun.coeFn_sub (AEEqFun.const (α × α) 1) W.toAEEqFun,
      AEEqFun.coeFn_const (α × α) (1 : ℝ)] with p hp hsub hc
    simp only [Pi.sub_apply, Function.const_apply, mem_Icc] at hp hsub hc ⊢
    rw [hsub, hc]
    constructor
    · linarith [hp.2]
    · linarith [hp.1]
@[simp]
theorem compl_compl (W : Graphon α μ) : W.compl.compl = W := by
  apply Graphon.ext
  apply SymmKernel.ext
  simp only [compl]
  rw [sub_sub_cancel]
@[simp]
theorem compl_zero : (zero : Graphon α μ).compl = one := by
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  simp only [compl, zero, one]
  filter_upwards [AEEqFun.coeFn_sub (AEEqFun.const (α × α) (1 : ℝ)) (AEEqFun.const (α × α) (0 : ℝ)),
    AEEqFun.coeFn_const (α × α) (1 : ℝ), AEEqFun.coeFn_const (α × α) (0 : ℝ)] with p hsub h1 h0
  simp only [Pi.sub_apply, Function.const_apply] at hsub h1 h0 ⊢
  rw [hsub, h1, h0, sub_zero]
@[simp]
theorem compl_one : (one : Graphon α μ).compl = zero := by
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  simp only [compl, zero, one]
  filter_upwards [AEEqFun.coeFn_sub (AEEqFun.const (α × α) (1 : ℝ)) (AEEqFun.const (α × α) (1 : ℝ)),
    AEEqFun.coeFn_const (α × α) (1 : ℝ), AEEqFun.coeFn_const (α × α) (0 : ℝ)] with p hsub h1 h0
  simp only [Pi.sub_apply, Function.const_apply] at hsub h1 h0 ⊢
  rw [hsub, h1, sub_self, h0]
end Graphon
namespace SignedGraphon
instance : CoeFun (SignedGraphon α μ) (fun _ => (α × α) →ₘ[μ.prod μ] ℝ) :=
  ⟨fun W => W.toSymmKernel.toAEEqFun⟩
instance : Coe (SignedGraphon α μ) (SymmKernel α μ) :=
  ⟨toSymmKernel⟩
theorem ext {W₁ W₂ : SignedGraphon α μ} (h : W₁.toSymmKernel = W₂.toSymmKernel) : W₁ = W₂ := by
  cases W₁; cases W₂; simp only [mk.injEq]; exact h
variable [IsProbabilityMeasure μ]
def ofGraphon (W : Graphon α μ) : SignedGraphon α μ where
  toSymmKernel := W.toSymmKernel
  ae_abs_le_one := by
    filter_upwards [W.ae_mem_Icc] with p hp
    rw [abs_le]
    constructor
    · linarith [hp.1]
    · exact hp.2
noncomputable def sub (W₁ W₂ : Graphon α μ) : SignedGraphon α μ where
  toAEEqFun := W₁.toAEEqFun - W₂.toAEEqFun
  symm' := by
    have hsub_ae := AEEqFun.coeFn_sub W₁.toAEEqFun W₂.toAEEqFun
    have hsub_swap := ae_prod_swap hsub_ae
    filter_upwards [W₁.symm_ae, W₂.symm_ae, hsub_ae, hsub_swap]
      with p h1 h2 hsub hsub_s
    simp only [Pi.sub_apply] at hsub hsub_s ⊢
    rw [hsub_s, hsub, h1, h2]
  ae_abs_le_one := by
    filter_upwards [W₁.ae_mem_Icc, W₂.ae_mem_Icc, AEEqFun.coeFn_sub W₁.toAEEqFun W₂.toAEEqFun]
      with p h1 h2 hsub
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, abs_le]
    constructor
    · linarith [h1.1, h2.2]
    · linarith [h1.2, h2.1]
end SignedGraphon
end
-- CutNorm
section
open MeasureTheory Set Filter
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace SymmKernel
section RectIntegral
variable [IsProbabilityMeasure μ]
noncomputable def rectIntegral (W : SymmKernel α μ) (S T : Set α) : ℝ :=
  ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)
theorem rectIntegral_symm (W : SymmKernel α μ) {S T : Set α}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    rectIntegral W S T = rectIntegral W T S := by
  simp only [rectIntegral]
  rw [← setIntegral_prod_swap S T W.toAEEqFun]
  apply setIntegral_congr_ae (hT.prod hS)
  have h_symm := W.symm'
  filter_upwards [h_symm] with p hp _
  exact hp
theorem rectIntegral_empty_left (W : SymmKernel α μ) (T : Set α) :
    rectIntegral W ∅ T = 0 := by
  simp only [rectIntegral, empty_prod, setIntegral_empty]
theorem rectIntegral_empty_right (W : SymmKernel α μ) (S : Set α) :
    rectIntegral W S ∅ = 0 := by
  simp only [rectIntegral, prod_empty, setIntegral_empty]
theorem rectIntegral_univ (W : SymmKernel α μ) :
    rectIntegral W univ univ = ∫ p, W.toAEEqFun p ∂(μ.prod μ) := by
  simp only [rectIntegral, univ_prod_univ, setIntegral_univ]
end RectIntegral
section CutNorm
variable [IsProbabilityMeasure μ]
noncomputable def cutNorm (W : SymmKernel α μ) : ℝ :=
  ⨆ (S : Set α) (hS : MeasurableSet S) (T : Set α) (hT : MeasurableSet T),
    |rectIntegral W S T|
theorem cutNorm_nonneg (W : SymmKernel α μ) : 0 ≤ cutNorm W := by
  unfold cutNorm
  apply Real.iSup_nonneg
  intro S
  apply Real.iSup_nonneg
  intro _
  apply Real.iSup_nonneg
  intro T
  apply Real.iSup_nonneg
  intro _
  exact abs_nonneg _
theorem graphon_abs_le_one (W : Graphon α μ) :
    ∀ᵐ p ∂(μ.prod μ), |W.toAEEqFun p| ≤ 1 := by
  filter_upwards [W.ae_mem_Icc] with p hp
  rw [abs_le]
  exact ⟨by linarith [hp.1], hp.2⟩
theorem graphon_integrable (W : Graphon α μ) : Integrable W.toAEEqFun (μ.prod μ) := by
  apply Integrable.of_mem_Icc 0 1
  · exact W.toAEEqFun.aemeasurable
  · exact W.ae_mem_Icc
theorem abs_rectIntegral_le_one (W : Graphon α μ) (S T : Set α) :
    |rectIntegral W.toSymmKernel S T| ≤ 1 := by
  simp only [rectIntegral]
  calc |∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)|
      ≤ ∫ p in S ×ˢ T, |W.toAEEqFun p| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
        apply setIntegral_mono_ae_restrict
        · exact (graphon_integrable W).abs.integrableOn
        · exact integrable_const 1
        · exact ae_restrict_of_ae (graphon_abs_le_one W)
    _ = ((μ.prod μ) (S ×ˢ T)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        rfl
    _ ≤ 1 := by
        have h_prob : IsProbabilityMeasure (μ.prod μ) := inferInstance
        have h_le : (μ.prod μ) (S ×ˢ T) ≤ ENNReal.ofReal 1 := by
          simp only [ENNReal.ofReal_one]
          calc (μ.prod μ) (S ×ˢ T) ≤ (μ.prod μ) univ := measure_mono (subset_univ _)
            _ = 1 := h_prob.measure_univ
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h_le
theorem abs_rectIntegral_le_cutNorm (W : Graphon α μ) {S T : Set α}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |rectIntegral W.toSymmKernel S T| ≤ cutNorm W.toSymmKernel := by
  unfold cutNorm
  have h_bound : ∀ S' T', |rectIntegral W.toSymmKernel S' T'| ≤ 1 :=
    fun S' T' => abs_rectIntegral_le_one W S' T'
  have hbS : BddAbove (Set.range fun S' =>
      ⨆ (_ : MeasurableSet S'), ⨆ T', ⨆ (_ : MeasurableSet T'), |rectIntegral W.toSymmKernel S' T'|) := by
    use 1
    rintro _ ⟨S', rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro T'
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact h_bound S' T'
  apply le_ciSup_of_le hbS S
  have hbhS : BddAbove (Set.range fun _ : MeasurableSet S =>
      ⨆ T', ⨆ (_ : MeasurableSet T'), |rectIntegral W.toSymmKernel S T'|) := by
    use 1
    rintro _ ⟨_, rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro T'
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact h_bound S T'
  apply le_ciSup_of_le hbhS hS
  have hbT : BddAbove (Set.range fun T' =>
      ⨆ (_ : MeasurableSet T'), |rectIntegral W.toSymmKernel S T'|) := by
    use 1
    rintro _ ⟨T', rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact h_bound S T'
  apply le_ciSup_of_le hbT T
  have hbhT : BddAbove (Set.range fun _ : MeasurableSet T =>
      |rectIntegral W.toSymmKernel S T|) := by
    use 1
    rintro _ ⟨_, rfl⟩
    exact h_bound S T
  exact le_ciSup hbhT hT
theorem cutNorm_le_one (W : Graphon α μ) : cutNorm W.toSymmKernel ≤ 1 := by
  unfold cutNorm
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro S
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro hS
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro T
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro hT
  simp only [rectIntegral]
  calc |∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)|
      ≤ ∫ p in S ×ˢ T, |W.toAEEqFun p| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
        apply setIntegral_mono_ae_restrict
        ·
          exact (graphon_integrable W).abs.integrableOn
        ·
          exact integrable_const 1
        ·
          have h_ae := graphon_abs_le_one W
          exact ae_restrict_of_ae h_ae
    _ = ((μ.prod μ) (S ×ˢ T)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        rfl
    _ ≤ 1 := by
        have h_prob : IsProbabilityMeasure (μ.prod μ) := inferInstance
        have h_le : (μ.prod μ) (S ×ˢ T) ≤ 1 := by
          calc (μ.prod μ) (S ×ˢ T) ≤ (μ.prod μ) univ := measure_mono (subset_univ _)
            _ = 1 := h_prob.measure_univ
        have h_le' : (μ.prod μ) (S ×ˢ T) ≤ ENNReal.ofReal 1 := by
          simp only [ENNReal.ofReal_one]
          exact h_le
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) h_le'
end CutNorm
end SymmKernel
namespace Graphon
noncomputable def cutNorm (W : Graphon α μ) [IsProbabilityMeasure μ] : ℝ :=
  SymmKernel.cutNorm W.toSymmKernel
theorem cutNorm_nonneg (W : Graphon α μ) [IsProbabilityMeasure μ] : 0 ≤ cutNorm W :=
  SymmKernel.cutNorm_nonneg W.toSymmKernel
theorem cutNorm_le_one (W : Graphon α μ) [IsProbabilityMeasure μ] : cutNorm W ≤ 1 :=
  SymmKernel.cutNorm_le_one W
section WeightedIntegral
variable [IsProbabilityMeasure μ]
theorem abs_weighted_integral_le_cutNorm (K : Graphon α μ) (f g : α → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1) (hg_bound : ∀ x, g x ∈ Set.Icc 0 1) :
    |∫ x, ∫ y, f x * g y * K.toAEEqFun (x, y) ∂μ ∂μ| ≤ cutNorm K := by
  have h_fg_bound : ∀ p : α × α, ‖f p.1 * g p.2‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_bound p.1).1 (hg_bound p.2).1)]
    exact mul_le_one₀ (hf_bound p.1).2 (hg_bound p.2).1 (hg_bound p.2).2
  have h_fgK_int : Integrable (fun p => f p.1 * g p.2 * K.toAEEqFun p) (μ.prod μ) := by
    apply Integrable.bdd_mul
    · exact SymmKernel.graphon_integrable K
    · exact (hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd) |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall h_fg_bound
  have h_fubini : ∫ x, ∫ y, f x * g y * K.toAEEqFun (x, y) ∂μ ∂μ =
      ∫ p, f p.1 * g p.2 * K.toAEEqFun p ∂(μ.prod μ) := (integral_prod _ h_fgK_int).symm
  have h_nonneg : 0 ≤ ∫ p, f p.1 * g p.2 * K.toAEEqFun p ∂(μ.prod μ) := by
    apply integral_nonneg_of_ae
    filter_upwards [K.ae_nonneg] with p hp
    exact mul_nonneg (mul_nonneg (hf_bound p.1).1 (hg_bound p.2).1) hp
  have h_le_rect : ∫ p, f p.1 * g p.2 * K.toAEEqFun p ∂(μ.prod μ) ≤
      SymmKernel.rectIntegral K.toSymmKernel Set.univ Set.univ := by
    simp only [SymmKernel.rectIntegral, Set.univ_prod_univ, setIntegral_univ]
    apply integral_mono_ae h_fgK_int (SymmKernel.graphon_integrable K)
    filter_upwards [K.ae_nonneg] with p hp
    calc f p.1 * g p.2 * K.toAEEqFun p
        ≤ 1 * K.toAEEqFun p := by
          apply mul_le_mul_of_nonneg_right _ hp
          exact mul_le_one₀ (hf_bound p.1).2 (hg_bound p.2).1 (hg_bound p.2).2
      _ = K.toAEEqFun p := one_mul _
  rw [h_fubini, abs_of_nonneg h_nonneg]
  calc ∫ p, f p.1 * g p.2 * K.toAEEqFun p ∂(μ.prod μ)
      ≤ SymmKernel.rectIntegral K.toSymmKernel Set.univ Set.univ := h_le_rect
    _ ≤ |SymmKernel.rectIntegral K.toSymmKernel Set.univ Set.univ| := le_abs_self _
    _ ≤ cutNorm K := SymmKernel.abs_rectIntegral_le_cutNorm K MeasurableSet.univ MeasurableSet.univ
theorem weighted_integral_indicator (K : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∫ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * T.indicator (fun _ => (1:ℝ)) y *
      K.toAEEqFun (x, y) ∂μ ∂μ = SymmKernel.rectIntegral K.toSymmKernel S T := by
  simp only [SymmKernel.rectIntegral]
  have h1 : ∀ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * T.indicator (fun _ => (1:ℝ)) y *
      K.toAEEqFun (x, y) ∂μ =
      S.indicator (fun x => ∫ y, T.indicator (fun _ => (1:ℝ)) y * K.toAEEqFun (x, y) ∂μ) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx, one_mul]
    · simp only [Set.indicator_of_notMem hx, zero_mul, integral_zero]
  simp_rw [h1]
  rw [MeasureTheory.integral_indicator hS]
  have h2 : ∀ x, ∫ y, T.indicator (fun _ => (1:ℝ)) y * K.toAEEqFun (x, y) ∂μ =
      ∫ y in T, K.toAEEqFun (x, y) ∂μ := by
    intro x
    rw [← MeasureTheory.integral_indicator hT]
    congr 1
    ext y
    by_cases hy : y ∈ T
    · simp [indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [h2]
  have h_int : IntegrableOn K.toAEEqFun (S ×ˢ T) (μ.prod μ) :=
    (SymmKernel.graphon_integrable K).integrableOn
  exact (MeasureTheory.setIntegral_prod K.toAEEqFun h_int).symm
theorem abs_weighted_integral_indicator_le_cutNorm (K : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * T.indicator (fun _ => (1:ℝ)) y *
      K.toAEEqFun (x, y) ∂μ ∂μ| ≤ cutNorm K := by
  rw [weighted_integral_indicator K S T hS hT]
  exact SymmKernel.abs_rectIntegral_le_cutNorm K hS hT
end WeightedIntegral
end Graphon
end
-- Step
section
open MeasureTheory Set Filter Finset
open scoped unitInterval
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
structure MeasurablePartition (α : Type*) [MeasurableSpace α] (μ : Measure α) where
  parts : Finset (Set α)
  measurable_parts : ∀ S ∈ parts, MeasurableSet S
  pairwiseDisjoint : (parts : Set (Set α)).PairwiseDisjoint id
  ae_covers : ∀ᵐ x ∂μ, ∃ S ∈ parts, x ∈ S
namespace MeasurablePartition
variable (P : MeasurablePartition α μ)
def card : ℕ := P.parts.card
theorem measurableSet_part {S : Set α} (hS : S ∈ P.parts) : MeasurableSet S :=
  P.measurable_parts S hS
theorem sum_measure_parts_le_one [IsProbabilityMeasure μ] :
    P.parts.sum (fun S => (μ S).toReal) ≤ 1 := by
  have h_disjoint : (P.parts : Set (Set α)).PairwiseDisjoint id := P.pairwiseDisjoint
  have h_meas : ∀ S ∈ P.parts, MeasurableSet S := P.measurable_parts
  calc P.parts.sum (fun S => (μ S).toReal)
      = (μ (⋃ S ∈ P.parts, S)).toReal := by
          rw [measure_biUnion_finset]
          · simp only [ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
          · intro S hS T hT hST
            exact h_disjoint hS hT hST
          · exact fun S hS => h_meas S hS
    _ ≤ (μ univ).toReal := by
          apply ENNReal.toReal_mono (measure_ne_top μ univ)
          exact measure_mono (subset_univ _)
    _ = 1 := by rw [measure_univ]; simp
end MeasurablePartition
namespace Graphon
variable [IsProbabilityMeasure μ]
noncomputable def trivialPartition : MeasurablePartition α μ where
  parts := {Set.univ}
  measurable_parts := fun S hS => by
    simp only [Finset.mem_singleton] at hS
    rw [hS]
    exact MeasurableSet.univ
  pairwiseDisjoint := by
    intro S hS T hT hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hS hT
    exact absurd (hS.trans hT.symm) hne
  ae_covers := by
    filter_upwards with x
    exact ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩
theorem trivialPartition_card : (trivialPartition (α := α) (μ := μ)).parts.card = 1 := by
  simp [trivialPartition]
section SimpleGraph
variable {n : ℕ} [NeZero n]
def adjIndicator (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0
theorem adjIndicator_symm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    adjIndicator G i j = adjIndicator G j i := by
  simp only [adjIndicator, G.adj_comm]
theorem adjIndicator_mem_Icc (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    adjIndicator G i j ∈ Set.Icc 0 1 := by
  simp only [adjIndicator, Set.mem_Icc]
  split_ifs <;> norm_num
theorem adjIndicator_eq_zero_or_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    adjIndicator G i j = 0 ∨ adjIndicator G i j = 1 := by
  simp only [adjIndicator]
  split_ifs <;> simp
noncomputable def toVertex (n : ℕ) [NeZero n] (x : I) : Fin n :=
  ⟨min (n - 1) ⌊(n : ℝ) * x.val⌋₊, by
    have h : min (n - 1) ⌊(n : ℝ) * x.val⌋₊ ≤ n - 1 := Nat.min_le_left _ _
    have hn : 0 < n := NeZero.pos n
    omega⟩
theorem measurable_minFloor_nat : Measurable (fun x : ℝ => min (n - 1) ⌊(n : ℝ) * x⌋₊) :=
  Measurable.min measurable_const (Measurable.nat_floor (measurable_const.mul measurable_id))
theorem measurable_minFloor : Measurable (fun x : ℝ => (↑(min (n - 1) ⌊(n : ℝ) * x⌋₊) : ℝ)) :=
  measurable_from_nat.comp measurable_minFloor_nat
theorem measurable_toVertex : Measurable (toVertex n : I → Fin n) := by
  apply measurable_to_countable'
  intro i
  have heq : toVertex n ⁻¹' {i} =
      (Subtype.val : I → ℝ) ⁻¹' {x | min (n - 1) ⌊(n : ℝ) * x⌋₊ = i.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    simp only [toVertex, Fin.ext_iff]
  rw [heq]
  apply MeasurableSet.preimage _ measurable_subtype_coe
  have hset : {x : ℝ | min (n - 1) ⌊(n : ℝ) * x⌋₊ = i.val} =
      {x : ℝ | (i.val : ℝ) ≤ (↑(min (n - 1) ⌊(n : ℝ) * x⌋₊) : ℝ)} ∩
      {x : ℝ | (↑(min (n - 1) ⌊(n : ℝ) * x⌋₊) : ℝ) ≤ (i.val : ℝ)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Nat.cast_le]
    omega
  rw [hset]
  apply MeasurableSet.inter
  ·
    exact measurableSet_le measurable_const measurable_minFloor
  ·
    exact measurableSet_le measurable_minFloor measurable_const
theorem measurable_adjIndicator_comp_toVertex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Measurable (fun p : I × I => adjIndicator G (toVertex n p.1) (toVertex n p.2)) := by
  have h : (fun p : I × I => adjIndicator G (toVertex n p.1) (toVertex n p.2)) =
      (fun q : Fin n × Fin n => adjIndicator G q.1 q.2) ∘
      (fun p : I × I => (toVertex n p.1, toVertex n p.2)) := rfl
  rw [h]
  apply Measurable.comp
  · exact measurable_of_finite _
  · exact Measurable.prodMk (measurable_toVertex.comp measurable_fst)
                            (measurable_toVertex.comp measurable_snd)
theorem stronglyMeasurable_adjIndicator_comp_toVertex (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    StronglyMeasurable (fun p : I × I => adjIndicator G (toVertex n p.1) (toVertex n p.2)) :=
  (measurable_adjIndicator_comp_toVertex G).stronglyMeasurable
noncomputable def ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : GraphonI := by
  let f : I × I → ℝ := fun p => adjIndicator G (toVertex n p.1) (toVertex n p.2)
  let hf : AEStronglyMeasurable f (volume.prod volume) :=
    (stronglyMeasurable_adjIndicator_comp_toVertex G).aestronglyMeasurable
  refine ⟨⟨AEEqFun.mk f hf, ?symm⟩, ?mem_Icc⟩
  case symm =>
    have h := AEEqFun.coeFn_mk f hf
    have h_swap := ae_prod_swap h
    filter_upwards [h, h_swap] with p hp hp_swap
    simp only [f, Prod.swap] at hp hp_swap ⊢
    rw [hp_swap, hp, adjIndicator_symm]
  case mem_Icc =>
    have h := AEEqFun.coeFn_mk f hf
    filter_upwards [h] with p hp
    simp only [f] at hp ⊢
    rw [hp]
    exact adjIndicator_mem_Icc G _ _
theorem ofSimpleGraph_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ᵐ p ∂(volume.prod volume : Measure (I × I)),
      (ofSimpleGraph G).toAEEqFun p =
        adjIndicator G (toVertex n p.1) (toVertex n p.2) :=
  AEEqFun.coeFn_mk _ _
theorem ofSimpleGraph_bot_ae :
    ∀ᵐ p ∂(volume.prod volume : Measure (I × I)),
      (ofSimpleGraph (⊥ : SimpleGraph (Fin n))).toAEEqFun p = 0 := by
  filter_upwards [ofSimpleGraph_apply (⊥ : SimpleGraph (Fin n))] with p hp
  simp only [hp, adjIndicator, SimpleGraph.bot_adj, ite_false]
theorem ofSimpleGraph_top_ae :
    ∀ᵐ p ∂(volume.prod volume : Measure (I × I)),
      (ofSimpleGraph (⊤ : SimpleGraph (Fin n))).toAEEqFun p =
        if toVertex n p.1 = toVertex n p.2 then 0 else 1 := by
  filter_upwards [ofSimpleGraph_apply (⊤ : SimpleGraph (Fin n))] with p hp
  simp only [hp, adjIndicator, SimpleGraph.top_adj, ne_eq, ite_not]
end SimpleGraph
end Graphon
end
-- HomDensity
section
open MeasureTheory Set Filter Finset
open scoped unitInterval
namespace Graphon
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
section HomDensity
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def homDensity (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon α μ) : ℝ :=
  ∫ x : V → α, ∏ e ∈ F.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)
    ∂Measure.pi (fun _ => μ)
noncomputable def homDensityIntegrand (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) (x : V → α) : ℝ :=
  ∏ e ∈ F.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)
theorem homDensity_eq_integral (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon α μ) :
    homDensity F W = ∫ x, homDensityIntegrand F W x ∂Measure.pi (fun _ => μ) := rfl
theorem homDensity_congr_decRel (F : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel F.Adj) (W : Graphon α μ) :
    @homDensity α _ μ V _ F inst₁ W = @homDensity α _ μ V _ F inst₂ W := by
  unfold homDensity
  congr 1; ext x; congr 1
  apply Finset.ext
  intro e
  simp only [SimpleGraph.mem_edgeFinset]
theorem homDensity_bot (W : Graphon α μ) :
    homDensity (⊥ : SimpleGraph V) W = 1 := by
  unfold homDensity
  convert integral_const (1 : ℝ) using 1
  · congr 1
    ext x
    apply prod_eq_one
    intro e he
    simp only [SimpleGraph.mem_edgeFinset] at he
    simp only [SimpleGraph.edgeSet_bot, Set.mem_empty_iff_false] at he
  · simp
theorem edge_out_ne {F : SimpleGraph V} [DecidableRel F.Adj] {e : Sym2 V}
    (he : e ∈ F.edgeSet) : (Quot.out e).1 ≠ (Quot.out e).2 := by
  have h_not_diag := F.not_isDiag_of_mem_edgeSet he
  have h_eq : e = s((Quot.out e).1, (Quot.out e).2) := by
    simp [Sym2.mk, Quot.out_eq]
  rw [h_eq, Sym2.mk_isDiag_iff] at h_not_diag
  exact h_not_diag
theorem graphonEval_mem_Icc_ae (W : Graphon α μ) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ), W.toAEEqFun (x v₁, x v₂) ∈ Set.Icc 0 1 := by
  have h_meas : Measurable (fun x : V → α => (x v₁, x v₂)) :=
    Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)
  have h_indep : ProbabilityTheory.iIndepFun (fun i (x : V → α) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  have h_indep_pair := h_indep.indepFun hne
  have h_map : Measure.map (fun x => (x v₁, x v₂)) (Measure.pi (fun _ : V => μ)) =
      (Measure.map (fun x => x v₁) (Measure.pi (fun _ : V => μ))).prod
      (Measure.map (fun x => x v₂) (Measure.pi (fun _ : V => μ))) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable] at h_indep_pair
    exact h_indep_pair
  have h_marg₁ : Measure.map (fun x => x v₁) (Measure.pi (fun _ : V => μ)) = μ :=
    (MeasureTheory.measurePreserving_eval (fun _ : V => μ) v₁).map_eq
  have h_marg₂ : Measure.map (fun x => x v₂) (Measure.pi (fun _ : V => μ)) = μ :=
    (MeasureTheory.measurePreserving_eval (fun _ : V => μ) v₂).map_eq
  have h_map_eq : Measure.map (fun x => (x v₁, x v₂)) (Measure.pi (fun _ : V => μ)) =
      μ.prod μ := by
    rw [h_map, h_marg₁, h_marg₂]
  have h_qmp : QuasiMeasurePreserving (fun x : V → α => (x v₁, x v₂))
      (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
    constructor
    · exact h_meas.aemeasurable
    · rw [h_map_eq]
  exact h_qmp.ae W.ae_mem_Icc
theorem homDensityIntegrand_nonneg_ae (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) : 0 ≤ᵐ[Measure.pi (fun _ : V => μ)] fun x => homDensityIntegrand F W x := by
  have h_edges : ∀ e ∈ F.edgeFinset,
      ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
        W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 :=
    fun e he => graphonEval_mem_Icc_ae W (edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))
  have h_all : ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
      ∀ e ∈ F.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 := by
    have aux : ∀ (s : Finset (Sym2 V)),
        (∀ e ∈ s, ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1) →
        ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          ∀ e ∈ s, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 := by
      intro s
      refine Finset.induction_on s ?empty ?insert
      case empty => simp
      case insert =>
        intro a s' _ ih hs
        simp only [Finset.mem_insert, forall_eq_or_imp] at hs ⊢
        filter_upwards [hs.1, ih hs.2] with x hx1 hx2
        exact ⟨hx1, hx2⟩
    exact aux F.edgeFinset h_edges
  filter_upwards [h_all] with x hx
  unfold homDensityIntegrand
  apply prod_nonneg
  intro e he
  exact (hx e he).1
theorem homDensityIntegrand_le_one_ae (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) :
    (fun x => homDensityIntegrand F W x) ≤ᵐ[Measure.pi (fun _ : V => μ)] fun _ => (1 : ℝ) := by
  have h_edges : ∀ e ∈ F.edgeFinset,
      ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
        W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 :=
    fun e he => graphonEval_mem_Icc_ae W (edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))
  have h_all : ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
      ∀ e ∈ F.edgeFinset, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 := by
    have aux : ∀ (s : Finset (Sym2 V)),
        (∀ e ∈ s, ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1) →
        ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          ∀ e ∈ s, W.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) ∈ Set.Icc 0 1 := by
      intro s
      refine Finset.induction_on s ?empty ?insert
      case empty => simp
      case insert =>
        intro a s' _ ih hs
        simp only [Finset.mem_insert, forall_eq_or_imp] at hs ⊢
        filter_upwards [hs.1, ih hs.2] with x hx1 hx2
        exact ⟨hx1, hx2⟩
    exact aux F.edgeFinset h_edges
  filter_upwards [h_all] with x hx
  unfold homDensityIntegrand
  apply prod_le_one₀
  · intro e he
    exact (hx e he).1
  · intro e he
    exact (hx e he).2
theorem homDensityIntegrand_mem_Icc_ae (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ), homDensityIntegrand F W x ∈ Set.Icc 0 1 := by
  filter_upwards [homDensityIntegrand_nonneg_ae F W, homDensityIntegrand_le_one_ae F W]
  intro x hx_nonneg hx_le_one
  exact ⟨hx_nonneg, hx_le_one⟩
theorem homDensityIntegrand_aemeasurable (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) : AEMeasurable (homDensityIntegrand F W) (Measure.pi (fun _ : V => μ)) := by
  unfold homDensityIntegrand
  apply Finset.aemeasurable_fun_prod
  intro e he
  have h_pair : Measurable (fun x : V → α => (x (Quot.out e).1, x (Quot.out e).2)) :=
    Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)
  have hne := edge_out_ne (SimpleGraph.mem_edgeFinset.mp he)
  have h_indep : ProbabilityTheory.iIndepFun (fun i (x : V → α) => x i)
      (Measure.pi (fun _ : V => μ)) :=
    ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
  have h_indep_pair := h_indep.indepFun hne
  have h_map : Measure.map (fun x => (x (Quot.out e).1, x (Quot.out e).2))
      (Measure.pi (fun _ : V => μ)) =
      (Measure.map (fun x => x (Quot.out e).1) (Measure.pi (fun _ : V => μ))).prod
      (Measure.map (fun x => x (Quot.out e).2) (Measure.pi (fun _ : V => μ))) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable] at h_indep_pair
    exact h_indep_pair
  have h_marg₁ : Measure.map (fun x => x (Quot.out e).1) (Measure.pi (fun _ : V => μ)) = μ :=
    (MeasureTheory.measurePreserving_eval (fun _ : V => μ) (Quot.out e).1).map_eq
  have h_marg₂ : Measure.map (fun x => x (Quot.out e).2) (Measure.pi (fun _ : V => μ)) = μ :=
    (MeasureTheory.measurePreserving_eval (fun _ : V => μ) (Quot.out e).2).map_eq
  have h_map_eq : Measure.map (fun x => (x (Quot.out e).1, x (Quot.out e).2))
      (Measure.pi (fun _ : V => μ)) = μ.prod μ := by
    rw [h_map, h_marg₁, h_marg₂]
  have h_graphon_aem : AEMeasurable W.toAEEqFun (μ.prod μ) := W.toAEEqFun.aemeasurable
  have h_aem_map : AEMeasurable W.toAEEqFun
      (Measure.map (fun x => (x (Quot.out e).1, x (Quot.out e).2)) (Measure.pi (fun _ : V => μ))) := by
    rw [h_map_eq]; exact h_graphon_aem
  exact h_aem_map.comp_measurable h_pair
theorem homDensityIntegrand_integrable (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon α μ) : Integrable (homDensityIntegrand F W) (Measure.pi (fun _ : V => μ)) :=
  Integrable.of_mem_Icc 0 1 (homDensityIntegrand_aemeasurable F W)
    (homDensityIntegrand_mem_Icc_ae F W)
theorem homDensity_nonneg (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon α μ) :
    0 ≤ homDensity F W := by
  rw [homDensity_eq_integral]
  apply integral_nonneg_of_ae
  exact homDensityIntegrand_nonneg_ae F W
theorem homDensity_le_one (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon α μ) :
    homDensity F W ≤ 1 := by
  rw [homDensity_eq_integral]
  have h1 : Integrable (fun _ : V → α => (1 : ℝ)) (Measure.pi (fun _ : V => μ)) :=
    integrable_const 1
  calc ∫ x, homDensityIntegrand F W x ∂Measure.pi (fun _ => μ)
      ≤ ∫ _, (1 : ℝ) ∂Measure.pi (fun _ : V => μ) :=
        integral_mono_ae (homDensityIntegrand_integrable F W) h1
          (homDensityIntegrand_le_one_ae F W)
    _ = 1 := by simp
theorem homDensity_mem_Icc (F : SimpleGraph V) [DecidableRel F.Adj] (W : Graphon α μ) :
    homDensity F W ∈ Set.Icc 0 1 :=
  ⟨homDensity_nonneg F W, homDensity_le_one F W⟩
end HomDensity
section HomDensityMap
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {W' : Type*} [Fintype W'] [DecidableEq W']
theorem homDensity_map_embedding (F : SimpleGraph V) [DecidableRel F.Adj]
    (f : V ↪ W') (G : Graphon α μ) :
    homDensity (F.map f) G = homDensity F G := by
  simp only [homDensity, SimpleGraph.edgeFinset_map, Finset.prod_map]
  have h_ae_eq : ∀ᵐ y ∂Measure.pi (fun _ : W' => μ),
      ∏ e ∈ F.edgeFinset,
        G.toAEEqFun (y ((f.sym2Map e).out.1), y ((f.sym2Map e).out.2)) =
      ∏ e ∈ F.edgeFinset,
        G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2)) := by
    have h_rel : ∀ e : Sym2 V,
        Sym2.Rel W' (Quot.out (f.sym2Map e)) (f (Quot.out e).1, f (Quot.out e).2) := by
      intro e
      apply (Equivalence.quot_mk_eq_iff Sym2.Rel.is_equivalence _ _).mp
      simp only [Quot.out_eq]
      change f.sym2Map e = f.sym2Map (Quot.mk _ (Quot.out e))
      congr 1; exact (Quot.out_eq e).symm
    have h_eq_or_swap : ∀ e : Sym2 V,
        (Quot.out (f.sym2Map e) = (f (Quot.out e).1, f (Quot.out e).2)) ∨
        (Quot.out (f.sym2Map e) = (f (Quot.out e).2, f (Quot.out e).1)) := by
      intro e; rcases Sym2.rel_iff'.mp (h_rel e) with h | h
      · left; exact h
      · right; simpa [Prod.swap] using h
    have h_factor_ae : ∀ e ∈ F.edgeFinset,
        ∀ᵐ y ∂Measure.pi (fun _ : W' => μ),
          G.toAEEqFun (y (Quot.out (f.sym2Map e)).1, y (Quot.out (f.sym2Map e)).2) =
          G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2)) := by
      intro e he
      rcases h_eq_or_swap e with h | h
      · filter_upwards with y; simp only [h]
      · have hne : f (Quot.out e).1 ≠ f (Quot.out e).2 := by
          intro heq; exact absurd (f.injective heq)
            (edge_out_ne (SimpleGraph.mem_edgeFinset.mp he))
        have h_qmp : QuasiMeasurePreserving
            (fun x : W' → α => (x (f (Quot.out e).1), x (f (Quot.out e).2)))
            (Measure.pi (fun _ : W' => μ)) (μ.prod μ) := by
          refine ⟨(Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)).aemeasurable, ?_⟩
          have h_indep := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : W' => μ)
            (fun _ => aemeasurable_id)).indepFun hne
          simp only [id_eq] at h_indep
          rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
            (measurable_pi_apply _).aemeasurable
            (measurable_pi_apply _).aemeasurable] at h_indep
          rw [h_indep, (measurePreserving_eval (fun _ : W' => μ) _).map_eq,
              (measurePreserving_eval (fun _ : W' => μ) _).map_eq]
        filter_upwards [h_qmp.ae G.symm_ae] with y hy
        conv_lhs =>
          rw [show (Quot.out (f.sym2Map e)).1 = f (Quot.out e).2 from congrArg Prod.fst h,
              show (Quot.out (f.sym2Map e)).2 = f (Quot.out e).1 from congrArg Prod.snd h]
        exact hy
    have h_all : ∀ᵐ y ∂Measure.pi (fun _ : W' => μ), ∀ e ∈ F.edgeFinset,
        G.toAEEqFun (y (Quot.out (f.sym2Map e)).1, y (Quot.out (f.sym2Map e)).2) =
        G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2)) := by
      have aux : ∀ (s : Finset (Sym2 V)),
          (∀ e ∈ s, ∀ᵐ y ∂Measure.pi (fun _ : W' => μ),
            G.toAEEqFun (y (Quot.out (f.sym2Map e)).1, y (Quot.out (f.sym2Map e)).2) =
            G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2))) →
          ∀ᵐ y ∂Measure.pi (fun _ : W' => μ), ∀ e ∈ s,
            G.toAEEqFun (y (Quot.out (f.sym2Map e)).1, y (Quot.out (f.sym2Map e)).2) =
            G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2)) := by
        intro s; refine Finset.induction_on s (fun _ => by simp) (fun a s' _ ih hs => ?_)
        simp only [Finset.mem_insert, forall_eq_or_imp] at hs ⊢
        filter_upwards [hs.1, ih hs.2] with x hx1 hx2; exact ⟨hx1, hx2⟩
      exact aux F.edgeFinset h_factor_ae
    filter_upwards [h_all] with y hy
    exact Finset.prod_congr rfl hy
  have h_map : Measure.map (· ∘ ⇑f) (Measure.pi (fun _ : W' => μ)) =
      Measure.pi (fun _ : V => μ) := by
    have h_meas : Measurable (fun y : W' → α => y ∘ ⇑f) :=
      measurable_pi_iff.mpr (fun v => measurable_pi_apply (f v))
    symm; refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply h_meas (MeasurableSet.pi Set.countable_univ (fun v _ => hs v))]
    have h_pre : (fun y : W' → α => y ∘ ⇑f) ⁻¹' (Set.pi Set.univ s) =
        Set.pi Set.univ (fun w : W' => if h : w ∈ Set.range (⇑f) then
          s (f.invOfMemRange ⟨w, h⟩) else Set.univ) := by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Function.comp, true_implies]
      constructor
      · intro hy w; by_cases hw : w ∈ Set.range (⇑f)
        · simp only [hw, dif_pos]; obtain ⟨v, rfl⟩ := hw
          rw [f.right_inv_of_invOfMemRange]; exact hy v
        · simp only [hw, dif_neg, not_false_eq_true]; exact Set.mem_univ _
      · intro hy v
        have h1 := hy (f v)
        simp only [Set.mem_range_self, dif_pos] at h1
        rwa [f.right_inv_of_invOfMemRange] at h1
    rw [h_pre, Measure.pi_pi]
    trans (∏ v : V, μ (s v)) * 1
    · rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : W' => w ∈ Set.range (⇑f))]
      congr 1
      ·
        have : Subtype.fintype (· ∈ Set.range (⇑f)) = fintypeRange (⇑f) :=
          Subsingleton.elim _ _
        rw [this]
        refine (Fintype.prod_equiv (Equiv.ofInjective (⇑f) f.injective)
          (fun v => μ (s v))
          (fun w => μ (if h : (w : W') ∈ Set.range (⇑f) then
            s (f.invOfMemRange ⟨↑w, h⟩) else Set.univ)) (fun v => ?_)).symm
        simp only [Equiv.ofInjective_apply, Subtype.coe_mk, Set.mem_range_self, dif_pos,
          f.right_inv_of_invOfMemRange]
      ·
        apply Finset.prod_eq_one; intro ⟨w, hw⟩ _
        simp only [hw, dif_neg, not_false_eq_true, measure_univ]
    · ring
  calc ∫ y, ∏ e ∈ F.edgeFinset,
          G.toAEEqFun (y ((f.sym2Map e).out.1), y ((f.sym2Map e).out.2))
        ∂Measure.pi (fun _ : W' => μ)
      = ∫ y, ∏ e ∈ F.edgeFinset,
          G.toAEEqFun (y (f (Quot.out e).1), y (f (Quot.out e).2))
        ∂Measure.pi (fun _ : W' => μ) := by
        exact integral_congr_ae h_ae_eq
    _ = ∫ y, (fun x => ∏ e ∈ F.edgeFinset,
          G.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)) (y ∘ ⇑f)
        ∂Measure.pi (fun _ : W' => μ) := by
        rfl
    _ = ∫ x, ∏ e ∈ F.edgeFinset,
          G.toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)
        ∂Measure.pi (fun _ : V => μ) := by
        rw [← h_map]
        rw [integral_map]
        · exact (measurable_pi_iff.mpr (fun v => measurable_pi_apply (f v))).aemeasurable
        · rw [h_map]
          exact (homDensityIntegrand_integrable F G).aestronglyMeasurable
end HomDensityMap
end Graphon
end
-- Pullback
section
open MeasureTheory Set Filter Finset
open scoped unitInterval
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
namespace SymmKernel
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem measurePreserving_prodMap_self {φ : α → β} (hφ : MeasurePreserving φ μ ν) :
    MeasurePreserving (Prod.map φ φ) (μ.prod μ) (ν.prod ν) :=
  hφ.prod hφ
noncomputable def pullback (W : SymmKernel β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    SymmKernel α μ where
  toAEEqFun := W.toAEEqFun.compMeasurePreserving (Prod.map φ φ) (measurePreserving_prodMap_self hφ)
  symm' := by
    have h_coeFn := AEEqFun.coeFn_compMeasurePreserving W.toAEEqFun
        (measurePreserving_prodMap_self hφ)
    have h_coeFn_swap := ae_prod_swap h_coeFn
    have h_W_symm : ∀ᵐ p ∂(μ.prod μ), W.toAEEqFun (Prod.map φ φ p.swap) =
        W.toAEEqFun (Prod.map φ φ p) := by
      have hqmp : QuasiMeasurePreserving (Prod.map φ φ) (μ.prod μ) (ν.prod ν) :=
        (measurePreserving_prodMap_self hφ).quasiMeasurePreserving
      have h := hqmp.ae W.symm'
      filter_upwards [h] with p hp
      simp only [Prod.swap, Prod.map] at hp ⊢
      exact hp
    filter_upwards [h_coeFn, h_coeFn_swap, h_W_symm] with p hp hp_swap hW
    simp only [Function.comp_apply] at hp hp_swap ⊢
    rw [hp_swap, hp, hW]
theorem pullback_toAEEqFun (W : SymmKernel β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    (pullback W φ hφ).toAEEqFun =
      W.toAEEqFun.compMeasurePreserving (Prod.map φ φ) (measurePreserving_prodMap_self hφ) :=
  rfl
theorem pullback_ae (W : SymmKernel β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    ∀ᵐ p ∂(μ.prod μ), (pullback W φ hφ).toAEEqFun p = W.toAEEqFun (φ p.1, φ p.2) := by
  have h := AEEqFun.coeFn_compMeasurePreserving W.toAEEqFun (measurePreserving_prodMap_self hφ)
  filter_upwards [h] with p hp
  simp only [pullback_toAEEqFun, Function.comp_apply] at hp ⊢
  exact hp
end SymmKernel
namespace Graphon
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
noncomputable def pullback (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    Graphon α μ where
  toSymmKernel := W.toSymmKernel.pullback φ hφ
  ae_mem_Icc := by
    have h_coeFn := AEEqFun.coeFn_compMeasurePreserving W.toAEEqFun
        (SymmKernel.measurePreserving_prodMap_self hφ)
    have hqmp : QuasiMeasurePreserving (Prod.map φ φ) (μ.prod μ) (ν.prod ν) :=
      (SymmKernel.measurePreserving_prodMap_self hφ).quasiMeasurePreserving
    have h_W_Icc := hqmp.ae W.ae_mem_Icc
    filter_upwards [h_coeFn, h_W_Icc] with p hp hW
    simp only [Function.comp_apply] at hp
    simp only [SymmKernel.pullback_toAEEqFun]
    rw [hp]
    exact hW
theorem pullback_toAEEqFun (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    (pullback W φ hφ).toAEEqFun =
      W.toAEEqFun.compMeasurePreserving (Prod.map φ φ) (SymmKernel.measurePreserving_prodMap_self hφ) :=
  rfl
theorem pullback_ae (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    ∀ᵐ p ∂(μ.prod μ), (pullback W φ hφ).toAEEqFun p = W.toAEEqFun (φ p.1, φ p.2) :=
  W.toSymmKernel.pullback_ae φ hφ
@[simp]
theorem pullback_id (W : Graphon α μ) : pullback W id (MeasurePreserving.id μ) = W := by
  have h := AEEqFun.coeFn_compMeasurePreserving W.toAEEqFun
      (SymmKernel.measurePreserving_prodMap_self (MeasurePreserving.id μ))
  have h' : ∀ᵐ p ∂(μ.prod μ), (pullback W id (MeasurePreserving.id μ)).toAEEqFun p =
      W.toAEEqFun p := by
    filter_upwards [h] with p hp
    simp only [pullback_toAEEqFun, Function.comp_apply] at hp ⊢
    exact hp
  apply Graphon.ext
  apply SymmKernel.ext
  exact AEEqFun.ext h'
theorem pullback_pullback {γ : Type*} [MeasurableSpace γ] {τ : Measure γ}
    [IsProbabilityMeasure τ]
    (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν)
    (ψ : γ → α) (hψ : MeasurePreserving ψ τ μ) :
    pullback (pullback W φ hφ) ψ hψ = pullback W (φ ∘ ψ) (hφ.comp hψ) := by
  have h1 := pullback_ae W φ hφ
  have h2 := pullback_ae (pullback W φ hφ) ψ hψ
  have h3 := pullback_ae W (φ ∘ ψ) (hφ.comp hψ)
  have h1' : ∀ᵐ p ∂(τ.prod τ), (pullback W φ hφ).toAEEqFun (ψ p.1, ψ p.2) =
      W.toAEEqFun (φ (ψ p.1), φ (ψ p.2)) := by
    have hqmp : QuasiMeasurePreserving (Prod.map ψ ψ) (τ.prod τ) (μ.prod μ) :=
      (SymmKernel.measurePreserving_prodMap_self hψ).quasiMeasurePreserving
    exact hqmp.ae h1
  have h_eq : ∀ᵐ p ∂(τ.prod τ),
      (pullback (pullback W φ hφ) ψ hψ).toAEEqFun p = (pullback W (φ ∘ ψ) (hφ.comp hψ)).toAEEqFun p := by
    filter_upwards [h2, h3, h1'] with p hp2 hp3 hp1'
    rw [hp2, hp1']
    simp only [Function.comp_apply] at hp3 ⊢
    rw [← hp3]
  apply Graphon.ext
  apply SymmKernel.ext
  exact AEEqFun.ext h_eq
theorem pullback_congr_ae (W : Graphon α μ) {f g : α → α}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (h : f =ᶠ[ae μ] g) : pullback W f hf = pullback W g hg := by
  apply Graphon.ext; apply SymmKernel.ext; apply AEEqFun.ext
  have h1 := pullback_ae W f hf
  have h2 := pullback_ae W g hg
  have h_prod_ae : ∀ᵐ p ∂(μ.prod μ), (f p.1, f p.2) = (g p.1, g p.2) := by
    have h_fst : ∀ᵐ p ∂(μ.prod μ), f p.1 = g p.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h
    have h_snd : ∀ᵐ p ∂(μ.prod μ), f p.2 = g p.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h
    filter_upwards [h_fst, h_snd] with p hp1 hp2
    exact Prod.ext hp1 hp2
  filter_upwards [h1, h2, h_prod_ae] with p hp1 hp2 hp_eq
  rw [hp1, hp2, hp_eq]
def WeakIso (U : Graphon α μ) (W : Graphon β ν) : Prop :=
  ∃ (φ : α → β) (hφ : MeasurePreserving φ μ ν), U = pullback W φ hφ
theorem WeakIso.refl (W : Graphon α μ) : WeakIso W W :=
  ⟨id, MeasurePreserving.id μ, (pullback_id W).symm⟩
theorem WeakIso.pullback {U : Graphon α μ} {W : Graphon β ν}
    {γ : Type*} [MeasurableSpace γ] {τ : Measure γ} [IsProbabilityMeasure τ]
    (h : WeakIso U W) (ψ : γ → α) (hψ : MeasurePreserving ψ τ μ) :
    WeakIso (pullback U ψ hψ) W := by
  obtain ⟨φ, hφ, hU⟩ := h
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  rw [hU]
  exact pullback_pullback W φ hφ ψ hψ
section HomDensityPullback
variable {V : Type*} [Fintype V] [DecidableEq V]
def piMap (φ : α → β) : (V → α) → (V → β) := fun x v => φ (x v)
theorem measurable_piMap {φ : α → β} (hφ : Measurable φ) : Measurable (piMap φ : (V → α) → V → β) :=
  Measurable.of_eval (fun v => hφ.comp (measurable_pi_apply v))
theorem measurePreserving_piMap {φ : α → β} (hφ : MeasurePreserving φ μ ν) :
    MeasurePreserving (piMap φ : (V → α) → V → β)
      (Measure.pi (fun _ : V => μ)) (Measure.pi (fun _ : V => ν)) :=
  measurePreserving_pi _ _ (fun _ => hφ)
def piMapEquiv (φ : α ≃ᵐ β) : (V → α) ≃ᵐ (V → β) :=
  MeasurableEquiv.piCongrRight (fun _ => φ)
theorem homDensityIntegrand_pullback_ae (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
      homDensityIntegrand F (pullback W φ hφ) x = homDensityIntegrand F W (piMap φ x) := by
  have h_pullback := pullback_ae W φ hφ
  have h_edges : ∀ e ∈ F.edgeFinset,
      ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
        (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
          W.toAEEqFun (φ (x (Quot.out e).1), φ (x (Quot.out e).2)) := by
    intro e he
    have hne := edge_out_ne (SimpleGraph.mem_edgeFinset.mp he)
    have h_pair : Measurable (fun x : V → α => (x (Quot.out e).1, x (Quot.out e).2)) :=
      Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _)
    have h_indep : ProbabilityTheory.iIndepFun (fun i (x : V → α) => x i)
        (Measure.pi (fun _ : V => μ)) :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have h_indep_pair := h_indep.indepFun hne
    have h_map : Measure.map (fun x => (x (Quot.out e).1, x (Quot.out e).2))
        (Measure.pi (fun _ : V => μ)) =
        (Measure.map (fun x => x (Quot.out e).1) (Measure.pi (fun _ : V => μ))).prod
        (Measure.map (fun x => x (Quot.out e).2) (Measure.pi (fun _ : V => μ))) := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable] at h_indep_pair
      exact h_indep_pair
    have h_marg₁ : Measure.map (fun x => x (Quot.out e).1) (Measure.pi (fun _ : V => μ)) = μ :=
      (MeasureTheory.measurePreserving_eval (fun _ : V => μ) (Quot.out e).1).map_eq
    have h_marg₂ : Measure.map (fun x => x (Quot.out e).2) (Measure.pi (fun _ : V => μ)) = μ :=
      (MeasureTheory.measurePreserving_eval (fun _ : V => μ) (Quot.out e).2).map_eq
    have h_map_eq : Measure.map (fun x => (x (Quot.out e).1, x (Quot.out e).2))
        (Measure.pi (fun _ : V => μ)) = μ.prod μ := by
      rw [h_map, h_marg₁, h_marg₂]
    have hqmp : QuasiMeasurePreserving (fun x : V → α => (x (Quot.out e).1, x (Quot.out e).2))
        (Measure.pi (fun _ : V => μ)) (μ.prod μ) := by
      constructor
      · exact h_pair.aemeasurable
      · rw [h_map_eq]
    exact hqmp.ae h_pullback
  have h_all : ∀ᵐ x ∂Measure.pi (fun _ : V => μ),
      ∀ e ∈ F.edgeFinset, (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
          W.toAEEqFun (φ (x (Quot.out e).1), φ (x (Quot.out e).2)) := by
    have aux : ∀ (s : Finset (Sym2 V)),
        (∀ e ∈ s, ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
            W.toAEEqFun (φ (x (Quot.out e).1), φ (x (Quot.out e).2))) →
        ∀ᵐ (x : V → α) ∂Measure.pi fun _ => μ,
          ∀ e ∈ s, (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2) =
            W.toAEEqFun (φ (x (Quot.out e).1), φ (x (Quot.out e).2)) := by
      intro s
      refine Finset.induction_on s ?empty ?insert
      case empty => simp
      case insert =>
        intro a s' _ ih hs
        simp only [Finset.mem_insert, forall_eq_or_imp] at hs ⊢
        filter_upwards [hs.1, ih hs.2] with x hx1 hx2
        exact ⟨hx1, hx2⟩
    exact aux F.edgeFinset h_edges
  filter_upwards [h_all] with x hx
  unfold homDensityIntegrand piMap
  apply Finset.prod_congr rfl
  intro e he
  exact hx e he
theorem homDensity_pullback (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon β ν) (φ : α ≃ᵐ β) (hφ : MeasurePreserving φ μ ν) :
    homDensity F (pullback W φ hφ) = homDensity F W := by
  unfold homDensity
  have h_mp' : MeasurePreserving (piMapEquiv (V := V) φ)
      (Measure.pi (fun _ : V => μ)) (Measure.pi (fun _ : V => ν)) :=
    measurePreserving_pi _ _ (fun _ => hφ)
  calc ∫ x, ∏ e ∈ F.edgeFinset, (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)
        ∂Measure.pi (fun _ => μ)
      = ∫ x, homDensityIntegrand F (pullback W φ hφ) x ∂Measure.pi (fun _ => μ) := by rfl
    _ = ∫ x, homDensityIntegrand F W (piMap (V := V) φ x) ∂Measure.pi (fun _ => μ) := by
        apply integral_congr_ae
        exact homDensityIntegrand_pullback_ae F W φ hφ
    _ = ∫ x, homDensityIntegrand F W ((piMapEquiv (V := V) φ) x) ∂Measure.pi (fun _ => μ) := by rfl
    _ = ∫ y, homDensityIntegrand F W y ∂Measure.pi (fun _ => ν) := by
        exact h_mp'.integral_comp' _
    _ = ∫ y, ∏ e ∈ F.edgeFinset, W.toAEEqFun (y (Quot.out e).1, y (Quot.out e).2)
        ∂Measure.pi (fun _ => ν) := by rfl
theorem homDensity_pullback_mp (F : SimpleGraph V) [DecidableRel F.Adj]
    (W : Graphon β ν) (φ : α → β) (hφ : MeasurePreserving φ μ ν) :
    homDensity F (pullback W φ hφ) = homDensity F W := by
  unfold homDensity
  have h_mp' : MeasurePreserving (piMap φ : (V → α) → V → β)
      (Measure.pi (fun _ : V => μ)) (Measure.pi (fun _ : V => ν)) :=
    measurePreserving_piMap hφ
  have h_aem : AEMeasurable (homDensityIntegrand F W) (Measure.pi (fun _ => ν)) :=
    homDensityIntegrand_aemeasurable F W
  have h_aesm : AEStronglyMeasurable (homDensityIntegrand F W)
      (Measure.map (piMap φ) (Measure.pi (fun _ => μ))) := by
    rw [h_mp'.map_eq]
    exact h_aem.aestronglyMeasurable
  calc ∫ x, ∏ e ∈ F.edgeFinset, (pullback W φ hφ).toAEEqFun (x (Quot.out e).1, x (Quot.out e).2)
        ∂Measure.pi (fun _ => μ)
      = ∫ x, homDensityIntegrand F (pullback W φ hφ) x ∂Measure.pi (fun _ => μ) := by rfl
    _ = ∫ x, homDensityIntegrand F W (piMap (V := V) φ x) ∂Measure.pi (fun _ => μ) := by
        apply integral_congr_ae
        exact homDensityIntegrand_pullback_ae F W φ hφ
    _ = ∫ y, homDensityIntegrand F W y ∂(Measure.map (piMap φ) (Measure.pi (fun _ => μ))) := by
        rw [integral_map (measurable_piMap hφ.measurable).aemeasurable h_aesm]
    _ = ∫ y, homDensityIntegrand F W y ∂Measure.pi (fun _ => ν) := by
        rw [h_mp'.map_eq]
    _ = ∫ y, ∏ e ∈ F.edgeFinset, W.toAEEqFun (y (Quot.out e).1, y (Quot.out e).2)
        ∂Measure.pi (fun _ => ν) := by rfl
theorem homDensity_weakIso (F : SimpleGraph V) [DecidableRel F.Adj]
    {U : Graphon α μ} {W : Graphon β ν}
    (φ : α ≃ᵐ β) (hφ : MeasurePreserving φ μ ν) (h : U = pullback W φ hφ) :
    homDensity F U = homDensity F W := by
  rw [h]
  exact homDensity_pullback F W φ hφ
end HomDensityPullback
end Graphon
end
-- MeasureIso
section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
namespace Graphon.MeasureIso
theorem continuous_cdf_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  have hleft : ∀ x, leftLim (cdf ν) x = cdf ν x := by
    intro x
    have hsing : (cdf ν).measure {x} = 0 := by rw [measure_cdf]; exact measure_singleton x
    rw [StieltjesFunction.measure_singleton] at hsing
    have hle : leftLim (cdf ν) x ≤ cdf ν x := (cdf ν).mono.leftLim_le le_rfl
    have hz : cdf ν x - leftLim (cdf ν) x ≤ 0 := ENNReal.ofReal_eq_zero.mp hsing
    exact le_antisymm hle (by linarith)
  rw [continuous_iff_continuousAt]
  intro x
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, hleft x,
    ((cdf ν).right_continuous x).rightLim_eq]
private lemma cdf_sublevel_measure (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (y : ℝ) (hy1 : y < 1) :
    ν {x | cdf ν x ≤ y} = ENNReal.ofReal y := by
  set S : Set ℝ := {x | cdf ν x ≤ y} with hS
  have hScl : IsClosed S := isClosed_Iic.preimage (continuous_cdf_of_noAtoms ν)
  have hevt : ∀ᶠ x in atTop, y < cdf ν x :=
    (tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hy1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hevt
  have hSbdd : BddAbove S := by
    refine ⟨M, fun x hx => ?_⟩
    by_contra hxM
    exact absurd (hM x (le_of_lt (not_le.mp hxM))) (not_lt.2 hx)
  by_cases hSne : S.Nonempty
  · set q := sSup S with hq
    have hq_mem : q ∈ S := hScl.csSup_mem hSne hSbdd
    have hSeq : S = Iic q := by
      ext x
      constructor
      · intro hx; exact le_csSup hSbdd hx
      · intro hx
        exact le_trans ((cdf ν).mono hx) hq_mem
    have hcdfq : cdf ν q = y := by
      refine le_antisymm hq_mem ?_
      have htend : Tendsto (cdf ν) (𝓝[>] q) (𝓝 (cdf ν q)) :=
        ((continuous_cdf_of_noAtoms ν).tendsto q).mono_left nhdsWithin_le_nhds
      have hevt2 : ∀ᶠ x in 𝓝[>] q, y ≤ cdf ν x := by
        refine Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => ?_)
        have : x ∉ S := fun hxS => absurd (le_csSup hSbdd hxS) (not_le.2 hx)
        exact le_of_lt (not_le.mp this)
      exact ge_of_tendsto htend hevt2
    rw [hSeq, ← ofReal_cdf ν q, hcdfq]
  · rw [not_nonempty_iff_eq_empty] at hSne
    have hyle : y ≤ 0 := by
      have hfor : ∀ᶠ x in atBot, y ≤ cdf ν x := by
        refine Filter.Eventually.of_forall (fun x => ?_)
        have : x ∉ S := by rw [hSne]; simp
        exact le_of_lt (not_le.mp this)
      exact ge_of_tendsto (tendsto_cdf_atBot ν) hfor
    have hνS : ν S = 0 := by rw [hSne]; exact measure_empty
    rw [ENNReal.ofReal_eq_zero.mpr hyle]
    exact hνS
theorem cdf_map_eq_volume_restrict (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Measure.map (cdf ν) ν = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (cdf ν) := (cdf ν).mono.measurable
  haveI : IsProbabilityMeasure (Measure.map (cdf ν) ν) :=
    inferInstance
  refine Measure.ext_of_Iic _ _ (fun y => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge y 1 with hy1 | hy1
  ·
    have hrset : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 y := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨hxy, hx0, _⟩; exact ⟨hx0, hxy⟩
      · rintro ⟨hx0, hxy⟩; exact ⟨hxy, hx0, le_of_lt (lt_of_le_of_lt hxy hy1)⟩
    rw [hrset, Real.volume_Icc, sub_zero]
    exact cdf_sublevel_measure ν y hy1
  ·
    have hset : cdf ν ⁻¹' Iic y = univ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact le_trans (cdf_le_one ν x) hy1
    have hrset : Iic y ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, and_iff_right_iff_imp]
      rintro ⟨_, hx1⟩; exact le_trans hx1 hy1
    rw [hset, hrset, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
noncomputable def cdfQuantile (ν : Measure ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ cdf ν x}
variable {ν : Measure ℝ}
private lemma setOf_cdf_ge_isClosed (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) : IsClosed {x | u ≤ cdf ν x} := by
  have hpre : {x : ℝ | u ≤ cdf ν x} = cdf ν ⁻¹' Ici u := by ext x; simp [mem_Ici]
  rw [hpre]
  exact isClosed_Ici.preimage (continuous_cdf_of_noAtoms ν)
private lemma setOf_cdf_ge_nonempty (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu1 : u < 1) : {x | u ≤ cdf ν x}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop ν).eventually (eventually_gt_nhds hu1)).exists
  exact ⟨x, le_of_lt hx⟩
private lemma setOf_cdf_ge_bddBelow (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu0 : 0 < u) : BddBelow {x | u ≤ cdf ν x} := by
  obtain ⟨M, hM⟩ :=
    eventually_atBot.mp ((tendsto_cdf_atBot ν).eventually (eventually_lt_nhds hu0))
  refine ⟨M, fun x hx => ?_⟩
  by_contra hxM
  exact absurd hx (not_le.mpr (hM x (le_of_lt (not_le.mp hxM))))
private lemma le_cdf_cdfQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : u ≤ cdf ν (cdfQuantile ν u) :=
  (setOf_cdf_ge_isClosed ν u).csInf_mem (setOf_cdf_ge_nonempty ν u hu1)
    (setOf_cdf_ge_bddBelow ν u hu0)
private lemma cdfQuantile_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u x : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : cdfQuantile ν u ≤ x ↔ u ≤ cdf ν x := by
  constructor
  · intro h
    exact le_trans (le_cdf_cdfQuantile ν u hu0 hu1) ((cdf ν).mono h)
  · intro h
    exact csInf_le (setOf_cdf_ge_bddBelow ν u hu0) h
private lemma cdfQuantile_of_nonpos (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu : u ≤ 0) : cdfQuantile ν u = 0 := by
  have huniv : {x : ℝ | u ≤ cdf ν x} = univ := by
    ext x; simp only [mem_setOf_eq, mem_univ, iff_true]
    exact le_trans hu (cdf_nonneg ν x)
  show sInf {x | u ≤ cdf ν x} = 0
  rw [huniv, Real.sInf_univ]
private lemma cdfQuantile_of_gt_one (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu : 1 < u) : cdfQuantile ν u = 0 := by
  have hempty : {x : ℝ | u ≤ cdf ν x} = ∅ := by
    ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt (cdf_le_one ν x) hu
  show sInf {x | u ≤ cdf ν x} = 0
  rw [hempty, Real.sInf_empty]
private lemma cdf_cdfQuantile_of_mem_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : cdf ν (cdfQuantile ν u) = u := by
  refine le_antisymm ?_ (le_cdf_cdfQuantile ν u hu0 hu1)
  have htend : Tendsto (cdf ν) (𝓝[<] (cdfQuantile ν u)) (𝓝 (cdf ν (cdfQuantile ν u))) :=
    ((continuous_cdf_of_noAtoms ν).tendsto _).mono_left nhdsWithin_le_nhds
  have hevt : ∀ᶠ x in 𝓝[<] (cdfQuantile ν u), cdf ν x ≤ u := by
    refine eventually_of_mem self_mem_nhdsWithin (fun x hx => ?_)
    have hxlt : x < cdfQuantile ν u := hx
    have hxA : ¬ u ≤ cdf ν x := fun hmem =>
      absurd (csInf_le (setOf_cdf_ge_bddBelow ν u hu0) hmem) (not_le.mpr hxlt)
    exact le_of_lt (not_le.mp hxA)
  exact le_of_tendsto htend hevt
theorem measurable_cdfQuantile (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Measurable (cdfQuantile ν) := by
  apply measurable_of_Iic
  intro c
  have hconst : ∀ P : Prop, MeasurableSet {_u : ℝ | P} := by
    intro P
    rcases Classical.em P with hP | hP
    · rw [show {_u : ℝ | P} = univ from by ext; simp [hP]]; exact MeasurableSet.univ
    · rw [show {_u : ℝ | P} = ∅ from by ext; simp [hP]]; exact MeasurableSet.empty
  have hset : cdfQuantile ν ⁻¹' Iic c
      = ((Iic 0 ∪ Ioi 1) ∩ {_u : ℝ | (0 : ℝ) ≤ c})
        ∪ (Ioo 0 1 ∩ Iic (cdf ν c))
        ∪ ({(1 : ℝ)} ∩ {_u : ℝ | cdfQuantile ν 1 ≤ c}) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ioo, mem_Ioi,
      mem_singleton_iff, mem_setOf_eq]
    rcases le_or_gt u 0 with h | h0
    · rw [cdfQuantile_of_nonpos ν u h]
      constructor
      · intro hc; exact Or.inl (Or.inl ⟨Or.inl h, hc⟩)
      · rintro ((⟨_, hc⟩ | ⟨⟨hu0, _⟩, _⟩) | ⟨he, _⟩)
        · exact hc
        · linarith
        · linarith
    · rcases lt_trichotomy u 1 with hu1 | heq | hgt
      · rw [cdfQuantile_le_iff ν u c h0 hu1]
        constructor
        · intro hc; exact Or.inl (Or.inr ⟨⟨h0, hu1⟩, hc⟩)
        · rintro ((⟨h' | h', _⟩ | ⟨_, hc⟩) | ⟨he, _⟩)
          · linarith
          · linarith
          · exact hc
          · linarith
      · subst heq
        constructor
        · intro hc; exact Or.inr ⟨rfl, hc⟩
        · rintro ((⟨h' | h', _⟩ | ⟨⟨_, h'⟩, _⟩) | ⟨_, hc⟩)
          · linarith
          · linarith
          · linarith
          · exact hc
      · rw [cdfQuantile_of_gt_one ν u hgt]
        constructor
        · intro hc; exact Or.inl (Or.inl ⟨Or.inr hgt, hc⟩)
        · rintro ((⟨_, hc⟩ | ⟨⟨_, h'⟩, _⟩) | ⟨he, _⟩)
          · exact hc
          · linarith
          · linarith
  rw [hset]
  exact (((measurableSet_Iic.union measurableSet_Ioi).inter (hconst _)).union
    (measurableSet_Ioo.inter measurableSet_Iic)).union
    (measurableSet_singleton 1 |>.inter (hconst _))
private lemma ae_not_mem_zero_one :
    ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({0, 1} : Set ℝ) := by
  rw [ae_iff]
  simp only [not_not, setOf_mem_eq]
  exact ((Set.countable_singleton (1 : ℝ)).insert 0).measure_zero volume
theorem cdf_cdfQuantile_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (fun u => cdf ν (cdfQuantile ν u)) =ᵐ[volume.restrict (Set.Icc 0 1)] id := by
  refine (ae_restrict_iff' measurableSet_Icc).mpr ?_
  filter_upwards [ae_not_mem_zero_one] with u hu huIcc
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  have hu1 : u ≠ 1 := fun h => hu (by simp [h])
  have h0 : 0 < u := lt_of_le_of_ne huIcc.1 (Ne.symm hu0)
  have h1 : u < 1 := lt_of_le_of_ne huIcc.2 hu1
  exact cdf_cdfQuantile_of_mem_Ioo ν u h0 h1
theorem map_cdfQuantile_volume_restrict (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Measure.map (cdfQuantile ν) (volume.restrict (Set.Icc (0 : ℝ) 1)) = ν := by
  have hmeas : Measurable (cdfQuantile ν) := measurable_cdfQuantile ν
  haveI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    simp [Real.volume_Icc]
  haveI : IsProbabilityMeasure (Measure.map (cdfQuantile ν) (volume.restrict (Set.Icc (0 : ℝ) 1)))
      := inferInstance
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply (hmeas measurableSet_Iic)]
  have hae : (((cdfQuantile ν ⁻¹' Iic t) ∩ Icc (0 : ℝ) 1 : Set ℝ)) =ᵐ[volume]
      (Ioc (0 : ℝ) (cdf ν t) : Set ℝ) := by
    rw [eventuallyEq_set]
    filter_upwards [ae_not_mem_zero_one] with u hu
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_Ioc]
    have hu0 : u ≠ 0 := fun h => hu (by simp [h])
    have hu1 : u ≠ 1 := fun h => hu (by simp [h])
    rcases lt_trichotomy u 0 with hlt | heq | hgt
    · constructor
      · rintro ⟨_, h0, _⟩; linarith
      · rintro ⟨h0, _⟩; linarith
    · exact absurd heq hu0
    · rcases lt_trichotomy u 1 with h1 | h1 | h1
      · rw [cdfQuantile_le_iff ν u t hgt h1]
        constructor
        · rintro ⟨hut, _, _⟩; exact ⟨hgt, hut⟩
        · rintro ⟨_, hut⟩; exact ⟨hut, le_of_lt hgt, le_of_lt h1⟩
      · exact absurd h1 hu1
      · constructor
        · rintro ⟨_, _, hle1⟩; linarith
        · rintro ⟨_, hut⟩
          exact absurd (le_trans hut (cdf_le_one ν t)) (by linarith)
  rw [measure_congr hae, Real.volume_Ioc, sub_zero, ← ofReal_cdf ν t]
theorem cdfQuantile_cdf_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (fun x => cdfQuantile ν (cdf ν x)) =ᵐ[ν] id := by
  have hmeasQ : Measurable (cdfQuantile ν) := measurable_cdfQuantile ν
  have hmeasCdf : Measurable (cdf ν) := (cdf ν).mono.measurable
  have hpos : ∀ᵐ x ∂ν, 0 < cdf ν x := by
    have h0 : ν {x | cdf ν x ≤ 0} = 0 := by
      have := cdf_sublevel_measure ν 0 (by norm_num)
      simpa using this
    rw [ae_iff]; simp only [not_lt]; exact h0
  have hle : ∀ᵐ x ∂ν, cdfQuantile ν (cdf ν x) ≤ x := by
    filter_upwards [hpos] with x hx
    exact csInf_le (setOf_cdf_ge_bddBelow ν (cdf ν x) hx) (le_refl (cdf ν x))
  have hmap : Measure.map (fun x => cdfQuantile ν (cdf ν x)) ν = ν := by
    rw [show (fun x => cdfQuantile ν (cdf ν x)) = cdfQuantile ν ∘ cdf ν from rfl,
      ← Measure.map_map hmeasQ hmeasCdf, cdf_map_eq_volume_restrict ν,
      map_cdfQuantile_volume_restrict ν]
  have habs : ∀ y : ℝ, ‖Real.arctan y‖ ≤ Real.pi / 2 := fun y => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_of_lt (Real.neg_pi_div_two_lt_arctan y), le_of_lt (Real.arctan_lt_pi_div_two y)⟩
  have hIg : Integrable (fun x => Real.arctan (cdfQuantile ν (cdf ν x))) ν :=
    Integrable.of_bound
      ((Real.continuous_arctan.measurable.comp (hmeasQ.comp hmeasCdf)).aestronglyMeasurable)
      (Real.pi / 2) (Filter.Eventually.of_forall (fun x => habs _))
  have hIid : Integrable (fun x => Real.arctan x) ν :=
    Integrable.of_bound Real.continuous_arctan.aestronglyMeasurable (Real.pi / 2)
      (Filter.Eventually.of_forall (fun x => habs x))
  have hInt : ∫ x, Real.arctan (cdfQuantile ν (cdf ν x)) ∂ν = ∫ x, Real.arctan x ∂ν := by
    have hm := integral_map (μ := ν) (φ := fun x => cdfQuantile ν (cdf ν x))
      (f := Real.arctan) (hmeasQ.comp hmeasCdf).aemeasurable
      Real.continuous_arctan.aestronglyMeasurable
    rw [hmap] at hm
    rw [← hm]
  have hmono : ∀ᵐ x ∂ν,
      Real.arctan (cdfQuantile ν (cdf ν x)) ≤ Real.arctan x := by
    filter_upwards [hle] with x hx
    exact Real.arctan_strictMono.monotone hx
  have hnonneg : 0 ≤ᵐ[ν] (fun x => Real.arctan x - Real.arctan (cdfQuantile ν (cdf ν x))) := by
    filter_upwards [hmono] with x hx
    simp only [Pi.zero_apply]; linarith
  have hzero : ∫ x, (Real.arctan x - Real.arctan (cdfQuantile ν (cdf ν x))) ∂ν = 0 := by
    rw [integral_sub hIid hIg, hInt, sub_self]
  have hvanish := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hIid.sub hIg)).mp hzero
  filter_upwards [hvanish] with x hx
  have heq : Real.arctan (cdfQuantile ν (cdf ν x)) = Real.arctan x := by
    simp only [Pi.zero_apply] at hx; linarith
  exact Real.arctan_injective heq
structure Mod0MeasureIso (α β : Type*) [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) where
  toFun : α → β
  invFun : β → α
  measurable_toFun : Measurable toFun
  measurable_invFun : Measurable invFun
  map_toFun : Measure.map toFun μ = ν
  map_invFun : Measure.map invFun ν = μ
  left_inv_ae : (fun x => invFun (toFun x)) =ᵐ[μ] id
  right_inv_ae : (fun y => toFun (invFun y)) =ᵐ[ν] id
def Mod0MeasureIso.trans {α β γ} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    (e : Mod0MeasureIso α β μ ν) (f : Mod0MeasureIso β γ ν ξ) : Mod0MeasureIso α γ μ ξ where
  toFun := f.toFun ∘ e.toFun
  invFun := e.invFun ∘ f.invFun
  measurable_toFun := f.measurable_toFun.comp e.measurable_toFun
  measurable_invFun := e.measurable_invFun.comp f.measurable_invFun
  map_toFun := by
    rw [← Measure.map_map f.measurable_toFun e.measurable_toFun, e.map_toFun, f.map_toFun]
  map_invFun := by
    rw [← Measure.map_map e.measurable_invFun f.measurable_invFun, f.map_invFun, e.map_invFun]
  left_inv_ae := by
    have hqmp : QuasiMeasurePreserving e.toFun μ ν := by
      refine ⟨e.measurable_toFun.aemeasurable, ?_⟩
      rw [e.map_toFun]
    have h1 := hqmp.ae_eq f.left_inv_ae
    filter_upwards [h1, e.left_inv_ae] with x hx1 hx2
    simp only [Function.comp_apply, id_eq] at hx1 hx2 ⊢
    rw [hx1]; exact hx2
  right_inv_ae := by
    have hqmp : QuasiMeasurePreserving f.invFun ξ ν := by
      refine ⟨f.measurable_invFun.aemeasurable, ?_⟩
      rw [f.map_invFun]
    have h2 := hqmp.ae_eq e.right_inv_ae
    filter_upwards [h2, f.right_inv_ae] with y hy1 hy2
    simp only [Function.comp_apply, id_eq] at hy1 hy2 ⊢
    rw [hy1]; exact hy2
noncomputable def realMod0MeasureIso (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Mod0MeasureIso ℝ ℝ ν (volume.restrict (Set.Icc 0 1)) where
  toFun := cdf ν
  invFun := cdfQuantile ν
  measurable_toFun := (cdf ν).mono.measurable
  measurable_invFun := measurable_cdfQuantile ν
  map_toFun := cdf_map_eq_volume_restrict ν
  map_invFun := map_cdfQuantile_volume_restrict ν
  left_inv_ae := cdfQuantile_cdf_ae ν
  right_inv_ae := cdf_cdfQuantile_ae ν
private lemma noAtoms_map_of_injective {α β} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [NullSingletonClass μ] {f : α → β} (hf : MeasurableEmbedding f) :
    NullSingletonClass (Measure.map f μ) := by
  refine ⟨fun y => ?_⟩
  rw [hf.map_apply]
  have hsub : (f ⁻¹' {y}).Subsingleton := by
    intro a ha b hb
    simp only [mem_preimage, mem_singleton_iff] at ha hb
    exact hf.injective (ha.trans hb.symm)
  exact hsub.measure_zero μ
noncomputable def embeddingRealMod0MeasureIso (α) [MeasurableSpace α] [StandardBorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [Nonempty α] :
    Mod0MeasureIso α ℝ μ (Measure.map (embeddingReal α) μ) :=
  let he := measurableEmbedding_embeddingReal α
  { toFun := embeddingReal α
    invFun := he.invFun
    measurable_toFun := he.measurable
    measurable_invFun := he.measurable_invFun
    map_toFun := rfl
    map_invFun := by
      rw [Measure.map_map he.measurable_invFun he.measurable]
      have : he.invFun ∘ embeddingReal α = id := funext he.leftInverse_invFun
      rw [this, Measure.map_id]
    left_inv_ae := ae_of_all _ he.leftInverse_invFun
    right_inv_ae := by
      haveI : IsProbabilityMeasure (Measure.map (embeddingReal α) μ) :=
        inferInstance
      have hrange : Measure.map (embeddingReal α) μ (range (embeddingReal α))ᶜ = 0 := by
        have h1 : Measure.map (embeddingReal α) μ (range (embeddingReal α)) = 1 := by
          rw [he.map_apply, preimage_range, measure_univ]
        rw [measure_compl he.measurableSet_range (measure_ne_top _ _), h1, measure_univ,
          tsub_self]
      have hmem : ∀ᵐ y ∂(Measure.map (embeddingReal α) μ), y ∈ range (embeddingReal α) := by
        rw [ae_iff]; exact hrange
      filter_upwards [hmem] with y hy
      obtain ⟨x, rfl⟩ := hy
      simp only [id_eq]
      rw [he.leftInverse_invFun x] }
theorem atomless_standardBorel_mod0MeasureIso_unitInterval (α) [MeasurableSpace α]
    [StandardBorelSpace α] (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Nonempty (Mod0MeasureIso α ℝ μ (volume.restrict (Set.Icc 0 1))) := by
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : (μ Set.univ) = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  haveI : IsProbabilityMeasure (Measure.map (embeddingReal α) μ) :=
    inferInstance
  haveI : NullSingletonClass (Measure.map (embeddingReal α) μ) :=
    noAtoms_map_of_injective (measurableEmbedding_embeddingReal α)
  exact ⟨(embeddingRealMod0MeasureIso α μ).trans
    (realMod0MeasureIso (Measure.map (embeddingReal α) μ))⟩
theorem Mod0MeasureIso.toMeasurableEquiv_of_null_reservoirs
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : Mod0MeasureIso α β μ ν)
    (A₀ : Set α) (hA₀ : MeasurableSet A₀) (hA₀0 : μ A₀ = 0) (hA₀c : ¬ A₀.Countable)
    (B₀ : Set β) (hB₀ : MeasurableSet B₀) (hB₀0 : ν B₀ = 0) (hB₀c : ¬ B₀.Countable) :
    ∃ φ : α ≃ᵐ β, MeasurePreserving φ μ ν ∧ φ =ᵐ[μ] e.toFun ∧ φ.symm =ᵐ[ν] e.invFun := by
  classical
  set Gα : Set α := {x | e.invFun (e.toFun x) = x} with hGαdef
  set Gβ : Set β := {y | e.toFun (e.invFun y) = y} with hGβdef
  have hGαmeas : MeasurableSet Gα :=
    measurableSet_eq_fun (e.measurable_invFun.comp e.measurable_toFun) measurable_id
  have hGβmeas : MeasurableSet Gβ :=
    measurableSet_eq_fun (e.measurable_toFun.comp e.measurable_invFun) measurable_id
  set S : Set α := (Gα ∩ e.toFun ⁻¹' Gβ) \ (A₀ ∪ e.toFun ⁻¹' B₀) with hSdef
  have hSmeas : MeasurableSet S :=
    (hGαmeas.inter (hGβmeas.preimage e.measurable_toFun)).diff
      (hA₀.union (hB₀.preimage e.measurable_toFun))
  set T : Set β := e.toFun '' S with hTdef
  have hSGα : ∀ x ∈ S, e.invFun (e.toFun x) = x := fun x hx => hx.1.1
  have hSinj : Set.InjOn e.toFun S := by
    intro a ha b hb hab
    have h := congrArg e.invFun hab
    rwa [hSGα a ha, hSGα b hb] at h
  have hTGβ : ∀ y ∈ T, e.toFun (e.invFun y) = y := by
    rintro y ⟨x, hxS, rfl⟩; exact hxS.1.2
  have hinvS : ∀ y ∈ T, e.invFun y ∈ S := by
    rintro y ⟨x, hxS, rfl⟩; rw [hSGα x hxS]; exact hxS
  haveI : StandardBorelSpace ↥S := hSmeas.standardBorel
  have hgSmeas : Measurable (fun x : ↥S => e.toFun x.1) :=
    e.measurable_toFun.comp measurable_subtype_coe
  have hgSinj : Function.Injective (fun x : ↥S => e.toFun x.1) := fun a b hab =>
    Subtype.ext (hSinj a.2 b.2 hab)
  have hgSemb : MeasurableEmbedding (fun x : ↥S => e.toFun x.1) :=
    hgSmeas.measurableEmbedding hgSinj
  have hTrange : T = Set.range (fun x : ↥S => e.toFun x.1) := by
    ext y; constructor
    · rintro ⟨x, hxS, rfl⟩; exact ⟨⟨x, hxS⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  have hTmeas : MeasurableSet T := by rw [hTrange]; exact hgSemb.measurableSet_range
  have hGαnull : μ Gαᶜ = 0 := ae_iff.mp e.left_inv_ae
  have hGβnull : ν Gβᶜ = 0 := ae_iff.mp e.right_inv_ae
  have hpre_Gβ : μ (e.toFun ⁻¹' Gβᶜ) = 0 := by
    rw [← Measure.map_apply e.measurable_toFun hGβmeas.compl, e.map_toFun]; exact hGβnull
  have hpre_B₀ : μ (e.toFun ⁻¹' B₀) = 0 := by
    rw [← Measure.map_apply e.measurable_toFun hB₀, e.map_toFun]; exact hB₀0
  have hScoNull : μ Sᶜ = 0 := by
    have hsub : Sᶜ ⊆ Gαᶜ ∪ e.toFun ⁻¹' Gβᶜ ∪ A₀ ∪ e.toFun ⁻¹' B₀ := by
      intro x hx
      simp only [hSdef, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
        Set.mem_preimage, not_and, not_not, not_or] at hx ⊢
      tauto
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null hGαnull hpre_Gβ) hA₀0) hpre_B₀)
  have hSprob : μ S = 1 := by
    have h := measure_add_measure_compl (μ := μ) hSmeas
    rw [hScoNull, add_zero, measure_univ] at h; exact h
  have hTcoNull : ν Tᶜ = 0 := by
    rw [← e.map_toFun, Measure.map_apply e.measurable_toFun hTmeas.compl]
    exact measure_mono_null (t := Sᶜ) (fun x hx hxS => hx (Set.mem_image_of_mem _ hxS)) hScoNull
  have hA₀subSc : A₀ ⊆ Sᶜ := fun x hx hxS => hxS.2 (Or.inl hx)
  have hB₀subTc : B₀ ⊆ Tᶜ := by rintro y hy ⟨x, hxS, rfl⟩; exact hxS.2 (Or.inr hy)
  haveI : StandardBorelSpace ↥(Sᶜ) := hSmeas.compl.standardBorel
  haveI : StandardBorelSpace ↥(Tᶜ) := hTmeas.compl.standardBorel
  have hScUnc : ¬ Countable ↥(Sᶜ) := fun h =>
    hA₀c (Set.Countable.mono hA₀subSc (Set.countable_coe_iff.mp h))
  have hTcUnc : ¬ Countable ↥(Tᶜ) := fun h =>
    hB₀c (Set.Countable.mono hB₀subTc (Set.countable_coe_iff.mp h))
  let τ : ↥S ≃ᵐ ↥T :=
    { toEquiv :=
        { toFun := fun x => ⟨e.toFun x.1, Set.mem_image_of_mem _ x.2⟩
          invFun := fun y => ⟨e.invFun y.1, hinvS y.1 y.2⟩
          left_inv := fun x => Subtype.ext (hSGα x.1 x.2)
          right_inv := fun y => Subtype.ext (hTGβ y.1 y.2) }
      measurable_toFun := (e.measurable_toFun.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (e.measurable_invFun.comp measurable_subtype_coe).subtype_mk }
  let p : ↥(Sᶜ) ≃ᵐ ↥(Tᶜ) := PolishSpace.measurableEquivOfNotCountable hScUnc hTcUnc
  let φ : α ≃ᵐ β :=
    (MeasurableEquiv.sumCompl hSmeas).symm.trans
      ((τ.sumCongr p).trans (MeasurableEquiv.sumCompl hTmeas))
  have hφeqS : ∀ x, x ∈ S → φ x = e.toFun x := by
    intro x hxS
    have key : (MeasurableEquiv.sumCompl hSmeas).symm x = Sum.inl ⟨x, hxS⟩ := by
      apply (MeasurableEquiv.sumCompl hSmeas).injective
      rw [MeasurableEquiv.apply_symm_apply]; rfl
    show (MeasurableEquiv.sumCompl hTmeas) ((τ.sumCongr p)
      ((MeasurableEquiv.sumCompl hSmeas).symm x)) = e.toFun x
    rw [key]; rfl
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by rw [ae_iff]; exact hScoNull
  have hφae : φ =ᵐ[μ] e.toFun := by filter_upwards [hSae] with x hx using hφeqS x hx
  have hMP : MeasurePreserving φ μ ν :=
    ⟨φ.measurable, by rw [Measure.map_congr hφae, e.map_toFun]⟩
  have hφsymm : φ.symm =ᵐ[ν] e.invFun := by
    have hTae : ∀ᵐ y ∂ν, y ∈ T := by rw [ae_iff]; exact hTcoNull
    filter_upwards [hTae] with y hyT
    have h1 : φ (e.invFun y) = y := by
      rw [hφeqS (e.invFun y) (hinvS y hyT)]; exact hTGβ y hyT
    calc φ.symm y = φ.symm (φ (e.invFun y)) := by rw [h1]
      _ = e.invFun y := MeasurableEquiv.symm_apply_apply φ (e.invFun y)
  exact ⟨φ, hMP, hφae, hφsymm⟩
section NullReservoir
open Metric
variable {α : Type*} [MeasurableSpace α] [MetricSpace α] [BorelSpace α]
  [SecondCountableTopology α]
omit [SecondCountableTopology α] in
private lemma exists_small_ball (nu : Measure α) [IsFiniteMeasure nu] (x : α)
    (hx : nu {x} = 0) {c : ENNReal} (hc : 0 < c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ nu (closedBall x r) ≤ c := by
  have hkey : ⋂ n : ℕ, closedBall x (ρ / (n + 1)) = {x} := by
    apply subset_antisymm
    · intro z hz
      simp only [mem_iInter, mem_closedBall] at hz
      have htend : Tendsto (fun n : ℕ => ρ / (n + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ρ
      have : dist z x ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hz)
      simp only [mem_singleton_iff]
      exact dist_le_zero.mp this
    · intro z hz
      simp only [mem_singleton_iff] at hz
      subst hz
      simp only [mem_iInter, mem_closedBall, dist_self]
      intro n
      positivity
  have hanti : Antitone (fun n : ℕ => closedBall x (ρ / (n + 1))) := by
    intro n m hnm
    apply closedBall_subset_closedBall
    apply div_le_div_of_nonneg_left hρ.le (by positivity)
    exact_mod_cast by omega
  have htends : Tendsto (fun n : ℕ => nu (closedBall x (ρ / (n + 1)))) atTop
      (𝓝 (nu (⋂ n : ℕ, closedBall x (ρ / (n + 1))))) := by
    apply tendsto_measure_iInter_atTop
    · intro n; exact measurableSet_closedBall.nullMeasurableSet
    · exact hanti
    · exact ⟨0, measure_ne_top _ _⟩
  rw [hkey, hx] at htends
  have hlt : ∀ᶠ n : ℕ in atTop, nu (closedBall x (ρ / (n + 1))) < c :=
    htends.eventually (eventually_lt_nhds hc)
  obtain ⟨n, hn⟩ := hlt.exists
  exact ⟨ρ / (n + 1), by positivity, by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hρ.le], hn.le⟩
private lemma exists_split (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {S : Set α} (hS : IsClosed S) (hpos : 0 < μ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ K₁ : Set α, IsClosed K₀ ∧ IsClosed K₁ ∧ K₀ ⊆ S ∧ K₁ ⊆ S ∧ Disjoint K₀ K₁ ∧
      0 < μ K₀ ∧ 0 < μ K₁ ∧ Metric.ediam K₀ ≤ ENNReal.ofReal ε ∧
      Metric.ediam K₁ ≤ ENNReal.ofReal ε ∧ μ K₀ ≤ μ S / 4 ∧ μ K₁ ≤ μ S / 4 := by
  classical
  set nu := μ.restrict S with hnu
  haveI : IsFiniteMeasure nu := by rw [hnu]; infer_instance
  have hnuuniv : nu univ = μ S := by rw [hnu, Measure.restrict_apply_univ]
  have hnu0 : nu ≠ 0 := by
    intro h; rw [h] at hnuuniv; simp only [Measure.coe_zero, Pi.zero_apply] at hnuuniv
    exact hpos.ne' hnuuniv.symm
  haveI : NullSingletonClass nu := by
    refine ⟨fun z => ?_⟩
    rw [hnu, Measure.restrict_apply (measurableSet_singleton z)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton z)
  obtain ⟨x, hx⟩ := Measure.nonempty_support hnu0
  have hex : ∃ y ∈ nu.support, y ≠ x := by
    by_contra h
    have hsub : nu.support ⊆ {x} := by
      intro y hy
      rw [mem_singleton_iff]
      by_contra hyx
      exact h ⟨y, hy, hyx⟩
    have h1 : nu univ ≤ nu nu.support := by
      calc nu univ = nu (nu.support ∪ nu.supportᶜ) := by rw [union_compl_self]
        _ ≤ nu nu.support + nu nu.supportᶜ := measure_union_le _ _
        _ = nu nu.support := by rw [Measure.measure_compl_support, add_zero]
    have h2 : nu nu.support ≤ nu {x} := measure_mono hsub
    rw [measure_singleton] at h2
    rw [hnuuniv] at h1
    exact absurd (h1.trans h2) (not_le.mpr hpos)
  obtain ⟨y, hy, hxy⟩ := hex
  have hballpos : ∀ (z : α), z ∈ nu.support → ∀ r : ℝ, 0 < r → 0 < nu (closedBall z r) := by
    intro z hz r hr
    exact lt_of_lt_of_le
      ((Measure.mem_support_iff_forall z).mp hz (ball z r) (ball_mem_nhds z hr))
      (measure_mono ball_subset_closedBall)
  set ρ : ℝ := min (ε / 2) (dist x y / 3) with hρdef
  have hρpos : 0 < ρ := by
    apply lt_min (by linarith)
    have : 0 < dist x y := dist_pos.mpr (Ne.symm hxy)
    linarith
  have hquarter : 0 < μ S / 4 := ENNReal.div_pos hpos.ne' (by simp)
  obtain ⟨rx, hrxpos, hrxρ, hrxμ⟩ :=
    exists_small_ball nu x (measure_singleton x) (c := μ S / 4) hquarter hρpos
  obtain ⟨ry, hrypos, hryρ, hryμ⟩ :=
    exists_small_ball nu y (measure_singleton y) (c := μ S / 4) hquarter hρpos
  refine ⟨closedBall x rx ∩ S, closedBall y ry ∩ S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_closedBall.inter hS
  · exact isClosed_closedBall.inter hS
  · exact Set.inter_subset_right
  · exact Set.inter_subset_right
  · apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
    apply closedBall_disjoint_closedBall
    have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hxy)
    have hx3 : rx ≤ dist x y / 3 := le_trans hrxρ (min_le_right _ _)
    have hy3 : ry ≤ dist x y / 3 := le_trans hryρ (min_le_right _ _)
    linarith
  · have h : μ (closedBall x rx ∩ S) = nu (closedBall x rx) := by
      rw [hnu, Measure.restrict_apply measurableSet_closedBall]
    rw [h]; exact hballpos x hx rx hrxpos
  · have h : μ (closedBall y ry ∩ S) = nu (closedBall y ry) := by
      rw [hnu, Measure.restrict_apply measurableSet_closedBall]
    rw [h]; exact hballpos y hy ry hrypos
  · refine le_trans (Metric.ediam_mono Set.inter_subset_left) ?_
    refine Metric.ediam_le ?_
    intro a ha b hb
    rw [mem_closedBall] at ha hb
    have hrxε : rx ≤ ε / 2 := le_trans hrxρ (min_le_left _ _)
    calc edist a b ≤ edist a x + edist x b := edist_triangle a x b
      _ = ENNReal.ofReal (dist a x) + ENNReal.ofReal (dist x b) := by rw [edist_dist, edist_dist]
      _ ≤ ENNReal.ofReal rx + ENNReal.ofReal rx := by
          gcongr
          rwa [dist_comm]
      _ = ENNReal.ofReal (rx + rx) := (ENNReal.ofReal_add hrxpos.le hrxpos.le).symm
      _ ≤ ENNReal.ofReal ε := by apply ENNReal.ofReal_le_ofReal; linarith
  · refine le_trans (Metric.ediam_mono Set.inter_subset_left) ?_
    refine Metric.ediam_le ?_
    intro a ha b hb
    rw [mem_closedBall] at ha hb
    have hryε : ry ≤ ε / 2 := le_trans hryρ (min_le_left _ _)
    calc edist a b ≤ edist a y + edist y b := edist_triangle a y b
      _ = ENNReal.ofReal (dist a y) + ENNReal.ofReal (dist y b) := by rw [edist_dist, edist_dist]
      _ ≤ ENNReal.ofReal ry + ENNReal.ofReal ry := by
          gcongr
          rwa [dist_comm]
      _ = ENNReal.ofReal (ry + ry) := (ENNReal.ofReal_add hrypos.le hrypos.le).symm
      _ ≤ ENNReal.ofReal ε := by apply ENNReal.ofReal_le_ofReal; linarith
  · have h : μ (closedBall x rx ∩ S) = nu (closedBall x rx) := by
      rw [hnu, Measure.restrict_apply measurableSet_closedBall]
    rw [h]; exact hrxμ
  · have h : μ (closedBall y ry ∩ S) = nu (closedBall y ry) := by
      rw [hnu, Measure.restrict_apply measurableSet_closedBall]
    rw [h]; exact hryμ
open scoped Classical in
private noncomputable def splitPair (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (S : Set α) (n : ℕ) : Set α × Set α :=
  if h : IsClosed S ∧ 0 < μ S then
    ((exists_split μ h.1 h.2 (show (0:ℝ) < (1/2)^(n+1) by positivity)).choose,
     (exists_split μ h.1 h.2 (show (0:ℝ) < (1/2)^(n+1) by positivity)).choose_spec.choose)
  else (∅, ∅)
private noncomputable def scheme (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    List Bool → Set α
  | [] => univ
  | b :: l => bif b then (splitPair μ (scheme μ l) l.length).2
                    else (splitPair μ (scheme μ l) l.length).1
private lemma splitPair_spec (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {S : Set α} {n : ℕ} (hS : IsClosed S) (hpos : 0 < μ S) :
    IsClosed (splitPair μ S n).1 ∧ IsClosed (splitPair μ S n).2 ∧
    (splitPair μ S n).1 ⊆ S ∧ (splitPair μ S n).2 ⊆ S ∧
    Disjoint (splitPair μ S n).1 (splitPair μ S n).2 ∧
    0 < μ (splitPair μ S n).1 ∧ 0 < μ (splitPair μ S n).2 ∧
    Metric.ediam (splitPair μ S n).1 ≤ ENNReal.ofReal ((1/2)^(n+1)) ∧
    Metric.ediam (splitPair μ S n).2 ≤ ENNReal.ofReal ((1/2)^(n+1)) ∧
    μ (splitPair μ S n).1 ≤ μ S / 4 ∧ μ (splitPair μ S n).2 ≤ μ S / 4 := by
  have hε : (0:ℝ) < (1/2)^(n+1) := by positivity
  have hpair : splitPair μ S n =
      ((exists_split μ hS hpos hε).choose, (exists_split μ hS hpos hε).choose_spec.choose) := by
    rw [splitPair, dif_pos ⟨hS, hpos⟩]
  rw [hpair]
  exact (exists_split μ hS hpos hε).choose_spec.choose_spec
private lemma scheme_node (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ l : List Bool, IsClosed (scheme μ l) ∧ 0 < μ (scheme μ l) ∧
      μ (scheme μ l) ≤ (1 / 4 : ENNReal) ^ l.length := by
  intro l
  induction l with
  | nil => exact ⟨isClosed_univ, by simp [scheme, measure_univ], by simp [scheme, measure_univ]⟩
  | cons b l ih =>
    obtain ⟨hcl, hpos, hmeas⟩ := ih
    obtain ⟨h0c, h1c, _, _, _, h0pos, h1pos, _, _, h0m, h1m⟩ :=
      splitPair_spec μ (n := l.length) hcl hpos
    have hbound : μ (scheme μ l) / 4 ≤ (1 / 4 : ENNReal) ^ (l.length + 1) := by
      calc μ (scheme μ l) / 4 ≤ (1 / 4 : ENNReal) ^ l.length / 4 := by gcongr
        _ = (1 / 4 : ENNReal) ^ (l.length + 1) := by rw [pow_succ, div_eq_mul_inv, one_div]
    cases b with
    | false => exact ⟨h0c, h0pos, le_trans h0m hbound⟩
    | true => exact ⟨h1c, h1pos, le_trans h1m hbound⟩
private lemma scheme_subset (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (l : List Bool) (b : Bool) : scheme μ (b :: l) ⊆ scheme μ l := by
  obtain ⟨hcl, hpos, _⟩ := scheme_node μ l
  obtain ⟨_, _, h0S, h1S, _⟩ := splitPair_spec μ (n := l.length) hcl hpos
  cases b with
  | false => exact h0S
  | true => exact h1S
private lemma scheme_diam (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (l : List Bool) (b : Bool) :
    Metric.ediam (scheme μ (b :: l)) ≤ ENNReal.ofReal ((1 / 2) ^ (l.length + 1)) := by
  obtain ⟨hcl, hpos, _⟩ := scheme_node μ l
  obtain ⟨_, _, _, _, _, _, _, h0d, h1d, _⟩ := splitPair_spec μ (n := l.length) hcl hpos
  cases b with
  | false => exact h0d
  | true => exact h1d
end NullReservoir
theorem exists_uncountable_null_measurableSet
    {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ R : Set α, MeasurableSet R ∧ μ R = 0 ∧ ¬ R.Countable := by
  letI := upgradeStandardBorel α
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable α
  have hclosed : ∀ l, IsClosed (scheme μ l) := fun l => (scheme_node μ l).1
  have hposm : ∀ l, 0 < μ (scheme μ l) := fun l => (scheme_node μ l).2.1
  have hmeas : ∀ l, μ (scheme μ l) ≤ (1 / 4 : ENNReal) ^ l.length := fun l => (scheme_node μ l).2.2
  have hanti : CantorScheme.Antitone (scheme μ) := fun l b => scheme_subset μ l b
  have hclanti : CantorScheme.ClosureAntitone (scheme μ) := hanti.closureAntitone hclosed
  have hne : ∀ l, (scheme μ l).Nonempty := fun l =>
    MeasureTheory.nonempty_of_measure_ne_zero (hposm l).ne'
  have hdisj : CantorScheme.Disjoint (scheme μ) := by
    intro l a b hab
    obtain ⟨_, _, _, _, hd, _⟩ := splitPair_spec μ (n := l.length) (hclosed l) (hposm l)
    match a, b with
    | false, true => exact hd
    | true, false => exact hd.symm
    | false, false => exact absurd rfl hab
    | true, true => exact absurd rfl hab
  have hvanish : CantorScheme.VanishingDiam (scheme μ) := by
    intro x
    have hbd : ∀ m : ℕ, Metric.ediam (scheme μ (PiNat.res x (m + 1))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 1)) := by
      intro m
      have h := scheme_diam μ (PiNat.res x m) (x m)
      rw [PiNat.res_length] at h
      rw [PiNat.res_succ]
      exact h
    have hg : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      rw [show (0 : ENNReal) = ENNReal.ofReal 0 by simp]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun n => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hbd m
  have hdom : (CantorScheme.inducedMap (scheme μ)).1 = univ :=
    hclanti.map_of_vanishingDiam hvanish hne
  set f := (CantorScheme.inducedMap (scheme μ)).2 with hf
  have hinj : Injective f := hdisj.map_injective
  set L : ℕ → Set α := fun n => ⋃ v : List.Vector Bool n, scheme μ v.1 with hLdef
  set R : Set α := ⋂ n, L n with hRdef
  have hLmeas : ∀ n, MeasurableSet (L n) := fun n =>
    MeasurableSet.iUnion fun v => (hclosed v.1).measurableSet
  have hRmeas : MeasurableSet R := MeasurableSet.iInter hLmeas
  have hrange : range f ⊆ R := by
    rintro _ ⟨x', rfl⟩
    simp only [hRdef, mem_iInter]
    intro n
    simp only [hLdef, mem_iUnion]
    exact ⟨⟨PiNat.res (x' : ℕ → Bool) n, PiNat.res_length _ _⟩, CantorScheme.map_mem x' n⟩
  have hnull : μ R = 0 := by
    have hle : ∀ n, μ R ≤ (1 / 2 : ENNReal) ^ n := by
      intro n
      calc μ R ≤ μ (L n) := measure_mono (iInter_subset _ n)
        _ ≤ ∑' v : List.Vector Bool n, μ (scheme μ v.1) := measure_iUnion_le _
        _ ≤ ∑' _ : List.Vector Bool n, (1 / 4 : ENNReal) ^ n := by
            apply ENNReal.tsum_le_tsum
            intro v
            have hv := hmeas v.1
            rwa [v.2] at hv
        _ = (Fintype.card (List.Vector Bool n)) • (1 / 4 : ENNReal) ^ n := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ]
        _ = (1 / 2 : ENNReal) ^ n := by
            have h2 : (2 : ENNReal) * (1 / 4) = 1 / 2 := by
              rw [one_div, one_div, show (4 : ENNReal) = 2 * 2 by norm_num,
                ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
                ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            rw [card_vector, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← mul_pow, h2]
    have htend0 : Tendsto (fun n : ℕ => (1 / 2 : ENNReal) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_antisymm (ge_of_tendsto htend0 (Eventually.of_forall hle)) bot_le
  refine ⟨R, hRmeas, hnull, ?_⟩
  intro hRc
  have hrc : (range f).Countable := hRc.mono hrange
  haveI : Countable ↥(range f) := hrc.to_subtype
  haveI hcd : Countable ↥(CantorScheme.inducedMap (scheme μ)).1 :=
    Countable.of_equiv _ (Equiv.ofInjective f hinj).symm
  rw [hdom] at hcd
  haveI hcount : Countable (ℕ → Bool) := Countable.of_equiv _ (Equiv.Set.univ (ℕ → Bool))
  have hunc : Uncountable (ℕ → Bool) := by
    rw [← Cardinal.aleph0_lt_mk_iff, ← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact hunc.not_countable hcount
theorem Mod0MeasureIso.toMeasurableEquiv
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] (e : Mod0MeasureIso α β μ ν) :
    ∃ φ : α ≃ᵐ β, MeasurePreserving φ μ ν ∧ φ =ᵐ[μ] e.toFun ∧ φ.symm =ᵐ[ν] e.invFun := by
  obtain ⟨A₀, hA₀, hA₀0, hA₀c⟩ := exists_uncountable_null_measurableSet μ
  obtain ⟨B₀, hB₀, hB₀0, hB₀c⟩ := exists_uncountable_null_measurableSet ν
  exact e.toMeasurableEquiv_of_null_reservoirs A₀ hA₀ hA₀0 hA₀c B₀ hB₀ hB₀0 hB₀c
end Graphon.MeasureIso
end
