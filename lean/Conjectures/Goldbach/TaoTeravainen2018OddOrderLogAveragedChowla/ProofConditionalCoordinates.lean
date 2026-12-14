import Mathlib.Probability.Kernel.Condexp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic
import Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofIntegrableCorner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω}

theorem complex_toLp_inner {f g : Ω → ℂ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ z, inner ℂ (f z) (g z) ∂ρ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hz' using congrArg₂ (inner ℂ) hz hz'

theorem complex_inner_integrable {f g : Ω → ℂ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    Integrable (fun z => inner ℂ (f z) (g z)) ρ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hz' using congrArg₂ (inner ℂ) hz hz'

theorem complex_toLp_norm_sq {f : Ω → ℂ} (hf : MemLp f 2 ρ) :
    ‖hf.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂ρ := by
  apply Complex.ofReal_injective
  calc
    _ = inner ℂ (hf.toLp f) (hf.toLp f) := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ z, inner ℂ (f z) (f z) ∂ρ := complex_toLp_inner hf hf
    _ = _ := by simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,integral_complex_ofReal]

variable [StandardBorelSpace Ω] [IsProbabilityMeasure ρ]

private theorem conditional_memLp_two {f : Ω → ℂ} (hf : StronglyMeasurable f) (hL : MemLp f 2 ρ) :
    ∀ᵐ z ∂ρ, MemLp f 2 (condExpKernel ρ m z) := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hL
  filter_upwards [hi.condExpKernel_ae (m := m)] with z hz
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hz

/-- A finite family whose conditional Gram matrix is the identity on a common
support and zero off it satisfies the localized Bessel estimate. The functions
may be unbounded, and the conditioning algebra may be nonergodic. -/
theorem conditional_bessel_local {n : ℕ} (hm : m ≤ mΩ) (s : Set Ω)
    (e : Fin n → Ω → ℂ) (he : ∀ i, StronglyMeasurable (e i)) (h₂ : ∀ i, MemLp (e i) 2 ρ)
    (hGram : ∀ i j, ρ[fun z => inner ℂ (e i z) (e j z) | m] =ᵐ[ρ]
      fun z => if i = j then s.indicator (fun _ => (1:ℂ)) z else 0)
    (F : Ω → ℂ) (hF : StronglyMeasurable F) (hbound : ∀ z, ‖F z‖ ≤ 1) :
    ∀ᵐ z ∂ρ, ∑ i, ‖ρ[fun y => inner ℂ (F y) (e i y) | m] z‖^2 ≤ s.indicator (fun _ => (1:ℝ)) z := by
  classical
  let κ := condExpKernel ρ m
  have hF₂ (ν : Measure Ω) [IsProbabilityMeasure ν] : MemLp F 2 ν :=
    MemLp.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hE : ∀ᵐ z ∂ρ, ∀ i, MemLp (e i) 2 (κ z) :=
    ae_all_iff.mpr fun i => conditional_memLp_two (he i) (h₂ i)
  have hG : ∀ᵐ z ∂ρ, ∀ i j, (∫ y, inner ℂ (e i y) (e j y) ∂κ z) =
      if i = j then s.indicator (fun _ => (1:ℂ)) z else 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (condExp_ae_eq_integral_condExpKernel hm (complex_inner_integrable (h₂ i) (h₂ j))).symm.trans (hGram i j)
  have hC : ∀ᵐ z ∂ρ, ∀ i, ρ[fun y => inner ℂ (F y) (e i y) | m] z =
      ∫ y, inner ℂ (F y) (e i y) ∂κ z :=
    ae_all_iff.mpr fun i => condExp_ae_eq_integral_condExpKernel hm (complex_inner_integrable (hF₂ ρ) (h₂ i))
  filter_upwards [hE,hG,hC] with z hz hgram hcoeff
  let v (i : Fin n) := (hz i).toLp (e i)
  let w := (hF₂ (κ z)).toLp F
  have hc (i : Fin n) : ‖ρ[fun y => inner ℂ (F y) (e i y) | m] z‖ = ‖inner ℂ (v i) w‖ := by
    rw [hcoeff i,← complex_toLp_inner (hF₂ _) (hz i)]
    exact norm_inner_symm (𝕜 := ℂ) w (v i)
  simp_rw [hc]
  by_cases hs : z ∈ s
  · have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun i j => by
      simpa only [v,complex_toLp_inner,Set.indicator_of_mem hs] using hgram i j
    have hnorm : ‖w‖^2 ≤ 1 := calc
      _ = ∫ y, ‖F y‖^2 ∂κ z := complex_toLp_norm_sq _
      _ ≤ ∫ _ : Ω, (1:ℝ) ∂κ z := integral_mono
        ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp (hF₂ _)) (integrable_const _) fun y =>
          by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hbound y)
      _ = 1 := by simp
    simpa only [Set.indicator_of_mem hs] using (hv.sum_inner_products_le (s := Finset.univ) w).trans hnorm
  · have hv (i : Fin n) : v i = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      change inner ℂ ((hz i).toLp (e i)) ((hz i).toLp (e i)) = 0
      rw [complex_toLp_inner,hgram,Set.indicator_of_notMem hs,ite_self]
    simp [hv,hs]

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

/-- Conditional orthonormality on a common measurable piece. -/
def ConditionalFrameOn (μ : Measure X) (m : MeasurableSpace X) (s : Set X) {n : ℕ}
    (e : Fin n → Lp ℂ 2 μ) : Prop :=
  ∀ i j, μ[fun x => inner ℂ (e i x) (e j x) | m] =ᵐ[μ]
    fun x => if i = j then s.indicator (fun _ => (1:ℂ)) x else 0

variable [IsProbabilityMeasure μ] {T : StationaryIntAction X μ} (P : CubeCoordinates T)

theorem ConditionalFrameOn.norm_sq {n : ℕ} {s : Set X} (hs : MeasurableSet s)
    (hm : m ≤ mX) {e : Fin n → Lp ℂ 2 μ} (h : ConditionalFrameOn μ m s e) (i : Fin n) :
    ‖e i‖^2 = μ.real s := by
  apply Complex.ofReal_injective
  calc
    _ = inner ℂ (e i) (e i) := by simp [inner_self_eq_norm_sq_to_K]
    _ = ∫ x, μ[fun x => inner ℂ (e i x) (e i x) | m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, s.indicator (fun _ => (1:ℂ)) x ∂μ := integral_congr_ae (by simpa only [ite_true,eq_self] using h i i)
    _ = _ := by rw [integral_indicator hs,setIntegral_const]; simp

omit [IsProbabilityMeasure μ] in
private theorem CubeCoordinates.indicator_puncture_meas {s : Set X}
    (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace P.Other).comap P.puncture]
      ((s.indicator fun _ => (1:ℂ)) ∘ P.cube.origin) P.cube.measure := by
  obtain ⟨t,ht,he⟩ := hs.2
  have hb : StronglyMeasurable[(inferInstance : MeasurableSpace P.Other).comap P.puncture]
      ((t.indicator fun _ => (1:ℂ)) ∘ P.puncture) :=
    (stronglyMeasurable_const.indicator ht).comp_measurable (Measurable.of_comap_le le_rfl)
  apply hb.aestronglyMeasurable.congr
  filter_upwards [he] with z hz
  change P.cube.origin z ∈ s ↔ P.puncture z ∈ t at hz
  by_cases h : P.cube.origin z ∈ s
  · simp [h,hz.mp h]
  · simp [h,show P.puncture z ∉ t from fun hh => h (hz.mpr hh)]

theorem CubeCoordinates.punctureGram {n : ℕ} {s : Set X}
    (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s)
    {e : Fin n → Lp ℂ 2 μ} (h : ConditionalFrameOn μ (recoverableField P.cube.measure P.cube.origin P.puncture) s e)
    (i j : Fin n) :
    P.cube.measure[fun z => inner ℂ (e i (P.cube.origin z)) (e j (P.cube.origin z)) |
      (inferInstance : MeasurableSpace P.Other).comap P.puncture] =ᵐ[P.cube.measure]
      fun z => if i = j then (P.cube.origin ⁻¹' s).indicator (fun _ => (1:ℂ)) z else 0 := by
  let f := fun x => inner ℂ (e i x) (e j x)
  let g : X → ℂ := fun x => if i=j then s.indicator (fun _ => (1:ℂ)) x else 0
  have hf : StronglyMeasurable f := (Lp.stronglyMeasurable (e i)).inner (Lp.stronglyMeasurable (e j))
  have hg : StronglyMeasurable g := by
    by_cases he : i=j <;> simp [g,he,stronglyMeasurable_const.indicator hs.1,stronglyMeasurable_const]
  have ig : Integrable g μ := by
    by_cases he : i=j <;> simp [g,he,(integrable_const (1:ℂ)).indicator hs.1]
  have hm : AEStronglyMeasurable[(inferInstance : MeasurableSpace P.Other).comap P.puncture]
      (g ∘ P.cube.origin) P.cube.measure := by
    by_cases he : i=j
    · simpa only [g,he,ite_true,eq_self] using P.indicator_puncture_meas hs
    · simp [g,he,Function.comp_def,aestronglyMeasurable_const]
  have hh := P.condExp_puncture_of_origin f g hf (L2.integrable_inner (e i) (e j)) hg ig (h i j) hm
  refine hh.trans (ae_of_all _ fun z => ?_)
  by_cases hz : P.cube.origin z ∈ s <;> simp [g,hz]

/-- The sum of the adjoint energies of any conditional frame on s is at most
the measure of s for a unit-bounded cube kernel. -/
theorem CubeCoordinates.kernel_frame_energy (J : UnitObservation P.cube.Space) {n : ℕ} {s : Set X}
    (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s)
    (e : Fin n → Lp ℂ 2 μ) (h : ConditionalFrameOn μ (recoverableField P.cube.measure P.cube.origin P.puncture) s e) :
    ∑ i, ‖(P.complexKernel J).adjoint (e i)‖^2 ≤ μ.real s := by
  let O := pullComplex P.cube.preserves
  let B := pullComplex P.punctureMP
  let M := J.complexMult P.cube.measure
  let K := P.complexKernel J
  let v (i : Fin n) := B (K.adjoint (e i))
  let S := P.cube.origin ⁻¹' s
  let f (i : Fin n) := fun z => e i (P.cube.origin z)
  let F := fun z => (J z : ℂ)
  let N := (inferInstance : MeasurableSpace P.Other).comap P.puncture
  let : MeasurableSpace P.cube.Space := P.cube.spaceMeasurable
  have hk : K.adjoint = B.adjoint.comp (M.comp O) := by
    change (O.adjoint.comp (M.comp B)).adjoint = _
    rw [adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc]
    rw [show M.adjoint = M from (J.complexMult_selfAdjoint _).star_eq]
  have hc (i : Fin n) :
      (v i : P.cube.Space → ℂ) =ᵐ[P.cube.measure] P.cube.measure[fun z => inner ℂ (F z) (f i z) | N] := by
    have hw : (M (O (e i)) : P.cube.Space → ℂ) =ᵐ[P.cube.measure] fun z => inner ℂ (F z) (f i z) := by
      filter_upwards [J.complexMult_apply (O (e i)),pullComplex_apply P.cube.preserves (e i)] with z hz ho
      change (O (e i)) z = e i (P.cube.origin z) at ho
      rw [show inner ℂ (F z) (f i z) = (J z : ℂ) * e i (P.cube.origin z) by
        simp only [F,f,RCLike.inner_apply',Complex.conj_ofReal],←ho]
      exact hz
    change (B (K.adjoint (e i)) : P.cube.Space → ℂ) =ᵐ[P.cube.measure] _
    rw [hk]
    exact (pullComplex_adjoint_condExp P.punctureMP (M (O (e i)))).trans (condExp_congr_ae hw)
  have hb := conditional_bessel_local P.measurable.comap_le S f
    (fun i => (Lp.stronglyMeasurable (e i)).comp_measurable P.cube.preserves.measurable)
    (fun i => (Lp.memLp (e i)).comp_measurePreserving P.cube.preserves)
    (P.punctureGram hs h) F (Complex.continuous_ofReal.comp_stronglyMeasurable J.measurable.stronglyMeasurable)
    (fun z => by simpa only [F,Complex.norm_real,Real.norm_eq_abs] using J.unit z)
  have hdom : ∀ᵐ z ∂P.cube.measure, ∑ i, ‖v i z‖^2 ≤ S.indicator (fun _ => (1:ℝ)) z := by
    filter_upwards [hb,ae_all_iff.mpr hc] with z hz he
    simp only [he]
    exact hz
  have hI (i : Fin n) : Integrable (fun z => ‖v i z‖^2) P.cube.measure :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).mp (Lp.memLp (v i))
  have hn (i : Fin n) : ‖K.adjoint (e i)‖^2 = ∫ z, ‖v i z‖^2 ∂P.cube.measure := by
    have he : ‖v i‖ = ‖K.adjoint (e i)‖ := Lp.norm_compMeasurePreserving _ P.punctureMP
    simpa only [Lp.toLp_coeFn,he] using complex_toLp_norm_sq (Lp.memLp (v i))
  have hS : MeasurableSet S := P.cube.preserves.measurable hs.1
  calc
    _ = ∑ i, ∫ z, ‖v i z‖^2 ∂P.cube.measure := Finset.sum_congr rfl fun i _ => hn i
    _ = ∫ z, ∑ i, ‖v i z‖^2 ∂P.cube.measure := (integral_finsetSum _ fun i _ => hI i).symm
    _ ≤ ∫ z, S.indicator (fun _ => (1:ℝ)) z ∂P.cube.measure :=
      integral_mono_ae (integrable_finsetSum _ fun i _ => hI i) ((integrable_const _).indicator hS) hdom
    _ = _ := by
      rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
      exact congrArg ENNReal.toReal (P.cube.preserves.measure_preimage hs.1.nullMeasurableSet)

/-- On each positive-measure piece the rank of a cut at t is at most 1/t, in
the sense that every conditional orthonormal family has n*t ≤ 1. -/
theorem CubeCoordinates.kernelCut_rank_bound (J : UnitObservation P.cube.Space) {t : ℝ} {n : ℕ} {s : Set X}
    (hs : MeasurableSet[recoverableField P.cube.measure P.cube.origin P.puncture] s)
    (hpos : 0 < μ.real s) (e : Fin n → Lp ℂ 2 μ)
    (hm : ∀ i, e i ∈ kernelCut (P.complexKernel J) t)
    (h : ConditionalFrameOn μ (recoverableField P.cube.measure P.cube.origin P.puncture) s e) :
    (n : ℝ)*t ≤ 1 := by
  have hsq := h.norm_sq hs.1 (recoverableField_le P.cube.measure P.cube.origin P.puncture)
  have hb := P.kernel_frame_energy J hs e h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => kernelCut_coercive (P.complexKernel J) t (hm i)
  have hh := hsum.trans hb
  simp only [hsq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply (mul_le_mul_iff_left₀ hpos).mp
  simpa only [mul_assoc,one_mul] using hh

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

def maskL2 (s : Set X) (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (UnitObservation.indicatorOne s hs).complexMult μ

theorem maskL2_apply {s : Set X} (hs : MeasurableSet s) (v : Lp ℂ 2 μ) :
    (maskL2 s hs v : X → ℂ) =ᵐ[μ] s.indicator (v : X → ℂ) := by
  filter_upwards [(UnitObservation.indicatorOne s hs).complexMult_apply v] with z hz
  by_cases h : z ∈ s <;> simpa [maskL2,UnitObservation.indicatorOne,h] using hz

/-- A closed complex L² subspace localizable on all events of the indicated factor. -/
structure IsFactorModule (hm : m ≤ mX) (M : Submodule ℂ (Lp ℂ 2 μ)) : Prop where
  closed : IsClosed (M : Set (Lp ℂ 2 μ))
  mask_mem : ∀ {s}, (hs : MeasurableSet[m] s) → ∀ {v}, v ∈ M → maskL2 s (hm s hs) v ∈ M

theorem CubeCoordinates.isFactorModule_kernelCut {T : StationaryIntAction X μ} (P : CubeCoordinates T)
    (J : UnitObservation P.cube.Space) (t : ℝ) :
    IsFactorModule (recoverableField_le P.cube.measure P.cube.origin P.puncture) (kernelCut (P.complexKernel J) t) :=
  ⟨Submodule.isClosed_topologicalClosure _,fun hs _ hv => P.kernelCut_indicator J hs t hv⟩

theorem IsFactorModule.inf {hm : m ≤ mX} {M N : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) (hN : IsFactorModule hm N) : IsFactorModule hm (M ⊓ N) :=
  ⟨hM.closed.inter hN.closed,fun hs _ hv => ⟨hM.mask_mem hs hv.1,hN.mask_mem hs hv.2⟩⟩

theorem IsFactorModule.orthogonal {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) : IsFactorModule hm Mᗮ := by
  refine ⟨M.isClosed_orthogonal,?_⟩
  intro s hs v hv w hw
  let D := maskL2 (μ := μ) s (hm s hs)
  have hD : D.adjoint = D := ((UnitObservation.indicatorOne s (hm s hs)).complexMult_selfAdjoint μ).star_eq
  calc
    inner ℂ w (D v) = inner ℂ (D w) v := by conv_lhs => rw [←hD,D.adjoint_inner_right]
    _ = 0 := hv _ (hM.mask_mem hs hw)

def condInner (μ : Measure X) (m : MeasurableSpace X) (u v : Lp ℂ 2 μ) : X → ℂ :=
  μ[fun x => inner ℂ (u x) (v x) | m]

variable [IsProbabilityMeasure μ]

theorem IsFactorModule.condInner_orthogonal {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) {v w : Lp ℂ 2 μ} (hv : v ∈ M) (hw : w ∈ Mᗮ) :
    condInner μ m w v =ᵐ[μ] 0 := by
  symm
  change (0 : X → ℂ) =ᵐ[μ] μ[fun x => inner ℂ (w x) (v x) | m]
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (L2.integrable_inner (𝕜 := ℂ) w v)
    (fun _ _ _ => integrableOn_zero) ?_ aestronglyMeasurable_zero
  intro s hs _
  let V := maskL2 s (hm s hs) v
  have hh : inner ℂ w V = 0 := (M.mem_orthogonal' _).mp hw _ (hM.mask_mem hs hv)
  simp only [Pi.zero_apply,integral_zero]
  rw [←hh,L2.inner_def,←integral_indicator (hm s hs)]
  apply integral_congr_ae
  filter_upwards [maskL2_apply (hm s hs) v] with z hz
  change inner ℂ (w z) (V z) = _
  change V z = _ at hz
  by_cases h : z ∈ s <;> simp [hz,h]

/-- A measurable coefficient of any size may multiply a module vector whenever the
product belongs to L². Orthogonality gives this directly without uniform truncation. -/
theorem IsFactorModule.mul_mem {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} (hM : IsFactorModule hm M)
    {v w : Lp ℂ 2 μ} (hv : v ∈ M) {a : X → ℂ} (ha : StronglyMeasurable[m] a)
    (hw : (w : X → ℂ) =ᵐ[μ] fun x => a x * v x) : w ∈ M := by
  rw [←hM.closed.submodule_topologicalClosure_eq,←M.orthogonal_orthogonal_eq_closure]
  intro u hu
  let f := fun x => inner ℂ (u x) (v x)
  have he : (fun x => inner ℂ (u x) (w x)) =ᵐ[μ] fun x => a x * f x := by
    filter_upwards [hw] with x hx
    simp only [f,hx,RCLike.inner_apply']
    ring
  have hprod := (L2.integrable_inner (𝕜 := ℂ) u w).congr he
  have h := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) ha hprod (L2.integrable_inner u v)
  have hc : μ[(fun x => a x * f x) | m] =ᵐ[μ] 0 := by
    filter_upwards [h,hM.condInner_orthogonal hv hu] with x hx hz
    change μ[(fun x => a x * f x) | m] x = a x * μ[f | m] x at hx
    change μ[f | m] x = 0 at hz
    simpa only [hz,mul_zero,Pi.zero_apply] using hx
  calc
    _ = ∫ x, a x * f x ∂μ := integral_congr_ae he
    _ = ∫ x, μ[(fun x => a x * f x) | m] x ∂μ := (integral_condExp hm).symm
    _ = 0 := by rw [integral_congr_ae hc]; simp

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Replacement by the conditional mean remains valid for arbitrary nonnegative
measurable weights on the base, including weights whose product is not known integrable. -/
theorem lintegral_conditional_weight (hm : m ≤ mX) {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : 0 ≤ᵐ[μ] f) {a : X → ℝ≥0∞} (ha : Measurable[m] a) :
    (∫⁻ x, ENNReal.ofReal (f x) * a x ∂μ) = ∫⁻ x, ENNReal.ofReal (μ[f | m] x) * a x ∂μ := by
  let q := μ[f | m]
  let u := fun x => ENNReal.ofReal (f x)
  let v := fun x => ENNReal.ofReal (q x)
  have hq : 0 ≤ᵐ[μ] q := condExp_nonneg hf₀
  have htrim : (μ.withDensity u).trim hm = (μ.withDensity v).trim hm := by
    apply @Measure.ext X m
    intro s hs
    rw [trim_measurableSet_eq hm hs,trim_measurableSet_eq hm hs,withDensity_apply _ (hm s hs),withDensity_apply _ (hm s hs)]
    change (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x in s, ENNReal.ofReal (q x) ∂μ
    rw [←ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_restrict_of_ae hf₀),
      ←ofReal_integral_eq_lintegral_ofReal integrable_condExp.restrict (ae_restrict_of_ae hq)]
    exact congrArg ENNReal.ofReal (setIntegral_condExp hm hf hs).symm
  have hu : AEMeasurable u μ := ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable
  have hv : AEMeasurable v μ := ENNReal.measurable_ofReal.comp_aemeasurable integrable_condExp.aemeasurable
  have hA : Measurable a := ha.mono hm le_rfl
  calc
    _ = ∫⁻ x, a x ∂(μ.withDensity u) := (lintegral_withDensity_eq_lintegral_mul₀ hu hA.aemeasurable).symm
    _ = ∫⁻ x, a x ∂((μ.withDensity u).trim hm) := (lintegral_trim hm ha).symm
    _ = ∫⁻ x, a x ∂((μ.withDensity v).trim hm) := by rw [htrim]
    _ = ∫⁻ x, a x ∂(μ.withDensity v) := lintegral_trim hm ha
    _ = _ := lintegral_withDensity_eq_lintegral_mul₀ hv hA.aemeasurable

theorem integrable_weight_of_conditional (hm : m ≤ mX) {f a : X → ℝ} (hf : Integrable f μ)
    (hf₀ : 0 ≤ᵐ[μ] f) (ha : Measurable[m] a) (ha₀ : ∀ x, 0 ≤ a x)
    (hc : Integrable (fun x => a x * μ[f | m] x) μ) : Integrable (fun x => a x * f x) μ := by
  have hq := condExp_nonneg (m := m) hf₀
  refine ⟨((ha.mono hm le_rfl).aemeasurable.mul hf.aemeasurable).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hf₀.mono fun x hx => mul_nonneg (ha₀ x) hx)]
  have ht := (hasFiniteIntegral_iff_ofReal (hq.mono fun x hx => mul_nonneg (ha₀ x) hx)).mp hc.2
  have hw := lintegral_conditional_weight hm hf hf₀ (ENNReal.measurable_ofReal.comp ha)
  simp only [Function.comp_apply] at hw
  simp_rw [ENNReal.ofReal_mul (ha₀ _),mul_comm (ENNReal.ofReal (a _))] at ht ⊢
  exact hw.trans_lt ht

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def condNormSq (μ : Measure X) (m : MeasurableSpace X) (v : Lp ℂ 2 μ) : X → ℝ :=
  μ[fun x => ‖v x‖^2 | m]

def condSupport (μ : Measure X) (m : MeasurableSpace X) (v : Lp ℂ 2 μ) : Set X :=
  {x | 0 < @condNormSq X mX μ m v x}

omit [IsProbabilityMeasure μ] in
theorem condSupport_measurable (v : Lp ℂ 2 μ) : MeasurableSet[m] (condSupport μ m v) :=
  measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable

omit [IsProbabilityMeasure μ] in
theorem condNormSq_integrable (v : Lp ℂ 2 μ) : Integrable (fun x => ‖v x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

omit [IsProbabilityMeasure μ] in
theorem condInner_self_eq (v : Lp ℂ 2 μ) :
    condInner μ m v v =ᵐ[μ] fun x => (condNormSq μ m v x : ℂ) := by
  have he := Complex.ofRealCLM.comp_condExp_comm (condNormSq_integrable v) (m := m)
  refine (condExp_congr_ae (ae_of_all _ fun x => ?_)).trans he.symm
  change inner ℂ (v x) (v x) = Complex.ofRealCLM (‖v x‖^2)
  simp [inner_self_eq_norm_sq_to_K]

private theorem inv_sqrt_norm (q : ℝ) : (Real.sqrt q)⁻¹^2 * q = if 0 < q then 1 else 0 := by
  by_cases h : 0 < q
  · simp only [h,ite_true,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']
  · simp [h,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]

/-- Normalize a module vector on its entire conditional support. The reciprocal
can be unbounded. The conditional weight identity proves integrability directly. -/
theorem IsFactorModule.exists_normalized {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsFactorModule hm M) {v : Lp ℂ 2 μ} (hv : v ∈ M) :
    ∃ w ∈ M, (w : X → ℂ) =ᵐ[μ] (fun x => ((Real.sqrt (condNormSq μ m v x))⁻¹ : ℝ) • v x) ∧
      condNormSq μ m w =ᵐ[μ] (condSupport μ m v).indicator (fun _ => (1:ℝ)) := by
  classical
  let f := fun x => ‖v x‖^2
  let q := condNormSq μ m v
  let a := fun x => (Real.sqrt (q x))⁻¹
  let S := condSupport μ m v
  have hs : MeasurableSet[m] S := condSupport_measurable v
  have ha : Measurable[m] a := stronglyMeasurable_condExp.measurable.sqrt.inv
  have ha₀ (x) : 0 ≤ a x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hval (x) : a x ^ 2 * q x = S.indicator (fun _ => (1:ℝ)) x := by
    classical
    rw [show a x ^ 2 * q x = _ from inv_sqrt_norm (q x)]
    by_cases h : 0 < q x
    · simp only [h,ite_true,Set.indicator_of_mem (show x ∈ S from h)]
    · simp only [h,ite_false,Set.indicator_of_notMem (show x ∉ S from h)]
  have hi : Integrable (fun x => a x^2 * q x) μ :=
    ((integrable_const (1:ℝ)).indicator (hm S hs)).congr (ae_of_all _ fun x => (hval x).symm)
  have hi' := integrable_weight_of_conditional hm (condNormSq_integrable v)
    (ae_of_all _ fun x => sq_nonneg ‖v x‖) (ha.pow_const 2) (fun x => sq_nonneg (a x)) hi
  let W := fun x => a x • v x
  have hW : StronglyMeasurable W := (ha.mono hm le_rfl).stronglyMeasurable.smul (Lp.stronglyMeasurable v)
  have hnorm (x : X) : ‖W x‖^2 = a x^2*f x := by
    simp only [W,f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha₀ x),mul_pow]
  have hL := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mpr
    (hi'.congr (ae_of_all _ fun x => (hnorm x).symm))
  let w := hL.toLp W
  have hw : (w : X → ℂ) =ᵐ[μ] W := hL.coeFn_toLp
  have he : (w : X → ℂ) =ᵐ[μ] fun x => (a x : ℂ)*v x :=
    hw.trans (ae_of_all _ fun _ => rfl)
  refine ⟨w,hM.mul_mem hv (Complex.continuous_ofReal.comp_stronglyMeasurable ha.stronglyMeasurable) he,hw,?_⟩
  have hh := condExp_mul_of_stronglyMeasurable_left (ha.pow_const 2).stronglyMeasurable hi' (condNormSq_integrable v)
  have he' : (fun x => ‖w x‖^2) =ᵐ[μ] (fun x => a x^2*f x) := by
    filter_upwards [hw] with x hx
    exact (congrArg (fun z : ℂ => ‖z‖^2) hx).trans (hnorm x)
  calc
    _ =ᵐ[μ] μ[(fun x => a x^2*f x) | m] := condExp_congr_ae he'
    _ =ᵐ[μ] (fun x => a x^2*q x) := hh
    _ =ᵐ[μ] _ := ae_of_all _ hval

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem maskL2_inter {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (v : Lp ℂ 2 μ) :
    maskL2 s hs (maskL2 t ht v) = maskL2 (s ∩ t) (hs.inter ht) v := by
  apply Lp.ext
  filter_upwards [maskL2_apply hs (maskL2 t ht v),maskL2_apply ht v,maskL2_apply (hs.inter ht) v] with x h₁ h₂ h₃
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h₁,h₂,h₃,h,h']

theorem maskL2_empty (v : Lp ℂ 2 μ) : maskL2 ∅ MeasurableSet.empty v = 0 := by
  apply Lp.ext
  filter_upwards [maskL2_apply MeasurableSet.empty v,Lp.coeFn_zero ℂ 2 μ] with x hx hz
  change (0 : Lp ℂ 2 μ) x = (0 : ℂ) at hz
  exact hx.trans ((Set.indicator_of_notMem (Set.notMem_empty x) (v : X → ℂ)).trans hz.symm)

theorem maskL2_disjoint {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : Disjoint s t) (v : Lp ℂ 2 μ) : maskL2 s hs (maskL2 t ht v) = 0 := by
  rw [maskL2_inter]
  simpa only [hst.inter_eq] using maskL2_empty v

theorem maskL2_self {s : Set X} (hs : MeasurableSet s) (v : Lp ℂ 2 μ) :
    maskL2 s hs (maskL2 s hs v) = maskL2 s hs v := by simp [maskL2_inter]

theorem maskL2_comm {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) (v : Lp ℂ 2 μ) :
    maskL2 s hs (maskL2 t ht v) = maskL2 t ht (maskL2 s hs v) := by
  simp only [maskL2_inter,Set.inter_comm s t]

theorem condNormSq_mask (hm : m ≤ mX) {s : Set X} (hs : MeasurableSet[m] s) (v : Lp ℂ 2 μ) :
    condNormSq μ m (maskL2 s (hm s hs) v) =ᵐ[μ] s.indicator (condNormSq μ m v) := by
  have he : (fun x => ‖(maskL2 s (hm s hs) v) x‖^2) =ᵐ[μ] s.indicator (fun x => ‖v x‖^2) := by
    filter_upwards [maskL2_apply (hm s hs) v] with z hz
    by_cases hh : z ∈ s <;> simp [hz,hh]
  exact (condExp_congr_ae he).trans (condExp_indicator (condNormSq_integrable v) hs)

theorem condNormSq_zero : condNormSq μ m (0 : Lp ℂ 2 μ) =ᵐ[μ] 0 := by
  have he : (fun x => ‖(0 : Lp ℂ 2 μ) x‖^2) =ᵐ[μ] (0 : X → ℝ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
    change (0 : Lp ℂ 2 μ) z = (0 : ℂ) at hz
    change ‖(0 : Lp ℂ 2 μ) z‖^2 = 0
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact (condExp_congr_ae he).trans (by simp)

variable [IsProbabilityMeasure μ]

theorem norm_sq_eq_integral_condNormSq (hm : m ≤ mX) (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, condNormSq μ m v x ∂μ := by
  rw [condNormSq,integral_condExp hm]
  simpa only [Lp.toLp_coeFn] using complex_toLp_norm_sq (Lp.memLp v)

theorem maskL2_eq_zero_iff (hm : m ≤ mX) {s : Set X} (hs : MeasurableSet[m] s) (v : Lp ℂ 2 μ) :
    maskL2 s (hm s hs) v = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → x ∉ condSupport μ m v := by
  let w := maskL2 s (hm s hs) v
  have he := condNormSq_mask hm hs v
  constructor
  · intro hw
    rw [hw] at he
    filter_upwards [he,condNormSq_zero (μ := μ) (m := m)] with x hx hz hsx
    rw [Set.indicator_of_mem hsx] at hx
    have h : condNormSq μ m v x = 0 := hx.symm.trans hz
    change ¬ 0 < condNormSq μ m v x
    simp [h]
  · intro h
    have hq : 0 ≤ᵐ[μ] condNormSq μ m v := condExp_nonneg (ae_of_all _ fun x => sq_nonneg ‖v x‖)
    have hz : condNormSq μ m w =ᵐ[μ] 0 := by
      filter_upwards [he,h,hq] with x hx hs' hq'
      by_cases hxs : x ∈ s
      · have h₀ : condNormSq μ m v x ≤ 0 := le_of_not_gt (hs' hxs)
        simpa only [Set.indicator_of_mem hxs,le_antisymm h₀ hq',Pi.zero_apply] using hx
      · simpa [hxs] using hx
    apply norm_eq_zero.mp
    have hw : ‖w‖^2 = 0 := by rw [norm_sq_eq_integral_condNormSq hm w,integral_congr_ae hz]; simp
    exact sq_eq_zero_iff.mp hw

theorem maskL2_support_compl (hm : m ≤ mX) (v : Lp ℂ 2 μ) :
    maskL2 (condSupport μ m v)ᶜ (hm _ (condSupport_measurable v).compl) v = 0 :=
  (maskL2_eq_zero_iff hm (condSupport_measurable v).compl v).mpr (ae_of_all _ fun _ h => h)

end

end OddLogChowla

end

section

namespace OddLogChowla

open Set MeasureTheory Filter

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}

theorem maskL2_univ (v : Lp ℂ 2 μ) : maskL2 univ MeasurableSet.univ v = v := by
  apply Lp.ext
  simpa only [indicator_univ] using maskL2_apply MeasurableSet.univ v

/-- The closed factor module generated by a set of vectors. -/
def factorSpan (hm : m ≤ mX) (S : Set (Lp ℂ 2 μ)) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {w | ∃ v ∈ S, ∃ (s : Set X) (hs : MeasurableSet[m] s), w = maskL2 s (hm s hs) v}).topologicalClosure

theorem mem_factorSpan (hm : m ≤ mX) {S : Set (Lp ℂ 2 μ)} {v} (hv : v ∈ S) :
    v ∈ factorSpan hm S :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v,hv,univ,.univ,(maskL2_univ v).symm⟩)

theorem factorSpan_le {hm : m ≤ mX} {M : Submodule ℂ (Lp ℂ 2 μ)} (hM : IsFactorModule hm M)
    {S : Set (Lp ℂ 2 μ)} (hS : S ⊆ M) : factorSpan hm S ≤ M := by
  apply Submodule.topologicalClosure_minimal _ _ hM.closed
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,s,hs,rfl⟩
  exact hM.mask_mem hs (hS hv)

theorem isFactorModule_factorSpan (hm : m ≤ mX) (S : Set (Lp ℂ 2 μ)) :
    IsFactorModule hm (factorSpan hm S) := by
  refine ⟨Submodule.isClosed_topologicalClosure _,?_⟩
  intro s hs
  let D := maskL2 (μ := μ) s (hm s hs)
  let G := {w | ∃ v ∈ S, ∃ (t : Set X) (ht : MeasurableSet[m] t), w = maskL2 t (hm t ht) v}
  let A := Submodule.span ℂ G
  have hA : A ∈ Module.End.invtSubmodule D.toLinearMap := by
    change A ≤ A.comap D.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,t,ht,rfl⟩
    exact Submodule.subset_span ⟨v,hv,s∩t,hs.inter ht,maskL2_inter _ _ v⟩
  exact Submodule.topologicalClosure_mem_invtSubmodule (f := D) hA

theorem factorSpan_mono (hm : m ≤ mX) {S R : Set (Lp ℂ 2 μ)} (h : S ⊆ R) :
    factorSpan hm S ≤ factorSpan hm R :=
  factorSpan_le (isFactorModule_factorSpan hm R) fun _ hx => mem_factorSpan hm (h hx)

/-- An ordinary orthogonal projection splits a closed module M along a closed
submodule C contained in M. The residual belongs to M and is orthogonal to C. -/
theorem le_of_residual_le {M C G : Submodule ℂ (Lp ℂ 2 μ)} (hC : IsClosed (C : Set (Lp ℂ 2 μ)))
    (hCM : C ≤ M) (hCG : C ≤ G) (hR : M ⊓ Cᗮ ≤ G) : M ≤ G := by
  let : CompleteSpace C := hC.completeSpace_coe
  intro x hx
  let y := C.starProjection x
  have hy : y ∈ C := (C.orthogonalProjectionOnto x).property
  have hr : x-y ∈ M ⊓ Cᗮ := ⟨M.sub_mem hx (hCM hy),Submodule.sub_starProjection_mem_orthogonal _⟩
  exact (sub_add_cancel x y) ▸ G.add_mem (hR hr) (hCG hy)

end

end OddLogChowla

end

section

namespace OddLogChowla

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [StandardBorelSpace X]

/-- Ordinary Cauchy–Schwarz on the conditional probability gives the pointwise
inequality for two arbitrary complex L² vectors, including unbounded ones. -/
theorem condInner_sq_le (hm : m ≤ mX) (u v : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ‖condInner μ m u v x‖^2 ≤ condNormSq μ m u x * condNormSq μ m v x := by
  let κ := condExpKernel μ m
  have hu := condNormSq_integrable u
  have hv := condNormSq_integrable v
  filter_upwards [hu.condExpKernel_ae (m := m),hv.condExpKernel_ae (m := m),
    condExp_ae_eq_integral_condExpKernel hm (L2.integrable_inner (𝕜 := ℂ) u v),
    condExp_ae_eq_integral_condExpKernel hm hu,condExp_ae_eq_integral_condExpKernel hm hv] with x h₁ h₂ h₃ h₄ h₅
  have hU : MemLp (u : X → ℂ) 2 (κ x) := (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable u).aestronglyMeasurable).mpr h₁
  have hV : MemLp (v : X → ℂ) 2 (κ x) := (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable v).aestronglyMeasurable).mpr h₂
  change ‖condInner μ m u v x‖^2 ≤ condNormSq μ m u x * condNormSq μ m v x
  rw [condInner,condNormSq,condNormSq,h₃,h₄,h₅,←complex_toLp_inner hU hV,←complex_toLp_norm_sq hU,←complex_toLp_norm_sq hV,←mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_inner_le_norm _ _)

/-- The coefficient of a conditional unit section is square integrable, and
vanishes outside the section's base support. -/
theorem condInner_unit_memLp (hm : m ≤ mX) {e : Lp ℂ 2 μ} {s : Set X}
    (he : condNormSq μ m e =ᵐ[μ] s.indicator (fun _ => (1:ℝ))) (v : Lp ℂ 2 μ) :
    MemLp (condInner μ m e v) 2 μ ∧
      ∀ᵐ x ∂μ, x ∉ s → condInner μ m e v x = 0 := by
  have h := condInner_sq_le hm e v
  have hq : 0 ≤ᵐ[μ] condNormSq μ m v := condExp_nonneg (ae_of_all _ fun x => sq_nonneg ‖v x‖)
  have ha : StronglyMeasurable[m] (condInner μ m e v) := stronglyMeasurable_condExp
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (ha.mono hm).aestronglyMeasurable).mpr
    apply (integrable_condExp (f := fun x => ‖v x‖^2) (m := m) (μ := μ)).mono' ((ha.mono hm).measurable.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [h,he,hq] with x hx hE hv
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change _ ≤ condNormSq μ m v x
    rw [hE] at hx
    by_cases hs : x ∈ s
    · simpa [hs] using hx
    · simp only [indicator_of_notMem hs,zero_mul] at hx
      exact hx.trans hv
  · filter_upwards [h,he] with x hx hE hs
    rw [hE,indicator_of_notMem hs,zero_mul] at hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _)))

/-- A conditional coordinate times its section lies in L² even when neither is
bounded. The conditional weight identity deals with the product. -/
theorem condInner_unit_mul_memLp (hm : m ≤ mX) {e : Lp ℂ 2 μ} {s : Set X}
    (he : condNormSq μ m e =ᵐ[μ] s.indicator (fun _ => (1:ℝ))) (v : Lp ℂ 2 μ) :
    MemLp (fun x => condInner μ m e v x * e x) 2 μ := by
  let a := condInner μ m e v
  have ha : StronglyMeasurable[m] a := stronglyMeasurable_condExp
  have ha₂ := (condInner_unit_memLp hm he v).1
  have haI := (memLp_two_iff_integrable_sq_norm (ha.mono hm).aestronglyMeasurable).mp ha₂
  have hq : StronglyMeasurable (condNormSq μ m e) := stronglyMeasurable_condExp.mono hm
  have haQ : Measurable[m] (fun x => ‖a x‖^2) := by
    let : MeasurableSpace X := m
    exact ha.measurable.norm.pow_const 2
  have hI : Integrable (fun x => ‖a x‖^2 * condNormSq μ m e x) μ := by
    apply haI.mono' ((haQ.mono hm le_rfl).stronglyMeasurable.mul hq).aestronglyMeasurable
    filter_upwards [he] with x hx
    change ‖‖a x‖^2 * condNormSq μ m e x‖ ≤ ‖a x‖^2
    rw [hx]
    by_cases h : x ∈ s <;> simp [h]
  have hW := integrable_weight_of_conditional hm (condNormSq_integrable e)
    (ae_of_all _ fun x => sq_nonneg ‖e x‖) haQ (fun x => sq_nonneg ‖a x‖) hI
  exact (memLp_two_iff_integrable_sq_norm ((ha.mono hm).mul (Lp.stronglyMeasurable e)).aestronglyMeasurable).mpr
    (hW.congr (ae_of_all _ fun x => by simp [mul_pow]))

end

end OddLogChowla

end
