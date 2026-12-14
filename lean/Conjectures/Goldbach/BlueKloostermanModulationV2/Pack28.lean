import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack09
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack16

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 28 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/Reflection/Core.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory

noncomputable section


variable {N : ℕ} (hN : 0 < N)

lemma poincareCoreGraph_reflection {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ poincareCoreGraph hN) : (unitary N p.1, unitary N p.2) ∈ poincareCoreGraph hN := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
    apply Submodule.subset_span
    refine ⟨-n, φ, hφ, b, B, hb, hcut, ?_⟩
    exact Prod.ext (unitary_poincareL2 hN n hφ.continuous hb hcut)
      (unitary_laplacianSeedL2 hN n hφ hb hcut)
  | zero =>
    change (unitary N 0, unitary N 0) ∈ poincareCoreGraph hN
    rw [map_zero]
    exact (poincareCoreGraph hN).zero_mem
  | add p q hp hq ihp ihq =>
    change (unitary N (p.1 + q.1), unitary N (p.2 + q.2)) ∈ poincareCoreGraph hN
    rw [map_add, map_add]
    exact (poincareCoreGraph hN).add_mem ihp ihq
  | smul c p hp ihp =>
    change (unitary N (c • p.1), unitary N (c • p.2)) ∈ poincareCoreGraph hN
    rw [map_smul, map_smul]
    exact (poincareCoreGraph hN).smul_mem c ihp

lemma reflection_mem_core_domain (x : (poincareCoreOperator hN).domain) :
    unitary N x.val ∈ (poincareCoreOperator hN).domain := by
  apply LinearPMap.mem_domain_of_mem_graph (y := unitary N (poincareCoreOperator hN x))
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_reflection hN (poincareCoreOperator_mem_graph hN x)

lemma poincareCoreOperator_reflection (x : (poincareCoreOperator hN).domain) :
    poincareCoreOperator hN ⟨unitary N x.val, reflection_mem_core_domain hN x⟩ =
      unitary N (poincareCoreOperator hN x) := by
  symm
  apply (LinearPMap.image_iff _).mpr
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_reflection hN (poincareCoreOperator_mem_graph hN x)

def coreReflection (x : (surfacePositiveCore hN).FormCore) : (surfacePositiveCore hN).FormCore :=
  ⟨unitary N x.val, reflection_mem_core_domain hN x⟩

@[simp] lemma coreReflection_value (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion (coreReflection hN x) =
      unitary N ((surfacePositiveCore hN).coreInclusion x) := rfl

lemma coreReflection_operator (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreOperator (coreReflection hN x) =
      unitary N ((surfacePositiveCore hN).coreOperator x) := poincareCoreOperator_reflection hN x

lemma coreReflection_inner (x y : (surfacePositiveCore hN).FormCore) :
    inner ℂ (coreReflection hN x) (coreReflection hN y) = inner ℂ x y := by
  simp only [HilbertResolvent.PositiveCore.formCore_inner,
    HilbertResolvent.PositiveCore.formInner, coreReflection_value, coreReflection_operator,
    (unitary N).inner_map_map]

lemma coreReflection_norm (x : (surfacePositiveCore hN).FormCore) : ‖coreReflection hN x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), coreReflection_inner]

def coreTransport : (surfacePositiveCore hN).FormCore →ₗᵢ[ℂ] SurfaceFormDomain hN where
  toFun x := (coreReflection hN x : SurfaceFormDomain hN)
  map_add' x y := by
    rw [← UniformSpace.Completion.coe_add]
    congr 1
    exact Subtype.ext ((unitary N).map_add x.val y.val)
  map_smul' c x := by
    rw [← UniformSpace.Completion.coe_smul]
    congr 1
    exact Subtype.ext ((unitary N).map_smul c x.val)
  norm_map' x := by
    change ‖(coreReflection hN x : SurfaceFormDomain hN)‖ = ‖x‖
    rw [UniformSpace.Completion.norm_coe]
    exact coreReflection_norm hN x

def formReflection : SurfaceFormDomain hN →ₗᵢ[ℂ] SurfaceFormDomain hN :=
  (coreTransport hN).fromCompletion

lemma formReflection_value (q : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (formReflection hN q) =
      unitary N ((surfaceEnergyEmbedding hN).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (formReflection hN).continuous)
      ((unitary N).continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfacePositiveCore hN).inclusion ((coreTransport hN).fromCompletion
      (x : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfacePositiveCore hN).inclusion (coreReflection hN x : SurfaceFormDomain hN) = _
    rw [HilbertResolvent.PositiveCore.inclusion_coe,
      show (surfaceEnergyEmbedding hN).j (x : SurfaceFormDomain hN) =
        (surfacePositiveCore hN).coreInclusion x from (surfacePositiveCore hN).inclusion_coe x]
    rfl

@[simp] lemma formReflection_involutive (q : SurfaceFormDomain hN) :
    formReflection hN (formReflection hN q) = q := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [formReflection_value, formReflection_value, unitary_involutive]

lemma formReflection_inner_left (q r : SurfaceFormDomain hN) :
    inner ℂ (formReflection hN q) r = inner ℂ q (formReflection hN r) := by
  have he := (formReflection hN).inner_map_map q (formReflection hN r)
  simpa only [formReflection_involutive] using he

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/MaassPoincare/Reflection/Smooth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section


lemma halfPlane_ofComplex_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    halfPlane (UpperHalfPlane.ofComplex w) = UpperHalfPlane.ofComplex (-conj w) := by
  have hw' : 0 < (-conj w).im := by simpa using hw
  apply UpperHalfPlane.ext
  rw [coe_halfPlane, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw']

lemma coordinateSmooth_reflection {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f) :
    CoordinateSmooth (fun z => f (halfPlane z)) := by
  intro z
  have hneg : ContDiff ℝ ∞ (fun w : ℂ => -conj w) := Complex.conjCLE.contDiff.neg
  have hF : ContDiffAt ℝ ∞ (fun w => f (UpperHalfPlane.ofComplex w)) (-conj (z : ℂ)) := by
    simpa only [coe_halfPlane] using hf (halfPlane z)
  have hh := hF.comp (z : ℂ) hneg.contDiffAt
  have he : (fun w : ℂ => f (halfPlane (UpperHalfPlane.ofComplex w))) =ᶠ[𝓝 (z : ℂ)]
      (fun w => f (UpperHalfPlane.ofComplex (-conj w))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos] with w hw
    rw [halfPlane_ofComplex_of_im_pos hw]
  apply hh.congr_of_eventuallyEq he

def smoothReflection {N : ℕ} : smoothL2Domain N →ₗ[ℂ] smoothL2Domain N where
  toFun f := ⟨fun z => f.val (halfPlane z),
    ⟨fun g z => by
        change f.val (halfPlane (g • z)) = f.val (halfPlane z)
        rw [← effectiveConjugate_smul g z, f.property.1],
      coordinateSmooth_reflection f.property.2.1, by
        have hh := ((smoothSurfaceFunction_memLp f).comp_measurePreserving
          (surfaceEquiv_measurePreserving N)).comp_measurePreserving (surfaceProjection_measurePreserving N)
        exact hh⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

lemma smoothSurfaceFunction_reflection {N : ℕ} (f : smoothL2Domain N) :
    smoothSurfaceFunction (smoothReflection f) = smoothSurfaceFunction f ∘ surfaceEquiv N := by
  funext q
  induction q using Quotient.inductionOn with | h z => rfl

lemma smoothReflection_embedding {N : ℕ} (f : smoothL2Domain N) :
    smoothL2Embedding N (smoothReflection f) = unitary N (smoothL2Embedding N f) := by
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp (smoothReflection f)).coeFn_toLp,
    unitary_rep_ae (smoothSurfaceFunction_memLp f)] with q hq hU
  exact hq.trans ((congrFun (smoothSurfaceFunction_reflection f) q).trans hU.symm)

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/HolomorphicPoincare/StripIntegrability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups

lemma norm_weighted_even (w : ℕ) (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    ‖weighted (2 * w) f z‖ = z.im ^ w * ‖f z‖ := by
  have he : ((2 * w : ℕ) : ℝ) / 2 = w := by push_cast; ring
  simp only [weighted, he, Real.rpow_natCast, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg z.im_pos.le _)]

lemma weighted_bounded {N k : ℕ} [NeZero N] (f : Forms N k) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖weighted k f z‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left (k : ℤ)
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) f f
  refine ⟨|C| + 1, by positivity, fun z => ?_⟩
  have hh := hC z
  rw [← weighted_inner, inner_self_eq_norm_sq_to_K] at hh
  simp only [norm_pow, RCLike.norm_ofReal, abs_norm] at hh
  have hnorm := norm_nonneg (weighted k f z)
  have hab := le_abs_self C
  nlinarith [abs_nonneg C]

lemma norm_petersson_seed_bound {N w : ℕ} [NeZero N] (n : ℕ) (f : Forms N (2 * w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z,
      ‖petersson (2 * w : ℕ) (seed n) f z‖ ≤
        C * (z.im ^ w * Real.exp (-(2 * Real.pi * n * z.im))) := by
  obtain ⟨C, hC, hf⟩ := weighted_bounded f
  refine ⟨C, hC, fun z => ?_⟩
  rw [← weighted_inner]
  have hh := (norm_inner_le_norm (𝕜 := ℂ) (weighted (2 * w) (seed n) z)
    (weighted (2 * w) f z)).trans
      (mul_le_mul_of_nonneg_left (hf z) (norm_nonneg _))
  rw [norm_weighted_even, norm_seed] at hh
  convert hh using 1 <;> ring

lemma scaled_powerExp_integrable_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun y : ℝ => powerExp m (a * y)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (powerExp m) 0 ha).mpr
      (by simpa using powerExp_integrable m)
  change Integrable (fun y : ℝ => y ^ m * Real.exp (-(a * y))) (volume.restrict (Ioi (0 : ℝ)))
  convert hi.const_mul (a ^ m)⁻¹ using 1
  funext y
  simp only [powerExp, mul_pow]
  field_simp

lemma integrableOn_standardStrip_of_coordinates {f : UpperHalfPlane → ℂ}
    (hf : Integrable (coordinateAreaIntegrand f)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    IntegrableOn f standardStrip := by
  rw [integrableOn_hyperbolic_iff_complex f standardStrip measurableSet_standardStrip,
    coe_standardStrip]
  have hh : IntegrableOn (coordinateAreaIntegrand f) (Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hf
  have hc := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hh
  simpa only [coordinateAreaIntegrand, Function.comp_def,
    MeasurableEquiv.symm_apply_apply] using hc

theorem integrableOn_petersson_seed_standardStrip {N w n : ℕ} [NeZero N]
    (hw : 2 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    IntegrableOn (petersson (2 * w : ℕ) (seed n) f) standardStrip := by
  obtain ⟨C, hC, hf⟩ := norm_petersson_seed_bound n f
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hradial := (scaled_powerExp_integrable_Ioi (w - 2)
    (by positivity : (0 : ℝ) < 2 * Real.pi * n)).const_mul C
  have hmajorant : Integrable
      (fun p : ℝ × ℝ => C * (p.2 ^ (w - 2) * Real.exp (-(2 * Real.pi * n * p.2))))
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    simpa only [one_mul] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℝ => (1 : ℝ))
        (volume.restrict (Ico (0 : ℝ) 1))).mul_prod hradial
  apply integrableOn_standardStrip_of_coordinates
  apply hmajorant.mono'
  · have hcont := petersson_continuous ((2 * w : ℕ) : ℤ)
      (seed_mdifferentiable n).continuous (ModularFormClass.continuous f)
    unfold coordinateAreaIntegrand complexAreaIntegrand
    exact ((measurable_const.div (measurable_snd.pow_const 2)).smul
      (hcont.measurable.comp (measurable_ofComplex_chart.comp
        Complex.measurableEquivRealProd.symm.measurable))).aestronglyMeasurable
  · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ico (0 : ℝ) 1)).prod
        (volume.restrict (Ioi (0 : ℝ)))), p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)
    filter_upwards [hae] with p hp
    have hy : 0 < p.2 := hp.2
    have him : (ofComplex (⟨p.1, p.2⟩ : ℂ)).im = p.2 := by
      rw [ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hy]
      rfl
    change ‖(1 / p.2 ^ 2 : ℝ) • petersson (2 * w : ℕ) (seed n) f
      (ofComplex (⟨p.1, p.2⟩ : ℂ))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / p.2 ^ 2)]
    have hb := mul_le_mul_of_nonneg_left (hf (ofComplex (⟨p.1, p.2⟩ : ℂ)))
      (by positivity : 0 ≤ 1 / p.2 ^ 2)
    rw [him] at hb
    convert hb using 1
    have he : p.2 ^ w = p.2 ^ (w - 2) * p.2 ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hw]
    rw [he]
    field_simp

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/Laplace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

def laplaceIntegrand (j : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ j * Complex.exp (-s * t)

lemma laplaceIntegrand_integrable (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (laplaceIntegrand j s) (Ioi (0 : ℝ)) := by
  apply (integrable_norm_iff (by unfold laplaceIntegrand; fun_prop)).mp
  apply (scaled_powerExp_integrable_Ioi j hs).congr_fun _ measurableSet_Ioi
  intro t ht
  simp only [laplaceIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul]

lemma laplaceIntegrand_tendsto_zero (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (laplaceIntegrand j s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) s.re hs
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [laplaceIntegrand, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_natCast, neg_mul]

theorem integral_laplaceIntegrand (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), laplaceIntegrand j s t) = (j.factorial : ℂ) / s ^ (j + 1) := by
  have hsne : s ≠ 0 := by intro he; simpa [he] using hs
  induction j with
  | zero =>
    have hh := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simpa [laplaceIntegrand] using hh
  | succ j ih =>
    have hderiv (t : ℝ) :
        HasDerivAt (laplaceIntegrand (j + 1) s)
          (((j + 1 : ℕ) : ℂ) * laplaceIntegrand j s t - s * laplaceIntegrand (j + 1) s t) t := by
      have hp := (hasDerivAt_id (t : ℂ)).pow (j + 1)
      have he := ((hasDerivAt_id (t : ℂ)).const_mul (-s)).cexp
      have hh := (hp.mul he).comp_ofReal
      convert hh using 1
      · rfl
      · simp only [laplaceIntegrand, Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one]
        push_cast
        ring
    have hint := ((laplaceIntegrand_integrable j hs).const_mul ((j + 1 : ℕ) : ℂ)).sub
      ((laplaceIntegrand_integrable (j + 1) hs).const_mul s)
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hderiv t) hint (laplaceIntegrand_tendsto_zero (j + 1) hs)
    simp only [laplaceIntegrand, Complex.ofReal_zero, zero_pow (by omega : j + 1 ≠ 0),
      mul_zero, Complex.exp_zero, zero_mul, sub_zero] at hh
    change (∫ t in Ioi (0 : ℝ), ((j + 1 : ℕ) : ℂ) * laplaceIntegrand j s t -
      s * laplaceIntegrand (j + 1) s t) = 0 at hh
    rw [integral_sub ((laplaceIntegrand_integrable j hs).const_mul _)
      ((laplaceIntegrand_integrable (j + 1) hs).const_mul _),
      integral_const_mul, integral_const_mul, ih, sub_eq_zero] at hh
    apply mul_left_cancel₀ hsne
    calc
      _ = ((j + 1 : ℕ) : ℂ) * ((j.factorial : ℂ) / s ^ (j + 1)) := hh.symm
      _ = _ := by
        rw [Nat.factorial_succ]
        push_cast
        simp only [pow_succ]
        field_simp

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/Unfolding.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise

lemma seed_translate (n : ℕ) (m : ℤ) (z : UpperHalfPlane) :
    seed n ((m : ℝ) +ᵥ z) = seed n z := by
  simp_rw [seed_eq_maass]
  exact MaassPoincare.seed_translate n m _ z

lemma petersson_seed_invariant_infinity {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (h : effectiveInfinity N) (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (seed n) f (h • z) =
      petersson (2 * w : ℕ) (seed n) f z := by
  obtain ⟨m, hm⟩ := effectiveInfinity_exists_translation h
  rw [hm]
  have hf : f ((m : ℝ) +ᵥ z) = f z := by
    apply SlashInvariantForm.vAdd_apply_of_mem_strictPeriods
    simp only [CongruenceSubgroup.strictPeriods_Gamma0, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by simp⟩
  simp only [petersson, seed_translate, hf, vadd_im]

lemma term_eq_slash_representative {N : ℕ} (w n : ℕ) (q : CuspCoset N) :
    term w n q = seed n ∣[((2 * w : ℕ) : ℤ)] (representative q).val := by
  have he : mkCoset (representative q) = q := Quotient.out_eq q
  calc
    _ = term w n (mkCoset (representative q)) := congrArg (term w n) he.symm
    _ = _ := rfl

lemma petersson_term_eq_comp {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (q : CuspCoset N) (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (term w n q) f z =
      petersson (2 * w : ℕ) (seed n) f (cuspRepresentative q • z) := by
  rw [term_eq_slash_representative, cuspRepresentative_smul]
  have hf : (f : UpperHalfPlane → ℂ) ∣[((2 * w : ℕ) : ℤ)] (representative q).val = f :=
    SlashInvariantForm.slash_action_eqn f _ ⟨(representative q).val, (representative q).property, rfl⟩
  conv_lhs => arg 3; rw [← hf]
  exact petersson_slash_SL _ _ _ _ _

lemma petersson_series_eq_tsum {N : ℕ} (w n : ℕ) (f : Forms N (2 * w))
    (z : UpperHalfPlane) :
    petersson (2 * w : ℕ) (series N w n) f z =
      ∑' q : CuspCoset N, petersson (2 * w : ℕ) (term w n q) f z := by
  simp only [petersson, series, Complex.conj_tsum, ← tsum_mul_right]

theorem petersson_cuspForm_unfold {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n)
    (f : Forms N (2 * w)) :
    (∫ z in congruenceDomain N, petersson (2 * w : ℕ) (cuspForm (N := N) hw hn) f z) =
      ∫ z in standardStrip, petersson (2 * w : ℕ) (seed n) f z := by
  let H : UpperHalfPlane → ℂ := petersson (2 * w : ℕ) (seed n) f
  have hperiodic := petersson_seed_invariant_infinity w n f
  have hstrip : IntegrableOn H standardStrip :=
    integrableOn_petersson_seed_standardStrip hw hn f
  have hwhole : IntegrableOn H (unfoldedDomain N) :=
    ((isFundamentalDomain_unfoldedDomain N).integrableOn_iff
      (isFundamentalDomain_standardStrip N) hperiodic).mpr hstrip
  have hpieces (q : CuspCoset N) : MeasurableSet (cuspRepresentative q • congruenceDomain N) :=
    ((isOpen_congruenceDomain N).smul _).measurableSet
  have hterm (q : CuspCoset N) :
      IntegrableOn (petersson (2 * w : ℕ) (term w n q) f) (congruenceDomain N) := by
    have hp : IntegrableOn H (cuspRepresentative q • congruenceDomain N) :=
      hwhole.mono_set (subset_iUnion (fun r => cuspRepresentative r • congruenceDomain N) q)
    have hmp := (measurePreserving_smul (cuspRepresentative q) volume).restrict_image_emb
      (measurableEmbedding_const_smul _) (congruenceDomain N)
    rw [image_smul] at hmp
    have hh := (hmp.integrable_comp_emb (measurableEmbedding_const_smul _)).mpr hp
    have he : petersson (2 * w : ℕ) (term w n q) f = H ∘ (cuspRepresentative q • ·) :=
      funext (petersson_term_eq_comp w n f q)
    rwa [← he] at hh
  have hnorm (q : CuspCoset N) :
      (∫ z in congruenceDomain N, ‖petersson (2 * w : ℕ) (term w n q) f z‖) =
        ∫ z in cuspRepresentative q • congruenceDomain N, ‖H z‖ := by
    simp_rw [petersson_term_eq_comp]
    have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖H z‖) (congruenceDomain N)
    rw [image_smul] at hh
    exact hh.symm
  have hsum : Summable (fun q : CuspCoset N =>
      ∫ z in congruenceDomain N, ‖petersson (2 * w : ℕ) (term w n q) f z‖) := by
    simp_rw [hnorm]
    exact (hasSum_integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole.norm).summable
  change (∫ z in congruenceDomain N, petersson (2 * w : ℕ) (series N w n) f z) = _
  calc
    _ = ∑' q : CuspCoset N,
        ∫ z in congruenceDomain N, petersson (2 * w : ℕ) (term w n q) f z := by
      simp_rw [petersson_series_eq_tsum]
      exact (integral_tsum_of_summable_integral_norm hterm hsum).symm
    _ = ∑' q : CuspCoset N, ∫ z in cuspRepresentative q • congruenceDomain N, H z := by
      apply tsum_congr
      intro q
      simp_rw [petersson_term_eq_comp]
      have hh := (measurePreserving_smul (cuspRepresentative q) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul _) H (congruenceDomain N)
      rw [image_smul] at hh
      exact hh.symm
    _ = ∫ z in unfoldedDomain N, H z :=
      (integral_iUnion hpieces (unfoldedDomain_pieces_disjoint N) hwhole).symm
    _ = _ := (isFundamentalDomain_unfoldedDomain N).setIntegral_eq
      (isFundamentalDomain_standardStrip N) hperiodic

theorem peterssonVector_inner_unfold {N w n : ℕ} [NeZero N] (hw : 2 ≤ w) (hn : 0 < n)
    (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (cuspForm (N := N) hw hn)) (peterssonVector f) =
      ∫ z in standardStrip, petersson (2 * w : ℕ) (seed n) f z := by
  rw [peterssonVector_inner, petersson_cuspForm_unfold]

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/DoubleHeight/GeometricIntegrability.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set KuznetsovRadial


def geometricSupportBox (l U k x : ℝ) : Set (ℝ × ℝ) :=
  Icc l U ×ˢ Icc (-(x ^ 2 / (l * k) + 1)) (x ^ 2 / (l * k) + 1)

lemma geometricProfileKernel_support {g h : ℝ → ℂ} {l U k V α β x : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V)
    {p : ℝ × ℝ} (hp : geometricProfileKernel g h α β x p.1 p.2 ≠ 0) : p ∈ geometricSupportBox l U k x := by
  have hg : g p.1 ≠ 0 := by
    intro hz
    exact hp (by simp only [geometricProfileKernel, hz, zero_mul, zero_smul, smul_zero])
  have hh : h (x ^ 2 / (p.1 * (1 + p.2 ^ 2))) ≠ 0 := by
    intro hz
    exact hp (by simp only [geometricProfileKernel, hz, map_zero, mul_zero, zero_mul, zero_smul, smul_zero])
  have hr := hgcut _ hg
  have hz := (hhcut _ hh).1
  have hpos : 0 < p.1 := hl.trans_le hr.1
  have hden := (le_div_iff₀ (mul_pos hpos (by positivity : (0 : ℝ) < 1 + p.2 ^ 2))).mp hz
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.1 hk.le) (sq_nonneg p.2)
  have hsq : p.2 ^ 2 ≤ x ^ 2 / (l * k) := by
    apply (le_div_iff₀ (mul_pos hl hk)).mpr
    nlinarith [mul_pos hk hpos]
  have hR : 0 ≤ x ^ 2 / (l * k) := div_nonneg (sq_nonneg x) (mul_pos hl hk).le
  have habs : |p.2| ≤ x ^ 2 / (l * k) + 1 := by nlinarith [sq_abs p.2, sq_nonneg (|p.2| - 1)]
  exact ⟨hr, abs_le.mp habs⟩

lemma continuousOn_geometricProfileKernel {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k α β x : ℝ} (hl : 0 < l) :
    ContinuousOn (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2) (geometricSupportBox l U k x) := by
  have hr : ∀ p ∈ geometricSupportBox l U k x, p.1 ≠ 0 := fun p hp => (hl.trans_le hp.1.1).ne'
  have hsqrt : ∀ p ∈ geometricSupportBox l U k x, Real.sqrt (1 + p.2 ^ 2) ≠ 0 :=
    fun p _ => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : ∀ p ∈ geometricSupportBox l U k x, p.1 * (1 + p.2 ^ 2) ≠ 0 :=
    fun p hp => mul_ne_zero (hr p hp) (by positivity)
  have hz : ContinuousOn (fun p : ℝ × ℝ => x ^ 2 / (p.1 * (1 + p.2 ^ 2))) (geometricSupportBox l U k x) :=
    continuousOn_const.div (continuous_fst.continuousOn.mul
      ((continuous_const.add (continuous_snd.pow 2)).continuousOn)) hden
  have hfactor : ContinuousOn (fun p : ℝ × ℝ => 1 / (p.1 * Real.sqrt (1 + p.2 ^ 2))) (geometricSupportBox l U k x) :=
    continuousOn_const.div (continuous_fst.continuousOn.mul
      ((Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.pow 2))).continuousOn))
        (fun p hp => mul_ne_zero (hr p hp) (hsqrt p hp))
  have hreal : ContinuousOn (fun p : ℝ × ℝ => p.2 * (α * p.1 + β * (x ^ 2 / (p.1 * (1 + p.2 ^ 2)))))
      (geometricSupportBox l U k x) := continuous_snd.continuousOn.mul
    ((continuousOn_const.mul continuous_fst.continuousOn).add (continuousOn_const.mul hz))
  have hphase : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((2 * Real.pi * Complex.I) *
      (((p.2 * (α * p.1 + β * (x ^ 2 / (p.1 * (1 + p.2 ^ 2))))) : ℝ) : ℂ))) (geometricSupportBox l U k x) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hreal))
  exact hfactor.smul (((hg.comp continuous_fst).continuousOn.mul
    (Complex.continuous_conj.comp_continuousOn (hh.comp_continuousOn hz))).mul hphase)

theorem integrable_geometricProfileKernel {g h : ℝ → ℂ} (hg : Continuous g) (hh : Continuous h)
    {l U k V α β x : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hgcut : ∀ r, g r ≠ 0 → l ≤ r ∧ r ≤ U) (hhcut : ∀ z, h z ≠ 0 → k ≤ z ∧ z ≤ V) :
    Integrable (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2) := by
  have hc : IsCompact (geometricSupportBox l U k x) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (fun p : ℝ × ℝ => geometricProfileKernel g h α β x p.1 p.2)
      (geometricSupportBox l U k x) (volume : Measure (ℝ × ℝ)) :=
    (continuousOn_geometricProfileKernel hg hh hl).integrableOn_compact hc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro p hp
  by_contra hn
  exact hp (geometricProfileKernel_support hl hk hgcut hhcut hn)

end
end Erdos287.DoubleHeight
end
end

-- Source: Erdos287/MaassPoincare/MixedInnerProduct.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory
open scoped MatrixGroups ComplexConjugate InnerProductSpace


variable {u v : ℕ} (w : Data u v) (hu : 0 < u) (hv : 0 < v)

lemma series_normalized_invariant (n : ℤ) (φ : ℝ → ℂ)
    (g : CongruenceSubgroup.Gamma0 (u * v)) (z : UpperHalfPlane) :
    series (u * v) n φ (w.element hu • (g.val • z)) = series (u * v) n φ (w.element hu • z) := by
  obtain ⟨δ, hδ, he⟩ := w.conjugate_exists hu g.val g.property
  have hmul : w.element hu * realEmbedding g.val = realEmbedding δ * w.element hu := by
    have hh := congrArg (fun A => A * w.element hu) he
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  rw [← realEmbedding_smul, ← mul_smul, hmul, mul_smul, realEmbedding_smul]
  exact series_invariant n φ ⟨δ, hδ⟩ _

include hv

lemma surface_pairing_normalized_unfold (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    (∫ q : CongruenceSurface (u * v), seriesOnSurface (u * v) n φ q *
      conj (seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q)) ∂quotientArea (u * v)) =
      ∫ z in standardStrip, seed n φ z * conj (series (u * v) m ψ (w.element hu • z)) := by
  have hP := measurable_seriesOnSurface (Nat.mul_pos hu hv) n hφ hb (fun y hy => (hφcut y hy).1)
  have hQ := measurable_seriesOnSurface (Nat.mul_pos hu hv) m hψ hc (fun y hy => (hψcut y hy).1)
  have hm : Measurable (fun q : CongruenceSurface (u * v) => seriesOnSurface (u * v) n φ q *
      conj (seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q))) :=
    hP.mul (Complex.continuous_conj.measurable.comp (hQ.comp (CuspTransport.surfaceEquiv w hu).measurable))
  have hπ : Measurable (surfaceProjection (u * v)) := measurable_quotient_mk''
  calc
    _ = ∫ z in congruenceDomain (u * v), series (u * v) n φ z *
        conj (series (u * v) m ψ (w.element hu • z)) := by
      rw [quotientArea, integral_map hπ.aemeasurable hm.aestronglyMeasurable]
      apply setIntegral_congr_fun (isOpen_congruenceDomain (u * v)).measurableSet
      intro z hz
      dsimp only
      rw [CuspTransport.surfaceEquiv_projection, seriesOnSurface_projection, seriesOnSurface_projection]
    _ = _ := by
      have hcont : Continuous (fun z => conj (series (u * v) m ψ (w.element hu • z))) :=
        Complex.continuous_conj.comp ((series_continuous (Nat.mul_pos hu hv) m hψ hc
          (fun y hy => (hψcut y hy).1)).comp (continuous_const_smul _))
      exact (integrable_and_unfold_series_mul (Nat.mul_pos hu hv) n hφ hb hφcut hcont
        (fun g z => congrArg conj (series_normalized_invariant w hu m ψ g z))).2

lemma poincareL2_inner_normalized_unfold (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) =
      ∫ z in standardStrip, seed n φ z * conj (series (u * v) m ψ (w.element hu • z)) := by
  rw [L2.inner_def]
  apply Eq.trans _ (surface_pairing_normalized_unfold w hu hv n m hφ hψ hb hc hφcut hψcut)
  apply integral_congr_ae
  have hP := (memLp_seriesOnSurface (Nat.mul_pos hu hv) n hφ hb hφcut).coeFn_toLp
  have hQ := CuspTransport.unitary_rep_ae w hu (memLp_seriesOnSurface (Nat.mul_pos hu hv) m hψ hc hψcut)
  filter_upwards [hP, hQ] with q hp hq
  change (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) q = seriesOnSurface (u * v) n φ q at hp
  change (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut)) q =
    seriesOnSurface (u * v) m ψ (CuspTransport.surfaceEquiv w hu q) at hq
  rw [RCLike.inner_apply, hp, hq]

lemma poincareL2_inner_normalized_height (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w hu (poincareL2 (Nat.mul_pos hu hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos hu hv) n hφ hb hφcut) =
      ∫ y in Set.Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) •
        (φ y * conj (heightFourierCoefficient (fun z => series (u * v) m ψ (w.element hu • z)) n y)) := by
  rw [poincareL2_inner_normalized_unfold w hu hv n m hφ hψ hb hc hφcut hψcut]
  exact integral_seed_pairing_eq_height n hφ hb hφcut
    ((series_continuous (Nat.mul_pos hu hv) m hψ hc (fun y hy => (hψcut y hy).1)).comp (continuous_const_smul _))

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/MixedGram.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open CuspNormalizer MeasureTheory Set
open scoped ComplexConjugate


def realModulusGram (n m : ℤ) (φ ψ : ℝ → ℂ) (q : ℝ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, realGramKernel n m φ ψ q (y, t)

def mixedGramHeightTerm {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) (y : ℝ) : ℂ :=
  (1 / y ^ 2 : ℝ) •
    (φ y * conj (mixedKloostermanSum q m n * ∫ t : ℝ, rationalGeometricKernel m n ψ (mixedRealModulus q) y t))

lemma mixedGramHeightTerm_eq {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) (y : ℝ) :
    mixedGramHeightTerm n m φ ψ q y =
      conj (mixedKloostermanSum q m n) * ∫ t : ℝ, realGramKernel n m φ ψ (mixedRealModulus q) (y, t) := by
  rw [integral_realGramKernel_horizontal]
  unfold mixedGramHeightTerm
  rw [map_mul]
  simp only [Complex.real_smul]
  ring

lemma integrableOn_mixedGramHeightTerm {u v : ℕ} (hu : 0 < u) (n m : ℤ)
    {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (q : MixedModulus u v)
    {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) :
    IntegrableOn (mixedGramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) := by
  have hi := (integrable_realGram_height n m hφ hψ (mixedRealModulus q) (mixedRealModulus_one_le hu q)
    hb hc hφcut hψcut).const_mul (conj (mixedKloostermanSum q m n))
  have he : mixedGramHeightTerm n m φ ψ q = fun y => conj (mixedKloostermanSum q m n) *
      ((1 / y ^ 2 : ℝ) • (φ y * conj (∫ t : ℝ, rationalGeometricKernel m n ψ (mixedRealModulus q) y t))) := by
    funext y
    rw [mixedGramHeightTerm_eq, integral_realGramKernel_horizontal]
  rw [he]
  exact hi.integrableOn

lemma integral_mixedGramHeightTerm {u v : ℕ} (n m : ℤ) (φ ψ : ℝ → ℂ) (q : MixedModulus u v) :
    (∫ y in Ioi (0 : ℝ), mixedGramHeightTerm n m φ ψ q y) =
      conj (mixedKloostermanSum q m n) * realModulusGram n m φ ψ (mixedRealModulus q) := by
  simp_rw [mixedGramHeightTerm_eq]
  rw [integral_const_mul]
  rfl

lemma height_pairing_mixed_geometric_finite {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ ψ : ℝ → ℂ} (hψ : Continuous ψ) {b B c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y) {y : ℝ} (hy : 0 < y) :
    (1 / y ^ 2 : ℝ) • (φ y * conj (heightFourierCoefficient
      (fun z => series (u * v) m ψ (w.element (by omega) • z)) n y)) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc, mixedGramHeightTerm n m φ ψ q y := by
  classical
  by_cases hzero : φ y = 0
  · simp only [hzero, zero_mul, smul_zero, mixedGramHeightTerm, Finset.sum_const_zero]
  · rw [heightFourierCoefficient_eq _ _ hy,
      fourierCoefficient_series_mixed_geometric_finite w hu hv m n hψ hb hc hψcut (hφcut y hzero).1]
    simp_rw [geometricFourierKernel_eq_rational]
    simp only [map_sum, Finset.mul_sum, Finset.smul_sum, mixedGramHeightTerm]

theorem poincareL2_inner_mixed_geometric {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n m : ℤ) {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {b B c C : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hφcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) (hψcut : ∀ y, ψ y ≠ 0 → c ≤ y ∧ y ≤ C) :
    inner ℂ (CuspTransport.unitary w (by omega) (poincareL2 (Nat.mul_pos (by omega) hv) m hψ hc hψcut))
      (poincareL2 (Nat.mul_pos (by omega) hv) n hφ hb hφcut) =
      ∑ q ∈ mixedActiveModuliFinset (by omega : 0 < u) hv hb hc,
        conj (mixedKloostermanSum q m n) * realModulusGram n m φ ψ (mixedRealModulus q) := by
  classical
  let s := mixedActiveModuliFinset (by omega : 0 < u) hv hb hc
  have hterms (q : MixedModulus u v) : IntegrableOn (mixedGramHeightTerm n m φ ψ q) (Ioi (0 : ℝ)) :=
    integrableOn_mixedGramHeightTerm (by omega) n m hφ hψ q hb hc hφcut (fun y hy => (hψcut y hy).1)
  rw [poincareL2_inner_normalized_height w (by omega) hv n m hφ hψ hb hc hφcut hψcut]
  calc
    _ = ∫ y in Ioi (0 : ℝ), ∑ q ∈ s, mixedGramHeightTerm n m φ ψ q y := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact height_pairing_mixed_geometric_finite w hu hv n m hψ hb hc hφcut
        (fun y hy => (hψcut y hy).1) hy
    _ = _ := by
      rw [integral_finsetSum s (fun q _ => hterms q)]
      simp_rw [integral_mixedGramHeightTerm]
      rfl

end
end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/RealGeometricProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

noncomputable section

open MeasureTheory Set KuznetsovRadial PoincareBound
open scoped ComplexConjugate

lemma realGramKernel_sqrtProfile_explicit (n m : ℤ) (g h : ℝ → ℂ) (a b y t : ℝ) (q : ℝ) :
    realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t) =
      (Real.sqrt y * Real.sqrt (y / (q ^ 2 * (t ^ 2 + y ^ 2))) / y ^ 2 : ℝ) •
        (g (a * y) * conj (h (b * (y / (q ^ 2 * (t ^ 2 + y ^ 2))))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((((n : ℝ) * t + (m : ℝ) * t / (q ^ 2 * (t ^ 2 + y ^ 2))) : ℝ) : ℂ))) := by
  let D := q ^ 2 * (t ^ 2 + y ^ 2)
  change (1 / y ^ 2 : ℝ) •
    (sqrtProfile g a y * conj (sqrtProfile h b (y / D) * phase m (-t / D) * phase (-n) t)) = _
  rw [mul_assoc (sqrtProfile h b (y / D)), map_mul, conjugate_rational_phases n m D t]
  simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, D]
  push_cast
  ring

lemma realGramKernel_logCoordinate (n m : ℤ) (g h : ℝ → ℂ) (a b s : ℝ) (q : ℝ)
    (hq : 0 < q) {y : ℝ} (hy : 0 < y) :
    y • realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, y * s) =
      (1 / (q * y * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (g (a * y) * conj (h (b / (q ^ 2 * y * (1 + s ^ 2)))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((s * ((n : ℝ) * y + (m : ℝ) / (q ^ 2 * y * (1 + s ^ 2))) : ℝ) : ℂ))) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have hv : b * (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      b / (q ^ 2 * y * (1 + s ^ 2)) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  have hphase : (n : ℝ) * (y * s) + (m : ℝ) * (y * s) / (q ^ 2 * ((y * s) ^ 2 + y ^ 2)) =
      s * ((n : ℝ) * y + (m : ℝ) / (q ^ 2 * y * (1 + s ^ 2))) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [realGramKernel_sqrtProfile_explicit, hv, hphase, smul_smul,
    sqrt_inverted_height_product hq0 hy]
  congr 1
  field_simp

lemma realGramKernel_normalized (n m : ℤ) (g h : ℝ → ℂ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (q : ℝ) (hq : 0 < q) (s : ℝ) :
    a⁻¹ • ((r / a) • realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) =
      (1 / (q : ℝ) : ℝ) • geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) r s := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hx : (Real.sqrt (a * b) / q) ^ 2 = (a * b) / q ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hz : (Real.sqrt (a * b) / q) ^ 2 / (r * (1 + s ^ 2)) =
      b / (q ^ 2 * (r / a) * (1 + s ^ 2)) := by
    rw [hx]
    field_simp
  have hp : s * ((n : ℝ) * (r / a) + (m : ℝ) / (q ^ 2 * (r / a) * (1 + s ^ 2))) =
      s * (((n : ℝ) / a) * r + ((m : ℝ) / b) *
        ((Real.sqrt (a * b) / q) ^ 2 / (r * (1 + s ^ 2)))) := by
    rw [hz]
    field_simp
  rw [realGramKernel_logCoordinate n m g h a b s q hq (div_pos hr ha), smul_smul]
  unfold geometricProfileKernel
  rw [hz, hp, show a * (r / a) = r by field_simp]
  rw [hz, smul_smul]
  congr 1
  field_simp

theorem realModulusGram_sqrtProfile_eq_geometricProfile (n m : ℤ) (g h : ℝ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℝ) (hq : 0 < q) :
    realModulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      (1 / (q : ℝ) : ℝ) • geometricProfile g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun y => ∫ t : ℝ, realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t))
    0 (inv_pos.mpr ha)
  have hheight : realModulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      a⁻¹ • ∫ r in Ioi (0 : ℝ), ∫ t : ℝ,
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
    simpa only [realModulusGram, mul_zero, mul_comm a⁻¹, ← div_eq_mul_inv, zero_div] using hscale.symm
  have hhorizontal (r : ℝ) (hr : 0 < r) :
      (∫ t : ℝ, realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) =
        (r / a) • ∫ s : ℝ,
          realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s) := by
    have hy : 0 < r / a := div_pos hr ha
    have hh := congrArg (fun z : ℂ => (r / a) • z) (Measure.integral_comp_mul_left
      (fun t => realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) (r / a))
    simp only [smul_smul, abs_of_pos (inv_pos.mpr hy), mul_inv_cancel₀ hy.ne', one_smul] at hh
    exact hh.symm
  calc
    _ = ∫ r in Ioi (0 : ℝ), a⁻¹ • ∫ t : ℝ,
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
      rw [hheight, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, a⁻¹ • ((r / a) •
        realGramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hhorizontal r hr, integral_smul, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, (1 / (q : ℝ) : ℝ) •
        geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b) (Real.sqrt (a * b) / q) r s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      apply integral_congr_ae
      filter_upwards [] with s
      exact realGramKernel_normalized n m g h ha hb hr q hq s
    _ = _ := by
      simp_rw [integral_smul]
      rfl

theorem realModulusGram_scaled_eq_diGeometricProfile (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (g h : ℝ → ℂ) (q : ℝ) (hq : 0 < q) :
    realModulusGram n m (sqrtProfile g (n.natAbs : ℝ)) (sqrtProfile h (m.natAbs : ℝ)) q =
      (1 / q : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
        (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) := by
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hma : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  rw [realModulusGram_sqrtProfile_eq_geometricProfile n m g h hna hma q hq,
    signedFrequencyRatio, signedFrequencyRatio, diGeometricProfile]
  have harg : (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) /
      (4 * Real.pi) = Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q := by
    field_simp
  rw [harg]

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/FullSpectrumBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve

theorem NativeSpectralBasis.fixed_full_spectrum {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((k + 1).factorial : ℝ) *
      (∑' j : B.index, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ ^ 2) ≤
      1000 * (k + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  intro J
  rw [← Finset.mul_sum]
  exact fixed_holomorphic_large_sieve (NeZero.pos N) B.forms B.orthonormal J I a hP hn hnP

theorem fixed_holomorphic_full_spectrum {N k : ℕ} [NeZero N]
    (I : Finset ℕ) (a : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ((k + 1).factorial : ℝ) *
      (∑' j : (nAtiveSpectralBasis N (k + 2)).index,
        ‖∑ n ∈ I, a n * normalizedCoefficient ((nAtiveSpectralBasis N (k + 2)).forms j) n‖ ^ 2) ≤
      1000 * (k + 2 : ℕ) * (1 + P / N) * ∑ n ∈ I, ‖a n‖ ^ 2 :=
  (nAtiveSpectralBasis N (k + 2)).fixed_full_spectrum I a hP hn hnP

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/FactorialSpectrumBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve

lemma NativeSpectralBasis.factorial_finite_bilinear {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (J : Finset B.index) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (k.factorial : ℝ) *
      (∑ j ∈ J, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) ≤
      400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  let A : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2
  let Bm : ℝ := ∑ n ∈ I, ‖b n‖ ^ 2
  let C : ℝ := 400 * (1 + P / N)
  let f : ℝ := k.factorial
  let x : B.index → ℝ := fun j => ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖
  let y : B.index → ℝ := fun j => ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ Bm := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hx : f * (∑ j ∈ J, x j ^ 2) ≤ C * A :=
    fixed_holomorphic_large_sieve_factorial (NeZero.pos N) B.forms B.orthonormal J I a hP hn hnP
  have hy : f * (∑ j ∈ J, y j ^ 2) ≤ C * Bm :=
    fixed_holomorphic_large_sieve_factorial (NeZero.pos N) B.forms B.orthonormal J I b hP hn hnP
  have hxy := Finset.sum_mul_sq_le_sq_mul_sq J x y
  have hs : (f * (∑ j ∈ J, x j * y j)) ^ 2 ≤
      (C * Real.sqrt A * Real.sqrt Bm) ^ 2 := by
    calc
      _ = f ^ 2 * (∑ j ∈ J, x j * y j) ^ 2 := by ring
      _ ≤ f ^ 2 * ((∑ j ∈ J, x j ^ 2) * (∑ j ∈ J, y j ^ 2)) :=
        mul_le_mul_of_nonneg_left hxy (sq_nonneg f)
      _ = (f * (∑ j ∈ J, x j ^ 2)) * (f * (∑ j ∈ J, y j ^ 2)) := by ring
      _ ≤ (C * A) * (C * Bm) := mul_le_mul hx hy
        (mul_nonneg hf (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (mul_nonneg hC hA)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  exact (sq_le_sq₀ (mul_nonneg hf (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp hs

lemma NativeSpectralBasis.bilinear_summable {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun j : B.index =>
      ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply summable_of_sum_le (c :=
    (400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
      Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)) / k.factorial)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro J
  apply (le_div_iff₀ hf).mpr
  simpa only [mul_comm] using B.factorial_finite_bilinear J I a b hP hn hnP

lemma NativeSpectralBasis.factorial_full_bilinear {N k : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (k + 2)) (I : Finset ℕ) (a b : ℕ → ℂ)
    {P : ℝ} (hP : 0 < P) (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    (k.factorial : ℝ) *
      (∑' j : B.index, ‖∑ n ∈ I, a n * normalizedCoefficient (B.forms j) n‖ *
        ‖∑ n ∈ I, b n * normalizedCoefficient (B.forms j) n‖) ≤
      400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  rw [← tsum_mul_left]
  apply Real.tsum_le_of_sum_le (fun _ => by positivity)
  intro J
  rw [← Finset.mul_sum]
  exact B.factorial_finite_bilinear J I a b hP hn hnP

end
end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/MaassPoincare/Conjugation/Basic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ}

def conjugate (u : Lp ℂ 2 (quotientArea N)) : Lp ℂ 2 (quotientArea N) := star u

lemma conjugate_ae (u : Lp ℂ 2 (quotientArea N)) :
    conjugate u =ᵐ[quotientArea N] fun q => conj (u q) := Lp.coeFn_star u

@[simp] lemma conjugate_conjugate (u : Lp ℂ 2 (quotientArea N)) :
    conjugate (conjugate u) = u := star_star u

@[simp] lemma conjugate_zero : conjugate (0 : Lp ℂ 2 (quotientArea N)) = 0 := by
  apply Lp.ext
  filter_upwards [conjugate_ae (0 : Lp ℂ 2 (quotientArea N)), Lp.coeFn_zero ℂ 2 (quotientArea N)] with q hq hz
  simpa only [hq, hz, Pi.zero_apply, map_zero]

@[simp] lemma conjugate_add (u v : Lp ℂ 2 (quotientArea N)) :
    conjugate (u + v) = conjugate u + conjugate v := by
  apply Lp.ext
  filter_upwards [conjugate_ae (u + v), conjugate_ae u, conjugate_ae v,
    Lp.coeFn_add u v, Lp.coeFn_add (conjugate u) (conjugate v)] with q hsum hu hv hA hB
  simp only [hsum, hA, hB, Pi.add_apply, hu, hv, map_add]

@[simp] lemma conjugate_smul (c : ℂ) (u : Lp ℂ 2 (quotientArea N)) :
    conjugate (c • u) = conj c • conjugate u := by
  apply Lp.ext
  filter_upwards [conjugate_ae (c • u), conjugate_ae u, Lp.coeFn_smul c u,
    Lp.coeFn_smul (conj c) (conjugate u)] with q hA hu hB hC
  simp only [hA, hB, hC, hu, Pi.smul_apply, smul_eq_mul, map_mul]

lemma conjugate_inner (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (conjugate u) (conjugate v) = conj (inner ℂ u v) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugate_ae u, conjugate_ae v] with q hu hv
  simp only [hu, hv, RCLike.inner_apply, map_mul, Complex.conj_conj]

@[simp] lemma conjugate_norm (u : Lp ℂ 2 (quotientArea N)) : ‖conjugate u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), conjugate_inner]
  rfl

def antiunitary : Lp ℂ 2 (quotientArea N) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (quotientArea N) where
  toFun := conjugate
  invFun := conjugate
  left_inv := conjugate_conjugate
  right_inv := conjugate_conjugate
  map_add' := conjugate_add
  map_smul' := conjugate_smul
  norm_map' := conjugate_norm

lemma conjugate_inner_left (u v : Lp ℂ 2 (quotientArea N)) :
    inner ℂ (conjugate u) v = conj (inner ℂ u (conjugate v)) := by
  simpa using conjugate_inner u (conjugate v)

end

end Erdos287.MaassPoincare.Conjugation
end
end

-- Source: Erdos287/MaassPoincare/Conjugation/Seeds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

lemma contDiff_conj {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y => conj (φ y)) :=
  Complex.conjCLE.contDiff.comp hφ

lemma conjugate_support {φ : ℝ → ℂ} {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∀ y, conj (φ y) ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  exact hcut y (by simpa using hy)

lemma seed_conj (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed (-n) (fun y => conj (φ y)) z = conj (seed n φ z) := by
  simp only [seed, map_mul, ← Complex.exp_conj, map_intCast, Int.cast_neg,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]

lemma term_conj {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term (-n) (fun y => conj (φ y)) q z = conj (term n φ q z) := by
  induction q using Quotient.inductionOn with | h g => exact seed_conj n φ (g.val • z)

lemma series_conj (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N (-n) (fun y => conj (φ y)) z = conj (series N n φ z) := by
  simp only [series, term_conj, Complex.conj_tsum]

lemma seriesOnSurface_conj (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (q : CongruenceSurface N) :
    seriesOnSurface N (-n) (fun y => conj (φ y)) q = conj (seriesOnSurface N n φ q) := by
  induction q using Quotient.inductionOn with | h z => exact series_conj N n φ z

lemma poincareL2_conj {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    poincareL2 hN (-n) (Complex.continuous_conj.comp hφ) hb (conjugate_support hcut) =
      conjugate (poincareL2 hN n hφ hb hcut) := by
  apply Lp.ext
  filter_upwards [(memLp_seriesOnSurface hN (-n) (Complex.continuous_conj.comp hφ) hb (conjugate_support hcut)).coeFn_toLp,
    conjugate_ae (poincareL2 hN n hφ hb hcut),
    (memLp_seriesOnSurface hN n hφ hb hcut).coeFn_toLp] with q hA hB hC
  exact hA.trans ((seriesOnSurface_conj N n φ q).trans (hB.trans (congrArg conj hC)).symm)

lemma iteratedDeriv_conj (k : ℕ) (φ : ℝ → ℂ) :
    iteratedDeriv k (fun y => conj (φ y)) = fun y => conj (iteratedDeriv k φ y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    exact deriv.star'

lemma laplacianHeight_conj (n : ℤ) (φ : ℝ → ℂ) :
    laplacianHeight (-n) (fun y => conj (φ y)) = fun y => conj (laplacianHeight n φ y) := by
  funext y
  rw [laplacianHeight, iteratedDeriv_conj]
  simp only [laplacianHeight, Complex.real_smul, Int.cast_neg, mul_neg, neg_sq, map_mul,
    map_sub, Complex.conj_ofReal, map_pow, map_intCast, map_natCast, map_ofNat]

lemma laplacianSeedL2_conj {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    laplacianSeedL2 hN (-n) (contDiff_conj hφ) hb (conjugate_support hcut) =
      conjugate (laplacianSeedL2 hN n hφ hb hcut) := by
  unfold laplacianSeedL2
  rw [← poincareL2_conj]
  congr 1
  exact laplacianHeight_conj n φ

end

end Erdos287.MaassPoincare.Conjugation
end
end

-- Source: Erdos287/MaassPoincare/Conjugation/Core.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {N : ℕ} (hN : 0 < N)

lemma poincareCoreGraph_conjugate {p : Lp ℂ 2 (quotientArea N) × Lp ℂ 2 (quotientArea N)}
    (hp : p ∈ poincareCoreGraph hN) : (conjugate p.1, conjugate p.2) ∈ poincareCoreGraph hN := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨n, φ, hφ, b, B, hb, hcut, rfl⟩
    apply Submodule.subset_span
    refine ⟨-n, fun y => conj (φ y), contDiff_conj hφ, b, B, hb, conjugate_support hcut, ?_⟩
    exact Prod.ext (poincareL2_conj hN n hφ.continuous hb hcut).symm
      (laplacianSeedL2_conj hN n hφ hb hcut).symm
  | zero =>
    change (conjugate 0, conjugate 0) ∈ poincareCoreGraph hN
    rw [conjugate_zero]
    exact (poincareCoreGraph hN).zero_mem
  | add p q hp hq ihp ihq =>
    change (conjugate (p.1 + q.1), conjugate (p.2 + q.2)) ∈ poincareCoreGraph hN
    rw [conjugate_add, conjugate_add]
    exact (poincareCoreGraph hN).add_mem ihp ihq
  | smul c p hp ihp =>
    change (conjugate (c • p.1), conjugate (c • p.2)) ∈ poincareCoreGraph hN
    rw [conjugate_smul, conjugate_smul]
    exact (poincareCoreGraph hN).smul_mem (conj c) ihp

lemma conjugate_mem_core_domain (x : (poincareCoreOperator hN).domain) :
    conjugate x.val ∈ (poincareCoreOperator hN).domain := by
  apply LinearPMap.mem_domain_of_mem_graph (y := conjugate (poincareCoreOperator hN x))
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_conjugate hN (poincareCoreOperator_mem_graph hN x)

lemma poincareCoreOperator_conjugate (x : (poincareCoreOperator hN).domain) :
    poincareCoreOperator hN ⟨conjugate x.val, conjugate_mem_core_domain hN x⟩ =
      conjugate (poincareCoreOperator hN x) := by
  symm
  apply (LinearPMap.image_iff _).mpr
  rw [poincareCoreOperator_graph]
  exact poincareCoreGraph_conjugate hN (poincareCoreOperator_mem_graph hN x)

def coreConjugate (x : (surfacePositiveCore hN).FormCore) : (surfacePositiveCore hN).FormCore :=
  ⟨conjugate x.val, conjugate_mem_core_domain hN x⟩

@[simp] lemma coreConjugate_value (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreInclusion (coreConjugate hN x) =
      conjugate ((surfacePositiveCore hN).coreInclusion x) := rfl

lemma coreConjugate_operator (x : (surfacePositiveCore hN).FormCore) :
    (surfacePositiveCore hN).coreOperator (coreConjugate hN x) =
      conjugate ((surfacePositiveCore hN).coreOperator x) := poincareCoreOperator_conjugate hN x

lemma coreConjugate_inner (x y : (surfacePositiveCore hN).FormCore) :
    inner ℂ (coreConjugate hN x) (coreConjugate hN y) = conj (inner ℂ x y) := by
  simp only [HilbertResolvent.PositiveCore.formCore_inner,
    HilbertResolvent.PositiveCore.formInner, coreConjugate_value, coreConjugate_operator,
    conjugate_inner, map_add]

lemma coreConjugate_norm (x : (surfacePositiveCore hN).FormCore) : ‖coreConjugate hN x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), coreConjugate_inner]
  rfl

def coreTransport : (surfacePositiveCore hN).FormCore →ₗᵢ⋆[ℂ] SurfaceFormDomain hN where
  toFun x := (coreConjugate hN x : SurfaceFormDomain hN)
  map_add' x y := by
    rw [← UniformSpace.Completion.coe_add]
    congr 1
    exact Subtype.ext (conjugate_add x.val y.val)
  map_smul' c x := by
    rw [← UniformSpace.Completion.coe_smul]
    congr 1
    exact Subtype.ext (conjugate_smul c x.val)
  norm_map' x := by
    change ‖(coreConjugate hN x : SurfaceFormDomain hN)‖ = ‖x‖
    rw [UniformSpace.Completion.norm_coe]
    exact coreConjugate_norm hN x

def formConjugate : SurfaceFormDomain hN →ₗᵢ⋆[ℂ] SurfaceFormDomain hN :=
  (coreTransport hN).fromCompletion

lemma formConjugate_value (q : SurfaceFormDomain hN) :
    (surfaceEnergyEmbedding hN).j (formConjugate hN q) =
      conjugate ((surfaceEnergyEmbedding hN).j q) := by
  refine UniformSpace.Completion.induction_on q ?_ ?_
  · exact isClosed_eq ((surfaceEnergyEmbedding hN).j.continuous.comp (formConjugate hN).continuous)
      (antiunitary.continuous.comp (surfaceEnergyEmbedding hN).j.continuous)
  · intro x
    change (surfacePositiveCore hN).inclusion ((coreTransport hN).fromCompletion
      (x : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe]
    change (surfacePositiveCore hN).inclusion (coreConjugate hN x : SurfaceFormDomain hN) = _
    rw [HilbertResolvent.PositiveCore.inclusion_coe,
      show (surfaceEnergyEmbedding hN).j (x : SurfaceFormDomain hN) =
        (surfacePositiveCore hN).coreInclusion x from (surfacePositiveCore hN).inclusion_coe x]
    rfl

@[simp] lemma formConjugate_involutive (q : SurfaceFormDomain hN) :
    formConjugate hN (formConjugate hN q) = q := by
  apply (surfaceEnergyEmbedding hN).injective
  rw [formConjugate_value, formConjugate_value, conjugate_conjugate]

lemma formConjugate_inner (q r : SurfaceFormDomain hN) :
    inner ℂ (formConjugate hN q) (formConjugate hN r) = conj (inner ℂ q r) :=
by
  refine UniformSpace.Completion.induction_on₂ q r ?_ ?_
  · exact isClosed_eq ((formConjugate hN).continuous.comp continuous_fst |>.inner
      ((formConjugate hN).continuous.comp continuous_snd))
      (Complex.continuous_conj.comp (continuous_fst.inner continuous_snd))
  · intro x y
    change inner ℂ ((coreTransport hN).fromCompletion (x : SurfaceFormDomain hN))
      ((coreTransport hN).fromCompletion (y : SurfaceFormDomain hN)) = _
    rw [LinearIsometry.fromCompletion_apply_coe, LinearIsometry.fromCompletion_apply_coe]
    change inner ℂ (coreConjugate hN x : SurfaceFormDomain hN)
      (coreConjugate hN y : SurfaceFormDomain hN) = _
    rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    exact coreConjugate_inner hN x y

end

end Erdos287.MaassPoincare.Conjugation
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedCoefficientNormalization.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open HolomorphicSieve
open scoped ComplexConjugate

theorem spectralCoefficient_cross_normalization {N k n m : ℕ} (f g : Forms N k)
    (hn : 0 < n) (hm : 0 < m) (G : ℝ) :
    (G : ℂ) * (spectralCoefficient f n * conj (spectralCoefficient g m)) =
      ((((m : ℝ) / n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ((G / (4 * Real.pi * m) ^ (k - 1) : ℝ) : ℂ) *
          (qCoefficient f n * conj (qCoefficient g m)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have he := congrArg Complex.ofReal (fourier_ratio_scale (k - 1) hnR hmR)
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one] at he
  unfold spectralCoefficient
  simp only [map_div₀, Complex.conj_ofReal]
  rw [Complex.ofReal_div]
  calc
    _ = (G : ℂ) * (1 /
        ((((4 * Real.pi * n) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((4 * Real.pi * m) ^ (((k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ))) *
            (qCoefficient f n * conj (qCoefficient g m)) := by ring
    _ = _ := by rw [← he]; ring

end
end Erdos287.HolomorphicPoincare
end
end

