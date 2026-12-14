import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack02
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack04
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 16 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/MaassPoincare/CuspTransport/Covariance.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open InnerProductSpace Laplacian
open scoped ContDiff MatrixGroups ComplexConjugate

lemma realMobius_derivative_height (g : SL(2, ℝ)) (z : UpperHalfPlane) :
    z.im ^ 2 * ‖(1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2‖ ^ 2 =
      (g • z).im ^ 2 := by
  have him : (g • z).im = z.im / Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z) := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ g) • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp only [Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  rw [him]
  simp only [norm_div, norm_one, norm_pow, Complex.normSq_eq_norm_sq, div_pow]
  ring

lemma hyperbolicLaplacian_realMobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : ContDiffAt ℝ 2 (fun w => f (UpperHalfPlane.ofComplex w)) ((g • z : UpperHalfPlane) : ℂ)) :
    hyperbolicLaplacian (fun w => f (g • w)) z = hyperbolicLaplacian f (g • z) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℂ 2 G (z : ℂ) := (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : ContDiffAt ℝ 2 F (G (z : ℂ)) := by simpa only [G, UpperHalfPlane.ofComplex_apply] using hf
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  have hs : ContDiffAt ℝ 2 (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
    rw [he]
    exact hF.comp _ (hG.restrict_scalars ℝ)
  rw [hyperbolicLaplacian_eq_nAtive hs, hyperbolicLaplacian_eq_nAtive hf, he,
    planeLaplacian_comp_holomorphic hF hG hder]
  change (-(z.im ^ 2) : ℝ) •
      ((‖(1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2‖ ^ 2 : ℝ) •
        (Δ F) (G (z : ℂ))) =
    (-((g • z).im ^ 2) : ℝ) • (Δ F) ((g • z : UpperHalfPlane) : ℂ)
  rw [smul_smul, neg_mul, realMobius_derivative_height]
  simp only [G, UpperHalfPlane.ofComplex_apply]

lemma coordinateDerivative_realMobius {f : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    coordinateDerivative (fun w => f (g • w)) z =
      (coordinateDerivative f (g • z)).comp
        (((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) := by
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 :=
    Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hder : HasDerivAt G
      ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2) (z : ℂ) := by
    simpa only [hdet, Complex.ofReal_one] using!
      (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt
  have hF : HasFDerivAt F (coordinateDerivative f (g • z)) (G (z : ℂ)) := by
    simpa only [F, coordinateDerivative, G, UpperHalfPlane.ofComplex_apply] using hf.hasFDerivAt
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  change fderiv ℝ (fun w => f (g • UpperHalfPlane.ofComplex w)) (z : ℂ) = _
  rw [he]
  exact (hF.comp _ hder.complexToReal_fderiv).fderiv

lemma dirichletDensity_realMobius {f h : UpperHalfPlane → ℂ} (g : SL(2, ℝ))
    (z : UpperHalfPlane)
    (hf : DifferentiableAt ℝ (fun w => f (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ))
    (hh : DifferentiableAt ℝ (fun w => h (UpperHalfPlane.ofComplex w))
      ((g • z : UpperHalfPlane) : ℂ)) :
    dirichletDensity (fun w => f (g • w)) (fun w => h (g • w)) z =
      dirichletDensity f h (g • z) := by
  unfold dirichletDensity
  rw [coordinateDerivative_realMobius g z hf, coordinateDerivative_realMobius g z hh]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  have he := linear_conformal_pairing (coordinateDerivative f (g • z))
    (coordinateDerivative h (g • z)) ((1 : ℂ) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ 2)
  rw [mul_comm Complex.I] at he
  rw [he, smul_smul, realMobius_derivative_height]

lemma coordinateSmooth_realMobius {f : UpperHalfPlane → ℂ} (hf : CoordinateSmooth f)
    (g : SL(2, ℝ)) : CoordinateSmooth (fun z => f (g • z)) := by
  intro z
  let F : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
  let G : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det = 1 := Matrix.SpecialLinearGroup.det_coe g
  have hg : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by rw [hdet]; norm_num
  have hG : ContDiffAt ℝ ∞ G (z : ℂ) :=
    (UpperHalfPlane.analyticAt_smul hg z).contDiffAt.restrict_scalars ℝ
  have hF : ContDiffAt ℝ ∞ F (G (z : ℂ)) := by
    simpa only [F, G, UpperHalfPlane.ofComplex_apply] using hf (g • z)
  have he : (fun w => f (g • UpperHalfPlane.ofComplex w)) = F ∘ G := by
    funext w
    simp only [Function.comp_def, F, G, UpperHalfPlane.ofComplex_apply]
  rw [he]
  exact hF.comp _ hG

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Smooth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff MatrixGroups

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

def smoothPullback : smoothL2Domain (u * v) →ₗ[ℂ] smoothL2Domain (u * v) where
  toFun f := ⟨fun z => f.val (w.element hu • z),
    ⟨fun g z => by
        change f.val (w.element hu • (g • z)) = f.val (w.element hu • z)
        have he : w.element hu • (g • z) = effectiveConjugate w hu g • (w.element hu • z) :=
          (effectiveConjugate_smul w hu g z).symm
        rw [he, f.property.1],
      coordinateSmooth_realMobius f.property.2.1 (w.element hu), by
        have hh := ((smoothSurfaceFunction_memLp f).comp_measurePreserving
          (surfaceEquiv_measurePreserving w hu)).comp_measurePreserving
            (surfaceProjection_measurePreserving (u * v))
        exact hh⟩⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

lemma smoothSurfaceFunction_smoothPullback (f : smoothL2Domain (u * v)) :
    smoothSurfaceFunction (smoothPullback w hu f) = smoothSurfaceFunction f ∘ surfaceEquiv w hu := by
  funext q
  induction q using Quotient.inductionOn with | h z => rfl

lemma smoothL2Embedding_smoothPullback (f : smoothL2Domain (u * v)) :
    smoothL2Embedding (u * v) (smoothPullback w hu f) = unitary w hu (smoothL2Embedding (u * v) f) := by
  apply Lp.ext
  filter_upwards [(smoothSurfaceFunction_memLp (smoothPullback w hu f)).coeFn_toLp,
    unitary_rep_ae w hu (smoothSurfaceFunction_memLp f)] with q hq hU
  exact hq.trans ((congrFun (smoothSurfaceFunction_smoothPullback w hu f) q).trans hU.symm)

lemma dirichletDensity_smoothPullback (f g : smoothL2Domain (u * v)) (z : UpperHalfPlane) :
    dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val z =
      dirichletDensity f.val g.val (w.element hu • z) :=
  dirichletDensity_realMobius (w.element hu) z
    ((f.property.2.1 _).differentiableAt (by simp))
    ((g.property.2.1 _).differentiableAt (by simp))

lemma integrable_dirichlet_smoothPullback_iff (f g : smoothL2Domain (u * v)) :
    IntegrableOn (dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val)
      (congruenceDomain (u * v)) ↔
        IntegrableOn (dirichletDensity f.val g.val) (congruenceDomain (u * v)) := by
  have he : dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val =
      dirichletDensity f.val g.val ∘ halfPlaneEquiv w hu :=
    funext (dirichletDensity_smoothPullback w hu f g)
  rw [he]
  have hmp : MeasurePreserving (halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  exact (hmp.integrableOn_image (f := dirichletDensity f.val g.val)
    (s := congruenceDomain (u * v)) (halfPlaneEquiv w hu).measurableEmbedding).symm.trans
      ((isFundamentalDomain_image w hu).integrableOn_iff
        (isFundamentalDomain_congruenceDomain (u * v)) (dirichletDensity_smooth_invariant f g))

lemma integral_dirichlet_smoothPullback (f g : smoothL2Domain (u * v)) :
    (∫ z in congruenceDomain (u * v),
      dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val z) =
        ∫ z in congruenceDomain (u * v), dirichletDensity f.val g.val z := by
  have he : dirichletDensity (smoothPullback w hu f).val (smoothPullback w hu g).val =
      dirichletDensity f.val g.val ∘ halfPlaneEquiv w hu :=
    funext (dirichletDensity_smoothPullback w hu f g)
  rw [he]
  change (∫ z in congruenceDomain (u * v), dirichletDensity f.val g.val (halfPlaneEquiv w hu z)) = _
  have hmp : MeasurePreserving (halfPlaneEquiv w hu) volume volume := w.measurePreserving hu
  rw [← hmp.setIntegral_image_emb (halfPlaneEquiv w hu).measurableEmbedding]
  exact (isFundamentalDomain_image w hu).setIntegral_eq
    (isFundamentalDomain_congruenceDomain (u * v)) (dirichletDensity_smooth_invariant f g)

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Poincare.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff ComplexConjugate

noncomputable section

variable {u v : ℕ} (w : CuspNormalizer.Data u v) (hu : 0 < u)

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/SeedCover.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.CuspTransport

open MeasureTheory Set CuspNormalizer
open scoped ContDiff MatrixGroups Topology

noncomputable section

lemma series_nonzero_has_heightBox_image {N : ℕ} (n : ℤ) {φ : ℝ → ℂ} {b B : ℝ}
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) {z : UpperHalfPlane} (hz : series N n φ z ≠ 0) :
    ∃ γ : CongruenceSubgroup.Gamma0 N, γ.val • z ∈ heightBox b B := by
  have hex : ∃ q : CuspCoset N, term n φ q z ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hz
    change (∑' q : CuspCoset N, term n φ q z) = 0
    simp only [hh, tsum_zero]
  obtain ⟨q, hq⟩ := hex
  rw [term_representative n φ q z] at hq
  let t := (representative q).val • z
  have ht : b ≤ t.im ∧ t.im ≤ B := hcut _ (left_ne_zero_of_mul hq)
  let k : ℤ := -⌊t.re⌋
  let γ : CongruenceSubgroup.Gamma0 N := translation N k * representative q
  have hγ : γ.val • z = (k : ℝ) +ᵥ t := by
    change ((translation N k).val * (representative q).val) • z = _
    rw [mul_smul]
    exact UpperHalfPlane.modular_T_zpow_smul t k
  refine ⟨γ, ?_⟩
  rw [hγ]
  change ((k : ℝ) +ᵥ t).re ∈ Icc (0 : ℝ) 1 ∧ ((k : ℝ) +ᵥ t).im ∈ Icc b B
  rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_im]
  refine ⟨⟨?_, ?_⟩, ht⟩
  · dsimp only [k]
    rw [Int.cast_neg]
    linarith [Int.floor_le t.re]
  · dsimp only [k]
    rw [Int.cast_neg]
    linarith [Int.lt_floor_add_one t.re]

lemma exists_transported_height_slab {u v : ℕ} (w : Data u v) (hu : 0 < u)
    (n : ℤ) {φ : ℝ → ℂ} {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    ∃ a A : ℝ, 0 < a ∧ ∀ z : UpperHalfPlane, series (u * v) n φ (w.element hu • z) ≠ 0 →
      ∃ δ : CongruenceSubgroup.Gamma0 (u * v), a ≤ (δ.val • z).im ∧ (δ.val • z).im ≤ A := by
  let K : Set UpperHalfPlane := (fun z => (w.element hu)⁻¹ • z) '' heightBox b (max B b)
  have hK : IsCompact K := by
    apply (isCompact_heightBox hb (max B b)).image
    simpa only [Data.element_inverse] using! (w.inverse.isometry hu).continuous
  let z₀ : UpperHalfPlane := ⟨⟨0, b⟩, hb⟩
  have hz₀ : z₀ ∈ heightBox b (max B b) := ⟨⟨le_rfl, by norm_num [z₀]⟩, le_rfl, le_max_right _ _⟩
  have hKne : K.Nonempty := ⟨(w.element hu)⁻¹ • z₀, z₀, hz₀, rfl⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKne UpperHalfPlane.continuous_im.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKne UpperHalfPlane.continuous_im.continuousOn
  refine ⟨p.im, q.im, p.im_pos, ?_⟩
  intro z hz
  obtain ⟨γ, hγ⟩ := series_nonzero_has_heightBox_image n hcut hz
  obtain ⟨δ, hδ, hconj⟩ := w.inverse.conjugate_exists hu γ.val γ.property
  rw [Data.element_inverse, inv_inv] at hconj
  have hact : δ • z = (w.element hu)⁻¹ • (γ.val • (w.element hu • z)) := by
    rw [← CuspNormalizer.realEmbedding_smul δ, ← hconj]
    simp only [mul_smul, CuspNormalizer.realEmbedding_smul]
  have hδK : δ • z ∈ K := by
    refine ⟨γ.val • (w.element hu • z), ⟨hγ.1, hγ.2.1, hγ.2.2.trans (le_max_left _ _)⟩, hact.symm⟩
  exact ⟨⟨δ, hδ⟩, hmin hδK, hmax hδK⟩

lemma exists_real_height_cutoff {a A : ℝ} (ha : 0 < a) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧
      (∀ y, χ y ≠ 0 → a / 4 ≤ y ∧ y ≤ 2 * max A a) ∧
      (∀ y, a ≤ y → y ≤ A → χ y = 1) := by
  let C := max A a
  have haC : a ≤ C := le_max_right _ _
  let χ : ContDiffBump C :=
    { rIn := C - a / 2
      rOut := C - a / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨χ, χ.contDiff, fun y => χ.nonneg, ?_, ?_⟩
  · intro y hy
    have hh : |y - C| < C - a / 4 := by
      have hh : y ∈ Function.support χ := hy
      rw [χ.support_eq] at hh
      simpa only [Metric.mem_ball, Real.dist_eq, χ] using hh
    have hh' := abs_lt.mp hh
    constructor <;> linarith
  · intro y hya hyA
    have hyC : y ≤ C := hyA.trans (le_max_left _ _)
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -(C - a / 2) ≤ y - C ∧ y - C ≤ C - a / 2
    constructor <;> linarith

lemma zeroMode_term_real {N : ℕ} (χ : ℝ → ℝ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term 0 (fun y => (χ y : ℂ)) q z = (χ (height q z) : ℂ) := by
  induction q using Quotient.inductionOn with | h γ =>
    change seed 0 (fun y => (χ y : ℂ)) (γ.val • z) = (χ (height (mkCoset γ) z) : ℂ)
    rw [height_mk]
    simp only [seed, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]

lemma zeroMode_series_re_ge {N : ℕ} (hN : 0 < N) {χ : ℝ → ℝ}
    (hχ : ∀ y, 0 ≤ χ y) {b : ℝ} (hb : 0 < b) (hcut : ∀ y, χ y ≠ 0 → b ≤ y)
    (z : UpperHalfPlane) : χ z.im ≤ (series N 0 (fun y => (χ y : ℂ)) z).re := by
  have hccut : ∀ y, (χ y : ℂ) ≠ 0 → b ≤ y := fun y hy => hcut y (Complex.ofReal_ne_zero.mp hy)
  have hs := summable_term hN 0 (fun y => (χ y : ℂ)) hb hccut z
  have he : (series N 0 (fun y => (χ y : ℂ)) z).re = ∑' q : CuspCoset N, χ (height q z) := by
    change (Complex.reCLM : ℂ →L[ℝ] ℝ) (∑' q : CuspCoset N, term 0 (fun y => (χ y : ℂ)) q z) = _
    rw [ContinuousLinearMap.map_tsum _ hs]
    apply tsum_congr
    intro q
    rw [zeroMode_term_real]
    exact Complex.ofReal_re _
  have hfin : (fun q : CuspCoset N => χ (height q z)).HasFiniteSupport := by
    apply (finite_height_ge hN z hb).subset
    intro q hq
    exact hcut _ hq
  have hsr : Summable (fun q : CuspCoset N => χ (height q z)) := summable_of_hasFiniteSupport hfin
  have hh := hsr.le_tsum (mkCoset (1 : CongruenceSubgroup.Gamma0 N))
    (fun _ _ => hχ _)
  rw [he]
  simpa only [height_mk, Subgroup.coe_one, one_smul] using hh

end

end Erdos287.MaassPoincare.CuspTransport
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity/Coefficients.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

def coefficient (F : UpperHalfPlane → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  if 0 < y then heightFourierCoefficient F n y else 0

lemma coefficient_eq {F : UpperHalfPlane → ℂ} (n : ℤ) {y : ℝ} (hy : 0 < y) :
    coefficient F n y = heightFourierCoefficient F n y := ite_eq_left hy

lemma heightFourierCoefficient_eq_zero_of_heightSupport {F : UpperHalfPlane → ℂ}
    {b B y : ℝ} (hy : 0 < y)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (hout : y < b ∨ B < y) (n : ℤ) :
    heightFourierCoefficient F n y = 0 := by
  have he : (fun x : ℝ => F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = 0 := by
    funext x
    have hF0 : F (UpperHalfPlane.ofComplex ⟨x, y⟩) = 0 := by
      by_contra hn
      have hh := hcut _ hn
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy] at hh
      change b ≤ y ∧ y ≤ B at hh
      rcases hout with hout | hout
      · exact (not_le_of_gt hout) hh.1
      · exact (not_le_of_gt hout) hh.2
    simp only [hF0, zero_mul, Pi.zero_apply]
  change (∫ x in (0 : ℝ)..1, F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = 0
  rw [he]
  exact intervalIntegral.integral_zero

lemma coefficient_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    ∀ y, coefficient F n y ≠ 0 → b ≤ y ∧ y ≤ B := by
  intro y hy
  have hypos : 0 < y := by
    by_contra hn
    exact hy (ite_eq_right hn)
  by_contra hh
  apply hy
  rw [coefficient_eq n hypos]
  apply heightFourierCoefficient_eq_zero_of_heightSupport hypos hcut _ n
  exact not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge

lemma coefficient_zero_germ {F : UpperHalfPlane → ℂ} {b B y : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (hy : y ≤ 0) (n : ℤ) :
    coefficient F n =ᶠ[𝓝 y] 0 := by
  filter_upwards [isOpen_Iio.mem_nhds (hy.trans_lt hb)] with t ht
  change coefficient F n t = 0
  by_contra hn
  exact (not_le_of_gt ht) (coefficient_heightSupport hcut n t hn).1

lemma coefficient_contDiff {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    ContDiff ℝ ∞ (coefficient F n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : 0 < y
  · apply ((heightFourierCoefficient_contDiffOn hF n).contDiffAt (isOpen_Ioi.mem_nhds hy)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact coefficient_eq n ht
  · exact contDiffAt_const.congr_of_eventuallyEq (coefficient_zero_germ hb hcut (le_of_not_gt hy) n)

lemma coefficient_hasDerivAt {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (n : ℤ) (y : ℝ) :
    HasDerivAt (coefficient F n) (coefficient (verticalDerivative F) n y) y := by
  by_cases hy : 0 < y
  · rw [coefficient_eq n hy]
    apply (heightFourierCoefficient_hasDerivAt hF n hy).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact coefficient_eq n ht
  · have he := coefficient_zero_germ hb hcut (le_of_not_gt hy) n
    rw [show coefficient (verticalDerivative F) n y = 0 from ite_eq_right hy]
    exact (hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq he

lemma coefficient_deriv {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (n : ℤ) :
    deriv (coefficient F n) = coefficient (verticalDerivative F) n :=
  funext (fun y => (coefficient_hasDerivAt hF hb hcut n y).deriv)

lemma coefficient_horizontalDerivative {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (n : ℤ) (y : ℝ) :
    coefficient (horizontalDerivative F) n y =
      ((n : ℂ) * (2 * Real.pi * Complex.I)) * coefficient F n y := by
  by_cases hy : 0 < y
  · rw [coefficient_eq n hy, coefficient_eq n hy]
    have he : UpperHalfPlane.ofComplex (⟨1, y⟩ : ℂ) =
        (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex (⟨0, y⟩ : ℂ) := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy,
        UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd]
    have hboundary : F (UpperHalfPlane.ofComplex ⟨1, y⟩) = F (UpperHalfPlane.ofComplex ⟨0, y⟩) := by
      rw [he]
      simpa only [Int.cast_one] using hper 1 (UpperHalfPlane.ofComplex ⟨0, y⟩)
    have hh := integral_deriv_mul_phase (hF.horizontal y hy) hboundary (-n)
    change (∫ x in (0 : ℝ)..1, horizontalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩) * phase (-n) x) = _
    simp_rw [horizontalDerivative_eq_deriv hF _ _ hy]
    rw [hh]
    simp only [Int.cast_neg, neg_mul, neg_neg]
    rfl
  · simp only [coefficient, hy, ↓reduceIte, mul_zero]

end

end Erdos287.MaassPoincare.StripEnergyDensity
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity/CircleProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter ContinuousMap
open scoped Topology ComplexConjugate

noncomputable section

def circleProjection (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑ n ∈ I, fourierCoeff f n • fourier n

lemma circleProjection_toLp (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f) =
      ∑ n ∈ I, fourierCoeff (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f) n • fourierLp 2 n := by
  simp only [circleProjection, map_sum, map_smul, fourierCoeff_toLp]

lemma circle_error_mass_eq_norm (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ‖toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f -
        toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (circleProjection I f)‖ ^ 2 := by
  rw [← map_sub, PoincareBound.l2_norm_sq_eq_integral]
  symm
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
    AddCircle.haarAddCircle (f - circleProjection I f)] with t ht
  rw [ht]
  rfl

lemma norm_sub_fourierProjection_sq_le (I : Finset ℤ)
    (x : Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance)) :
    ‖x - ∑ n ∈ I, fourierCoeff x n • fourierLp 2 n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let v : ℤ → Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) inferInstance) := fourierLp 2
  have hv : Orthonormal ℂ v := orthonormal_fourier
  have hcoef (i : ℤ) : fourierCoeff x i = inner ℂ (v i) x := by
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply]
    rw [coe_fourierBasis]
  simp_rw [hcoef]
  have h₂ : (∑ i ∈ I, ∑ j ∈ I, inner ℂ (v i) x * inner ℂ x (v j) * inner ℂ (v j) (v i)) =
      ∑ k ∈ I, inner ℂ (v k) x * inner ℂ x (v k) := hv.inner_left_right_finset
  have herror : ‖x - ∑ i ∈ I, inner ℂ (v i) x • v i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ I, ‖inner ℂ (v i) x‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, sub_add]
    simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ, inner_sum, sum_inner]
    simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
      (add_sub_cancel_right), sub_right_inj]
    simp only [map_sum, ← inner_conj_symm x]
    apply Finset.sum_congr rfl
    intro i hi
    rw [RCLike.inner_apply]
  change ‖x - ∑ i ∈ I, inner ℂ (v i) x • v i‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [herror]
  exact sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma circle_error_mass_le (I : Finset ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    (∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  rw [circle_error_mass_eq_norm, circleProjection_toLp]
  apply (norm_sub_fourierProjection_sq_le I _).trans_eq
  rw [PoincareBound.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle f] with t ht
  rw [ht]

lemma circle_error_mass_tendsto (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun I : Finset ℤ =>
      ∫ t : AddCircle (1 : ℝ), ‖f t - circleProjection I f t‖ ^ 2 ∂AddCircle.haarAddCircle)
      atTop (𝓝 0) := by
  have hs := hasSum_fourier_series_L2 (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  have hdiff := (tendsto_const_nhds (x := toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)).sub hs
  have hn := hdiff.norm.pow 2
  simpa only [circle_error_mass_eq_norm, circleProjection_toLp, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0)] using! hn

end

end Erdos287.MaassPoincare.StripEnergyDensity
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity/HorocycleProjection.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter ContinuousMap
open scoped Topology ComplexConjugate

noncomputable section

def partialSum (I : Finset ℤ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑ n ∈ I, coefficient F n z.im * phase n z.re

def horocycleFunction {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    C(AddCircle (1 : ℝ), ℂ) := by
  have he : UpperHalfPlane.ofComplex (⟨1, y⟩ : ℂ) =
      (1 : ℝ) +ᵥ UpperHalfPlane.ofComplex (⟨0, y⟩ : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨1, y⟩ : ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨0, y⟩ : ℂ)) hy]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [UpperHalfPlane.coe_vadd]
  have hboundary : F (UpperHalfPlane.ofComplex ⟨0, y⟩) = F (UpperHalfPlane.ofComplex ⟨1, y⟩) := by
    rw [he]
    simpa only [Int.cast_one] using (hper 1 (UpperHalfPlane.ofComplex ⟨0, y⟩)).symm
  exact ⟨AddCircle.liftIco (1 : ℝ) 0 (fun x => F (UpperHalfPlane.ofComplex ⟨x, y⟩)),
    AddCircle.liftIco_zero_continuous hboundary (hF.horizontal y hy).continuous.continuousOn⟩

lemma horocycleFunction_apply {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    horocycleFunction hF hper hy (x : AddCircle (1 : ℝ)) = F (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  change AddCircle.liftIco (1 : ℝ) 0 (fun t => F (UpperHalfPlane.ofComplex ⟨t, y⟩))
    (x : AddCircle (1 : ℝ)) = _
  exact AddCircle.liftIco_zero_coe_apply hx

lemma fourierCoeff_horocycleFunction {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (n : ℤ) :
    fourierCoeff (horocycleFunction hF hper hy) n = coefficient F n y := by
  rw [coefficient_eq n hy]
  change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0
    (fun x => F (UpperHalfPlane.ofComplex ⟨x, y⟩))) n = _
  rw [fourierCoeff_liftIco_eq]
  simpa only [zero_add] using! (heightFourierCoefficient_eq_fourierCoeffOn F n y).symm

lemma circleProjection_horocycle_apply {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    (I : Finset ℤ) (x : ℝ) :
    circleProjection I (horocycleFunction hF hper hy) (x : AddCircle (1 : ℝ)) =
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩) := by
  simp only [circleProjection, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    fourierCoeff_horocycleFunction, smul_eq_mul, StripFourierDensity.fourier_eq_phase]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

lemma horocycle_error_mass_eq_circle {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) -
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ),
        ‖horocycleFunction hF hper hy t - circleProjection I (horocycleFunction hF hper hy) t‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0, zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  change ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) - partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 =
    ‖horocycleFunction hF hper hy (x : AddCircle (1 : ℝ)) -
      circleProjection I (horocycleFunction hF hper hy) (x : AddCircle (1 : ℝ))‖ ^ 2
  rw [horocycleFunction_apply hF hper hy hx, circleProjection_horocycle_apply]

lemma horocycle_mass_eq_circle {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) =
      ∫ t : AddCircle (1 : ℝ), ‖horocycleFunction hF hper hy t‖ ^ 2 ∂AddCircle.haarAddCircle := by
  simpa only [partialSum, circleProjection, Finset.sum_empty, ContinuousMap.zero_apply, sub_zero]
    using horocycle_error_mass_eq_circle hF hper hy ∅

lemma horocycle_error_mass_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) (I : Finset ℤ) :
    (∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) -
      partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2) ≤
        ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 := by
  rw [horocycle_error_mass_eq_circle hF hper hy I, horocycle_mass_eq_circle hF hper hy]
  exact circle_error_mass_le I _

lemma horocycle_error_mass_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun I : Finset ℤ => ∫ x in Ico (0 : ℝ) 1,
      ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩) - partialSum I F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2)
      atTop (𝓝 0) := by
  simpa only [horocycle_error_mass_eq_circle hF hper hy] using circle_error_mass_tendsto (horocycleFunction hF hper hy)

end

end Erdos287.MaassPoincare.StripEnergyDensity
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity/Derivatives.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology MatrixGroups

noncomputable section

lemma coordinateDerivative_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (d : ℂ) :
    ∀ z, coordinateDerivative F z d ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_contra hh
  have hout : z.im < b ∨ B < z.im := not_and_or.mp hh |>.imp lt_of_not_ge lt_of_not_ge
  have hgerm : F =ᶠ[𝓝 z] (0 : UpperHalfPlane → ℂ) := by
    rcases hout with hlo | hhi
    · filter_upwards [(isOpen_lt UpperHalfPlane.continuous_im continuous_const).mem_nhds hlo] with t ht
      change F t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).1
    · filter_upwards [(isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hhi] with t ht
      change F t = 0
      by_contra hn
      exact (not_le_of_gt ht) (hcut t hn).2
  apply hz
  rw [coordinateDerivative_congr_nhds hgerm, coordinateDerivative_zero, zero_apply]

lemma coordinateDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    coordinateDerivative F ((k : ℝ) +ᵥ z) = coordinateDerivative F z := by
  let g : SL(2, ℤ) := ModularGroup.T ^ k
  have hg (t : UpperHalfPlane) : g • t = (k : ℝ) +ᵥ t :=
    UpperHalfPlane.modular_T_zpow_smul t k
  have he : (fun t => F (g • t)) = F := funext (fun t => (congrArg F (hg t)).trans (hper k t))
  have hden : UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z = 1 := by
    change (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) = 1
    simp [g, ModularGroup.coe_T_zpow]
  have hh := coordinateDerivative_mobius g z ((hF (g • z)).differentiableAt (by simp))
  rw [he, hg, hden] at hh
  apply ContinuousLinearMap.ext
  intro d
  simpa only [one_pow, div_one, one_smul, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    using congrArg (fun L : ℂ →L[ℝ] ℂ => L d) hh.symm

lemma horizontalDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    horizontalDerivative F ((k : ℝ) +ᵥ z) = horizontalDerivative F z :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (coordinateDerivative_periodic hF hper k z)

lemma verticalDerivative_periodic {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) (k : ℤ) (z : UpperHalfPlane) :
    verticalDerivative F ((k : ℝ) +ᵥ z) = verticalDerivative F z :=
  congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) (coordinateDerivative_periodic hF hper k z)

lemma partialSum_heightSupport {F : UpperHalfPlane → ℂ} {b B : ℝ}
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (I : Finset ℤ) :
    ∀ z, partialSum I F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
  intro z hz
  by_contra hh
  apply hz
  apply Finset.sum_eq_zero
  intro n hn
  have hcoeff : coefficient F n z.im = 0 := by
    by_contra hc
    exact hh (coefficient_heightSupport hcut n z.im hc)
  exact mul_eq_zero_of_left hcoeff _

lemma partialSum_periodic (I : Finset ℤ) (F : UpperHalfPlane → ℂ) (k : ℤ) (z : UpperHalfPlane) :
    partialSum I F ((k : ℝ) +ᵥ z) = partialSum I F z := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [UpperHalfPlane.vadd_im, UpperHalfPlane.vadd_re, add_comm (k : ℝ) z.re, phase_add_int]

lemma partialSum_coordinateSmooth {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) (I : Finset ℤ) :
    CoordinateSmooth (partialSum I F) := by
  intro z
  change ContDiffAt ℝ ∞ (fun w => ∑ n ∈ I, seed n (coefficient F n) (UpperHalfPlane.ofComplex w)) (z : ℂ)
  exact ContDiffAt.sum (fun n _ => seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z)

lemma horizontalDerivative_partialSum {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (I : Finset ℤ) : horizontalDerivative (partialSum I F) = partialSum I (horizontalDerivative F) := by
  funext z
  change coordinateDerivative (fun t => ∑ n ∈ I, seed n (coefficient F n) t) z 1 = _
  rw [coordinateDerivative_finset_sum I _ z
    (fun n _ => (seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z).differentiableAt (by simp))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coordinateDerivative_seed_one n (coefficient_contDiff hF hb hcut n)]
  rw [coefficient_horizontalDerivative hF hper]
  ring

lemma verticalDerivative_partialSum {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    (I : Finset ℤ) : verticalDerivative (partialSum I F) = partialSum I (verticalDerivative F) := by
  funext z
  change coordinateDerivative (fun t => ∑ n ∈ I, seed n (coefficient F n) t) z Complex.I = _
  rw [coordinateDerivative_finset_sum I _ z
    (fun n _ => (seed_coordinate_contDiffAt n (coefficient_contDiff hF hb hcut n) z).differentiableAt (by simp))]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coordinateDerivative_seed_I n (coefficient_contDiff hF hb hcut n), coefficient_deriv hF hb hcut]

end

end Erdos287.MaassPoincare.StripEnergyDensity
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity/Integrated.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.StripEnergyDensity

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

def horizontalMass (F : UpperHalfPlane → ℂ) (y : ℝ) : ℝ :=
  ∫ x in Ico (0 : ℝ) 1, ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2

lemma horizontalMass_nonneg (F : UpperHalfPlane → ℂ) (y : ℝ) : 0 ≤ horizontalMass F y :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma horizontalMass_stronglyMeasurable {F : UpperHalfPlane → ℂ} (hF : Continuous F) :
    StronglyMeasurable (horizontalMass F) := by
  have hm : Measurable (fun p : ℝ × ℝ => ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) :=
    ((hF.measurable.comp (measurable_ofComplex_chart.comp
      Complex.measurableEquivRealProd.symm.measurable)).norm.pow_const 2)
  exact hm.stronglyMeasurable.integral_prod_left'

lemma weighted_horizontalMass_integrable_and_integral {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi (0 : ℝ))) :
    IntegrableOn (fun y => w y * horizontalMass F y) (Ioi (0 : ℝ)) ∧
      IntegrableOn (fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2) standardStrip ∧
      (∫ y in Ioi (0 : ℝ), w y * horizontalMass F y) =
        ∫ z in standardStrip, z.im ^ 2 * w z.im * ‖F z‖ ^ 2 := by
  have hwc : Continuous (fun z : UpperHalfPlane => w z.im) :=
    hw.comp_continuous UpperHalfPlane.continuous_im (fun z => z.im_pos)
  let A : UpperHalfPlane → ℝ := fun z => z.im ^ 2 * w z.im * ‖F z‖ ^ 2
  have hAc : IntegrableOn (fun z => (A z : ℂ)) standardStrip := by
    apply integrableOn_standardStrip_of_height_support
      (Complex.continuous_ofReal.comp
        (((UpperHalfPlane.continuous_im.pow 2).mul hwc).mul (hF.norm.pow 2))) hb
    intro z hz
    apply hcut z
    intro h
    apply hz
    change ((z.im ^ 2 * w z.im * ‖F z‖ ^ 2 : ℝ) : ℂ) = 0
    simp only [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero]
  have hcoord := integrable_coordinateAreaIntegrand hAc
  have hinner (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y)) =
        ((w y * horizontalMass F y : ℝ) : ℂ) := by
    have heval (x : ℝ) : coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y) =
        ((w y * ‖F (UpperHalfPlane.ofComplex ⟨x, y⟩)‖ ^ 2 : ℝ) : ℂ) := by
      have him : (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)).im = y := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
        rfl
      change (1 / y ^ 2 : ℝ) • ((A (UpperHalfPlane.ofComplex ⟨x, y⟩)) : ℂ) = _
      simp only [A, him, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ => heval x), integral_complex_ofReal,
      integral_const_mul]
    rfl
  have hmass : IntegrableOn (fun y => w y * horizontalMass F y) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hcoord.integral_prod_right.re _ measurableSet_Ioi
    intro y hy
    change (∫ x in Ico (0 : ℝ) 1, coordinateAreaIntegrand (fun z => (A z : ℂ)) (x, y)).re = _
    rw [hinner y hy, Complex.ofReal_re]
  have hA : IntegrableOn A standardStrip := by
    apply hAc.re.congr
    filter_upwards [] with z
    exact Complex.ofReal_re (A z)
  refine ⟨hmass, hA, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  exact (setIntegral_congr_fun measurableSet_Ioi hinner).symm.trans
    (integral_standardStrip_eq_iterated hAc).symm

lemma weighted_horizontal_error_mass_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi (0 : ℝ))) (hwpos : ∀ y, 0 < y → 0 ≤ w y) :
    Tendsto (fun I : Finset ℤ =>
      ∫ y in Ioi (0 : ℝ), w y * horizontalMass (fun z => F z - partialSum I F z) y)
      atTop (𝓝 0) := by
  have hbound := (weighted_horizontalMass_integrable_and_integral hF.continuous hb hcut hw).1
  have hmeas (I : Finset ℤ) : AEStronglyMeasurable
      (fun y => w y * horizontalMass (fun z => F z - partialSum I F z) y)
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply (hw.aestronglyMeasurable measurableSet_Ioi).mul
    exact (horizontalMass_stronglyMeasurable (hF.continuous.sub
      (partialSum_coordinateSmooth hF hb hcut I).continuous)).aestronglyMeasurable
  have hdom (I : Finset ℤ) : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖w y * horizontalMass (fun z => F z - partialSum I F z) y‖ ≤ w y * horizontalMass F y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwpos y hy) (horizontalMass_nonneg _ y))]
    exact mul_le_mul_of_nonneg_left (horocycle_error_mass_le hF hper hy I) (hwpos y hy)
  have hlim : ∀ᵐ y : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun I : Finset ℤ => w y * horizontalMass (fun z => F z - partialSum I F z) y) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa only [horizontalMass, mul_zero] using! (horocycle_error_mass_tendsto hF hper hy).const_mul (w y)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun y => w y * horizontalMass F y)
    (Filter.Eventually.of_forall hmeas) (Filter.Eventually.of_forall hdom) hbound hlim
  simpa only [integral_zero] using ht

end

end Erdos287.MaassPoincare.StripEnergyDensity
end
end

-- Source: Erdos287/MaassPoincare/StripEnergyDensity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace StripEnergyDensity

def stripFormError (F G : UpperHalfPlane → ℂ) : ℝ :=
  (∫ z in standardStrip, ‖F z - G z‖ ^ 2) +
    ∫ z in standardStrip, (dirichletDensity (F - G) (F - G) z).re

lemma coordinateDerivative_sub {F G : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (hG : CoordinateSmooth G) (z : UpperHalfPlane) :
    coordinateDerivative (F - G) z = coordinateDerivative F z - coordinateDerivative G z :=
  fderiv_sub ((hF z).differentiableAt (by simp)) ((hG z).differentiableAt (by simp))

lemma strip_square_mass_eq_horizontalMass {F : UpperHalfPlane → ℂ} (hF : Continuous F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫ z in standardStrip, ‖F z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * horizontalMass F y := by
  have hw : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  rw [(weighted_horizontalMass_integrable_and_integral hF hb hcut hw).2.2]
  apply setIntegral_congr_fun measurableSet_standardStrip
  intro z hz
  have hz0 : z.im ≠ 0 := ne_of_gt z.im_pos
  field_simp

lemma strip_dirichlet_eq_horizontalMass {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    (∫ z in standardStrip, (dirichletDensity F F z).re) =
      (∫ y in Ioi (0 : ℝ), horizontalMass (horizontalDerivative F) y) +
        ∫ y in Ioi (0 : ℝ), horizontalMass (verticalDerivative F) y := by
  have hx := weighted_horizontalMass_integrable_and_integral hF.horizontalDerivative.continuous hb
    (coordinateDerivative_heightSupport hcut 1) (continuous_const (y := (1 : ℝ))).continuousOn
  have hy := weighted_horizontalMass_integrable_and_integral hF.verticalDerivative.continuous hb
    (coordinateDerivative_heightSupport hcut Complex.I) (continuous_const (y := (1 : ℝ))).continuousOn
  simp only [mul_one, one_mul] at hx hy
  calc
    _ = ∫ z in standardStrip, z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2 +
        z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_standardStrip
      intro z hz
      change (dirichletDensity F F z).re =
        z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2 + z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2
      rw [dirichletDensity_self, Complex.ofReal_re]
      change z.im ^ 2 * (‖horizontalDerivative F z‖ ^ 2 + ‖verticalDerivative F z‖ ^ 2) = _
      ring
    _ = (∫ z in standardStrip, z.im ^ 2 * ‖horizontalDerivative F z‖ ^ 2) +
        ∫ z in standardStrip, z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2 := integral_add hx.2.1 hy.2.1
    _ = _ := congrArg₂ (· + ·) hx.2.2.symm hy.2.2.symm

lemma stripFormError_partialSum_tendsto {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im ∧ z.im ≤ B) :
    Tendsto (fun I : Finset ℤ => stripFormError F (partialSum I F)) atTop (𝓝 0) := by
  have hw : ContinuousOn (fun y : ℝ => 1 / y ^ 2) (Ioi (0 : ℝ)) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt hy))
  have hmass := weighted_horizontal_error_mass_tendsto hF hper hb hcut hw (fun _ _ => by positivity)
  have hx := weighted_horizontal_error_mass_tendsto hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hb (coordinateDerivative_heightSupport hcut 1)
    (continuous_const (y := (1 : ℝ))).continuousOn (fun _ _ => zero_le_one)
  have hy := weighted_horizontal_error_mass_tendsto hF.verticalDerivative
    (verticalDerivative_periodic hF hper) hb (coordinateDerivative_heightSupport hcut Complex.I)
    (continuous_const (y := (1 : ℝ))).continuousOn (fun _ _ => zero_le_one)
  simp only [one_mul] at hx hy
  have hall := hmass.add (hx.add hy)
  simp only [zero_add] at hall
  apply hall.congr'
  filter_upwards [] with I
  have hG := partialSum_coordinateSmooth hF hb hcut I
  have hH : CoordinateSmooth (F - partialSum I F) := fun z => (hF z).sub (hG z)
  have hHcut : ∀ z, (F - partialSum I F) z ≠ 0 → b ≤ z.im ∧ z.im ≤ B := by
    intro z hz
    by_cases hFz : F z = 0
    · have hGz : partialSum I F z ≠ 0 := by simpa only [Pi.sub_apply, hFz, zero_sub, neg_ne_zero] using hz
      exact partialSum_heightSupport hcut I z hGz
    · exact hcut z hFz
  have hdX : horizontalDerivative (F - partialSum I F) =
      fun z => horizontalDerivative F z - partialSum I (horizontalDerivative F) z := by
    funext z
    change coordinateDerivative (F - partialSum I F) z 1 = _
    rw [coordinateDerivative_sub hF hG]
    change horizontalDerivative F z - horizontalDerivative (partialSum I F) z = _
    rw [horizontalDerivative_partialSum hF hper hb hcut]
  have hdY : verticalDerivative (F - partialSum I F) =
      fun z => verticalDerivative F z - partialSum I (verticalDerivative F) z := by
    funext z
    change coordinateDerivative (F - partialSum I F) z Complex.I = _
    rw [coordinateDerivative_sub hF hG]
    change verticalDerivative F z - verticalDerivative (partialSum I F) z = _
    rw [verticalDerivative_partialSum hF hb hcut]
  have hL : (∫ z in standardStrip, ‖F z - partialSum I F z‖ ^ 2) =
      ∫ y in Ioi (0 : ℝ), (1 / y ^ 2) * horizontalMass (fun z => F z - partialSum I F z) y :=
    strip_square_mass_eq_horizontalMass hH.continuous hb hHcut
  rw [stripFormError, hL, strip_dirichlet_eq_horizontalMass hH hb hHcut, hdX, hdY]

lemma partialSum_eq_seedCombination (I : Finset ℤ) (F : UpperHalfPlane → ℂ) :
    partialSum I F = PoincareBound.seedCombination I (fun _ => 1) (coefficient F) := by
  funext z
  simp only [partialSum, PoincareBound.seedCombination, one_mul, seed, phase]

end StripEnergyDensity

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/Gradient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

lemma locallyFinite_terms {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    {b : ℝ} (hb : 0 < b) (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) :
    LocallyFinite (fun q : CuspCoset N => Function.support (fun z => F (cuspRepresentative q • z))) := by
  apply (locallyFinite_height_ge hN hb).subset
  intro q z hz
  change b ≤ height q z
  rw [← PoincareBound.representative_height]
  exact hcut _ hz

lemma coordinateDerivative_periodization {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    coordinateDerivative (PoincareBound.periodization N F) z =
      ∑' q : CuspCoset N, coordinateDerivative (fun t => F (cuspRepresentative q • t)) z := by
  classical
  obtain ⟨s, hs⟩ := (locallyFinite_terms hN hb hcut).exists_finset_support z
  have he : PoincareBound.periodization N F =ᶠ[𝓝 z]
      (fun t => ∑ q ∈ s, F (cuspRepresentative q • t)) := by
    filter_upwards [hs] with t ht
    apply tsum_eq_sum
    intro q hq
    by_contra hn
    exact hq (ht hn)
  have hzero (q : CuspCoset N) (hq : q ∉ s) : coordinateDerivative (fun t => F (cuspRepresentative q • t)) z = 0 := by
    have hz : (fun t => F (cuspRepresentative q • t)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hs] with t ht
      by_contra hn
      exact hq (ht hn)
    rw [coordinateDerivative_congr_nhds hz, coordinateDerivative_zero]
  rw [coordinateDerivative_congr_nhds he,
    coordinateDerivative_finset_sum s _ z (fun q _ => ?_)]
  · exact (tsum_eq_sum hzero).symm
  · have hh := hF.mobius (representative q).val z
    simpa only [cuspRepresentative_smul] using hh.differentiableAt (by simp)

lemma coordinateDerivative_term_eq_zero_of_height_lt {N : ℕ} {F : UpperHalfPlane → ℂ}
    {b : ℝ} (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (q : CuspCoset N) (z : UpperHalfPlane)
    (hz : height q z < b) : coordinateDerivative (fun t => F (cuspRepresentative q • t)) z = 0 := by
  have hcont : Continuous (fun t : UpperHalfPlane => (cuspRepresentative q • t).im) :=
    UpperHalfPlane.continuous_im.comp (continuous_const_smul _)
  have he : (fun t => F (cuspRepresentative q • t)) =ᶠ[𝓝 z] 0 := by
    have hz' : (cuspRepresentative q • z).im < b := by rwa [PoincareBound.representative_height]
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hz'] with t ht
    change F (cuspRepresentative q • t) = 0
    by_contra hn
    exact (not_le_of_gt ht) (hcut _ hn)
  rw [coordinateDerivative_congr_nhds he, coordinateDerivative_zero]

lemma dirichletDensity_term {N : ℕ} {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) (q : CuspCoset N) (z : UpperHalfPlane) :
    dirichletDensity (fun t => F (cuspRepresentative q • t))
      (fun t => F (cuspRepresentative q • t)) z = dirichletDensity F F (cuspRepresentative q • z) := by
  simp only [cuspRepresentative_smul]
  exact dirichletDensity_mobius (representative q).val z
    ((hF _).differentiableAt (by simp)) ((hF _).differentiableAt (by simp))

lemma norm_sum_sq_le_card_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := by
      have hn := norm_sum_le s f
      have hnonneg : 0 ≤ ∑ i ∈ s, ‖f i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      nlinarith [norm_nonneg (∑ i ∈ s, f i)]
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/MaassPoincare/PeriodizationEnergy/Pointwise.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.PeriodizationEnergy

open MeasureTheory Set

noncomputable section

def energy (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℝ := (dirichletDensity F F z).re

lemma energy_nonneg (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : 0 ≤ energy F z :=
  dirichletDensity_self_re_nonneg F z

lemma energy_eq (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    energy F z = z.im ^ 2 * (‖coordinateDerivative F z 1‖ ^ 2 + ‖coordinateDerivative F z Complex.I‖ ^ 2) := by
  rw [energy, dirichletDensity_self, Complex.ofReal_re]

lemma energy_term {N : ℕ} {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (q : CuspCoset N) (z : UpperHalfPlane) :
    energy (fun t => F (cuspRepresentative q • t)) z = energy F (cuspRepresentative q • z) :=
  congrArg Complex.re (dirichletDensity_term hF q z)

lemma energy_periodization_le {N : ℕ} (hN : 0 < N) {F : UpperHalfPlane → ℂ}
    (hF : CoordinateSmooth F) {b : ℝ} (hb : 0 < b)
    (hcut : ∀ z, F z ≠ 0 → b ≤ z.im) (z : UpperHalfPlane) :
    energy (PoincareBound.periodization N F) z ≤
      (1 + Real.pi / ((N : ℝ) * b)) * ∑' q : CuspCoset N, energy F (cuspRepresentative q • z) := by
  classical
  let hs := finite_height_ge hN z hb
  let s := hs.toFinset
  let L : CuspCoset N → ℂ →L[ℝ] ℂ := fun q => coordinateDerivative (fun t => F (cuspRepresentative q • t)) z
  have hzero (q : CuspCoset N) (hq : q ∉ s) : L q = 0 := by
    apply coordinateDerivative_term_eq_zero_of_height_lt hcut q z
    exact lt_of_not_ge (fun hh => hq (hs.mem_toFinset.mpr hh))
  have hgrad : coordinateDerivative (PoincareBound.periodization N F) z = ∑ q ∈ s, L q := by
    rw [coordinateDerivative_periodization hN hF hb hcut z]
    exact tsum_eq_sum hzero
  have hsum : (∑ q ∈ s, energy F (cuspRepresentative q • z)) =
      z.im ^ 2 * ∑ q ∈ s, (‖L q 1‖ ^ 2 + ‖L q Complex.I‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← energy_term hF q z, energy_eq]
  have htsum : (∑' q : CuspCoset N, energy F (cuspRepresentative q • z)) =
      ∑ q ∈ s, energy F (cuspRepresentative q • z) := by
    apply tsum_eq_sum
    intro q hq
    rw [← energy_term hF q z, energy_eq]
    change z.im ^ 2 * (‖L q 1‖ ^ 2 + ‖L q Complex.I‖ ^ 2) = 0
    rw [hzero q hq]
    simp
  have hcard : (s.card : ℝ) ≤ 1 + Real.pi / ((N : ℝ) * b) := by
    simpa only [s, ← Set.ncard_eq_toFinset_card _ hs] using ncard_height_ge_le hN z hb
  calc
    _ = z.im ^ 2 * (‖∑ q ∈ s, L q 1‖ ^ 2 + ‖∑ q ∈ s, L q Complex.I‖ ^ 2) := by
      rw [energy_eq, hgrad]
      simp only [sum_apply]
    _ ≤ z.im ^ 2 * ((s.card : ℝ) * (∑ q ∈ s, ‖L q 1‖ ^ 2) +
        (s.card : ℝ) * ∑ q ∈ s, ‖L q Complex.I‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_sum_sq_le_card_sum_sq s (fun q => L q 1))
        (norm_sum_sq_le_card_sum_sq s (fun q => L q Complex.I))) (sq_nonneg _)
    _ = (s.card : ℝ) * ∑ q ∈ s, energy F (cuspRepresentative q • z) := by
      rw [hsum, Finset.sum_add_distrib]
      ring
    _ ≤ (1 + Real.pi / ((N : ℝ) * b)) * ∑ q ∈ s, energy F (cuspRepresentative q • z) :=
      mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => energy_nonneg F _))
    _ = _ := by rw [htsum]

end

end Erdos287.MaassPoincare.PeriodizationEnergy
end
end

-- Source: Erdos287/KuznetsovRadial/GeometricProfile.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Erdos287.KuznetsovRadial

open MaassPoincare PoincareBound

def geometricProfileKernel (g h : ℝ → ℂ) (α β x : ℝ) (r s : ℝ) : ℂ :=
  (1 / (r * Real.sqrt (1 + s ^ 2)) : ℝ) •
    (g r * conj (h (x ^ 2 / (r * (1 + s ^ 2)))) *
      Complex.exp ((2 * Real.pi * Complex.I) *
        ((s * (α * r + β * (x ^ 2 / (r * (1 + s ^ 2)))) : ℝ) : ℂ)))

def geometricProfile (g h : ℝ → ℂ) (α β x : ℝ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, geometricProfileKernel g h α β x r s

lemma conjugate_rational_phases (n m : ℤ) (D t : ℝ) :
    conj (phase m (-t / D) * phase (-n) t) =
      Complex.exp ((2 * Real.pi * Complex.I) * ((((n : ℝ) * t + (m : ℝ) * t / D) : ℝ) : ℂ)) := by
  rw [map_mul, phase_conj, phase_conj]
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma gramKernel_sqrtProfile_explicit (n m : ℤ) (g h : ℝ → ℂ) (a b y t : ℝ) (q : ℕ) :
    gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t) =
      (Real.sqrt y * Real.sqrt (y / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))) / y ^ 2 : ℝ) •
        (g (a * y) * conj (h (b * (y / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((((n : ℝ) * t + (m : ℝ) * t / ((q : ℝ) ^ 2 * (t ^ 2 + y ^ 2))) : ℝ) : ℂ))) := by
  let D := (q : ℝ) ^ 2 * (t ^ 2 + y ^ 2)
  change (1 / y ^ 2 : ℝ) •
    (sqrtProfile g a y * conj (sqrtProfile h b (y / D) * phase m (-t / D) * phase (-n) t)) = _
  rw [mul_assoc (sqrtProfile h b (y / D)), map_mul, conjugate_rational_phases n m D t]
  simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, D]
  push_cast
  ring

lemma sqrt_inverted_height_product {q y s : ℝ} (hq : 0 < q) (hy : 0 < y) :
    Real.sqrt y * Real.sqrt (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      1 / (q * Real.sqrt (1 + s ^ 2)) := by
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have he : y * (y / (q ^ 2 * ((y * s) ^ 2 + y ^ 2))) = 1 / (q ^ 2 * (1 + s ^ 2)) := by
    field_simp [hq.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [← Real.sqrt_mul hy.le, he, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq_eq_abs, abs_of_pos hq]

lemma gramKernel_logCoordinate (n m : ℤ) (g h : ℝ → ℂ) (a b s : ℝ) (q : ℕ)
    (hq : 0 < q) {y : ℝ} (hy : 0 < y) :
    y • gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, y * s) =
      (1 / ((q : ℝ) * y * Real.sqrt (1 + s ^ 2)) : ℝ) •
        (g (a * y) * conj (h (b / ((q : ℝ) ^ 2 * y * (1 + s ^ 2)))) *
          Complex.exp ((2 * Real.pi * Complex.I) *
            ((s * ((n : ℝ) * y + (m : ℝ) / ((q : ℝ) ^ 2 * y * (1 + s ^ 2))) : ℝ) : ℂ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hD : 0 < (y * s) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (y * s), sq_pos_of_pos hy]
  have hv : b * (y / ((q : ℝ) ^ 2 * ((y * s) ^ 2 + y ^ 2))) =
      b / ((q : ℝ) ^ 2 * y * (1 + s ^ 2)) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  have hphase : (n : ℝ) * (y * s) + (m : ℝ) * (y * s) / ((q : ℝ) ^ 2 * ((y * s) ^ 2 + y ^ 2)) =
      s * ((n : ℝ) * y + (m : ℝ) / ((q : ℝ) ^ 2 * y * (1 + s ^ 2))) := by
    field_simp [hq0.ne', hy.ne', hD.ne', hU.ne']
    ring
  rw [gramKernel_sqrtProfile_explicit, hv, hphase, smul_smul,
    sqrt_inverted_height_product hq0 hy]
  congr 1
  field_simp

lemma gramKernel_normalized (n m : ℤ) (g h : ℝ → ℂ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (q : ℕ) (hq : 0 < q) (s : ℝ) :
    a⁻¹ • ((r / a) • gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) =
      (1 / (q : ℝ) : ℝ) • geometricProfileKernel g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) r s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hU : 0 < 1 + s ^ 2 := by positivity
  have hx : (Real.sqrt (a * b) / (q : ℝ)) ^ 2 = (a * b) / (q : ℝ) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hz : (Real.sqrt (a * b) / (q : ℝ)) ^ 2 / (r * (1 + s ^ 2)) =
      b / ((q : ℝ) ^ 2 * (r / a) * (1 + s ^ 2)) := by
    rw [hx]
    field_simp
  have hp : s * ((n : ℝ) * (r / a) + (m : ℝ) / ((q : ℝ) ^ 2 * (r / a) * (1 + s ^ 2))) =
      s * (((n : ℝ) / a) * r + ((m : ℝ) / b) *
        ((Real.sqrt (a * b) / (q : ℝ)) ^ 2 / (r * (1 + s ^ 2)))) := by
    rw [hz]
    field_simp
  rw [gramKernel_logCoordinate n m g h a b s q hq (div_pos hr ha), smul_smul]
  unfold geometricProfileKernel
  rw [hz, hp, show a * (r / a) = r by field_simp]
  rw [hz, smul_smul]
  congr 1
  field_simp

theorem modulusGram_sqrtProfile_eq_geometricProfile (n m : ℤ) (g h : ℝ → ℂ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) (hq : 0 < q) :
    modulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      (1 / (q : ℝ) : ℝ) • geometricProfile g h ((n : ℝ) / a) ((m : ℝ) / b)
        (Real.sqrt (a * b) / q) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun y => ∫ t : ℝ, gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (y, t))
    0 (inv_pos.mpr ha)
  have hheight : modulusGram n m (sqrtProfile g a) (sqrtProfile h b) q =
      a⁻¹ • ∫ r in Ioi (0 : ℝ), ∫ t : ℝ,
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
    simpa only [modulusGram, mul_zero, mul_comm a⁻¹, ← div_eq_mul_inv, zero_div] using hscale.symm
  have hhorizontal (r : ℝ) (hr : 0 < r) :
      (∫ t : ℝ, gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) =
        (r / a) • ∫ s : ℝ,
          gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s) := by
    have hy : 0 < r / a := div_pos hr ha
    have hh := congrArg (fun z : ℂ => (r / a) • z) (Measure.integral_comp_mul_left
      (fun t => gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t)) (r / a))
    simp only [smul_smul, abs_of_pos (inv_pos.mpr hy), mul_inv_cancel₀ hy.ne', one_smul] at hh
    exact hh.symm
  calc
    _ = ∫ r in Ioi (0 : ℝ), a⁻¹ • ∫ t : ℝ,
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, t) := by
      rw [hheight, integral_smul]
    _ = ∫ r in Ioi (0 : ℝ), ∫ s : ℝ, a⁻¹ • ((r / a) •
        gramKernel n m (sqrtProfile g a) (sqrtProfile h b) q (r / a, (r / a) * s)) := by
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
      exact gramKernel_normalized n m g h ha hb hr q hq s
    _ = _ := by
      simp_rw [integral_smul]
      rfl

def diGeometricProfile (g h : ℝ → ℂ) (α β x : ℝ) : ℂ :=
  geometricProfile g h α β (x / (4 * Real.pi))

lemma signedFrequencyRatio (n : ℤ) : (n : ℝ) / (n.natAbs : ℝ) = (n.sign : ℝ) := by
  by_cases hn : n = 0
  · simp only [hn, Int.natAbs_zero, Nat.cast_zero, zero_div, Int.sign_zero, Int.cast_zero]
  · have habs : (n.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hn
    apply (div_eq_iff habs).mpr
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_natAbs n).symm
    simpa only [Int.cast_mul, Int.cast_natCast] using hh

theorem modulusGram_scaled_eq_diGeometricProfile (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (g h : ℝ → ℂ) (q : ℕ) (hq : 0 < q) :
    modulusGram n m (sqrtProfile g (n.natAbs : ℝ)) (sqrtProfile h (m.natAbs : ℝ)) q =
      (1 / (q : ℝ) : ℝ) • diGeometricProfile g h (n.sign : ℝ) (m.sign : ℝ)
        (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / q) := by
  have hna : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hma : (0 : ℝ) < m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
  rw [modulusGram_sqrtProfile_eq_geometricProfile n m g h hna hma q hq,
    signedFrequencyRatio, signedFrequencyRatio, diGeometricProfile]
  have harg : (4 * Real.pi * Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / (q : ℝ)) /
      (4 * Real.pi) = Real.sqrt ((n.natAbs : ℝ) * (m.natAbs : ℝ)) / (q : ℝ) := by
    field_simp
  rw [harg]

lemma diagonalGram_sqrtProfile (g h : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    diagonalGram (sqrtProfile g a) (sqrtProfile h a) =
      ∫ r in Ioi (0 : ℝ), (1 / r : ℝ) • (g r * conj (h r)) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), (1 / y : ℝ) • (g (a * y) * conj (h (a * y))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      calc
        _ = (Real.sqrt y ^ 2 / y ^ 2 : ℝ) • (g (a * y) * conj (h (a * y))) := by
          simp only [sqrtProfile, map_mul, Complex.conj_ofReal, Complex.real_smul,
            Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
          ring
        _ = _ := by
          rw [Real.sq_sqrt (le_of_lt hy)]
          congr 1
          field_simp
    _ = _ := SpectralProbe.complex_logIntegral_dilate (fun r => g r * conj (h r)) ha

end Erdos287.KuznetsovRadial
end
end
end

-- Source: Erdos287/KuznetsovRadial/DIProfileCoordinates.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

theorem integral_comp_sinh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ u : ℝ, Real.cosh u • f (Real.sinh u)) = ∫ s : ℝ, f s := by
  have him : Real.sinh '' (univ : Set ℝ) = univ := by
    rw [image_univ, Real.sinh_surjective.range_eq]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) Real.sinh_injective.injOn f
  simpa only [him, setIntegral_univ, abs_of_pos (Real.cosh_pos _)] using h.symm

theorem sqrt_one_add_sinh_sq (u : ℝ) : Real.sqrt (1 + Real.sinh u ^ 2) = Real.cosh u := by
  rw [show 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 by
    linarith [Real.cosh_sq_sub_sinh_sq u], Real.sqrt_sq (Real.cosh_pos u).le]

def diLogHeight (x R u : ℝ) : ℝ :=
  (x / (4 * Real.pi)) ^ 2 / (Real.exp R * Real.cosh u ^ 2)

def diLogProfileKernel (g h : ℝ → ℂ) (α β x R u : ℝ) : ℂ :=
  g (Real.exp R) * conj (h (diLogHeight x R u)) *
    Complex.exp ((2 * Real.pi * Complex.I) *
      ((Real.sinh u * (α * Real.exp R + β * diLogHeight x R u) : ℝ) : ℂ))

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralGap/CuspTail.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare MaassPoincare.StripEnergyDensity ContinuousMap
open scoped ContDiff ComplexConjugate

noncomputable section

lemma hasSum_coefficient_sq {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => ‖coefficient F n y‖ ^ 2) (horizontalMass F y) := by
  let f := horocycleFunction hF hper hy
  have hsum := hasSum_sq_fourierCoeff (toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  dsimp only [f] at hsum
  simp_rw [fourierCoeff_toLp, fourierCoeff_horocycleFunction] at hsum
  have hm : (∫ t : AddCircle (1 : ℝ),
      ‖toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      horizontalMass F y := by
    rw [horizontalMass, horocycle_mass_eq_circle hF hper hy]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) AddCircle.haarAddCircle f] with t ht
    rw [ht]
  rwa [hm] at hsum

theorem horizontalMass_le_derivative {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z) {y : ℝ} (hy : 0 < y)
    (hzero : heightFourierCoefficient F 0 y = 0) :
    horizontalMass F y ≤ horizontalMass (horizontalDerivative F) y := by
  have hFsum := hasSum_coefficient_sq hF hper hy
  have hDsum := hasSum_coefficient_sq hF.horizontalDerivative
    (horizontalDerivative_periodic hF hper) hy
  rw [← hFsum.tsum_eq, ← hDsum.tsum_eq]
  apply hFsum.summable.tsum_le_tsum _ hDsum.summable
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [coefficient_eq 0 hy, hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [coefficient_horizontalDerivative hF hper, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, mul_pow, mul_pow]
    have hn0 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn
    have hpi : 1 ≤ (2 : ℝ) * |Real.pi| := by
      rw [abs_of_pos Real.pi_pos]
      linarith [Real.pi_gt_three]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hfactor : 1 ≤ ‖(n : ℂ)‖ ^ 2 * ((2 : ℝ) * |Real.pi|) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn0) (one_le_pow₀ hpi)
    nlinarith [sq_nonneg ‖coefficient F n y‖]

theorem cusp_horizontal_tail_le {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (hper : ∀ k : ℤ, ∀ z, F ((k : ℝ) +ᵥ z) = F z)
    {b : ℝ} (hb : 0 < b)
    (hzero : ∀ᵐ y ∂volume.restrict (Ici b), heightFourierCoefficient F 0 y = 0)
    (hD : IntegrableOn (horizontalMass (horizontalDerivative F)) (Ici b)) :
    (∫ y in Ici b, (1 / y ^ 2) * horizontalMass F y) ≤
      (1 / b ^ 2) * ∫ y in Ici b, horizontalMass (horizontalDerivative F) y := by
  have hbound : ∀ᵐ y ∂volume.restrict (Ici b),
      (1 / y ^ 2) * horizontalMass F y ≤
        (1 / b ^ 2) * horizontalMass (horizontalDerivative F) y := by
    filter_upwards [hzero, ae_restrict_mem measurableSet_Ici] with y hy hyb
    have hypos := hb.trans_le hyb
    have hmass := horizontalMass_le_derivative hF hper hypos hy
    have hweight : 1 / y ^ 2 ≤ 1 / b ^ 2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos hb)
      change b ≤ y at hyb
      nlinarith
    exact mul_le_mul hweight hmass (horizontalMass_nonneg F y) (by positivity)
  have hm : IntegrableOn (fun y => (1 / y ^ 2) * horizontalMass F y) (Ici b) := by
    apply (hD.const_mul (1 / b ^ 2)).mono'
      (((measurable_const.div (measurable_id.pow_const 2)).mul
        (horizontalMass_stronglyMeasurable hF.continuous).measurable).aestronglyMeasurable)
    filter_upwards [hbound] with y hy
    change ‖(1 / y ^ 2) * horizontalMass F y‖ ≤ _
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (horizontalMass_nonneg F y))]
  exact (integral_mono_ae hm (hD.const_mul _) hbound).trans_eq (integral_const_mul _ _)

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/MaassPoincare/CuspTransport/Lifts.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped Pointwise

lemma surfaceProjection_quasiMeasurePreserving (N : ℕ) :
    QuasiMeasurePreserving (surfaceProjection N) volume (quotientArea N) where
  aemeasurable := (measurable_quotient_mk'').aemeasurable
  absolutelyContinuous := by
    have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
    have hmap : (volume : Measure UpperHalfPlane).map (surfaceProjection N) =
        Measure.sum (fun _ : effectiveGamma0 N => quotientArea N) := by
      calc
        _ = (Measure.sum (fun g : effectiveGamma0 N => volume.restrict (g • congruenceDomain N))).map
            (surfaceProjection N) := by rw [(isFundamentalDomain_congruenceDomain N).sum_restrict]
        _ = Measure.sum (fun g : effectiveGamma0 N =>
            (volume.restrict (g • congruenceDomain N)).map (surfaceProjection N)) := Measure.map_sum hπ.aemeasurable
        _ = _ := by
          congr 1
          funext g
          exact ((isFundamentalDomain_congruenceDomain N).smul g).projection_respects_measure (quotientArea N) |>.symm
    rw [hmap]
    exact Measure.absolutelyContinuous_sum_left (fun _ => Measure.AbsolutelyContinuous.rfl)

namespace CuspTransport

open CuspNormalizer

noncomputable section

variable {u v : ℕ} (w : Data u v) (hu : 0 < u)

def cuspLift (f : Lp ℂ 2 (quotientArea (u * v))) (z : UpperHalfPlane) : ℂ :=
  surfaceL2Lift f (w.element hu • z)

lemma surfaceL2Lift_unitary_ae (f : Lp ℂ 2 (quotientArea (u * v))) :
    surfaceL2Lift (unitary w hu f) =ᵐ[volume] cuspLift w hu f := by
  have hrep := (surfaceL2MeasurableRep_ae (unitary w hu f)).symm.trans
    ((unitary_coe_ae w hu f).trans ((surfaceEquiv_measurePreserving w hu).quasiMeasurePreserving.ae
      (surfaceL2MeasurableRep_ae f)))
  have hh := (surfaceProjection_quasiMeasurePreserving (u * v)).ae hrep
  filter_upwards [hh] with z hz
  change surfaceL2MeasurableRep (unitary w hu f) (surfaceProjection (u * v) z) =
    surfaceL2MeasurableRep f (surfaceProjection (u * v) (w.element hu • z))
  rw [← surfaceEquiv_projection w hu z]
  exact hz

end

end CuspTransport

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/SmallBandCompactness/RectangleHardy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.SmallBandCompactness

open MeasureTheory Set

noncomputable section


lemma productAreaIntegrand_mass (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) :
    productAreaIntegrand (fun z => ‖F z‖ ^ 2) p =
      ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 / p.2 ^ 2 := by
  simp only [productAreaIntegrand, planarAreaIntegrand, Complex.measurableEquivRealProd_symm_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm, mul_one]

lemma productAreaIntegrand_vertical (F : UpperHalfPlane → ℂ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    productAreaIntegrand (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) p =
      ‖verticalDerivative F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 := by
  simp only [productAreaIntegrand, planarAreaIntegrand, Complex.measurableEquivRealProd_symm_apply,
    smul_eq_mul]
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨p.1, p.2⟩ : ℂ)) hp]
  change (1 / p.2 ^ 2) * (p.2 ^ 2 * _) = _
  field_simp

theorem rectangle_hardy_collar {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    {J : Set ℝ} (hJ : MeasurableSet J) {a : ℝ} (ha : 0 < a)
    (hmass : IntegrableOn (fun z => ‖F z‖ ^ 2) (rectangle J (Ici a)))
    (henergy : IntegrableOn (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2)
      (rectangle J (Ici a))) :
    (∫ z in rectangle J (Ici a), ‖F z‖ ^ 2) ≤
      4 * (∫ z in rectangle J (Ici a), z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) +
      5 * (∫ z in rectangle J (Icc a (2 * a)), ‖F z‖ ^ 2) := by
  have hpos : Ici a ⊆ Ioi (0 : ℝ) := fun _ hy => ha.trans_le hy
  have hpos' : Icc a (2 * a) ⊆ Ioi (0 : ℝ) := fun _ hy => ha.trans_le hy.1
  have hmassfn : productAreaIntegrand (fun z => ‖F z‖ ^ 2) =
      (fun p : ℝ × ℝ => ‖F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2 / p.2 ^ 2) :=
    funext (productAreaIntegrand_mass F)
  have hm := (integrable_rectangle_iff_product hJ measurableSet_Ici hpos (fun z => ‖F z‖ ^ 2)).mp hmass
  rw [hmassfn] at hm
  have hv := (integrable_rectangle_iff_product hJ measurableSet_Ici hpos _).mp henergy
  have hae : productAreaIntegrand (fun z => z.im ^ 2 * ‖verticalDerivative F z‖ ^ 2) =ᵐ[
      (volume.restrict J).prod (volume.restrict (Ici a))]
      (fun p : ℝ × ℝ => ‖verticalDerivative F (UpperHalfPlane.ofComplex ⟨p.1, p.2⟩)‖ ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)] with p hp
    exact productAreaIntegrand_vertical F p (hpos hp)
  have hv' := hv.congr hae
  have hc (x : ℝ) : ContinuousOn (fun y => F (UpperHalfPlane.ofComplex ⟨x, y⟩)) (Ici a) :=
    fun y hy => (hF.vertical x y (hpos hy)).continuousAt.continuousWithinAt
  have hdc (x : ℝ) : ContinuousOn
      (fun y => verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) (Ici a) :=
    fun y hy => (hF.verticalDerivative.vertical x y (hpos hy)).continuousAt.continuousWithinAt
  have hd (x y : ℝ) (hy : y ∈ Ici a) :
      HasDerivAt (fun t => F (UpperHalfPlane.ofComplex ⟨x, t⟩))
        (verticalDerivative F (UpperHalfPlane.ofComplex ⟨x, y⟩)) y := by
    rw [verticalDerivative_eq_deriv hF x y (hpos hy)]
    exact ((hF.vertical x y (hpos hy)).differentiableAt (by simp)).hasDerivAt
  have hh := product_hardy_collar (μ := volume.restrict J) ha hc hdc hd hm hv'
  rw [integral_rectangle_eq_product hJ measurableSet_Ici hpos,
    integral_rectangle_eq_product hJ measurableSet_Ici hpos,
    integral_rectangle_eq_product hJ measurableSet_Icc hpos']
  rw [hmassfn]
  rw [integral_congr_ae hae]
  exact hh

end

end Erdos287.MaassPoincare.SmallBandCompactness
end
end

-- Source: Erdos287/SpectralGap/Hecke/FiniteEnergy.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap.Hecke

open MeasureTheory Set MaassPoincare

noncomputable section

lemma effective_coordinateSmooth {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (g : effectiveModular) : CoordinateSmooth (fun z => F (g • z)) := by
  simpa only [effectiveRepresentative_smul] using hF.mobius (effectiveRepresentative g)

lemma energy_effective {F : UpperHalfPlane → ℂ} (hF : CoordinateSmooth F)
    (g : effectiveModular) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (fun w => F (g • w)) z = PeriodizationEnergy.energy F (g • z) := by
  have he := dirichletDensity_mobius (effectiveRepresentative g) z
    ((hF _).differentiableAt (by simp)) ((hF _).differentiableAt (by simp))
  simpa only [PeriodizationEnergy.energy, effectiveRepresentative_smul] using congrArg Complex.re he

theorem energy_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → UpperHalfPlane → ℂ)
    (hf : ∀ i ∈ s, CoordinateSmooth (f i)) (z : UpperHalfPlane) :
    PeriodizationEnergy.energy (fun w => ∑ i ∈ s, f i w) z ≤
      (s.card : ℝ) * ∑ i ∈ s, PeriodizationEnergy.energy (f i) z := by
  let L := fun i => coordinateDerivative (f i) z
  have hgrad : coordinateDerivative (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, L i :=
    coordinateDerivative_finset_sum s f z (fun i hi => (hf i hi z).differentiableAt (by simp))
  have hs : (∑ i ∈ s, PeriodizationEnergy.energy (f i) z) = z.im ^ 2 *
      ((∑ i ∈ s, ‖L i 1‖ ^ 2) + ∑ i ∈ s, ‖L i Complex.I‖ ^ 2) := by
    simp_rw [PeriodizationEnergy.energy_eq]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [PeriodizationEnergy.energy_eq, hgrad]
  simp only [sum_apply]
  calc
    _ ≤ z.im ^ 2 * ((s.card : ℝ) * (∑ i ∈ s, ‖L i 1‖ ^ 2) +
        (s.card : ℝ) * ∑ i ∈ s, ‖L i Complex.I‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (PeriodizationEnergy.norm_sum_sq_le_card_sum_sq s (fun i => L i 1))
        (PeriodizationEnergy.norm_sum_sq_le_card_sum_sq s (fun i => L i Complex.I))) (sq_nonneg _)
    _ = _ := by rw [hs]; ring

end

end Erdos287.SpectralGap.Hecke
end
end

-- Source: Erdos287/MaassPoincare/SurfaceFourierRegularity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

lemma surfaceEigenvector_fourier_exists_regular {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 2 c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y =
        (((((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ))) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  obtain ⟨c, hc, hae, hode⟩ := surfaceEigenvector_fourier_exists_contDiff_two_rep hN u r heig n
  refine ⟨c, hc, hae, hode, fun b hb => ?_⟩
  apply (surfaceL2Lift_fourier_integrable_quotient_sq hN u.val n hb).congr
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ici] with y hy hyb
  rw [hy (hb.trans_le hyb)]

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/Euler.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

noncomputable section

def power (a y : ℝ) : ℂ := (y ^ a : ℝ)

def powerDerivative (a y : ℝ) : ℂ := (a * y ^ (a - 1) : ℝ)

def powerSecond (a y : ℝ) : ℂ := (a * (a - 1) * y ^ (a - 2) : ℝ)

lemma power_hasDerivAt (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (power a) (powerDerivative a y) y :=
  (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).ofReal_comp

lemma powerDerivative_hasDerivAt (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative a) (powerSecond a y) y := by
  have hh := ((Real.hasDerivAt_rpow_const (x := y) (p := a - 1) (Or.inl hy.ne')).const_mul a).ofReal_comp
  simpa only [powerDerivative, powerSecond, show a - 1 - 1 = a - 2 by ring, mul_assoc] using! hh

lemma powerSecond_eq_potential (a : ℝ) {y : ℝ} (hy : 0 < y) :
    powerSecond a y = ((a * (a - 1) / y ^ 2 : ℝ) : ℂ) * power a y := by
  have hp : y ^ (a - 2) = y ^ a / y ^ 2 := by rw [Real.rpow_sub hy, Real.rpow_two]
  simp only [powerSecond, power, hp, Complex.ofReal_mul, Complex.ofReal_div]
  ring

lemma powerDerivative_hasDerivAt_potential (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative a) (((a * (a - 1) / y ^ 2 : ℝ) : ℂ) * power a y) y := by
  rw [← powerSecond_eq_potential a hy]
  exact powerDerivative_hasDerivAt a hy

lemma plusDerivative_hasDerivAt (s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative (1 / 2 + s))
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * power (1 / 2 + s) y) y := by
  have he : (1 / 2 + s) * ((1 / 2 + s) - 1) = s ^ 2 - 1 / 4 := by ring
  simpa only [he] using powerDerivative_hasDerivAt_potential (1 / 2 + s) hy

lemma minusDerivative_hasDerivAt (s : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerDerivative (1 / 2 - s))
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * power (1 / 2 - s) y) y := by
  have he : (1 / 2 - s) * ((1 / 2 - s) - 1) = s ^ 2 - 1 / 4 := by ring
  simpa only [he] using powerDerivative_hasDerivAt_potential (1 / 2 - s) hy

@[simp] lemma power_one (a : ℝ) : power a 1 = 1 := by simp [power]

@[simp] lemma powerDerivative_one (a : ℝ) : powerDerivative a 1 = (a : ℂ) := by simp [powerDerivative]

def initialPlus (s : ℝ) (u v : ℂ) : ℂ := (v - ((1 / 2 - s : ℝ) : ℂ) * u) / ((2 * s : ℝ) : ℂ)

def initialSolution (s : ℝ) (u v : ℂ) (y : ℝ) : ℂ :=
  initialPlus s u v * power (1 / 2 + s) y + (u - initialPlus s u v) * power (1 / 2 - s) y

def initialDerivative (s : ℝ) (u v : ℂ) (y : ℝ) : ℂ :=
  initialPlus s u v * powerDerivative (1 / 2 + s) y +
    (u - initialPlus s u v) * powerDerivative (1 / 2 - s) y

lemma initialSolution_hasDerivAt (s : ℝ) (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (initialSolution s u v) (initialDerivative s u v y) y :=
  ((power_hasDerivAt (1 / 2 + s) hy).const_mul _).add
    ((power_hasDerivAt (1 / 2 - s) hy).const_mul _)

lemma initialDerivative_hasDerivAt (s : ℝ) (u v : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (initialDerivative s u v)
      ((((s ^ 2 - 1 / 4) / y ^ 2 : ℝ) : ℂ) * initialSolution s u v y) y := by
  convert! ((plusDerivative_hasDerivAt s hy).const_mul (initialPlus s u v)).add
    ((minusDerivative_hasDerivAt s hy).const_mul (u - initialPlus s u v)) using 1
  simp only [initialSolution]
  ring

@[simp] lemma initialSolution_one (s : ℝ) (u v : ℂ) : initialSolution s u v 1 = u := by
  simp only [initialSolution, power_one, mul_one]
  ring

lemma initialDerivative_one {s : ℝ} (hs : s ≠ 0) (u v : ℂ) : initialDerivative s u v 1 = v := by
  simp only [initialDerivative, powerDerivative_one, initialPlus, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  field_simp
  ring

end

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/MaassPoincare/ZeroMode/TestEquation.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.ZeroMode

open MeasureTheory Set
open scoped ContDiff ComplexConjugate

def ShiftedTestEquation {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) : Prop :=
  ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (b B : ℝ) (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B),
    inner ℂ u (laplacianSeedL2 hN 0 hφ hb hcut) =
      -inner ℂ u (poincareL2 hN 0 hφ.continuous hb hcut)

end Erdos287.MaassPoincare.ZeroMode
end
end

-- Source: Erdos287/SpectralGap/PositiveHeightSecondGreen.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralGap

open MeasureTheory Set MaassPoincare
open scoped ContDiff ComplexConjugate

noncomputable section

lemma integral_mul_deriv_conj_of_positive {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, φ y * conj (deriv ψ y)) = -(∫ y : ℝ, deriv φ y * conj (ψ y)) := by
  let a := b / 2
  let A := max B b + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  have hBA : B < A := by dsimp [A]; linarith [le_max_left B b]
  have hbA : b < A := by dsimp [A]; linarith [le_max_right B b]
  have haA : a ≤ A := (hab.trans hbA).le
  have hypos {y : ℝ} (hy : y ∈ uIcc a A) : 0 < y := by
    rw [uIcc_of_le haA] at hy
    exact ha.trans_le hy.1
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hψc : ContinuousOn ψ (uIcc a A) :=
    fun y hy => (hψ y (hypos hy)).continuousAt.continuousWithinAt
  have hdψc : ContinuousOn (deriv ψ) (uIcc a A) := by
    intro y hy
    exact ((hψ y (hypos hy)).derivWithin (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := φ) (u' := deriv φ) (v := fun y => conj (ψ y)) (v' := fun y => conj (deriv ψ y))
    hφ.continuous.continuousOn (Complex.continuous_conj.comp_continuousOn hψc)
    (fun y _ => (hφ.differentiable (by simp) y).hasDerivAt)
    (fun y hy => by
      have hyy : y ∈ uIcc a A := ⟨hy.1.le, hy.2.le⟩
      exact ((hψ y (hypos hyy)).differentiableAt (by simp)).hasDerivAt.star)
    (hdφ.continuous.intervalIntegrable a A)
    (Complex.continuous_conj.comp_continuousOn hdψc).intervalIntegrable
  have hφa : φ a = 0 := by
    by_contra hn
    exact (not_le_of_gt hab) (hcut a hn).1
  have hφA : φ A = 0 := by
    by_contra hn
    exact (not_le_of_gt hBA) (hcut A hn).2
  rw [integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => hcut y (left_ne_zero_of_mul hy)),
    integral_eq_interval_of_height_support hab hBA haA
      (fun y hy => deriv_support_height_interval φ hcut (left_ne_zero_of_mul hy))]
  simpa only [hφa, hφA, zero_mul, sub_self, zero_sub] using hh

theorem integral_second_mul_conj_eq_mul_second_of_positive {φ ψ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ∀ y : ℝ, 0 < y → ContDiffAt ℝ ∞ ψ y)
    {b B : ℝ} (hb : 0 < b) (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    (∫ y : ℝ, iteratedDeriv 2 φ y * conj (ψ y)) =
      ∫ y : ℝ, φ y * conj (iteratedDeriv 2 ψ y) := by
  have h1 := integral_second_mul_conj_of_positive hφ hψ hb hcut
  have h2 := integral_mul_deriv_conj_of_positive hφ
    (fun y hy => (hψ y hy).derivWithin (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) hb hcut
  rw [← iteratedDeriv_two_eq] at h2
  exact h1.trans h2.symm

end

end Erdos287.SpectralGap
end
end

-- Source: Erdos287/ScalarODE/HarmonicL2.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.ScalarODE

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

end

end Erdos287.ScalarODE
end
end

-- Source: Erdos287/SpectralProbe/LpProfilePairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.SpectralProbe

noncomputable section

open MeasureTheory Set PoincareBound MaassPoincare
open scoped ComplexConjugate

theorem logProbe_pairing_of_ae (c : ℝ → ℂ) (k : ℝ → ℝ) (ρ : ℂ)
    {a : ℝ} (ha : 0 < a) (u : ℝ)
    (hcoef : c =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k (a * y) : ℂ)) :
    (∫ y in Ioi (0 : ℝ), (1 / y ^ 2 : ℝ) • (sqrtProfile (scaledProbe u) a y * conj (c y))) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  calc
    _ = ∫ y in Ioi (0 : ℝ), conj ρ * ((probeR (a * y / u) * k (a * y) / y : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hcoef, ae_restrict_mem measurableSet_Ioi] with y hy hypos
      rw [hy]
      exact sqrtProfile_pairing_integrand k ρ a u hypos
    _ = conj ρ * (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y : ℝ) := by
      rw [integral_const_mul, integral_complex_ofReal]
    _ = _ := by
      have hd : (∫ y in Ioi (0 : ℝ), probeR (a * y / u) * k (a * y) / y) = realProbeAverage k u :=
        logIntegral_dilate (fun s => probeR (s / u) * k s) ha
      rw [hd]

theorem surfaceL2_inner_scaledPoincare_of_fourier_ae {N : ℕ} (hN : 0 < N)
    (v : Lp ℂ 2 (quotientArea N)) (n : ℤ) (k : ℝ → ℝ) (ρ : ℂ)
    {u : ℝ} (hu : 0 < u) (hn : n ≠ 0)
    (hcoef : heightFourierCoefficient (surfaceL2Lift v) n =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y => (Real.sqrt y : ℂ) * ρ * (k ((n.natAbs : ℝ) * y) : ℂ)) :
    inner ℂ v
      (poincareL2 hN n (sqrtProfile_continuous (scaledProbe_continuous u) _)
        (div_pos hu (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn))
        (fun y hy => sqrtProfile_heightSupport
          (show (0 : ℝ) < n.natAbs by exact_mod_cast Int.natAbs_pos.mpr hn)
          (fun s hs => scaledProbe_support hu hs) hy)) =
      conj ρ * (realProbeAverage k u : ℂ) := by
  rw [surfaceL2_inner_poincare_eq_height]
  exact logProbe_pairing_of_ae _ k ρ (by exact_mod_cast Int.natAbs_pos.mpr hn) u hcoef

end

end Erdos287.SpectralProbe
end
end

-- Source: Erdos287/TauCetiPort/Smooth/Fourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare

open MeasureTheory Set
open scoped ContDiff

noncomputable section

lemma surfaceFourierPotential_contDiffOn (r : ℝ) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun y : ℝ =>
      (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ)) (Ioi 0) := by
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  exact contDiffOn_const.sub (contDiffOn_const.div (contDiffOn_id.pow 2)
    (fun y hy => pow_ne_zero _ (ne_of_gt hy)))

theorem surfaceEigenvector_fourier_exists_smooth {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ ∞ c (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y = c y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 c y =
        (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) * c y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn (fun y : ℝ => ‖c y / (y : ℂ)‖ ^ 2) (Ici b) := by
  obtain ⟨c, hc, hae, hode, htail⟩ := surfaceEigenvector_fourier_exists_regular hN u r heig n
  exact ⟨c, TauCetiPort.Smooth.contDiffOn_of_secondDeriv_eq_mul isOpen_Ioi hc
    (surfaceFourierPotential_contDiffOn r n) hode, hae, hode, htail⟩

def surfaceEigenvectorSmoothFourier {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) : ℝ → ℂ :=
  (surfaceEigenvector_fourier_exists_smooth hN u r heig n).choose

lemma surfaceEigenvectorSmoothFourier_spec {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (r : ℝ)
    (heig : surfaceLaplacian hN u = (r : ℂ) • u.val) (n : ℤ) :
    ContDiffOn ℝ ∞ (surfaceEigenvectorSmoothFourier hN u r heig n) (Ioi 0) ∧
      (∀ᵐ y, 0 < y → heightFourierCoefficient (surfaceL2Lift u.val) n y =
        surfaceEigenvectorSmoothFourier hN u r heig n y) ∧
      (∀ y, 0 < y → iteratedDeriv 2 (surfaceEigenvectorSmoothFourier hN u r heig n) y =
        (((2 * Real.pi * (n : ℝ)) ^ 2 - r / y ^ 2 : ℝ) : ℂ) *
          surfaceEigenvectorSmoothFourier hN u r heig n y) ∧
      ∀ b : ℝ, 0 < b → IntegrableOn
        (fun y : ℝ => ‖surfaceEigenvectorSmoothFourier hN u r heig n y / (y : ℂ)‖ ^ 2) (Ici b) :=
  (surfaceEigenvector_fourier_exists_smooth hN u r heig n).choose_spec

end

end Erdos287.MaassPoincare
end
end

-- Source: Erdos287/MaassPoincare/Reflection/Geometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate Pointwise

noncomputable section

def halfPlane (z : UpperHalfPlane) : UpperHalfPlane := UpperHalfPlane.J • z

@[simp] lemma coe_halfPlane (z : UpperHalfPlane) : (halfPlane z : ℂ) = -conj (z : ℂ) :=
  UpperHalfPlane.coe_J_smul z

@[simp] lemma halfPlane_re (z : UpperHalfPlane) : (halfPlane z).re = -z.re := by
  change (halfPlane z : ℂ).re = _
  rw [coe_halfPlane]
  simp

@[simp] lemma halfPlane_im (z : UpperHalfPlane) : (halfPlane z).im = z.im := by
  change (halfPlane z : ℂ).im = _
  rw [coe_halfPlane]
  simp

@[simp] lemma halfPlane_involutive (z : UpperHalfPlane) : halfPlane (halfPlane z) = z := by
  apply UpperHalfPlane.ext
  simp

lemma halfPlane_measurePreserving : MeasurePreserving halfPlane volume volume :=
  measurePreserving_smul UpperHalfPlane.J volume

def intConjugate (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have hg := g.property
    rw [Matrix.det_fin_two] at hg
    simpa only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_mul_neg] using hg⟩

@[simp] lemma intConjugate_involutive (g : SL(2, ℤ)) : intConjugate (intConjugate g) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intConjugate]

lemma mapGL_intConjugate (g : SL(2, ℤ)) :
    mapGL ℝ (intConjugate g) = UpperHalfPlane.J * mapGL ℝ g * UpperHalfPlane.J := by
  have h : ((mapGL ℝ (intConjugate g) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![g 0 0, -g 0 1; -g 1 0, g 1 1] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) := rfl
  ext i j
  rw [h, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma intConjugate_smul (g : SL(2, ℤ)) (z : UpperHalfPlane) :
    intConjugate g • halfPlane z = halfPlane (g • z) := by
  change mapGL ℝ (intConjugate g) • (UpperHalfPlane.J • z) =
    UpperHalfPlane.J • (mapGL ℝ g • z)
  rw [mapGL_intConjugate]
  simp only [mul_smul]
  change UpperHalfPlane.J • (mapGL ℝ g • halfPlane (halfPlane z)) = _
  rw [halfPlane_involutive]

lemma intConjugate_mem_gamma0 {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    intConjugate g.val ∈ CongruenceSubgroup.Gamma0 N := by
  have hg : (N : ℤ) ∣ g.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g.property
  change (((-g.val 1 0 : ℤ) : ZMod N)) = 0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_neg.mpr hg)

lemma exists_effective_conjugate {N : ℕ} (g : effectiveGamma0 N) :
    ∃ δ : effectiveGamma0 N, ∀ z : UpperHalfPlane, δ • halfPlane z = halfPlane (g • z) := by
  obtain ⟨γ, rfl⟩ := gammaEffectiveProjection_surjective N g
  refine ⟨gammaEffectiveProjection N ⟨intConjugate γ.val, intConjugate_mem_gamma0 γ⟩, ?_⟩
  intro z
  rw [gammaEffectiveProjection_smul, gammaEffectiveProjection_smul]
  exact intConjugate_smul γ.val z

def effectiveConjugate {N : ℕ} (g : effectiveGamma0 N) : effectiveGamma0 N :=
  (exists_effective_conjugate g).choose

lemma effectiveConjugate_smul {N : ℕ} (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveConjugate g • halfPlane z = halfPlane (g • z) :=
  (exists_effective_conjugate g).choose_spec z

lemma effectiveConjugate_apply {N : ℕ} (g : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveConjugate g • z = halfPlane (g • halfPlane z) := by
  simpa only [halfPlane_involutive] using effectiveConjugate_smul g (halfPlane z)

@[simp] lemma effectiveConjugate_involutive {N : ℕ} (g : effectiveGamma0 N) :
    effectiveConjugate (effectiveConjugate g) = g := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := UpperHalfPlane)
  intro z
  simp only [effectiveConjugate_apply, halfPlane_involutive]

def effectiveConjugateEquiv (N : ℕ) : effectiveGamma0 N ≃ effectiveGamma0 N where
  toFun := effectiveConjugate
  invFun := effectiveConjugate
  left_inv := effectiveConjugate_involutive
  right_inv := effectiveConjugate_involutive

def halfPlaneEquiv : UpperHalfPlane ≃ᵐ UpperHalfPlane where
  toFun := halfPlane
  invFun := halfPlane
  left_inv := halfPlane_involutive
  right_inv := halfPlane_involutive
  measurable_toFun := halfPlane_measurePreserving.measurable
  measurable_invFun := halfPlane_measurePreserving.measurable

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/MaassPoincare/Reflection/Quotient.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set

noncomputable section


def surfaceMap (N : ℕ) : CongruenceSurface N → CongruenceSurface N :=
  Quotient.lift (fun z => surfaceProjection N (halfPlane z)) (fun x y hxy => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hxy
    apply Quotient.sound
    exact MulAction.mem_orbit_iff.mpr ⟨effectiveConjugate g, (effectiveConjugate_smul g y).trans (congrArg halfPlane hg)⟩)

@[simp] lemma surfaceMap_projection (N : ℕ) (z : UpperHalfPlane) :
    surfaceMap N (surfaceProjection N z) = surfaceProjection N (halfPlane z) := rfl

lemma surfaceMap_measurable (N : ℕ) : Measurable (surfaceMap N) := by
  apply measurable_from_quotient.mpr
  exact measurable_quotient_mk''.comp halfPlane_measurePreserving.measurable

@[simp] lemma surfaceMap_involutive (N : ℕ) (q : CongruenceSurface N) :
    surfaceMap N (surfaceMap N q) = q := by
  induction q using Quotient.inductionOn with | h z =>
    change surfaceProjection N (halfPlane (halfPlane z)) = surfaceProjection N z
    rw [halfPlane_involutive]

def surfaceEquiv (N : ℕ) : CongruenceSurface N ≃ᵐ CongruenceSurface N where
  toFun := surfaceMap N
  invFun := surfaceMap N
  left_inv := surfaceMap_involutive N
  right_inv := surfaceMap_involutive N
  measurable_toFun := surfaceMap_measurable N
  measurable_invFun := surfaceMap_measurable N

@[simp] lemma surfaceEquiv_projection (N : ℕ) (z : UpperHalfPlane) :
    surfaceEquiv N (surfaceProjection N z) = surfaceProjection N (halfPlane z) := rfl

lemma isFundamentalDomain_image (N : ℕ) : IsFundamentalDomain (effectiveGamma0 N)
    (halfPlaneEquiv '' congruenceDomain N) volume := by
  apply (isFundamentalDomain_congruenceDomain N).image_of_equiv halfPlaneEquiv.toEquiv
    halfPlane_measurePreserving.quasiMeasurePreserving (effectiveConjugateEquiv N)
  intro g z
  change halfPlane (effectiveConjugate g • z) = g • halfPlane z
  simpa only [effectiveConjugate_involutive] using
    (effectiveConjugate_smul (effectiveConjugate g) z).symm

lemma surfaceEquiv_measurePreserving (N : ℕ) :
    MeasurePreserving (surfaceEquiv N) (quotientArea N) (quotientArea N) where
  measurable := (surfaceEquiv N).measurable
  map_eq := by
    have hπ : Measurable (surfaceProjection N) := measurable_quotient_mk''
    have hσ : MeasurePreserving halfPlaneEquiv
        (volume.restrict (congruenceDomain N))
        (volume.restrict (halfPlaneEquiv '' congruenceDomain N)) :=
      halfPlane_measurePreserving.restrict_image_emb halfPlaneEquiv.measurableEmbedding _
    calc
      _ = (volume.restrict (congruenceDomain N)).map (surfaceEquiv N ∘ surfaceProjection N) := by
        rw [quotientArea, Measure.map_map (surfaceEquiv N).measurable hπ]
      _ = (volume.restrict (congruenceDomain N)).map (surfaceProjection N ∘ halfPlaneEquiv) := rfl
      _ = ((volume.restrict (congruenceDomain N)).map halfPlaneEquiv).map (surfaceProjection N) :=
        (Measure.map_map hπ halfPlaneEquiv.measurable).symm
      _ = (volume.restrict (halfPlaneEquiv '' congruenceDomain N)).map (surfaceProjection N) := by
        rw [hσ.map_eq]
      _ = quotientArea N :=
        (isFundamentalDomain_image N).projection_respects_measure (quotientArea N) |>.symm

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/MaassPoincare/Reflection/Unitary.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set

noncomputable section


variable {N : ℕ}

set_option maxHeartbeats 1000000 in
def unitary (N : ℕ) : Lp ℂ 2 (quotientArea N) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientArea N) where
  toLinearMap := Lp.compMeasurePreservingₗ ℂ (surfaceEquiv N) (surfaceEquiv_measurePreserving N)
  invFun := Lp.compMeasurePreserving (surfaceEquiv N) (surfaceEquiv_measurePreserving N)
  left_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv N) _
      (Lp.compMeasurePreserving (surfaceEquiv N) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv N) ∘ (surfaceEquiv N) = id := funext (surfaceMap_involutive N)
    simp only [he, Lp.compMeasurePreserving_id_apply]
  right_inv f := by
    change Lp.compMeasurePreserving (surfaceEquiv N) _
      (Lp.compMeasurePreserving (surfaceEquiv N) _ f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : (surfaceEquiv N) ∘ (surfaceEquiv N) = id := funext (surfaceMap_involutive N)
    simp only [he, Lp.compMeasurePreserving_id_apply]
  norm_map' f := Lp.norm_compMeasurePreserving f (surfaceEquiv_measurePreserving N)

set_option maxHeartbeats 1000000 in
lemma unitary_coe_ae (f : Lp ℂ 2 (quotientArea N)) :
    unitary N f =ᵐ[quotientArea N] f ∘ surfaceEquiv N :=
  Lp.coeFn_compMeasurePreserving f (surfaceEquiv_measurePreserving N)

set_option maxHeartbeats 1000000 in
@[simp] lemma unitary_involutive (f : Lp ℂ 2 (quotientArea N)) : unitary N (unitary N f) = f :=
  (unitary N).left_inv f

set_option maxHeartbeats 1000000 in
@[simp] lemma unitary_symm : (unitary N).symm = unitary N := by
  apply LinearIsometryEquiv.ext
  intro f
  apply (unitary N).injective
  rw [LinearIsometryEquiv.apply_symm_apply, unitary_involutive]

set_option maxHeartbeats 1000000 in
lemma unitary_rep_ae {F : CongruenceSurface N → ℂ} (hF : MemLp F 2 (quotientArea N)) :
    unitary N (hF.toLp F) =ᵐ[quotientArea N] F ∘ surfaceEquiv N := by
  filter_upwards [unitary_coe_ae (hF.toLp F),
    (surfaceEquiv_measurePreserving N).quasiMeasurePreserving.ae hF.coeFn_toLp] with q hq hrep
  exact hq.trans hrep

set_option maxHeartbeats 1000000 in
lemma surfaceL2Lift_unitary_ae (f : Lp ℂ 2 (quotientArea N)) :
    surfaceL2Lift (unitary N f) =ᵐ[volume] fun z => surfaceL2Lift f (halfPlane z) := by
  have hrep := (surfaceL2MeasurableRep_ae (unitary N f)).symm.trans
    ((unitary_coe_ae f).trans ((surfaceEquiv_measurePreserving N).quasiMeasurePreserving.ae
      (surfaceL2MeasurableRep_ae f)))
  have hh := (surfaceProjection_quasiMeasurePreserving N).ae hrep
  filter_upwards [hh] with z hz
  change surfaceL2MeasurableRep (unitary N f) (surfaceProjection N z) =
    surfaceL2MeasurableRep f (surfaceProjection N (halfPlane z))
  rw [← surfaceEquiv_projection]
  exact hz

set_option maxHeartbeats 1000000 in
def operator (N : ℕ) : Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N) :=
  (unitary N).toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 1000000 in
lemma operator_isSelfAdjoint (N : ℕ) : IsSelfAdjoint (operator N) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (unitary N u) v = inner ℂ u (unitary N v)
  simpa only [unitary_symm] using (unitary N).inner_map_eq_flip u v

end

end Erdos287.MaassPoincare.Reflection
end
end

-- Source: Erdos287/MaassPoincare/Reflection/Seeds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.MaassPoincare.Reflection

open MeasureTheory Set Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups ComplexConjugate ContDiff

noncomputable section


lemma seed_reflection (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    seed n φ (halfPlane z) = seed (-n) φ z := by
  simp only [seed, halfPlane_im, halfPlane_re, Complex.ofReal_neg, Int.cast_neg,
    mul_neg, neg_mul]

def gammaConjugate {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) : CongruenceSubgroup.Gamma0 N :=
  ⟨intConjugate g.val, intConjugate_mem_gamma0 g⟩

@[simp] lemma gammaConjugate_involutive {N : ℕ} (g : CongruenceSubgroup.Gamma0 N) :
    gammaConjugate (gammaConjugate g) = g := Subtype.ext (intConjugate_involutive g.val)

lemma cosetRow_conjugate_eq {g h : SL(2, ℤ)} (he : cosetRow g = cosetRow h) :
    cosetRow (intConjugate g) = cosetRow (intConjugate h) := by
  apply (cosetRow_eq_iff _ _).mpr
  have hh := (cosetRow_eq_iff g h).mp he
  simp only [intConjugate, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination -hh

def cuspCosetEquiv (N : ℕ) : CuspCoset N ≃ CuspCoset N where
  toFun := Quotient.map gammaConjugate (fun _ _ h => cosetRow_conjugate_eq h)
  invFun := Quotient.map gammaConjugate (fun _ _ h => cosetRow_conjugate_eq h)
  left_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset (gammaConjugate (gammaConjugate g)) = mkCoset g
      rw [gammaConjugate_involutive]
  right_inv q := by
    induction q using Quotient.inductionOn with | h g =>
      change mkCoset (gammaConjugate (gammaConjugate g)) = mkCoset g
      rw [gammaConjugate_involutive]

lemma term_reflection {N : ℕ} (n : ℤ) (φ : ℝ → ℂ) (q : CuspCoset N) (z : UpperHalfPlane) :
    term n φ q (halfPlane z) = term (-n) φ (cuspCosetEquiv N q) z := by
  induction q using Quotient.inductionOn with | h g =>
    change seed n φ (g.val • halfPlane z) = seed (-n) φ (intConjugate g.val • z)
    have he : g.val • halfPlane z = halfPlane (intConjugate g.val • z) := by
      simpa only [intConjugate_involutive] using intConjugate_smul (intConjugate g.val) z
    rw [he, seed_reflection]

lemma series_reflection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (z : UpperHalfPlane) :
    series N n φ (halfPlane z) = series N (-n) φ z := by
  unfold series
  simp only [term_reflection]
  exact (cuspCosetEquiv N).tsum_eq (fun q => term (-n) φ q z)

lemma seriesOnSurface_reflection (N : ℕ) (n : ℤ) (φ : ℝ → ℂ) (q : CongruenceSurface N) :
    seriesOnSurface N n φ (surfaceEquiv N q) = seriesOnSurface N (-n) φ q := by
  induction q using Quotient.inductionOn with | h z => exact series_reflection N n φ z

lemma unitary_poincareL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : Continuous φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    unitary N (poincareL2 hN n hφ hb hcut) = poincareL2 hN (-n) hφ hb hcut := by
  apply Lp.ext
  filter_upwards [unitary_rep_ae (memLp_seriesOnSurface hN n hφ hb hcut),
    (memLp_seriesOnSurface hN (-n) hφ hb hcut).coeFn_toLp] with q hU hP
  exact hU.trans ((seriesOnSurface_reflection N n φ q).trans hP.symm)

lemma laplacianHeight_neg (n : ℤ) (φ : ℝ → ℂ) : laplacianHeight (-n) φ = laplacianHeight n φ := by
  funext y
  simp [laplacianHeight]

lemma unitary_laplacianSeedL2 {N : ℕ} (hN : 0 < N) (n : ℤ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) {b B : ℝ} (hb : 0 < b)
    (hcut : ∀ y, φ y ≠ 0 → b ≤ y ∧ y ≤ B) :
    unitary N (laplacianSeedL2 hN n hφ hb hcut) = laplacianSeedL2 hN (-n) hφ hb hcut := by
  unfold laplacianSeedL2
  rw [unitary_poincareL2]
  congr 1
  exact (laplacianHeight_neg n φ).symm

end

end Erdos287.MaassPoincare.Reflection
end
end

