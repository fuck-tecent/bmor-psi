import Conjectures.Tfc.Tf010.NewtonRadial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Port of the original TFC 4.32.1 source released in the Goldbach Proofs
-- Apache-2.0 repository at 243c7a8980cd5688cb28803d8a461ec88d290945.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Harmonicity of the literal Newton kernel away from its pole

F027, the necessary local differentiation input in original G1.1. First and
second Frechet derivatives of the norm power are computed from the squared
norm derivative and the scalar rpow chain rule. Their orthonormal trace is
computed explicitly; at exponent 2-N it vanishes. The original Gamma factor
and null-origin choice are preserved. No desired Laplacian or spherical mean
identity is a hypothesis. Integration of these derivatives over a sphere,
radial harmonic classification, and the equal-radius cap estimate remain
separate G1.1 obligations.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Laplacian
open scoped RealInnerProductSpace Topology

namespace TfcTf000.NewtonHarmonic

private def realInnerMap (N : ℕ) : Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  innerSL ℝ

def normPowerGradient (N : ℕ) (p : ℝ) (x : Space N) : Space N →L[ℝ] ℝ :=
  (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x

def normPowerHessian (N : ℕ) (p : ℝ) (x : Space N) :
    Space N →L[ℝ] (Space N →L[ℝ] ℝ) :=
  (p * ‖x‖ ^ (p - 2)) • (realInnerMap N) +
    ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x).smulRight (innerSL ℝ x)

/-- Unlike the global positive-power theorem, this chain rule works for the
actual negative Newton exponent because its pole is explicitly excluded. -/
theorem normPower_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space N => ‖y‖ ^ p) (normPowerGradient N p x) x := by
  unfold normPowerGradient
  convert! (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p / 2) (Or.inl (by simp [hx])) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

theorem normPower_fderiv {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Space N => ‖y‖ ^ p) x = normPowerGradient N p x :=
  (normPower_hasFDerivAt hx).fderiv

theorem normPowerGradient_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x := by
  have hc : HasFDerivAt (fun y : Space N => p * ‖y‖ ^ (p - 2))
      ((p * (p - 2) * ‖x‖ ^ (p - 4)) • innerSL ℝ x) x := by
    apply ((normPower_hasFDerivAt (p := p - 2) hx).const_mul p).congr_fderiv
    ext v
    simp only [normPowerGradient, smul_apply, smul_eq_mul]
    ring_nf
  have h := hc.smul
    (realInnerMap N).hasFDerivAt
  change HasFDerivAt (normPowerGradient N p) (normPowerHessian N p x) x at h
  exact h

/-- The second derivative is proved for the actual fderiv, not just for a
separately named vector field. -/
theorem normPower_fderiv_hasFDerivAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    HasFDerivAt (fderiv ℝ (fun y : Space N => ‖y‖ ^ p)) (normPowerHessian N p x) x := by
  apply (normPowerGradient_hasFDerivAt hx).congr_of_eventuallyEq
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := by
    exact isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  exact normPower_fderiv hy

theorem normPower_iteratedFDeriv_two {N : ℕ} {p : ℝ} {x : Space N}
    (hx : x ≠ 0) (v w : Space N) :
    iteratedFDeriv ℝ 2 (fun y : Space N => ‖y‖ ^ p) x ![v, w] =
      p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
        p * (p - 2) * ‖x‖ ^ (p - 4) * (⟪x, v⟫ * ⟪x, w⟫) := by
  rw [iteratedFDeriv_two_apply, (normPower_fderiv_hasFDerivAt hx).fderiv]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    normPowerHessian, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  change p * ‖x‖ ^ (p - 2) * ⟪v, w⟫ +
      (p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, v⟫) * ⟪x, w⟫ = _
  ring

/-- Explicit trace calculation of the norm-power Hessian in the original
Euclidean dimension. This is the source harmonicity input used by G1.1. -/
theorem laplacian_normPower {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    Δ (fun y : Space N => ‖y‖ ^ p) x = p * (p + (N : ℝ) - 2) * ‖x‖ ^ (p - 2) := by
  let b : OrthonormalBasis (Fin N) ℝ (Space N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hdiag : ∀ i : Fin N, ⟪b i, b i⟫ = (1 : ℝ) := by
    intro i
    simpa only [ite_true] using (orthonormal_iff_ite.mp b.orthonormal i i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [normPower_iteratedFDeriv_two hx, hdiag, mul_one, ← sq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, b.sum_sq_inner_left]
  have hp : ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring
  calc
    (N : ℝ) * (p * ‖x‖ ^ (p - 2)) +
        p * (p - 2) * ‖x‖ ^ (p - 4) * ‖x‖ ^ 2 =
      (N : ℝ) * p * ‖x‖ ^ (p - 2) +
        p * (p - 2) * (‖x‖ ^ (p - 4) * ‖x‖ ^ 2) := by ring
    _ = (N : ℝ) * p * ‖x‖ ^ (p - 2) + p * (p - 2) * ‖x‖ ^ (p - 2) := by rw [hp]
    _ = _ := by ring

theorem normPower_contDiffAt {N : ℕ} {p : ℝ} {x : Space N} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Space N => ‖y‖ ^ p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- The pole-free Newton power is harmonic in a neighborhood of each point. -/
theorem newtonPower_harmonicAt {N : ℕ} {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (fun y : Space N => ‖y‖ ^ (2 - (N : ℝ))) x := by
  refine ⟨normPower_contDiffAt hx, ?_⟩
  have hne : ∀ᶠ y : Space N in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  filter_upwards [hne] with y hy
  simp only [laplacian_normPower hy, sub_add_cancel, sub_self, mul_zero, zero_mul,
    Pi.zero_apply]

/-- The actual source Gamma kernel is harmonic away from its null-origin pole. -/
theorem rieszKernel_harmonicAt {N : ℕ} (hN : 3 ≤ N) {x : Space N} (hx : x ≠ 0) :
    HarmonicAt (rieszKernel N 2) x := by
  have hNr : (2 : ℝ) < N := by exact_mod_cast (by omega : 2 < N)
  have h := (newtonPower_harmonicAt hx).const_smul (c := rieszConstant N 2)
  change HarmonicAt (fun y : Space N => rieszConstant N 2 * ‖y‖ ^ (2 - (N : ℝ))) x at h
  rw [rieszKernel_eq_norm_rpow hNr]
  exact h

theorem rieszKernel_harmonicOn_punctured {N : ℕ} (hN : 3 ≤ N) :
    HarmonicOnNhd (rieszKernel N 2) ({(0 : Space N)}ᶜ) := by
  intro x hx
  apply rieszKernel_harmonicAt hN
  simpa only [mem_compl_iff, mem_singleton_iff] using hx

end TfcTf000.NewtonHarmonic
