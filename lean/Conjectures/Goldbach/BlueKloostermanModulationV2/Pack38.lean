import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack23
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack24
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack30
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack31
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack36
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 38 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/SpectralGap/Hecke/CoefficientShape.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section


theorem smoothEigenvector_fourier_fullCoefficient {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (heig : surfaceLaplacian hN u = ((1 / 4 - r ^ 2 : ℝ) : ℂ) • u.val)
    (F : smoothL2Domain N) (hF : smoothL2Embedding N F = u.val)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient F.val n y =
      (Real.sqrt y : ℂ) * exceptionalCoefficient hN u.val r n *
        (SpectralKernel.K r (2 * Real.pi * ((n.natAbs : ℝ) * y)) : ℂ) := by
  have hrep : F = TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative hN u hr hr' heig :=
    smoothL2Embedding_injective N (hF.trans
      (TauCetiPort.Smooth.originalEigenvectorSmoothRepresentative_embedding hN u hr hr' heig).symm)
  rw [hrep]
  change heightFourierCoefficient (TauCetiPort.Smooth.originalEigenfunction hN u r heig) n y = _
  change heightFourierCoefficient (fun z =>
    TauCetiPort.Smooth.exceptionalFourierReconstruction hN u.val r z +
      surfaceEigenvectorSmoothFourier hN u (1 / 4 - r ^ 2) heig 0 z.im) n y = _
  rw [TauCetiPort.Smooth.heightFourierCoefficient_add_height
    (TauCetiPort.Smooth.exceptionalFourierReconstruction_coordinateSmooth hN u.val r).continuous _ n hy,
    TauCetiPort.Smooth.exceptionalFourierReconstruction_fourier hN u.val r hy, if_neg hn, add_zero]
  simp only [TauCetiPort.Smooth.exceptionalReconstructionCoefficient]
  ring

end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/SpectralGap/Hecke/CoefficientRecurrence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralGap.Hecke

open MaassPoincare SpectralProbe

noncomputable section


end

end Erdos287.SpectralGap.Hecke
end

-- Source: Erdos287/BesselTransform/MellinTwist.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/ConcreteTest.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set BesselOrder
open scoped ContDiff Topology

lemma iteratedDeriv_ofReal_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun t => (f t : ℂ)) = fun t => ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simpa only [iteratedDeriv_succ] using
      ((hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt.ofReal_comp).deriv

def sourceLogTest (Y : ℝ) (hY : 1 ≤ Y) : LogTest Y where
  profile u := (logDensity (u + Real.log (1000 * Y)) : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (logDensity_contDiff.comp (contDiff_id.add contDiff_const))
  compact := by
    apply HasCompactSupport.intro (K := Icc (-Real.log (1000 * Y)) (1 - Real.log (1000 * Y))) isCompact_Icc
    intro u hu
    have hz : logDensity (u + Real.log (1000 * Y)) = 0 := by
      by_contra hn
      have hs := support_logDensity hn
      exact hu ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [hz, Complex.ofReal_zero]
  window u hu := by
    have hr : logDensity (u + Real.log (1000 * Y)) ≠ 0 := by
      intro hz
      exact hu (by simp only [hz, Complex.ofReal_zero])
    apply phi_source_support hY
    change phi Y (Real.exp u) ≠ 0
    simpa only [phi, ite_eq_left (Real.exp_pos u), Real.log_exp] using hr

lemma sourceLogTest_physical (Y : ℝ) (hY : 1 ≤ Y) (x : ℝ) :
    (sourceLogTest Y hY).physical x = (phi Y x : ℂ) := by
  by_cases hx : 0 < x <;> simp only [LogTest.physical, sourceLogTest, phi, hx, ↓reduceIte, Complex.ofReal_zero]

lemma sourceLogTest_iteratedDeriv (Y : ℝ) (hY : 1 ≤ Y) (j : ℕ) :
    iteratedDeriv j (sourceLogTest Y hY).profile =
      fun u => ((iteratedDeriv j logDensity (u + Real.log (1000 * Y)) : ℝ) : ℂ) := by
  change iteratedDeriv j (fun u => (logDensity (u + Real.log (1000 * Y)) : ℂ)) = _
  have hf : ContDiff ℝ ∞ (fun u : ℝ => logDensity (u + Real.log (1000 * Y))) :=
    logDensity_contDiff.comp (contDiff_id.add contDiff_const)
  have he := iteratedDeriv_ofReal_smooth hf j
  simpa only [iteratedDeriv_comp_add_const] using he

lemma tsupport_iteratedDeriv_logDensity (j : ℕ) : tsupport (iteratedDeriv j logDensity) ⊆ Icc (0 : ℝ) 1 := by
  induction j with
  | zero => exact closure_minimal (support_logDensity.trans Ioc_subset_Icc_self) isClosed_Icc
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

lemma integral_abs_iteratedDeriv_logDensity {j : ℕ} (hj : j ≤ 16) :
    (∫ u : ℝ, |iteratedDeriv j logDensity u|) ≤ (68 : ℝ) ^ (j + 1) := by
  let f := fun u : ℝ => |iteratedDeriv j logDensity u|
  have hc : Continuous f := (ContDiff.continuous_iteratedDeriv j logDensity_contDiff (by simp)).abs
  have hi : IntegrableOn f (Icc (0 : ℝ) 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have he : f = (Icc (0 : ℝ) 1).indicator f := by
    funext u
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hz : iteratedDeriv j logDensity u = 0 := by
        by_contra hn
        exact hu (tsupport_iteratedDeriv_logDensity j (subset_tsupport _ hn))
      simp only [f, hz, abs_zero]
  calc
    _ = ∫ u in Icc (0 : ℝ) 1, f u := by
      change (∫ u, f u) = _
      conv_lhs => rw [he]
      rw [integral_indicator measurableSet_Icc]
    _ ≤ ∫ u in Icc (0 : ℝ) 1, (68 : ℝ) ^ (j + 1) :=
      setIntegral_mono_on hi (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun u _ => logDensity_derivative_bound j hj u)
    _ = _ := by simp

theorem sourceLogTest_derivativeBudget (Y : ℝ) (hY : 1 ≤ Y) :
    derivativeBudget (sourceLogTest Y hY) ≤ 10000000000000 := by
  have hi (j : ℕ) (hj : j ∈ Finset.range 7) :
      (∫ u : ℝ, ‖iteratedDeriv j (sourceLogTest Y hY).profile u‖) ≤ (68 : ℝ) ^ (j + 1) := by
    rw [sourceLogTest_iteratedDeriv]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [integral_add_right_eq_self (fun u : ℝ => |iteratedDeriv j logDensity u|)]
    exact integral_abs_iteratedDeriv_logDensity (by simp only [Finset.mem_range] at hj; omega)
  unfold derivativeBudget
  apply (Finset.sum_le_sum hi).trans
  norm_num [Finset.sum_range_succ]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/HolomorphicPoincare/GaussianMass.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma gaussianLineKernel_integrable (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) : Integrable (gaussianLineKernel n c ε y) := by
  apply (integrable_inv_add_sq hy).mono'
  · have hh : Continuous (gaussianLineKernel n c ε y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gaussianLineKernel n c ε hy t).continuousAt
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_gaussianLineKernel_le n hc hε hy)

lemma gaussianLineDerivative_integrable (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) : Integrable (gaussianLineDerivative n c ε y) := by
  apply ((integrable_inv_add_sq hy).const_mul (‖lineParameter n c‖ / y ^ 2 + 3 / y)).mono'
  · have hh : Continuous (gaussianLineDerivative n c ε y) := by
      have hz : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun t => linePoint_ne_zero hy t
      unfold gaussianLineDerivative linePoint
      fun_prop (disch := aesop)
    exact hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_gaussianLineDerivative_le n hc hε hy)

lemma integral_norm_gaussianLineKernel_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) :
    (∫ t : ℝ, ‖gaussianLineKernel n c ε y t‖) ≤ Real.pi / y := by
  apply (integral_mono (gaussianLineKernel_integrable n hc hε hy).norm
    (integrable_inv_add_sq hy) (norm_gaussianLineKernel_le n hc hε hy)).trans_eq
  exact integral_inv_add_sq hy

lemma integral_norm_gaussianLineDerivative_le (n : ℕ) {c ε y : ℝ} (hc : c ≠ 0)
    (hε : 0 ≤ ε) (hy : 0 < y) :
    (∫ t : ℝ, ‖gaussianLineDerivative n c ε y t‖) ≤
      (‖lineParameter n c‖ / y ^ 2 + 3 / y) * (Real.pi / y) := by
  apply (integral_mono (gaussianLineDerivative_integrable n hc hε hy).norm
    ((integrable_inv_add_sq hy).const_mul _) (norm_gaussianLineDerivative_le n hc hε hy)).trans_eq
  rw [integral_const_mul, integral_inv_add_sq hy]

lemma norm_lineParameter_le (n : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    ‖lineParameter n c‖ ≤ 2 * Real.pi * n := by
  have hc0 : 0 < c := by linarith
  have he : ‖lineParameter n c‖ = (2 * Real.pi * n) / c ^ 2 := by
    simp [lineParameter, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hc0]
  rw [he]
  exact div_le_self (by positivity) (by nlinarith)

def gaussianLineBudget (n : ℕ) (b : ℝ) : ℝ :=
  Real.pi / b + 2 * ((2 * Real.pi * n / b ^ 2 + 3 / b) * (Real.pi / b))

theorem gaussianLine_mass_budget (n : ℕ) {c ε b y : ℝ} (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hb : 0 < b) (hby : b ≤ y) :
    (∫ t : ℝ, ‖gaussianLineKernel n c ε y t‖) +
      2 * (∫ t : ℝ, ‖gaussianLineDerivative n c ε y t‖) ≤ gaussianLineBudget n b := by
  have hy : 0 < y := hb.trans_le hby
  have hc0 : c ≠ 0 := by linarith
  have hπ : Real.pi / y ≤ Real.pi / b := div_le_div_of_nonneg_left Real.pi_pos.le hb hby
  have hparam : ‖lineParameter n c‖ / y ^ 2 + 3 / y ≤
      2 * Real.pi * n / b ^ 2 + 3 / b := by
    apply add_le_add
    · exact (div_le_div_of_nonneg_right (norm_lineParameter_le n hc) (sq_nonneg y)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hb)
          (pow_le_pow_left₀ hb.le hby 2))
    · exact div_le_div_of_nonneg_left (by norm_num) hb hby
  apply add_le_add
  · exact (integral_norm_gaussianLineKernel_le n hc0 hε hy).trans hπ
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (integral_norm_gaussianLineDerivative_le n hc0 hε hy).trans
      (mul_le_mul hparam hπ (by positivity) (by positivity))

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane Filter Set

def gaussianModulusBlock {N : ℕ} (n : ℕ) (ε : ℝ) (q : Modulus N) (z : UpperHalfPlane) : ℂ :=
  (1 / (q.val : ℂ) ^ 2) * ∑' k : ℤ,
    reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k

theorem norm_gaussianModulusBlock_le {N : ℕ} (n : ℕ) {ε b : ℝ} (hε : 0 ≤ ε)
    (hb : 0 < b) (q : Modulus N) (z : UpperHalfPlane) (hz : b ≤ z.im) :
    ‖gaussianModulusBlock n ε q z‖ ≤
      gaussianLineBudget n b * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
  have hc : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hc0 : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hh := (reciprocalBlock_summable_norm_and_bound q.val n
    (gaussianLineKernel_integrable n hc0 hε z.im_pos)
    (gaussianLineDerivative_integrable n hc0 hε z.im_pos)
    (hasDerivAt_gaussianLineKernel n q.val ε z.im_pos) z.re).2
  have hmass := gaussianLine_mass_budget n hc hε hb hz
  rw [gaussianModulusBlock, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (1 / (q.val : ℝ) ^ 2) * (completionBudget q.val n *
        ((∫ t : ℝ, ‖gaussianLineKernel n q.val ε z.im t‖) +
          2 * ∫ t : ℝ, ‖gaussianLineDerivative n q.val ε z.im t‖)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (1 / (q.val : ℝ) ^ 2) * (completionBudget q.val n * gaussianLineBudget n b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmass (completionBudget_nonneg q.val n)) (by positivity)
    _ = _ := by ring

theorem summable_norm_gaussianModulusBlock {N n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (z : UpperHalfPlane) :
    Summable (fun q : Modulus N => ‖gaussianModulusBlock n ε q z‖) := by
  apply ((summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n z.im)).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact fun q => norm_gaussianModulusBlock_le n hε z.im_pos q z le_rfl

theorem gaussianModulus_tendstoUniformlyOn {N n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    TendstoUniformlyOn
      (fun s : Finset (Modulus N) => fun p : ℝ × UpperHalfPlane =>
        ∑ q ∈ s, gaussianModulusBlock n p.1 q p.2)
      (fun p : ℝ × UpperHalfPlane => ∑' q : Modulus N, gaussianModulusBlock n p.1 q p.2)
      atTop {p | 0 ≤ p.1 ∧ b ≤ p.2.im} := by
  apply tendstoUniformlyOn_tsum (hu :=
    (summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n b))
  intro q p hp
  exact norm_gaussianModulusBlock_le n hp.1 hb q p.2 hp.2

def groupedGaussianSeries (N n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  seed n z * (Real.exp (-ε / z.im) : ℂ) +
    ∑' q : Modulus N, gaussianModulusBlock n ε q z

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/GaussianBlockLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter MaassPoincare UpperHalfPlane
open scoped Topology

lemma norm_reciprocalPhase_le_one (q : ℕ) [NeZero q] (n : ℤ) (u : ZMod q) :
    ‖Kloosterman.reciprocalPhase q n u‖ ≤ 1 := by
  classical
  by_cases hu : IsUnit u
  · simp only [Kloosterman.reciprocalPhase, if_pos hu, Kloosterman.stdAddChar_norm, le_refl]
  · simp [Kloosterman.reciprocalPhase, hu]

lemma norm_gaussianLineKernel_le_zero (n : ℕ) (c : ℝ) {ε y : ℝ} (hε : 0 ≤ ε)
    (hy : 0 < y) (t : ℝ) :
    ‖gaussianLineKernel n c ε y t‖ ≤ ‖gaussianLineKernel n c 0 y t‖ := by
  have hα : 0 ≤ ε * c ^ 2 / y := by positivity
  have he : Real.exp (-(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by positivity))
  simp only [gaussianLineKernel, zero_mul, zero_div, neg_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) he

lemma gaussianLineKernel_tendsto_zero_parameter (n : ℕ) (c y t : ℝ) :
    Tendsto (fun ε : ℝ => gaussianLineKernel n c ε y t) (𝓝 0)
      (𝓝 (gaussianLineKernel n c 0 y t)) := by
  have hh : Continuous (fun ε : ℝ => gaussianLineKernel n c ε y t) := by
    unfold gaussianLineKernel
    fun_prop
  exact hh.continuousAt.tendsto

theorem gaussianModulusBlock_tendsto {N : ℕ} (n : ℕ) (q : Modulus N) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => gaussianModulusBlock n ε q z) (𝓝[>] 0)
      (𝓝 (gaussianModulusBlock n 0 q z)) := by
  let f : ℝ → ℂ := gaussianLineKernel n q.val 0 z.im
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hf := gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  have hf' := gaussianLineDerivative_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  let bound : ℤ → ℝ := fun k => ∑ j ∈ Finset.range q.val,
    ‖f ((z.re + k) + (j : ℝ) / q.val)‖
  have hs (j : ℕ) : Summable (fun k : ℤ => ‖f ((z.re + k) + (j : ℝ) / q.val)‖) := by
    have hh := (sampling_norm_summable_and_tsum_le hf hf'
      (hasDerivAt_gaussianLineKernel n q.val 0 z.im_pos) (z.re + (j : ℝ) / q.val)).1
    apply hh.congr
    intro k
    congr 2
    ring
  have hbound : Summable bound := summable_sum (s := Finset.range q.val) (fun j _ => hs j)
  have hlim (k : ℤ) :
      Tendsto (fun ε : ℝ => reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k)
        (𝓝[>] 0) (𝓝 (reciprocalBlock q.val n f z.re k)) := by
    unfold reciprocalBlock
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.mul
      ((gaussianLineKernel_tendsto_zero_parameter n q.val z.im
        ((z.re + k) + (j : ℝ) / q.val)).mono_left nhdsWithin_le_nhds)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℤ,
      ‖reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro k
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reciprocalPhase_le_one q.val n _)).trans
      (norm_gaussianLineKernel_le_zero n q.val hε.le z.im_pos _)
  have hh := tendsto_tsum_of_dominated_convergence hbound hlim hdom
  exact tendsto_const_nhds.mul hh

theorem groupedGaussianSeries_tendsto {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => groupedGaussianSeries N n ε z) (𝓝[>] 0)
      (𝓝 (groupedGaussianSeries N n 0 z)) := by
  have hs := (summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n z.im)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : Modulus N,
      ‖gaussianModulusBlock n ε q z‖ ≤
        gaussianLineBudget n z.im * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fun q => norm_gaussianModulusBlock_le n hε.le z.im_pos q z le_rfl
  have hh := tendsto_tsum_of_dominated_convergence hs (fun q => gaussianModulusBlock_tendsto n q z) hdom
  have hidentity : Continuous (fun ε : ℝ => seed n z * (Real.exp (-ε / z.im) : ℂ)) := by fun_prop
  exact (hidentity.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add hh

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/GaussianGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare CuspMultiplicity
open scoped MatrixGroups ModularForm

lemma phase_zero (x : ℝ) : phase 0 x = 1 := by simp [phase]

lemma gaussianGeometricKernel_eq_line (n : ℕ) (ε : ℝ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (t : ℝ) :
    geometricKernel 1 n 0 c hc hy t *
      (Real.exp (-ε / (scaledInversion c hc • horocyclePoint t y hy).im) : ℂ) =
        (1 / (c : ℂ) ^ 2) * gaussianLineKernel n c ε y t := by
  rw [geometricKernel_eq_exponential, scaledInversion_horocycle_im]
  simp only [Nat.reduceMul, Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have he : -ε / (y / (c ^ 2 * (t ^ 2 + y ^ 2))) = -(ε * c ^ 2 / y) * (t ^ 2 + y ^ 2) := by
    field_simp
  rw [he]
  unfold gaussianLineKernel holomorphicLineKernel lineParameter
  rw [linePoint_eq_horocycle hy]
  simp only [zpow_neg, zpow_natCast, one_div, mul_assoc, zero_mul, Complex.exp_zero, mul_one]
  rfl

lemma gaussianRowTerm_eq_line {N : ℕ} (n : ℕ) (ε : ℝ) (r : PrimitiveRow N)
    (hc : 0 < r.val.1) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    gaussianTerm n ε (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) =
      phase n (((matrixOfRow r).val 0 0 : ℝ) / (r.val.1 : ℝ)) *
        ((1 / (r.val.1 : ℂ) ^ 2) *
          gaussianLineKernel n r.val.1 ε y (x + (r.val.2 : ℝ) / (r.val.1 : ℝ))) := by
  have hhol := rowFourierKernel_eq_geometric 1 n 0 r hc hy x
  simp only [rowFourierKernel, neg_zero, phase_zero, mul_one, Nat.cast_ofNat] at hhol
  have hheight : height (mkCoset (matrixOfRow r)) (horocyclePoint x y hy) =
      (scaledInversion (r.val.1 : ℝ) (by exact_mod_cast hc.ne') •
        horocyclePoint (x + (r.val.2 : ℝ) / (r.val.1 : ℝ)) y hy).im := by
    rw [height_mk, matrixOfRow_im, scaledInversion_horocycle_im]
    unfold imageHeight
    field_simp
  rw [gaussianTerm, term_mk]
  change (seed n ∣[(2 : ℤ)] (matrixOfRow r).val) (horocyclePoint x y hy) *
    (Real.exp (-ε / height (mkCoset (matrixOfRow r)) (horocyclePoint x y hy)) : ℂ) = _
  rw [hhol, hheight, mul_assoc,
    gaussianGeometricKernel_eq_line n ε (by exact_mod_cast hc.ne') hy]
  simp only [Complex.ofReal_intCast]

lemma gaussianRowTerm_shift {N : ℕ} (n : ℕ) (ε : ℝ) (r : PrimitiveRow N)
    (k : ℤ) (z : UpperHalfPlane) :
    gaussianTerm n ε (mkCoset (matrixOfRow (shiftRow r k))) z =
      gaussianTerm n ε (mkCoset (matrixOfRow r)) ((k : ℝ) +ᵥ z) := by
  have hb : modularBottomRow ((matrixOfRow r).val * ModularGroup.T ^ k) = (shiftRow r k).val := by
    rw [modularBottomRow_mul_translation]
    have hh := matrixOfRow_bottomRow r
    have hc := congrArg Prod.fst hh
    have hd := congrArg Prod.snd hh
    change (matrixOfRow r).val 1 0 = r.val.1 at hc
    change (matrixOfRow r).val 1 1 = r.val.2 at hd
    simp only [hc, hd, shiftRow]
  have he : cosetRow (matrixOfRow (shiftRow r k)).val =
      cosetRow ((matrixOfRow r).val * ModularGroup.T ^ k) := by
    simp only [cosetRow, matrixOfRow_bottomRow, hb]
  have hcos : mkCoset (matrixOfRow (shiftRow r k)) =
      rightEquiv (translation N k) (mkCoset (matrixOfRow r)) := Quotient.sound he
  rw [hcos, ← gaussianTerm_slash]
  rw [ModularForm.SL_slash_apply]
  have hden : denom (ModularGroup.T ^ k : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_T_zpow]
  change gaussianTerm n ε (mkCoset (matrixOfRow r)) (ModularGroup.T ^ k • z) *
    denom (ModularGroup.T ^ k : SL(2, ℤ)) z ^ (-(2 : ℤ)) = _
  rw [hden, one_zpow, mul_one, modular_T_zpow_smul]

lemma rowOfUnit_reciprocalPhase {N : ℕ} (q : ℕ) [NeZero q] (hN : N ∣ q)
    (n : ℕ) (u : (ZMod q)ˣ) :
    phase n (((matrixOfRow (rowOfUnit q hN u)).val 0 0 : ℝ) / q) =
      Kloosterman.reciprocalPhase q n (u : ZMod q) := by
  have hh := rowOfUnit_phase q hN (n : ℤ) 0 u
  simpa only [phase_zero, mul_one, Int.cast_zero, zero_mul, zero_add,
    Kloosterman.reciprocalPhase, u.isUnit, if_pos, ZMod.inv_coe_unit] using hh

lemma gaussian_parameterRow {N : ℕ} (n : ℕ) (ε : ℝ) (q : Modulus N)
    (u : (ZMod q.val)ˣ) (k : ℤ) (z : UpperHalfPlane) :
    gaussianTerm n ε (mkCoset (matrixOfRow (parameterRow ⟨q, u, k⟩))) z =
      (1 / (q.val : ℂ) ^ 2) * Kloosterman.reciprocalPhase q.val n (u : ZMod q.val) *
        gaussianLineKernel n q.val ε z.im ((z.re + k) + ((u : ZMod q.val).val : ℝ) / q.val) := by
  have hc : 0 < (rowOfUnit q.val q.property.2 u).val.1 := by
    rw [rowOfUnit_first]
    exact_mod_cast q.property.1
  have hz : horocyclePoint z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> rfl
  change gaussianTerm n ε (mkCoset (matrixOfRow
    (shiftRow (rowOfUnit q.val q.property.2 u) k))) z = _
  rw [gaussianRowTerm_shift, ← hz, ← horocyclePoint_add_int,
    gaussianRowTerm_eq_line n ε _ hc z.im_pos]
  simp only [rowOfUnit_first, rowOfUnit_second, Int.cast_natCast, rowOfUnit_reciprocalPhase,
    horocyclePoint_im, horocyclePoint_re]
  ring

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/GaussianGrouping.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Finset
open scoped MatrixGroups ModularForm

lemma sum_zmod_eq_range_complex (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    (∑ u : ZMod q, f u) = ∑ j ∈ range q, f (j : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

lemma sum_unit_reciprocal_eq_range (q : ℕ) [NeZero q] (n : ℤ) (f : ℝ → ℂ) (x : ℝ)
    (k : ℤ) :
    (∑ u : (ZMod q)ˣ, Kloosterman.reciprocalPhase q n (u : ZMod q) *
      f ((x + k) + ((u : ZMod q).val : ℝ) / q)) = reciprocalBlock q n f x k := by
  classical
  let W : ZMod q → ℂ := fun u => f ((x + k) + (u.val : ℝ) / q)
  have he : (∑ u : (ZMod q)ˣ, Kloosterman.reciprocalPhase q n (u : ZMod q) * W u) =
      ∑ u : ZMod q, Kloosterman.reciprocalPhase q n u * W u := by
    apply Fintype.sum_of_injective Units.val Units.val_injective
    · intro u hu
      have hn : ¬ IsUnit u := by rintro ⟨v, rfl⟩; exact hu ⟨v, rfl⟩
      simp [Kloosterman.reciprocalPhase, hn]
    · intro u
      rfl
  rw [he, sum_zmod_eq_range_complex]
  unfold reciprocalBlock
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [W]
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]

theorem gaussianSeries_eq_grouped {N : ℕ} (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (z : UpperHalfPlane) : gaussianSeries N n ε z = groupedGaussianSeries N n ε z := by
  classical
  let F : PrimitiveRow N → ℂ := fun r => gaussianTerm n ε (mkCoset (matrixOfRow r)) z
  have hF : Summable F := ((primitiveRowEquiv N).symm.summable_iff).mpr
    (summable_gaussianTerm (N := N) n hε z)
  have hparam : Summable (fun v : RowParameters N => F (parameterRow v)) :=
    hF.comp_injective parameterRow_injective
  have hsplit : (∑' r : PrimitiveRow N, F r) = F (identityRow N) +
      ∑' v : RowParameters N, F (parameterRow v) := by
    have hh := hF.sum_add_tsum_subtype_compl ({identityRow N} : Finset (PrimitiveRow N))
    simp only [Finset.sum_singleton] at hh
    rw [← hh]
    congr 1
    calc
      (∑' r : {r : PrimitiveRow N // r ∉ ({identityRow N} : Finset (PrimitiveRow N))}, F r.val) =
          ∑' r : PositivePrimitiveRow N, F r.val :=
        ((positiveComplementEquiv N).symm.tsum_eq (fun r => F r.val)).symm
      _ = ∑' v : RowParameters N, F (parameterRow v) :=
        ((rowDecompositionEquiv N).tsum_eq (fun r => F r.val)).symm
  have hdiag : F (identityRow N) = seed n z * (Real.exp (-ε / z.im) : ℂ) := by
    have he : mkCoset (matrixOfRow (identityRow N)) = identityCoset N :=
      (primitiveRowEquiv N).symm_apply_apply (identityCoset N)
    dsimp only [F]
    rw [he]
    change gaussianTerm n ε (mkCoset (1 : CongruenceSubgroup.Gamma0 N)) z = _
    simp only [gaussianTerm, term_mk, height_mk, Subgroup.coe_one, one_smul, SlashAction.slash_one]
  have hblock (q : Modulus N) :
      (∑' p : (ZMod q.val)ˣ × ℤ, F (parameterRow ⟨q, p⟩)) = gaussianModulusBlock n ε q z := by
    have hq := hparam.sigma_factor q
    have hcomm : (∑' u : (ZMod q.val)ˣ, ∑' k : ℤ, F (parameterRow ⟨q, u, k⟩)) =
        ∑' k : ℤ, ∑' u : (ZMod q.val)ˣ, F (parameterRow ⟨q, u, k⟩) := hq.tsum_comm.symm
    calc
      _ = ∑' k : ℤ, ∑ u : (ZMod q.val)ˣ, F (parameterRow ⟨q, u, k⟩) := by
        rw [hq.tsum_prod, hcomm]
        simp only [tsum_fintype]
      _ = ∑' k : ℤ, (1 / (q.val : ℂ) ^ 2) *
          reciprocalBlock q.val n (gaussianLineKernel n q.val ε z.im) z.re k := by
        apply tsum_congr
        intro k
        simp only [F, gaussian_parameterRow, mul_assoc]
        rw [← Finset.mul_sum, sum_unit_reciprocal_eq_range]
      _ = _ := by rw [tsum_mul_left]; rfl
  have he : gaussianSeries N n ε z = ∑' r : PrimitiveRow N, F r :=
    ((primitiveRowEquiv N).symm.tsum_eq (fun q => gaussianTerm n ε q z)).symm
  rw [he, hsplit, hdiag, hparam.tsum_sigma]
  unfold groupedGaussianSeries
  congr 1
  exact tsum_congr hblock

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/GaussianEndpoint.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter
open scoped MatrixGroups ModularForm Topology

def weightTwoFunction (N n : ℕ) : UpperHalfPlane → ℂ := groupedGaussianSeries N n 0

theorem gaussianSeries_tendsto_endpoint {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => gaussianSeries N n ε z) (𝓝[>] 0) (𝓝 (weightTwoFunction N n z)) := by
  apply (groupedGaussianSeries_tendsto (N := N) hn z).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (gaussianSeries_eq_grouped n hε z).symm

theorem weightTwoFunction_slash_invariant {N n : ℕ} (hn : 0 < n)
    (a : CongruenceSubgroup.Gamma0 N) :
    weightTwoFunction N n ∣[(2 : ℤ)] a.val = weightTwoFunction N n := by
  funext z
  rw [ModularForm.SL_slash_apply]
  have hL := (gaussianSeries_tendsto_endpoint (N := N) hn (a.val • z)).mul_const
    (denom a.val z ^ (-(2 : ℤ)))
  have hR := gaussianSeries_tendsto_endpoint (N := N) hn z
  have he : (fun ε : ℝ => gaussianSeries N n ε (a.val • z) * denom a.val z ^ (-(2 : ℤ))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => gaussianSeries N n ε z) := by
    apply Filter.Eventually.of_forall
    intro ε
    simpa only [ModularForm.SL_slash_apply] using congrFun (gaussianSeries_slash_invariant n ε a) z
  exact tendsto_nhds_unique (hL.congr' he) hR

def weightTwoSlashInvariantForm {N n : ℕ} (hn : 0 < n) :
    SlashInvariantForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := weightTwoFunction N n
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    exact weightTwoFunction_slash_invariant hn ⟨g, hg⟩

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianModuli.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory MaassPoincare UpperHalfPlane CuspNormalizer


def mixedReciprocalFrequency {u v : ℕ} (n : ℕ) (q : MixedModulus u v) : ℤ :=
  (n : ℤ) * ((((ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹ : (ZMod (v * q.val))ˣ) : ZMod (v * q.val)).val : ℕ)

theorem mixedReciprocalFrequency_gcd {u v : ℕ} (n : ℕ) (q : MixedModulus u v) :
    Nat.gcd (v * q.val) (mixedReciprocalFrequency n q).natAbs = Nat.gcd (v * q.val) n := by
  let U : (ZMod (v * q.val))ˣ := (ZMod.unitOfIsCoprime (u : ℤ) q.property.2)⁻¹
  have he := Nat.Coprime.gcd_mul_right_cancel n (ZMod.val_coe_unit_coprime U)
  simpa only [mixedReciprocalFrequency, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_comm, U] using he

theorem completionBudget_mixedReciprocalFrequency {u v : ℕ} (n : ℕ) (q : MixedModulus u v) :
    completionBudget (v * q.val) (mixedReciprocalFrequency n q) = completionBudget (v * q.val) n := by
  unfold completionBudget
  rw [mixedReciprocalFrequency_gcd, Int.natAbs_natCast]

def mixedGaussianModulusBlock {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ) (q : MixedModulus u v)
    (z : UpperHalfPlane) : ℂ :=
  (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑' k : ℤ,
    reciprocalBlock (v * q.val) (mixedReciprocalFrequency n q)
      (gaussianLineKernel n (mixedRealModulus q) ε z.im) z.re k

theorem mixedRealModulus_ge_arithmetic {u v : ℕ} (hu : 0 < u) (q : MixedModulus u v) :
    ((v * q.val : ℕ) : ℝ) ≤ mixedRealModulus q := by
  have hs : 1 ≤ Real.sqrt (u : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ u by exact_mod_cast hu)
  unfold mixedRealModulus
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) hs

theorem norm_mixedGaussianModulusBlock_le {u v : ℕ} (hu : 0 < u) (n : ℕ) {ε b : ℝ}
    (hε : 0 ≤ ε) (hb : 0 < b) (q : MixedModulus u v) (z : UpperHalfPlane) (hz : b ≤ z.im) :
    ‖mixedGaussianModulusBlock hu n ε q z‖ ≤
      gaussianLineBudget n b * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2) := by
  have hc := mixedRealModulus_one_le hu q
  have hc0 := mixedRealModulus_ne_zero hu q
  have hq0 : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hh := (reciprocalBlock_summable_norm_and_bound (v * q.val) (mixedReciprocalFrequency n q)
    (gaussianLineKernel_integrable n hc0 hε z.im_pos)
    (gaussianLineDerivative_integrable n hc0 hε z.im_pos)
    (hasDerivAt_gaussianLineKernel n (mixedRealModulus q) ε z.im_pos) z.re).2
  rw [completionBudget_mixedReciprocalFrequency] at hh
  have hmass := gaussianLine_mass_budget n hc hε hb hz
  have hB : 0 ≤ gaussianLineBudget n b := (by positivity : (0 : ℝ) ≤
      (∫ t : ℝ, ‖gaussianLineKernel n (mixedRealModulus q) ε z.im t‖) +
        2 * (∫ t : ℝ, ‖gaussianLineDerivative n (mixedRealModulus q) ε z.im t‖)).trans hmass
  rw [mixedGaussianModulusBlock, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hc)]
  calc
    _ ≤ (1 / mixedRealModulus q ^ 2) * (completionBudget (v * q.val) n * gaussianLineBudget n b) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hmass (completionBudget_nonneg _ _))) (by positivity)
    _ = gaussianLineBudget n b * (completionBudget (v * q.val) n / mixedRealModulus q ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (completionBudget_nonneg _ _)
      (sq_pos_of_pos hq0) (by nlinarith [mixedRealModulus_ge_arithmetic hu q])) hB

def mixedArithmeticModulus {u v : ℕ} (q : MixedModulus u v) : Modulus 1 :=
  ⟨v * q.val, q.property.1, one_dvd _⟩

theorem mixedArithmeticModulus_injective {u v : ℕ} (hv : 0 < v) :
    Function.Injective (mixedArithmeticModulus (u := u) (v := v)) := by
  intro q r he
  apply Subtype.ext
  have hh := congrArg Subtype.val he
  exact Nat.eq_of_mul_eq_mul_left hv hh

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/DoubleHeight/MixedNeumannArithmetic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare KuznetsovRadial
open scoped Topology


set_option maxHeartbeats 1600000 in
theorem norm_mixedKloostermanSum_le_seed {u v : ℕ} (q : MixedModulus u v) (n m : ℕ) (hm : 0 < m) :
    ‖mixedKloostermanSum q m n‖ ≤ ((v * q.val).divisors.card : ℝ) * Real.sqrt m * Real.sqrt (v * q.val : ℕ) := by
  rw [mixedKloostermanSum, kloostermanSum_eq_project, Kloosterman.sum_intCast]
  have hh := Kloosterman.completeKloosterman_weil_zmod (v * q.val) (n : ZMod (v * q.val)) (mixedReciprocalFrequency m q)
  have hd : Nat.gcd (v * q.val) ((n : ZMod (v * q.val)).val.gcd (mixedReciprocalFrequency m q).natAbs) ∣
      Nat.gcd (v * q.val) (mixedReciprocalFrequency m q).natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  rw [mixedReciprocalFrequency_gcd] at hd
  have hg := Nat.le_of_dvd hm (hd.trans (Nat.gcd_dvd_right _ _))
  have hgR : ((Nat.gcd (v * q.val) ((n : ZMod (v * q.val)).val.gcd (mixedReciprocalFrequency m q).natAbs)) : ℝ) ≤ m := by
    exact_mod_cast hg
  simpa only [mixedReciprocalFrequency, Int.cast_natCast] using hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgR) (by positivity)) (by positivity))

set_option maxHeartbeats 1600000 in
def mixedNeumannArithmeticTerm {u v : ℕ} {Y : ℝ} (g : LogTest Y) (n m : ℕ)
    (k : ℕ) (q : MixedModulus u v) : ℂ :=
  mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) * neumannTerm g (2 * k + 1)
    ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ))

set_option maxHeartbeats 1600000 in
lemma norm_mixedNeumannArithmeticTerm_le {u v : ℕ} (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (n m : ℕ) (hm : 0 < m) (k : ℕ) (q : MixedModulus u v) :
    ‖mixedNeumannArithmeticTerm g n m k q‖ ≤
      neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (v * q.val : ℕ) ^ (-1 - (1 / 2 : ℝ))) := by
  have hq : (0 : ℝ) < (v * q.val : ℕ) := by exact_mod_cast q.property.1
  have hc := mixedRealModulus_one_le hu q
  have hc0 : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one hc
  have hRq := mixedRealModulus_ge_arithmetic hu q
  have hR : 0 ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by positivity
  have hz : ‖(((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ)‖ ≤ 4 * Real.pi * Real.sqrt ((n : ℝ) * m) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR, le_refl]
  have hJ := (norm_neumannTerm_div_le g hR hc (by omega : 1 ≤ 2 * k + 1) hz).trans
    (div_le_div_of_nonneg_left (neumannMajorant_nonneg g hR _) hq hRq)
  have hK := (div_le_div_of_nonneg_right (norm_mixedKloostermanSum_le_seed q n m hm) hc0.le).trans
    (div_le_div_of_nonneg_left (by positivity) hq hRq)
  rw [mixedNeumannArithmeticTerm, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  apply (mul_le_mul hK hJ (norm_nonneg _) (by positivity)).trans_eq
  have he : Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2 =
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hq]
    norm_num
  calc
    _ = neumannMajorant g (4 * Real.pi * Real.sqrt ((n : ℝ) * m)) (2 * k + 1) *
        ((Real.sqrt m) * ((v * q.val).divisors.card : ℝ) * (Real.sqrt (v * q.val : ℕ) / ((v * q.val : ℕ) : ℝ) ^ 2)) := by ring
    _ = _ := by rw [he]

set_option maxHeartbeats 1600000 in
theorem summable_norm_mixedNeumannArithmeticTerm {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) (hm : 0 < m) :
    Summable (fun p : ℕ × MixedModulus u v => ‖mixedNeumannArithmeticTerm g n m p.1 p.2‖) := by
  have hinj : Function.Injective (fun q : MixedModulus u v => v * q.val) := by
    intro q r h
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hv h)
  have hs := ((SinglePrimeMoment.divisor_rpow_summable (by norm_num : (0 : ℝ) < 1 / 2)).comp_injective hinj).mul_left (Real.sqrt m)
  have hs' : Summable (fun q : MixedModulus u v => (Real.sqrt m) * ((v * q.val).divisors.card : ℝ) *
      ((v * q.val : ℕ) : ℝ) ^ (-1 - (1 / 2 : ℝ))) := by
    convert hs using 1
    funext q
    dsimp only [Function.comp_apply]
    ring
  have hmajor := (summable_neumannMajorant_odd g (4 * Real.pi * Real.sqrt ((n : ℝ) * m))).mul_of_nonneg hs'
    (fun k => neumannMajorant_nonneg g (by positivity) _) (fun q => by positivity)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_mixedNeumannArithmeticTerm_le hu g n m hm p.1 p.2) hmajor

end
end Erdos287.DoubleHeight
end

-- Source: Erdos287/BesselSeries/GlobalOrderBounds.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselSeries

noncomputable section

open BesselTransform KuznetsovRadial
open scoped Topology

theorem norm_remainderDeriv_all_argument {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) (w : ℂ) :
    ‖remainderDeriv w z‖ ≤ 2 * Real.exp (4 * ‖w‖) := by
  have hs := (Real.summable_pow_div_factorial (4 * ‖w‖)).mul_left 2
  have ht := hs.comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have hn : Summable (fun n : ℕ ↦ ‖termDeriv w z (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_termDeriv_le_exponential hz w (n + 1)) ht
  have he : (∑' n : ℕ, 2 * ((4 * ‖w‖) ^ n / (n.factorial : ℝ))) =
      2 * Real.exp (4 * ‖w‖) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at htail
  rw [he] at htail
  calc
    _ ≤ ∑' n : ℕ, ‖termDeriv w z (n + 1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, 2 * ((4 * ‖w‖) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
      hn.tsum_le_tsum (fun n ↦ norm_termDeriv_le_exponential hz w (n + 1)) ht
    _ ≤ _ := by linarith only [htail]

def imaginaryOrderDerivativeBudget (x : ℝ) : ℝ :=
  (|Real.log (x / 2)| * Real.exp 4 + 8 * Real.exp 8) * Real.exp (x ^ 2 / 4) +
    2 * Real.exp 4 * Real.exp (x ^ 2)

theorem imaginaryOrderDerivativeBudget_nonneg (x : ℝ) : 0 ≤ imaginaryOrderDerivativeBudget x := by
  unfold imaginaryOrderDerivativeBudget
  positivity

theorem norm_orderJDeriv_all_argument {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : z.re = 0) (hzi : |z.im| ≤ 2) :
    ‖orderJDeriv x z‖ ≤ imaginaryOrderDerivativeBudget x := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hlog : ‖Complex.log ((x : ℂ) / 2)‖ = |Real.log (x / 2)| := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs]
  have hi : ‖(Complex.Gamma (z + 1))⁻¹‖ ≤ Real.exp 4 := by
    have hez : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz]
    rw [norm_inv, hez, add_comm _ 1]
    exact inv_norm_Gamma_one_add_imag_le_exp_four hzi
  have hg := norm_gammaInverseDeriv_le hz hzi
  have hw : ‖-((x : ℂ) / 2) ^ 2‖ = x ^ 2 / 4 := by
    rw [norm_neg, norm_square_argument hx.le]
  have hR : ‖1 + R x z‖ ≤ Real.exp (x ^ 2 / 4) := by
    have hh := BesselConnection.norm_remainder_le_exp_sub_one (ν := z)
      (by rw [hz]) (-((x : ℂ) / 2) ^ 2)
    rw [hw] at hh
    have hh' := (norm_add_le (1 : ℂ) (R x z)).trans (add_le_add le_rfl hh)
    norm_num only [norm_one] at hh'
    linarith only [hh']
  have hDR : ‖deriv (R x) z‖ ≤ 2 * Real.exp (x ^ 2) := by
    have hd : HasDerivAt (R x) (remainderDeriv (-((x : ℂ) / 2) ^ 2) z) z :=
      hasDerivAt_remainder_all_argument (by change -(1 / 2 : ℝ) < z.re; rw [hz]; norm_num)
    rw [hd.deriv]
    have hh := norm_remainderDeriv_all_argument (z := z) (by rw [hz]; norm_num) (-((x : ℂ) / 2) ^ 2)
    rw [hw, show 4 * (x ^ 2 / 4) = x ^ 2 by ring] at hh
    exact hh
  have hA : ‖Complex.log ((x : ℂ) / 2) * ((x : ℂ) / 2) ^ z *
      (Complex.Gamma (z + 1))⁻¹ + ((x : ℂ) / 2) ^ z * gammaInverseDeriv z‖ ≤
      |Real.log (x / 2)| * Real.exp 4 + 8 * Real.exp 8 := by
    apply (norm_add_le _ _).trans
    simp only [norm_mul, hp, hlog, mul_one, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _)) hg
  unfold orderJDeriv imaginaryOrderDerivativeBudget
  apply (norm_add_le _ _).trans
  simp only [norm_mul, hp, one_mul]
  have hh := add_le_add (mul_le_mul hA hR (norm_nonneg _) (by positivity))
    (mul_le_mul hi hDR (norm_nonneg _) (Real.exp_pos _).le)
  convert hh using 1 <;> ring

end
end Erdos287.BesselSeries
end

-- Source: Erdos287/BesselSeries/GlobalKernelBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselSeries KuznetsovRadial Set
open scoped Topology

theorem norm_diCoefficient_mul_nAtiveJ_all_argument {x t : ℝ} (hx : 0 < x) {z : ℂ}
    (ht : 1 ≤ |t|) (hz : z.re = 0) (hzi : |z.im| = 2 * |t|) :
    ‖diCoefficient t * Complex.besselJ z x‖ ≤ 2 * Real.exp (x ^ 2 / 4) := by
  have hp : ‖((x : ℂ) / 2) ^ z‖ = 1 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hz, Real.rpow_zero]
  have hR : ‖1 + R x z‖ ≤ Real.exp (x ^ 2 / 4) := by
    have hh := BesselConnection.norm_remainder_le_exp_sub_one (ν := z)
      (by rw [hz]) (-((x : ℂ) / 2) ^ 2)
    rw [norm_neg, norm_square_argument hx.le] at hh
    have hh' := (norm_add_le (1 : ℂ) (R x z)).trans (add_le_add le_rfl hh)
    norm_num only [norm_one] at hh'
    linarith only [hh']
  have he : diCoefficient t * Complex.besselJ z x =
      (diCoefficient t / Complex.Gamma (z + 1)) * ((x : ℂ) / 2) ^ z * (1 + R x z) := by
    rw [besselJ_eq_orderJ (by rw [hz]; norm_num)]
    unfold orderJ
    ring
  rw [he, norm_mul, norm_mul, hp, mul_one]
  exact mul_le_mul (norm_diCoefficient_div_Gamma_le_two ht hz hzi) hR (norm_nonneg _) (by norm_num)

theorem norm_sameSignKernel_largeFrequency_all_argument {x t : ℝ}
    (hx : 0 < x) (ht : 1 ≤ |t|) :
    ‖sameSignKernel t x‖ ≤ 4 * Real.exp (x ^ 2 / 4) := by
  have ht0 : t ≠ 0 := by intro he; simp only [he, abs_zero] at ht; linarith
  have hp := norm_diCoefficient_mul_nAtiveJ_all_argument hx (z := 2 * Complex.I * (t : ℂ)) ht
    (by simp [Complex.mul_re]) (by simp [Complex.mul_im, abs_mul])
  have hm := norm_diCoefficient_mul_nAtiveJ_all_argument hx (z := -2 * Complex.I * (t : ℂ)) ht
    (by simp [Complex.mul_re]) (by simp [Complex.mul_im, abs_mul])
  rw [sameSignKernel_eq_diCoefficient t x ht0, mul_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

theorem norm_besselJ_imag_difference_all_argument {x t : ℝ} (hx : 0 < x) (ht : |t| ≤ 1) :
    ‖Complex.besselJ (((2 * t : ℝ) : ℂ) * Complex.I) x -
      Complex.besselJ (((-2 * t : ℝ) : ℂ) * Complex.I) x‖ ≤
      4 * |t| * imaginaryOrderDerivativeBudget x := by
  have hminus : (((-2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hplus : (((2 * t : ℝ) : ℂ) * Complex.I) ∈ smallOrderStrip := by
    norm_num [smallOrderStrip, Complex.mul_re, Complex.mul_im]
    constructor <;> linarith [abs_le.mp ht |>.1, abs_le.mp ht |>.2]
  have hd (z : ℂ) (hz : z ∈ smallOrderStrip) :
      HasDerivAt (fun ν : ℂ ↦ Complex.besselJ ν x) (orderJDeriv x z) z :=
    hasDerivAt_nAtiveJ_order_strip_all_argument hx (by rw [hz.1]; norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℂ ↦ Complex.besselJ z x) (C := imaginaryOrderDerivativeBudget x) (s := smallOrderStrip)
    (fun z hz ↦ (hd z hz).differentiableAt)
    (fun z hz ↦ by rw [(hd z hz).deriv]; exact norm_orderJDeriv_all_argument hx hz.1 (abs_le.mpr hz.2))
    convex_smallOrderStrip hminus hplus
  have he : (((2 * t : ℝ) : ℂ) * Complex.I) - (((-2 * t : ℝ) : ℂ) * Complex.I) =
      (4 : ℂ) * (t : ℂ) * Complex.I := by push_cast; ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  norm_num only [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at h
  nlinarith only [h]

theorem norm_sameSignKernel_smallFrequency_all_argument {x t : ℝ}
    (hx : 0 < x) (ht : |t| ≤ 1) :
    ‖sameSignKernel t x‖ ≤ 2 * imaginaryOrderDerivativeBudget x := by
  by_cases ht0 : t = 0
  · subst t
    simp only [sameSignKernel, Complex.ofReal_zero, ite_true, norm_mul]
    norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hd := norm_orderJDeriv_all_argument hx (z := 0) (by simp) (by simp)
    rw [← (hasDerivAt_nAtiveJ_order_strip_all_argument hx (z := 0) (by norm_num)).deriv] at hd
    exact mul_le_mul_of_nonneg_left hd (by norm_num)
  have hJ := norm_besselJ_imag_difference_all_argument hx ht
  have hord₁ : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hord₂ : -2 * Complex.I * (t : ℂ) = ((-2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [sameSignKernel_eq_diCoefficient t x ht0, hord₁, hord₂, norm_mul]
  have hcoef := mul_le_mul_of_nonneg_right (norm_diCoefficient_mul_frequency_le_half ht0)
    (imaginaryOrderDerivativeBudget_nonneg x)
  have hh := mul_le_mul_of_nonneg_left hJ (norm_nonneg (diCoefficient t))
  nlinarith only [hcoef, hh]

theorem norm_sameSignKernel_all_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖sameSignKernel t x‖ ≤ 2 * imaginaryOrderDerivativeBudget x + 4 * Real.exp (x ^ 2 / 4) := by
  rcases le_total |t| 1 with ht | ht
  · exact (norm_sameSignKernel_smallFrequency_all_argument hx ht).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (norm_sameSignKernel_largeFrequency_all_argument hx ht).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (imaginaryOrderDerivativeBudget_nonneg x)))

def sameSignKernelSlabBudget (a b : ℝ) : ℝ :=
  2 * (((|Real.log (a / 2)| + |Real.log (b / 2)|) * Real.exp 4 + 8 * Real.exp 8) *
    Real.exp (b ^ 2 / 4) + 2 * Real.exp 4 * Real.exp (b ^ 2)) + 4 * Real.exp (b ^ 2 / 4)

theorem sameSignKernelSlabBudget_nonneg (a b : ℝ) : 0 ≤ sameSignKernelSlabBudget a b := by
  unfold sameSignKernelSlabBudget
  positivity

theorem norm_sameSignKernel_slab {a b x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) (t : ℝ) :
    ‖sameSignKernel t x‖ ≤ sameSignKernelSlabBudget a b := by
  have hx0 := ha.trans_le hx.1
  have hb0 := hx0.trans_le hx.2
  have hsq : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
  have hlo := Real.log_le_log (div_pos ha (by norm_num)) (div_le_div_of_nonneg_right hx.1 (by norm_num : (0 : ℝ) ≤ 2))
  have hhi := Real.log_le_log (div_pos hx0 (by norm_num)) (div_le_div_of_nonneg_right hx.2 (by norm_num : (0 : ℝ) ≤ 2))
  have hlog : |Real.log (x / 2)| ≤ |Real.log (a / 2)| + |Real.log (b / 2)| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (a / 2)), abs_nonneg (Real.log (b / 2))]
    · linarith [le_abs_self (Real.log (b / 2)), abs_nonneg (Real.log (a / 2))]
  apply (norm_sameSignKernel_all_argument hx0 t).trans
  unfold imaginaryOrderDerivativeBudget sameSignKernelSlabBudget
  gcongr

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/KuznetsovRadial/SameSignKernelReality.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology ComplexConjugate


set_option maxHeartbeats 600000 in
lemma complexKIntegrand_conj_realOrder (t : ℝ) (z : ℂ) (v : ℝ) :
    conj (complexKIntegrand (2 * Complex.I * (t : ℂ)) z v) =
      complexKIntegrand (2 * Complex.I * (t : ℂ)) (conj z) v := by
  have hc : Complex.cosh ((2 * Complex.I * (t : ℂ)) * (v : ℂ)) =
      ((Real.cos (2 * t * v) : ℝ) : ℂ) := by
    rw [show (2 * Complex.I * (t : ℂ)) * (v : ℂ) =
      (((2 * t * v : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.cosh_mul_I, ← Complex.ofReal_cos]
  simp only [complexKIntegrand, hc, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg]

set_option maxHeartbeats 600000 in
lemma complexKIntegral_conj_realOrder (t : ℝ) (z : ℂ) :
    conj (complexKIntegral (2 * Complex.I * (t : ℂ)) z) =
      complexKIntegral (2 * Complex.I * (t : ℂ)) (conj z) := by
  rw [complexKIntegral, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall (fun v => complexKIntegrand_conj_realOrder t z v))

set_option maxHeartbeats 600000 in
theorem conj_sameSignKernel_real_nonzero {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    conj (sameSignKernel (t : ℂ) x) = sameSignKernel (t : ℂ) x := by
  have hν : 2 * Complex.I * (t : ℂ) ∈ BesselConnection.orderStrip := by
    norm_num [BesselConnection.orderStrip, Complex.mul_re]
  have hs : Complex.sin ((Real.pi : ℂ) * (2 * Complex.I * (t : ℂ))) ≠ 0 := by
    rw [show 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact BesselConnection.sin_pi_imag_ne_zero (mul_ne_zero (by norm_num) ht)
  let F : ℝ → ℂ := fun ε =>
    complexKIntegral (2 * Complex.I * (t : ℂ)) (((ε : ℂ) + Complex.I) * (x : ℂ)) +
      complexKIntegral (2 * Complex.I * (t : ℂ)) (((ε : ℂ) - Complex.I) * (x : ℂ))
  have hL : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-sameSignKernel (t : ℂ) x)) :=
    complexKIntegral_boundary_sum_tendsto (Complex.ofReal_ne_zero.mpr ht) hν hs hx
  have hreal (ε : ℝ) : conj (F ε) = F ε := by
    simp only [F, map_add, complexKIntegral_conj_realOrder, map_mul, map_sub,
      Complex.conj_ofReal, Complex.conj_I]
    simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    rw [add_comm]
  have hconj := (Complex.continuous_conj.tendsto _).comp hL
  have he : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (conj (-sameSignKernel (t : ℂ) x))) :=
    hconj.congr' (Eventually.of_forall hreal)
  have hh := tendsto_nhds_unique he hL
  simpa only [map_neg, neg_inj] using hh

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/BesselSeries/GlobalKernelContinuity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform
noncomputable section
open Filter
open scoped Topology

theorem continuousAt_sameSignKernel_zero_pos {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t : ℂ ↦ sameSignKernel t x) 0 := by
  let F : ℂ → ℂ := fun z ↦ Complex.besselJ z x
  let D : ℂ := deriv F 0
  let N : ℂ → ℂ := fun t ↦ F (2 * Complex.I * t) - F (-2 * Complex.I * t)
  have hF : HasDerivAt F D 0 :=
    (KuznetsovRadial.differentiable_nAtiveJ_order_pos hx 0).hasDerivAt
  have hp : HasDerivAt (fun t : ℂ ↦ F (2 * Complex.I * t)) (D * (2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)) (by simp) using 1
    simp
  have hm : HasDerivAt (fun t : ℂ ↦ F (-2 * Complex.I * t)) (D * (-2 * Complex.I)) 0 := by
    convert! hF.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_mul (-2 * Complex.I)) (by simp) using 1
    simp
  have hN : HasDerivAt N (4 * Complex.I * D) 0 := by
    convert! hp.sub hm using 1
    ring
  have hS : HasDerivAt (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t)) (Real.pi : ℂ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csinh
  have hn : Tendsto (fun t : ℂ ↦ N t / t) (𝓝[≠] 0) (𝓝 (4 * Complex.I * D)) := by
    simpa [slope_fun_def_field, N] using hN.tendsto_slope
  have hs : Tendsto (fun t : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * t) / t) (𝓝[≠] 0)
      (𝓝 (Real.pi : ℂ)) := by
    simpa [slope_fun_def_field] using hS.tendsto_slope
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hlim := (tendsto_const_nhds (x := (Real.pi : ℂ) / (2 * Complex.I))).mul (hn.div hs hπ)
  have hval : (Real.pi : ℂ) / (2 * Complex.I) * ((4 * Complex.I * D) / (Real.pi : ℂ)) = 2 * D := by
    field_simp
    ring
  rw [hval] at hlim
  rw [continuousAt_iff_punctured_nhds]
  have hzero : sameSignKernel 0 x = 2 * D := by simp [sameSignKernel, D, F]
  rw [hzero]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [sameSignKernel, ite_eq_right ht0]
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ ht0]
  dsimp [N, F]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem continuousAt_sameSignKernel_nonzero_pos {x : ℝ} (hx : 0 < x) {t : ℂ}
    (ht : t ≠ 0) (hs : Complex.sinh ((Real.pi : ℂ) * t) ≠ 0) :
    ContinuousAt (fun w : ℂ ↦ sameSignKernel w x) t := by
  have hpos := (KuznetsovRadial.differentiable_nAtiveJ_order_pos hx
    (2 * Complex.I * t)).continuousAt.comp
    (f := fun w : ℂ ↦ 2 * Complex.I * w) (x := t) (by fun_prop)
  have hneg := (KuznetsovRadial.differentiable_nAtiveJ_order_pos hx
    (-2 * Complex.I * t)).continuousAt.comp
    (f := fun w : ℂ ↦ -2 * Complex.I * w) (x := t) (by fun_prop)
  have hc := (continuousAt_const.div (f := fun _ : ℂ ↦ (Real.pi : ℂ))
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * w)) t) hs).mul
      ((hpos.sub hneg).div_const (2 * Complex.I))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with w hw
  simp only [sameSignKernel, ite_eq_right hw, Function.comp_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/ClassicalDI/Bessel/Continuity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel
noncomputable section
open MeasureTheory Set Filter Erdos287.BesselTransform
open scoped Topology

lemma continuous_sameSignKernel_exceptional {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignKernel ((r.val : ℂ) * Complex.I) x) := by
  have hi : Continuous (fun r : Icc (0 : ℝ) (1 / 4) => (r.val : ℂ) * Complex.I) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r.val = 0
  · have hh := continuousAt_sameSignKernel_zero hx hx'
    exact ContinuousAt.comp_of_eq hh hi.continuousAt (by simp [hr])
  · have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
    have hs : Complex.sinh ((Real.pi : ℂ) * ((r.val : ℂ) * Complex.I)) ≠ 0 := by
      rw [← mul_assoc, Complex.sinh_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sin_exceptional_pos hrpos r.property.2).ne') Complex.I_ne_zero
    exact (Erdos287.BesselTransform.continuousAt_sameSignKernel_nonzero_pos hx
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero) hs).comp
        (f := fun s : Icc (0 : ℝ) (1 / 4) => (s.val : ℂ) * Complex.I) (x := r) hi.continuousAt

theorem continuous_sameSignTransform_exceptional {Y : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    Continuous (fun r : Icc (0 : ℝ) (1 / 4) => sameSignTransform g.physical ((r.val : ℂ) * Complex.I)) := by
  simp_rw [sameSignTransform_eq_logIntegral]
  let C := Real.exp 200 * (1 + Real.log (2 * Y)) * Y ^ (1 / 2 : ℝ)
  have hbase : 0 ≤ Real.exp 200 * (1 + Real.log (2 * Y)) := by
    have hh := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Y)
    positivity
  apply continuous_of_dominated (bound := fun u => C * ‖g.profile u‖)
  · intro r
    by_cases hr : r.val = 0
    · simpa only [hr, Complex.ofReal_zero, zero_mul] using aestronglyMeasurable_sameSignKernel_zero g
    · exact (integrable_sameSignKernel_nonzero g
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)).aestronglyMeasurable
  · intro r
    apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero, norm_zero, le_refl]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hw := g.window u hu
      by_cases hr : r.val = 0
      · simp only [hr, Complex.ofReal_zero, zero_mul]
        have hh := norm_sameSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1
          (t := 0) (by norm_num)
        norm_num only [abs_zero, add_zero, one_pow, div_one, Complex.ofReal_zero] at hh
        exact hh.trans (le_mul_of_one_le_right hbase (Real.one_le_rpow hY (by norm_num)))
      · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
        have hh := norm_sameSignKernel_exceptional_support_le (Real.exp_pos u) hw.2.2 hY hw.1 hpos r.property.2
        exact hh.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY (by linarith [r.property.2])) hbase)
  · exact g.integrable.norm.const_mul C
  · apply Eventually.of_forall
    intro u
    by_cases hu : g.profile u = 0
    · simp only [hu, mul_zero]
      exact continuous_const
    · exact (continuous_sameSignKernel_exceptional (Real.exp_pos u) (g.window u hu).2.2).mul continuous_const

end
end Erdos287.ClassicalDI.Bessel

namespace Erdos287.ClassicalDI.Bessel

lemma exceptional_cos_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/4) :
    1/2 ≤ Real.cos (Real.pi*r) := by
  have hp : 0 ≤ Real.pi*r := mul_nonneg Real.pi_pos.le hr
  have hu : Real.pi*r ≤ 1 := by nlinarith [Real.pi_le_four]
  have hs : (Real.pi*r)^2 ≤ 1 := by nlinarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=Real.pi*r)]

end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/ClassicalDI/Bessel/SourceSign.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.ClassicalDI.Bessel

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselOrder Erdos287.BesselTransform
open scoped Topology

def clippedExceptionalOrder (r : ℝ) : Icc (0 : ℝ) (1 / 4) :=
  ⟨max 0 (min (1 / 4) r), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clippedExceptionalOrder_continuous : Continuous clippedExceptionalOrder := by
  unfold clippedExceptionalOrder
  fun_prop

lemma clippedExceptionalOrder_coe {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    (clippedExceptionalOrder r).val = r := by
  simp only [clippedExceptionalOrder, min_eq_right hr', max_eq_right hr]

def sourceExceptionalWeight (Y : ℝ) (hY : 1 ≤ Y) : C(ℝ, ℂ) :=
  ⟨fun r => BesselTransform.sameSignTransform (sourceLogTest Y hY).physical
      (((clippedExceptionalOrder r).val : ℂ) * Complex.I) /
    (Real.cos (Real.pi * (clippedExceptionalOrder r).val) : ℂ), by
    exact ((continuous_sameSignTransform_exceptional (sourceLogTest Y hY) hY).comp clippedExceptionalOrder_continuous).div
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul
        (continuous_subtype_val.comp clippedExceptionalOrder_continuous)))) (fun r => Complex.ofReal_ne_zero.mpr
        (cos_exceptional_pos (clippedExceptionalOrder r).property.1 (clippedExceptionalOrder r).property.2).ne')⟩

lemma sourceExceptionalWeight_apply (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    sourceExceptionalWeight Y hY r = BesselTransform.sameSignTransform (sourceLogTest Y hY).physical ((r : ℂ) * Complex.I) /
      (Real.cos (Real.pi * r) : ℂ) := by
  simp only [sourceExceptionalWeight, ContinuousMap.coe_mk, clippedExceptionalOrder_coe hr hr']

lemma sourceExceptionalWeight_positive_order (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    sourceExceptionalWeight Y hY r = (exceptionalTransform Y r / Real.cos (Real.pi * r) : ℝ) := by
  rw [sourceExceptionalWeight_apply Y hY hr.le hr']
  have hg : (sourceLogTest Y hY).physical = fun x => (phi Y x : ℂ) := funext (sourceLogTest_physical Y hY)
  rw [hg, BesselTransform.sameSignTransform_ofReal (phi Y)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero),
    show Erdos287.BesselOrder.sameSignTransform (phi Y) ((r : ℂ) * Complex.I) = (exceptionalTransform Y r : ℂ) from sameSignTransformReal_exceptional (by linarith) hr hr', ← Complex.ofReal_div]

lemma sourceExceptionalWeight_coercive_positive (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -(sourceExceptionalWeight Y hY r).re := by
  rw [sourceExceptionalWeight_positive_order Y hY hr hr', Complex.ofReal_re]
  have hlo := neg_exceptionalTransform_lower hY hr hr'
  have hneg := exceptionalTransform_neg hY hr hr'
  have hcos := cos_exceptional_pos hr.le hr'
  have hdiv : -exceptionalTransform Y r ≤ -exceptionalTransform Y r / Real.cos (Real.pi * r) := by
    apply (le_div_iff₀ hcos).mpr
    have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * r)) (le_of_lt (neg_pos.mpr hneg))
    simpa only [mul_one] using hh
  simpa only [neg_div] using hlo.trans hdiv

theorem sourceExceptionalWeight_coercive (Y : ℝ) (hY : 1 ≤ Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) :
    Y ^ (2 * r) / 16 ≤ -(sourceExceptionalWeight Y hY r).re := by
  have hc : Continuous (fun s : ℝ => Y ^ (2 * s) / 16) := by
    exact ((Real.continuous_const_rpow (by linarith : Y ≠ 0)).comp (continuous_const.mul continuous_id)).div_const 16
  apply le_on_closure (s := Ioc (0 : ℝ) (1 / 4))
    (fun s hs => sourceExceptionalWeight_coercive_positive Y hY hs.1 hs.2) hc.continuousOn
      ((Complex.continuous_re.comp (sourceExceptionalWeight Y hY).continuous).neg.continuousOn)
  rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1 / 4)]
  exact ⟨hr, hr'⟩

end
end Erdos287.ClassicalDI.Bessel
end

-- Source: Erdos287/MaassPoincare/Conjugation/RadialCalculus.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.MaassPoincare.Conjugation

noncomputable section

open KuznetsovRadial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma radialCoefficient_realLinear (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (J : H →L[ℝ] H) (hMJ : ∀ u, M (J u) = J (M u)) {a : ℝ} (ha : 0 < a) (u v : H) :
    radialCoefficient M hM a ha (J u) (J v) = J (radialCoefficient M hM a ha u v) := by
  have hc (f : C(spectrum ℝ M, ℝ)) (w : H) : cfcHom hM f (J w) = J (cfcHom hM f w) :=
    cfcHom_realLinear M hM J hMJ f w
  unfold radialCoefficient physicalKOperator physicalKFirstOperator
  rw [hc, hc, ← map_add, hc]

end

end Erdos287.MaassPoincare.Conjugation
end

-- Source: Erdos287/MaassPoincare/Conjugation/Band.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.MaassPoincare.Conjugation

open MeasureTheory Set Filter KuznetsovRadial
open scoped ComplexConjugate ContDiff Topology

noncomputable section


set_option maxHeartbeats 1600000 in
lemma continuous_eq_of_height_tests {c d : ℝ → ℂ}
    (hc : ContinuousOn c (Ioi 0)) (hd : ContinuousOn d (Ioi 0))
    (hTest : ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → ∀ {b B : ℝ}, 0 < b →
      (∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B) → (∫ y, χ y • c y) = ∫ y, χ y • d y) :
    EqOn c d (Ioi 0) := by
  have hzero : ∀ᵐ y, 0 < y → c y - d y = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.sub hd).locallyIntegrableOn measurableSet_Ioi)
    intro χ hχ hχc hχs
    by_cases hne : (tsupport χ).Nonempty
    · obtain ⟨b, hb, hmin⟩ := hχc.exists_isMinOn hne continuous_id.continuousOn
      obtain ⟨B, hB, hmax⟩ := hχc.exists_isMaxOn hne continuous_id.continuousOn
      have hb0 : 0 < b := hχs hb
      have hcut : ∀ y, χ y ≠ 0 → b ≤ y ∧ y ≤ B :=
        fun y hy => ⟨hmin (subset_tsupport χ hy), hmax (subset_tsupport χ hy)⟩
      have hi := integrable_positive_test_smul (hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hb0 hcut
      have hj := integrable_positive_test_smul (hd.locallyIntegrableOn (μ := volume) measurableSet_Ioi)
        hχ.continuous hb0 hcut
      change (∫ y, χ y • (c y - d y)) = 0
      simp_rw [smul_sub]
      rw [integral_sub hi hj, hTest χ hχ hb0 hcut, sub_self]
    · have hχ0 : χ = 0 := by
        ext y
        by_contra hn
        exact hne ⟨y, subset_tsupport χ hn⟩
      simp [hχ0]
  have hae : c =ᵐ[volume.restrict (Ioi (0 : ℝ))] d := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hzero] with y hy hy0
    exact sub_eq_zero.mp (hy hy0)
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hc hd

set_option maxHeartbeats 1600000 in
lemma heightTest_conj (χ : ℝ → ℝ) : (fun y => conj (heightTest χ y)) = heightTest χ := by
  funext y
  simp [heightTest]

set_option maxHeartbeats 1600000 in
lemma bandFourier_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    bandFourier hN T (-n) (conjugate u) y = conj (bandFourier hN T n u y) := by
  apply continuous_eq_of_height_tests
    (bandFourier_contDiff hN T (-n) (conjugate u)).continuousOn
    (Complex.continuous_conj.comp_continuousOn (bandFourier_contDiff hN T n u).continuousOn) ?_ hy
  intro χ hχ b B hb hcut
  have hp : poincareL2 hN (-n) (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut) =
      conjugate (poincareL2 hN n (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut)) := by
    apply Lp.ext
    filter_upwards [(memLp_seriesOnSurface hN (-n) (heightTest_continuous hχ.continuous) hb
      (heightTest_support χ hcut)).coeFn_toLp,
      conjugate_ae (poincareL2 hN n (heightTest_continuous hχ.continuous) hb (heightTest_support χ hcut)),
      (memLp_seriesOnSurface hN n (heightTest_continuous hχ.continuous) hb
        (heightTest_support χ hcut)).coeFn_toLp] with q hA hB hC
    have hs := seriesOnSurface_conj N n (heightTest χ) q
    rw [heightTest_conj] at hs
    exact hA.trans (hs.trans (hB.trans (congrArg conj hC)).symm)
  rw [integral_test_fourier_rep hN _ (-n) (bandFourier_rep hN T (-n) (conjugate u))
    hχ.continuous hb hcut, surfaceSpectralProjection_conjugate, hp, conjugate_inner,
    Complex.conj_conj]
  calc
    _ = conj (∫ y, χ y • bandFourier hN T n u y) := by
      rw [integral_test_fourier_rep hN _ n (bandFourier_rep hN T n u) hχ.continuous hb hcut,
        Complex.conj_conj]
    _ = _ := by
      rw [← integral_conj]
      apply integral_congr_ae
      filter_upwards [] with t
      simp [Complex.real_smul]

set_option maxHeartbeats 1600000 in
lemma deriv_bandFourier_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    (u : Lp ℂ 2 (quotientArea N)) {y : ℝ} (hy : 0 < y) :
    deriv (bandFourier hN T (-n) (conjugate u)) y = conj (deriv (bandFourier hN T n u) y) := by
  have he : bandFourier hN T (-n) (conjugate u) =ᶠ[𝓝 y]
      (fun t => conj (bandFourier hN T n u t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hy)] with t ht
    exact bandFourier_conjugate hN T n u (Set.mem_Ioi.mp ht)
  rw [he.deriv_eq]
  exact deriv.star

set_option maxHeartbeats 1600000 in
lemma bandRadialVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    bandRadialVector hN T (-n) y = conjugate (bandRadialVector hN T n y) := by
  apply ext_inner_right ℂ
  intro u
  rw [bandRadialVector_inner hN T (-n) hy, conjugate_inner_left,
    bandRadialVector_inner hN T n hy]
  simpa only [conjugate_conjugate] using bandFourier_conjugate hN T n (conjugate u) hy

set_option maxHeartbeats 1600000 in
lemma bandRadialDerivativeVector_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ)
    {y : ℝ} (hy : 0 < y) :
    bandRadialDerivativeVector hN T (-n) y = conjugate (bandRadialDerivativeVector hN T n y) := by
  apply ext_inner_right ℂ
  intro u
  rw [bandRadialDerivativeVector_inner hN T (-n) hy, conjugate_inner_left,
    bandRadialDerivativeVector_inner hN T n hy]
  simpa only [conjugate_conjugate] using deriv_bandFourier_conjugate hN T n (conjugate u) hy

set_option maxHeartbeats 1600000 in
lemma bandLaplacian_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ)
    (u : Lp ℂ 2 (quotientArea N)) :
    bandLaplacian hN T (conjugate u) = conjugate (bandLaplacian hN T u) :=
  surfaceBorelCalculus_conjugate hN _ u

set_option maxHeartbeats 1600000 in
local instance bandConjugateRealOperatorCFC {N : ℕ} :
    ContinuousFunctionalCalculus ℝ (Lp ℂ 2 (quotientArea N) →L[ℂ] Lp ℂ 2 (quotientArea N)) IsSelfAdjoint :=
  (fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] =>
    (inferInstance : ContinuousFunctionalCalculus ℝ (E →L[ℂ] E) IsSelfAdjoint)) _

set_option maxHeartbeats 1600000 in
lemma bandRadialCoefficient_conjugate {N : ℕ} (hN : 0 < N) (T : ℝ) (n : ℤ) (hn : n ≠ 0) :
    bandRadialCoefficient hN T (-n) (neg_ne_zero.mpr hn) =
      conjugate (bandRadialCoefficient hN T n hn) := by
  have hf : bandFourierFrequency (-n) = bandFourierFrequency n := by
    simp [bandFourierFrequency]
  unfold bandRadialCoefficient
  simp only [hf]
  rw [bandRadialVector_conjugate hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn)),
    bandRadialDerivativeVector_conjugate hN T n (radialBaseHeight_pos (bandFourierFrequency_pos hn))]
  exact radialCoefficient_realLinear _ _ realOperator (bandLaplacian_conjugate hN T) _ _ _

end

end Erdos287.MaassPoincare.Conjugation
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianGeometry.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


def realGaussianTerm (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (z : UpperHalfPlane) : ℂ :=
  realHolomorphicTerm 1 n g z * (Real.exp (-ε / (g • z).im) : ℂ)

theorem gaussianTerm_slash_relativeElement {u v : ℕ} (w r : Data u v) (hu : 0 < u) (n : ℕ) (ε : ℝ) :
    gaussianTerm n ε (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
        ∣[(2 : ℤ)] normalizerGL w hu = realGaussianTerm n ε (r.element hu) := by
  funext z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply]
  have hheight : height (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
      (w.element hu • z) = (r.element hu • z).im := by
    rw [height_mk, ← CuspNormalizer.realEmbedding_smul, ← mul_smul, Data.realEmbedding_relativeElement_mul]
  have hhol := congrFun (slash_relativeElement_eq_realHolomorphicTerm w r hu 1 n) z
  rw [show normalizerGL w hu = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu) from rfl,
    real_slash_apply] at hhol
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at hhol
  change (term 1 n (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
      (w.element hu • z) * (Real.exp (-ε / height (mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩)
        (w.element hu • z)) : ℂ)) * _ = _
  rw [hheight]
  change ((seed n ∣[(2 : ℤ)] (Data.relativeElement w r)) (w.element hu • z) * _ ) * _ = _
  rw [mul_right_comm, hhol]
  rfl

theorem realGaussianTerm_rightTranslation (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (k : ℝ) (z : UpperHalfPlane) :
    realGaussianTerm n ε (g * realTranslation k) z = realGaussianTerm n ε g (k +ᵥ z) := by
  simp only [realGaussianTerm, realHolomorphicTerm_rightTranslation, mul_smul, realTranslation_smul]

theorem realGaussianTerm_eq_line (n : ℕ) (ε : ℝ) (g : SL(2, ℝ)) (hc : g 1 0 ≠ 0)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realGaussianTerm n ε g (horocyclePoint x y hy) = phase n (g 0 0 / g 1 0) *
      ((1 / (g 1 0 : ℂ) ^ 2) * gaussianLineKernel n (g 1 0) ε y (x + g 1 1 / g 1 0)) := by
  have hhol := realRowFourierKernel_eq_geometric 1 n 0 g hc hy x
  simp only [realRowFourierKernel, neg_zero, phase_zero, mul_one] at hhol
  have hheight : (g • horocyclePoint x y hy).im =
      (scaledInversion (g 1 0) hc • horocyclePoint (x + g 1 1 / g 1 0) y hy).im := by
    conv_lhs => rw [real_specialLinear_factorization g hc]
    rw [mul_smul, mul_smul, realTranslation_smul, realTranslation_smul, ← horocyclePoint_add, vadd_im]
  rw [realGaussianTerm, hhol, hheight, mul_assoc, gaussianGeometricKernel_eq_line n ε hc hy]

theorem mixedGaussianTerm_eq_line {u v : ℕ} (r : Data u v) (hu : 0 < u) (hq : (v : ℝ) * r.c ≠ 0)
    (n : ℕ) (ε : ℝ) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    realGaussianTerm n ε (r.element hu) (horocyclePoint x y hy) =
      phase n ((r.a : ℝ) / ((v : ℝ) * r.c)) *
        ((1 / ((Real.sqrt (u : ℝ) * ((v : ℝ) * r.c) : ℝ) : ℂ) ^ 2) *
          gaussianLineKernel n (Real.sqrt (u : ℝ) * ((v : ℝ) * r.c)) ε y (x + (r.d : ℝ) / ((v : ℝ) * r.c))) := by
  have hc : r.element hu 1 0 ≠ 0 := by
    rw [mixed_element_bottomLeft]
    exact mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hu)).ne' hq
  have he := realGaussianTerm_eq_line n ε (r.element hu) hc hy x
  rw [(mixed_element_ratios r hu hq).1, (mixed_element_ratios r hu hq).2] at he
  simpa only [mixed_element_bottomLeft] using he

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianParameters.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


theorem realGaussianTerm_eq_of_mixedRows {u v : ℕ} (w r s : Data u v) (hu : 0 < u) (hv : 0 < v)
    (he : positiveRepresentative (r.c, r.d) = positiveRepresentative (s.c, s.d)) (n : ℕ) (ε : ℝ) :
    realGaussianTerm n ε (r.element hu) = realGaussianTerm n ε (s.element hu) := by
  have hcoset : mkCoset ⟨Data.relativeElement w r, Data.relativeElement_mem_Gamma0 w r⟩ =
      mkCoset ⟨Data.relativeElement w s, Data.relativeElement_mem_Gamma0 w s⟩ :=
    Quotient.sound ((relativeElement_cosetRow_iff w r s hu hv).mpr he)
  have hh := congrArg (fun q : CuspCoset (u * v) => gaussianTerm n ε q ∣[(2 : ℤ)] normalizerGL w hu) hcoset
  simpa only [gaussianTerm_slash_relativeElement] using hh

theorem gaussianTerm_slash_mixedParameters {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℕ) (ε : ℝ) (p : MixedRowParameters u v) :
    gaussianTerm n ε (mixedParametersCosetEquiv w hu hv p) ∣[(2 : ℤ)] normalizerGL w (by omega) =
      realGaussianTerm n ε ((mixedParameterData p).element (by omega)) := by
  change gaussianTerm n ε (MixedPositiveRow.coset w (mixedParameterRow p)) ∣[(2 : ℤ)] normalizerGL w (by omega) = _
  rw [MixedPositiveRow.coset, gaussianTerm_slash_relativeElement]
  apply realGaussianTerm_eq_of_mixedRows w _ _ (by omega) hv
  exact congrArg positiveRepresentative (MixedPositiveRow.datum_row (mixedParameterRow p))

theorem mixedRowOfUnit_reciprocalPhase {u v : ℕ} (n : ℕ) (q : MixedModulus u v)
    (d : (ZMod (v * q.val))ˣ) :
    phase n (((mixedRowOfUnit u v q.val q.property.2 d).datum.a : ℝ) / (v * q.val : ℕ)) =
      Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) := by
  have hh := mixedRowOfUnit_phase u v q.val q.property.2 (n : ℤ) 0 d
  simp only [phase_zero, mul_one, Int.cast_zero, zero_mul, zero_add] at hh
  rw [hh]
  simp only [Kloosterman.reciprocalPhase, d.isUnit, ite_eq_left, ZMod.inv_coe_unit,
    mixedReciprocalFrequency, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem mixedGaussian_parameterRow {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ)
    (q : MixedModulus u v) (d : (ZMod (v * q.val))ˣ) (k : ℤ) (z : UpperHalfPlane) :
    realGaussianTerm n ε ((mixedParameterData ⟨q, d, k⟩).element hu) z =
      Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) *
        ((1 / (mixedRealModulus q : ℂ) ^ 2) * gaussianLineKernel n (mixedRealModulus q) ε z.im
          ((z.re + k) + ((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ))) := by
  have hq : (v : ℝ) * q.val ≠ 0 := by rw [← Nat.cast_mul]; exact_mod_cast q.property.1.ne'
  have hc : (mixedRowOfUnit u v q.val q.property.2 d).datum.c = (q.val : ℤ) := rfl
  have hdc : (mixedRowOfUnit u v q.val q.property.2 d).datum.d = (((d : ZMod (v * q.val)).val : ℕ) : ℤ) := rfl
  have hqr : (v : ℝ) * (mixedRowOfUnit u v q.val q.property.2 d).datum.c ≠ 0 := by
    simpa only [hc, Int.cast_natCast] using hq
  have hz : horocyclePoint z.re z.im z.im_pos = z := by ext <;> rfl
  rw [show (mixedParameterData ⟨q, d, k⟩).element hu =
      (mixedRowOfUnit u v q.val q.property.2 d).datum.element hu * realTranslation (k : ℝ) by
    exact mixed_rightShift_element _ hu k,
    realGaussianTerm_rightTranslation, ← hz, ← horocyclePoint_add_int,
    mixedGaussianTerm_eq_line _ hu hqr]
  simp only [hc, hdc, Int.cast_natCast, ← Nat.cast_mul, mixedRowOfUnit_reciprocalPhase, mixedRealModulus,
    horocyclePoint_im, horocyclePoint_re]

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter MaassPoincare UpperHalfPlane
open scoped Topology


theorem reciprocalGaussianPeriodization_tendsto (q : ℕ) [NeZero q] (a : ℤ) (n : ℕ)
    {c : ℝ} (hc : c ≠ 0) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => ∑' k : ℤ,
      reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k) (𝓝[>] 0)
      (𝓝 (∑' k : ℤ, reciprocalBlock q a (gaussianLineKernel n c 0 z.im) z.re k)) := by
  let f : ℝ → ℂ := gaussianLineKernel n c 0 z.im
  have hf := gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  have hf' := gaussianLineDerivative_integrable n hc (le_refl (0 : ℝ)) z.im_pos
  let bound : ℤ → ℝ := fun k => ∑ j ∈ Finset.range q, ‖f ((z.re + k) + (j : ℝ) / q)‖
  have hs (j : ℕ) : Summable (fun k : ℤ => ‖f ((z.re + k) + (j : ℝ) / q)‖) := by
    have hh := (sampling_norm_summable_and_tsum_le hf hf'
      (hasDerivAt_gaussianLineKernel n c 0 z.im_pos) (z.re + (j : ℝ) / q)).1
    apply hh.congr
    intro k
    congr 2
    ring
  have hbound : Summable bound := summable_sum (s := Finset.range q) (fun j _ => hs j)
  have hlim (k : ℤ) : Tendsto
      (fun ε : ℝ => reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k)
      (𝓝[>] 0) (𝓝 (reciprocalBlock q a f z.re k)) := by
    unfold reciprocalBlock
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.mul
      ((gaussianLineKernel_tendsto_zero_parameter n c z.im ((z.re + k) + (j : ℝ) / q)).mono_left nhdsWithin_le_nhds)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : ℤ,
      ‖reciprocalBlock q a (gaussianLineKernel n c ε z.im) z.re k‖ ≤ bound k := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro k
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_reciprocalPhase_le_one q a _)).trans
      (norm_gaussianLineKernel_le_zero n c hε.le z.im_pos _)
  exact tendsto_tsum_of_dominated_convergence hbound hlim hdom

theorem mixedGaussianModulusBlock_tendsto {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v)
    (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => mixedGaussianModulusBlock hu n ε q z) (𝓝[>] 0)
      (𝓝 (mixedGaussianModulusBlock hu n 0 q z)) := by
  exact (reciprocalGaussianPeriodization_tendsto (v * q.val) (mixedReciprocalFrequency n q) n
    (mixedRealModulus_ne_zero hu q) z).const_mul _

def mixedGroupedGaussianSeries {u v : ℕ} (hu : 0 < u) (n : ℕ) (ε : ℝ) (z : UpperHalfPlane) : ℂ :=
  ∑' q : MixedModulus u v, mixedGaussianModulusBlock hu n ε q z

theorem mixedGroupedGaussianSeries_tendsto {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {n : ℕ}
    (hn : 0 < n) (z : UpperHalfPlane) :
    Tendsto (fun ε : ℝ => mixedGroupedGaussianSeries (v := v) hu n ε z) (𝓝[>] 0)
      (𝓝 (mixedGroupedGaussianSeries (v := v) hu n 0 z)) := by
  let bound : MixedModulus u v → ℝ := fun q =>
    gaussianLineBudget n z.im * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2)
  have hs := ((summable_completionBudget_div_sq (N := 1) hn).comp_injective
    (mixedArithmeticModulus_injective (u := u) hv)).mul_left (gaussianLineBudget n z.im)
  have hbound : Summable bound := hs
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : MixedModulus u v,
      ‖mixedGaussianModulusBlock hu n ε q z‖ ≤ bound q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro q
    exact norm_mixedGaussianModulusBlock_le hu n hε.le z.im_pos q z le_rfl
  exact tendsto_tsum_of_dominated_convergence hbound (fun q => mixedGaussianModulusBlock_tendsto hu n q z) hdom

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianGrouping.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped MatrixGroups ModularForm


theorem gaussianSeries_slash_eq_mixedGrouped {u v : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) (z : UpperHalfPlane) :
    (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w (by omega)) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n ε z := by
  classical
  let hu0 : 0 < u := by omega
  let F : MixedRowParameters u v → ℂ := fun p => realGaussianTerm n ε ((mixedParameterData p).element hu0) z
  let c : ℂ := ((w.element hu0 1 0 : ℂ) * (z : ℂ) + (w.element hu0 1 1 : ℂ)) ^ (-(2 : ℤ))
  have hpoint (p : MixedRowParameters u v) :
      gaussianTerm n ε (mixedParametersCosetEquiv w hu hv p) (w.element hu0 • z) * c = F p := by
    have he := congrFun (gaussianTerm_slash_mixedParameters w hu hv n ε p) z
    rw [show normalizerGL w hu0 = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu0) from rfl,
      real_slash_apply] at he
    exact he
  have hparam : Summable F := by
    have hi := ((summable_gaussianTerm (N := u * v) n hε (w.element hu0 • z)).mul_right c).comp_injective
      (mixedParametersCosetEquiv w hu hv).injective
    exact hi.congr hpoint
  have hseries : (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z = ∑' p, F p := by
    rw [show normalizerGL w hu0 = Matrix.SpecialLinearGroup.mapGL ℝ (w.element hu0) from rfl,
      real_slash_apply]
    change (∑' q : CuspCoset (u * v), gaussianTerm n ε q (w.element hu0 • z)) * c = _
    rw [← tsum_mul_right, ← (mixedParametersCosetEquiv w hu hv).tsum_eq]
    exact tsum_congr hpoint
  rw [hseries, hparam.tsum_sigma]
  change (∑' q : MixedModulus u v, ∑' p : (ZMod (v * q.val))ˣ × ℤ, F ⟨q, p⟩) = _
  apply tsum_congr
  intro q
  have hq := hparam.sigma_factor q
  have hcomm : (∑' d : (ZMod (v * q.val))ˣ, ∑' k : ℤ, F ⟨q, d, k⟩) =
      ∑' k : ℤ, ∑' d : (ZMod (v * q.val))ˣ, F ⟨q, d, k⟩ := hq.tsum_comm.symm
  calc
    _ = ∑' k : ℤ, ∑ d : (ZMod (v * q.val))ˣ, F ⟨q, d, k⟩ := by
      rw [hq.tsum_prod, hcomm]
      simp only [tsum_fintype]
    _ = ∑' k : ℤ, (1 / (mixedRealModulus q : ℂ) ^ 2) *
        reciprocalBlock (v * q.val) (mixedReciprocalFrequency n q)
          (gaussianLineKernel n (mixedRealModulus q) ε z.im) z.re k := by
      apply tsum_congr
      intro k
      simp only [F, mixedGaussian_parameterRow]
      calc
        _ = (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑ d : (ZMod (v * q.val))ˣ,
            Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (d : ZMod (v * q.val)) *
              gaussianLineKernel n (mixedRealModulus q) ε z.im ((z.re + k) + ((d : ZMod (v * q.val)).val : ℝ) / (v * q.val : ℕ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = _ := by rw [sum_unit_reciprocal_eq_range]
    _ = _ := by rw [tsum_mul_left]; rfl

end
end Erdos287.HolomorphicPoincare
end

