import Mathlib.NumberTheory.ModularForms.Bounds
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack03
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack06
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack07
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack08
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack14
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack15
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack21
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack28
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack29
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack35
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack36
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack37
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack38

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 39 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/HolomorphicPoincare/EndpointHolomorphic.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped Manifold Topology

lemma gaussianModulusBlock_zero_eq {N : ℕ} (n : ℕ) (q : Modulus N) (z : UpperHalfPlane) :
    gaussianModulusBlock n 0 q z = (1 / (q.val : ℂ) ^ 2) *
      ∑ j ∈ Finset.range q.val, Kloosterman.reciprocalPhase q.val n (j : ZMod q.val) *
        shiftedLineSeries n q.val ((j : ℝ) / q.val) z := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hterm (j : ℕ) (k : ℤ) :
      gaussianLineKernel n q.val 0 z.im ((z.re + k) + (j : ℝ) / q.val) =
        shiftedLineKernel n q.val ((j : ℝ) / q.val) k z := by
    rw [shiftedLineKernel_eq]
    simp [gaussianLineKernel]
  unfold gaussianModulusBlock reciprocalBlock
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun (j : ℕ) _ =>
    (shiftedLineKernel_summable n hc ((j : ℝ) / q.val) z).mul_left
      (Kloosterman.reciprocalPhase q.val n (j : ZMod q.val)))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact tsum_mul_left

lemma gaussianModulusBlock_zero_mdifferentiable {N : ℕ} (n : ℕ) (q : Modulus N) :
    MDiff (gaussianModulusBlock n 0 q) := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  let F : ℕ → UpperHalfPlane → ℂ := fun j z =>
    Kloosterman.reciprocalPhase q.val n (j : ZMod q.val) *
      shiftedLineSeries n q.val ((j : ℝ) / q.val) z
  have hsum : MDiff (∑ j ∈ Finset.range q.val, F j) :=
    MDifferentiable.sum (fun j _ => mdifferentiable_const.mul
      (shiftedLineSeries_mdifferentiable n hc ((j : ℝ) / q.val)))
  have hh := mdifferentiable_const.mul hsum (p := fun _ => 1 / (q.val : ℂ) ^ 2)
  convert hh using 1
  funext z
  rw [gaussianModulusBlock_zero_eq]
  simp only [Pi.mul_apply, Finset.sum_apply, F]

theorem endpointModulus_tendstoLocallyUniformly {N n : ℕ} (hn : 0 < n) :
    TendstoLocallyUniformly
      (fun J : Finset (Modulus N) => fun z => ∑ q ∈ J, gaussianModulusBlock n 0 q z)
      (fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, b, hb, hKb⟩ := subset_verticalStrip_of_isCompact hK
  have hh := (gaussianModulus_tendstoUniformlyOn (N := N) hn hb).comp
    (fun z : UpperHalfPlane => ((0 : ℝ), z))
  exact hh.mono (fun z hz => ⟨le_rfl, (hKb hz).2⟩)

theorem weightTwoFunction_mdifferentiable {N n : ℕ} (hn : 0 < n) :
    MDiff (weightTwoFunction N n) := by
  have hh : TendstoLocallyUniformlyOn
      (fun J : Finset (Modulus N) => ↑ₕ(fun z => ∑ q ∈ J, gaussianModulusBlock n 0 q z))
      (↑ₕ(fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z)) atTop
        {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact endpointModulus_tendstoLocallyUniformly hn
    · exact fun _ _ => Set.mem_univ _
  have hsum : MDiff (fun z => ∑' q : Modulus N, gaussianModulusBlock n 0 q z) := by
    rw [mdifferentiable_iff]
    apply hh.differentiableOn _ isOpen_upperHalfPlaneSet
    apply Eventually.of_forall
    intro J
    apply DifferentiableOn.fun_sum
    intro q hq
    exact mdifferentiable_iff.mp (gaussianModulusBlock_zero_mdifferentiable n q)
  have hfn : weightTwoFunction N n = fun z => seed n z +
      ∑' q : Modulus N, gaussianModulusBlock n 0 q z := by
    funext z
    simp [weightTwoFunction, groupedGaussianSeries]
  rw [hfn]
  exact (seed_mdifferentiable n).add hsum

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EndpointInfinity.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Filter MaassPoincare UpperHalfPlane
open scoped Topology

def completionMass (N n : ℕ) : ℝ :=
  ∑' q : Modulus N, completionBudget q.val n / (q.val : ℝ) ^ 2

lemma completionMass_nonneg (N n : ℕ) : 0 ≤ completionMass N n :=
  tsum_nonneg (fun q => div_nonneg (completionBudget_nonneg q.val n) (sq_nonneg _))

theorem norm_weightTwoFunction_le {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    ‖weightTwoFunction N n z‖ ≤ ‖seed n z‖ + gaussianLineBudget n z.im * completionMass N n := by
  have hs := summable_norm_gaussianModulusBlock (N := N) hn (le_refl (0 : ℝ)) z
  have hh := hs.tsum_le_tsum
    (fun q => norm_gaussianModulusBlock_le n (le_refl (0 : ℝ)) z.im_pos q z le_rfl)
    ((summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n z.im))
  rw [tsum_mul_left] at hh
  have ht := (norm_tsum_le_tsum_norm hs).trans hh
  change ‖groupedGaussianSeries N n 0 z‖ ≤ _
  simp only [groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ht)

lemma gaussianLineBudget_tendsto_atImInfty (n : ℕ) :
    Tendsto (fun z : UpperHalfPlane => gaussianLineBudget n z.im) atImInfty (𝓝 0) := by
  have hi : Tendsto (fun z : UpperHalfPlane => z.im⁻¹) atImInfty (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_comap
  have hh := (hi.const_mul Real.pi).add
    ((((hi.pow 2).const_mul (2 * Real.pi * n)).add (hi.const_mul 3)).mul
      (hi.const_mul Real.pi) |>.const_mul 2)
  convert hh using 1
  · funext z
    unfold gaussianLineBudget
    simp only [div_eq_mul_inv, inv_pow]
  · simp

theorem weightTwoFunction_isZeroAtImInfty {N n : ℕ} (hn : 0 < n) :
    IsZeroAtImInfty (weightTwoFunction N n) := by
  rw [IsZeroAtImInfty, ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
  have hseed := (seed_isZeroAtImInfty hn).norm
  have hb := (gaussianLineBudget_tendsto_atImInfty n).mul_const (completionMass N n)
  have hh := hseed.add hb
  simp only [norm_zero, zero_mul, zero_add] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_weightTwoFunction_le hn) hh

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/ModularCellBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare MeasureTheory Set Filter
open scoped MatrixGroups Pointwise Topology

lemma exists_bound_fdo_of_tendsto_strip {H : UpperHalfPlane → ℝ} (hH : Continuous H)
    (ht : Tendsto H (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0)) :
    ∃ C : ℝ, ∀ z ∈ ModularGroup.fdo, H z ≤ C := by
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (eventually_inf_principal.mp hev)
  obtain ⟨C, hC⟩ := (ModularGroup.isCompact_truncatedFundamentalDomain (max Y 1)).exists_bound_of_continuousOn
    hH.continuousOn
  refine ⟨max C 1, fun z hz => ?_⟩
  by_cases hy : max Y 1 ≤ z.im
  · have hzs : z ∈ verticalStrip 1 1 := by
      refine ⟨?_, (le_max_right Y 1).trans hy⟩
      exact hz.2.le.trans (by norm_num)
    have hh := hY z ((le_max_left Y 1).trans hy) hzs
    have hh0 : |H z| < 1 := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hh
    have hh' : H z < 1 := (le_abs_self (H z)).trans_lt hh0
    exact hh'.le.trans (le_max_right C 1)
  · have hzc : z ∈ ModularGroup.truncatedFundamentalDomain (max Y 1) :=
      ⟨ModularGroup.fdo_subset_fd hz, (not_le.mp hy).le⟩
    exact (le_trans (le_abs_self _) (hC z hzc)).trans (le_max_left C 1)

theorem exists_bound_congruenceDomain_of_tendsto_cells {N : ℕ} [NeZero N]
    {H : UpperHalfPlane → ℝ} (hH : Continuous H)
    (ht : ∀ a : SL(2, ℤ), Tendsto (fun z => H (a • z))
      (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0)) :
    ∃ C : ℝ, ∀ z ∈ congruenceDomain N, H z ≤ C := by
  classical
  letI := Fintype.ofFinite (CongruenceCoset N)
  have hb (q : CongruenceCoset N) : ∃ C : ℝ, ∀ z ∈ ModularGroup.fdo, H (q.out • z) ≤ C := by
    obtain ⟨a, ha⟩ := effectiveProjection_surjective q.out
    have he : (fun z : UpperHalfPlane => H (q.out • z)) = fun z => H (a • z) := by
      funext z
      rw [← ha, effectiveProjection_smul]
    have hc : Continuous (fun z : UpperHalfPlane => H (a • z)) := by
      change Continuous (fun z : UpperHalfPlane => H ((a : GL (Fin 2) ℝ) • z))
      exact hH.comp (continuous_const_smul _)
    obtain ⟨C, hC⟩ := exists_bound_fdo_of_tendsto_strip hc (ht a)
    refine ⟨C, fun z hz => ?_⟩
    rw [← ha, effectiveProjection_smul]
    exact hC z hz
  choose C hC using hb
  refine ⟨∑ q : CongruenceCoset N, |C q|, fun z hz => ?_⟩
  obtain ⟨q, hz⟩ := mem_iUnion.mp hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact (hC q w hw).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun r _ => abs_nonneg (C r)) (Finset.mem_univ q)))

end

end Erdos287.HolomorphicPoincare
end
end

-- Source: Erdos287/HolomorphicPoincare/GaussianMajorant.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Set Filter
open scoped MatrixGroups ModularForm Topology

lemma norm_groupedGaussianSeries_le {N n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (z : UpperHalfPlane) :
    ‖groupedGaussianSeries N n ε z‖ ≤ 1 + gaussianLineBudget n z.im * completionMass N n := by
  have hs := summable_norm_gaussianModulusBlock (N := N) hn hε z
  have hh := hs.tsum_le_tsum
    (fun q => norm_gaussianModulusBlock_le n hε z.im_pos q z le_rfl)
    ((summable_completionBudget_div_sq (N := N) hn).mul_left (gaussianLineBudget n z.im))
  rw [tsum_mul_left] at hh
  have ht := (norm_tsum_le_tsum_norm hs).trans hh
  unfold groupedGaussianSeries
  apply (norm_add_le _ _).trans
  apply add_le_add _ ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-ε / z.im) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) z.im_pos.le)
  exact (mul_le_mul (norm_seed_le_one n z) he (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)

def gaussianPairingMajorant {N : ℕ} (n : ℕ) (f : Forms N 2) (z : UpperHalfPlane) : ℝ :=
  (1 + gaussianLineBudget n z.im * completionMass N n) * ‖f z‖ * z.im ^ 2

lemma gaussianPairingMajorant_nonneg {N : ℕ} (n : ℕ) (f : Forms N 2) (z : UpperHalfPlane) :
    0 ≤ gaussianPairingMajorant n f z := by
  unfold gaussianPairingMajorant gaussianLineBudget
  positivity [completionMass_nonneg N n]

lemma gaussianPairingMajorant_continuous {N : ℕ} (n : ℕ) (f : Forms N 2) :
    Continuous (gaussianPairingMajorant n f) := by
  have hf := (ModularFormClass.continuous f).norm
  have hz : ∀ z : UpperHalfPlane, z.im ≠ 0 := fun z => z.im_ne_zero
  unfold gaussianPairingMajorant gaussianLineBudget
  fun_prop (disch := aesop)

lemma norm_petersson_groupedGaussianSeries_le {N n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 ≤ ε) (f : Forms N 2) (z : UpperHalfPlane) :
    ‖petersson 2 (groupedGaussianSeries N n ε) f z‖ ≤ gaussianPairingMajorant n f z := by
  simp only [petersson, norm_mul, Complex.norm_conj, zpow_ofNat, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos z.im_pos, gaussianPairingMajorant]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_groupedGaussianSeries_le (N := N) hn hε z) (norm_nonneg (f z)))
    (sq_nonneg z.im)

lemma denom_one_bounds (a : SL(2, ℤ)) (z : UpperHalfPlane) (hx : |z.re| ≤ 1)
    (hy : 1 ≤ z.im) :
    1 ≤ ‖denom a z‖ ∧ ‖denom a z‖ ≤ cuspDenominatorConstant a 1 * z.im := by
  by_cases hc : a 1 0 = 0
  · have hd : a 1 1 ≠ 0 := by
      intro hd
      have he : (a : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := a.det_coe
      simp only [Matrix.det_fin_two, hc, hd, mul_zero, zero_mul, sub_zero] at he
      norm_num at he
    have hd1 : (1 : ℝ) ≤ |(a 1 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    have he : ‖denom a z‖ = |(a 1 1 : ℝ)| := by simp [ModularGroup.denom_apply, hc]
    rw [he]
    refine ⟨hd1, ?_⟩
    simp only [cuspDenominatorConstant, hc, Int.cast_zero, abs_zero, zero_mul, zero_add]
    nlinarith
  · obtain ⟨hl, hu⟩ := denom_verticalStrip_bounds a hc (by norm_num) z hx hy
    exact ⟨hy.trans hl, hu⟩

lemma gaussianPairingMajorant_slash_bound {N : ℕ} (n : ℕ) (f : Forms N 2)
    (a : SL(2, ℤ)) (z : UpperHalfPlane) (hx : |z.re| ≤ 1) (hy : 1 ≤ z.im) :
    gaussianPairingMajorant n f (a • z) ≤
      (1 + Real.pi * completionMass N n +
        4 * Real.pi ^ 2 * n * completionMass N n * cuspDenominatorConstant a 1 ^ 4 +
        6 * Real.pi * completionMass N n * cuspDenominatorConstant a 1 ^ 2) *
        (z.im ^ 3 * ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖) := by
  let D := ‖denom a z‖
  let B := cuspDenominatorConstant a 1
  let M := completionMass N n
  obtain ⟨hl, hu⟩ := denom_one_bounds a z hx hy
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hl
  have hB : 0 ≤ B := by unfold B cuspDenominatorConstant; positivity
  have hM : 0 ≤ M := completionMass_nonneg N n
  have him : (a • z).im = z.im / D ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  have hf : ‖f (a • z)‖ = D ^ 2 * ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖ := by
    simp only [ModularForm.SL_slash_apply, zpow_neg, zpow_ofNat, norm_mul, norm_inv, norm_pow]
    dsimp only [D]
    field_simp
  have he : gaussianPairingMajorant n f (a • z) =
      (z.im ^ 2 / D ^ 2 + Real.pi * M * z.im +
        4 * Real.pi ^ 2 * n * M * (D ^ 4 / z.im) + 6 * Real.pi * M * D ^ 2) *
          ‖((f : UpperHalfPlane → ℂ) ∣[(2 : ℤ)] a) z‖ := by
    unfold gaussianPairingMajorant gaussianLineBudget
    rw [him, hf]
    dsimp only [M]
    field_simp
    ring
  have hy3 : z.im ≤ z.im ^ 3 := by nlinarith [sq_nonneg (z.im - 1)]
  have hy23 : z.im ^ 2 ≤ z.im ^ 3 := by nlinarith [sq_nonneg z.im]
  have hfirst : z.im ^ 2 / D ^ 2 ≤ z.im ^ 3 :=
    (div_le_self (sq_nonneg z.im) (by nlinarith : 1 ≤ D ^ 2)).trans hy23
  have hpow2 : D ^ 2 ≤ B ^ 2 * z.im ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hD.le hu 2
  have hpow4 : D ^ 4 ≤ B ^ 4 * z.im ^ 4 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hD.le hu 4
  have hthird : D ^ 4 / z.im ≤ B ^ 4 * z.im ^ 3 := by
    apply (div_le_div_of_nonneg_right hpow4 z.im_pos.le).trans_eq
    field_simp
  have hsecond : D ^ 2 ≤ B ^ 2 * z.im ^ 3 :=
    hpow2.trans (mul_le_mul_of_nonneg_left hy23 (sq_nonneg B))
  rw [he]
  apply (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (add_le_add hfirst
      (mul_le_mul_of_nonneg_left hy3 (by positivity : 0 ≤ Real.pi * M)))
      (mul_le_mul_of_nonneg_left hthird (by positivity : 0 ≤ 4 * Real.pi ^ 2 * n * M)))
      (mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ 6 * Real.pi * M)))
    (norm_nonneg _)).trans_eq
  dsimp only [B, M]
  ring

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/LineFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare
open scoped ComplexConjugate

lemma holomorphicLineKernel_integrable (n : ℕ) {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) :
    Integrable (holomorphicLineKernel n c y) := by
  have he : gaussianLineKernel n c 0 y = holomorphicLineKernel n c y := by
    funext t
    simp [gaussianLineKernel]
  rw [← he]
  exact gaussianLineKernel_integrable n hc (le_refl (0 : ℝ)) hy

lemma holomorphicLineKernel_phase_integrable (n : ℕ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (s : ℝ) (m : ℤ) :
    Integrable (fun t : ℝ => holomorphicLineKernel n c y (t + s) * phase (-m) t) := by
  have hi := (holomorphicLineKernel_integrable n hc hy).comp_add_right s
  apply hi.norm.mono'
  · have hH : Continuous (holomorphicLineKernel n c y) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_holomorphicLineKernel n c hy t).continuousAt
    exact ((hH.comp (continuous_id.add continuous_const)).mul (phase_continuous _)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by rw [norm_mul, norm_phase, mul_one])

theorem fourierCoefficient_shiftedLineSeries (n : ℕ) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (shiftedLineSeries n c s) m hy =
      ∫ t : ℝ, holomorphicLineKernel n c y (t + s) * phase (-m) t := by
  let F : ℝ → ℂ := fun t => holomorphicLineKernel n c y (t + s) * phase (-m) t
  have hF : Integrable F := holomorphicLineKernel_phase_integrable n hc hy s m
  have he (k : ℤ) (x : ℝ) : shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x =
      F (x + k) := by
    simp only [shiftedLineKernel_eq, horocyclePoint_re, horocyclePoint_im, F, phase_add_int]
  have hint (k : ℤ) : IntegrableOn
      (fun x => shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((shiftedLineKernel_mdifferentiable n c s k).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _)).integrableOn_Ioc
  have habs : Summable (fun k : ℤ => ∫ x in Ioc (0 : ℝ) 1,
      ‖shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x‖) := by
    have hh := hF.norm.hasSum_intervalIntegral_comp_add_int
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
    simpa only [he] using hh.summable
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' k : ℤ,
        shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x := by
      congr 1
      funext x
      exact tsum_mul_right.symm
    _ = ∑' k : ℤ, ∫ x in Ioc (0 : ℝ) 1,
        shiftedLineKernel n c s k (horocyclePoint x y hy) * phase (-m) x :=
      (integral_tsum_of_summable_integral_norm hint habs).symm
    _ = _ := by
      have hh := hF.hasSum_intervalIntegral_comp_add_int
      simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
      simpa only [he] using hh.tsum_eq

lemma integral_shifted_holomorphicLineKernel_phase (n : ℕ) (c s : ℝ) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    (∫ t : ℝ, holomorphicLineKernel n c y (t + s) * phase (-m) t) =
      phase m s * ∫ t : ℝ, holomorphicLineKernel n c y t * phase (-m) t := by
  have he (t : ℝ) : holomorphicLineKernel n c y (t + s) * phase (-m) t =
      phase m s * (holomorphicLineKernel n c y (t + s) * phase (-m) (t + s)) := by
    rw [phase_add]
    have hh := phase_neg_mul m s
    linear_combination -(holomorphicLineKernel n c y (t + s) * phase (-m) t) * hh
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_const_mul]
  change phase m s * (∫ t : ℝ, (fun u => holomorphicLineKernel n c y u * phase (-m) u) (t + s)) = _
  refine congrArg (HMul.hMul _) ?_
  exact integral_add_right_eq_self
    (fun u : ℝ => holomorphicLineKernel n c y u * phase (-m) u) s

lemma holomorphicLineKernel_phase_eq_geometric (n : ℕ) {c y : ℝ} (hc : c ≠ 0)
    (hy : 0 < y) (m : ℤ) (t : ℝ) :
    holomorphicLineKernel n c y t * phase (-m) t =
      (c : ℂ) ^ 2 * geometricKernel 1 n m c hc hy t := by
  have hh := gaussianGeometricKernel_eq_line n 0 hc hy t
  simp only [neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one,
    gaussianLineKernel, zero_mul] at hh
  have hm : geometricKernel 1 n m c hc hy t = geometricKernel 1 n 0 c hc hy t * phase (-m) t := by
    simp only [geometricKernel, neg_zero, phase_zero, mul_one]
  rw [hm, hh]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EndpointBlockFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare Finset

lemma sum_reciprocalPhase_phase (q : ℕ) [NeZero q] (n : ℕ) (m : ℤ) :
    (∑ j ∈ range q, Kloosterman.reciprocalPhase q n (j : ZMod q) *
      phase m ((j : ℝ) / q)) = kloostermanSum q m n := by
  have hh := sum_unit_reciprocal_eq_range q (n : ℤ) (phase m) 0 0
  simp only [Int.cast_zero, add_zero, zero_add, reciprocalBlock] at hh
  rw [← hh]
  simp_rw [← rowOfUnit_reciprocalPhase q (one_dvd q)]
  exact sum_rowOfUnit_phase q (one_dvd q) n m

theorem fourierCoefficient_gaussianModulusBlock_zero {N : ℕ} (n : ℕ)
    (q : Modulus N) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (gaussianModulusBlock n 0 q) m hy =
      kloostermanSum q.val m n * ∫ t : ℝ,
        geometricKernel 1 n m (q.val : ℝ) (by exact_mod_cast NeZero.ne q.val) hy t := by
  have hc : (q.val : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  have hcC : (q.val : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q.val
  let W : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase q.val n (j : ZMod q.val)
  let G : ℕ → UpperHalfPlane → ℂ := fun j => shiftedLineSeries n q.val ((j : ℝ) / q.val)
  have hi (j : ℕ) : IntervalIntegrable
      (fun x => W j * (G j (horocyclePoint x y hy) * phase (-m) x)) volume 0 1 :=
    (continuous_const.mul (((shiftedLineSeries_mdifferentiable n hc _).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _))).intervalIntegrable 0 1
  have he (x : ℝ) : gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x =
      (1 / (q.val : ℂ) ^ 2) * ∑ j ∈ range q.val,
        W j * (G j (horocyclePoint x y hy) * phase (-m) x) := by
    rw [gaussianModulusBlock_zero_eq]
    simp only [W, G, mul_assoc, Finset.sum_mul]
  rw [fourierCoefficient, intervalIntegral.integral_congr (fun x _ => he x),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul]
  change (1 / (q.val : ℂ) ^ 2) *
    (∑ j ∈ range q.val, W j * fourierCoefficient (G j) m hy) = _
  simp_rw [G, fourierCoefficient_shiftedLineSeries n hc,
    integral_shifted_holomorphicLineKernel_phase n q.val _ m hy]
  have hH : (∫ t : ℝ, holomorphicLineKernel n q.val y t * phase (-m) t) =
      (q.val : ℂ) ^ 2 * ∫ t : ℝ, geometricKernel 1 n m q.val hc hy t := by
    simp_rw [holomorphicLineKernel_phase_eq_geometric n hc hy]
    rw [integral_const_mul]
    simp only [Complex.ofReal_natCast]
  rw [hH]
  simp only [← mul_assoc, ← Finset.sum_mul, W, sum_reciprocalPhase_phase]
  field_simp

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EndpointFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare

lemma summable_integral_norm_endpointBlock {N n : ℕ} (hn : 0 < n) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    Summable (fun q : Modulus N => ∫ x in Ioc (0 : ℝ) 1,
      ‖gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x‖) := by
  apply ((summable_completionBudget_div_sq (N := N) hn).mul_left
    (gaussianLineBudget n y)).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc := (((gaussianModulusBlock_zero_mdifferentiable n q).continuous.comp
    (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).norm
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1,
        gaussianLineBudget n y * (completionBudget q.val n / (q.val : ℝ) ^ 2) := by
      apply setIntegral_mono_on hc.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, norm_phase, mul_one]
      exact norm_gaussianModulusBlock_le n (le_refl (0 : ℝ)) hy q _ (by simp)
    _ = _ := by simp

theorem fourierCoefficient_weightTwoFunction_geometric {N n : ℕ} (hn : 0 < n) (m : ℤ)
    {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (weightTwoFunction N n) m hy =
      (if m = (n : ℤ) then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) +
      ∑' q : Modulus N, kloostermanSum q.val m n *
        ∫ t : ℝ, geometricKernel 1 n m (q.val : ℝ)
          (by exact_mod_cast NeZero.ne q.val) hy t := by
  letI : Countable (Modulus N) := by unfold Modulus; infer_instance
  have hi (q : Modulus N) : IntegrableOn
      (fun x => gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) :=
    (((gaussianModulusBlock_zero_mdifferentiable n q).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _)).integrableOn_Ioc
  have hs := integral_tsum_of_summable_integral_norm hi
    (summable_integral_norm_endpointBlock hn m hy)
  have hsum : IntegrableOn (fun x => ∑' q : Modulus N,
      gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) := by
    have hh : IntegrableOn (fun x : ℝ =>
        (weightTwoFunction N n (horocyclePoint x y hy) - seed n (horocyclePoint x y hy)) *
          phase (-m) x) (Ioc (0 : ℝ) 1) volume :=
      ((((weightTwoFunction_mdifferentiable (N := N) hn).continuous.sub
      (seed_mdifferentiable n).continuous).comp
        (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).integrableOn_Ioc
    convert hh using 1
    funext x
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, weightTwoFunction,
      groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
      mul_one, add_sub_cancel_left, tsum_mul_right]
  have hseed : IntegrableOn (fun x => seed n (horocyclePoint x y hy) * phase (-m) x)
      (Ioc (0 : ℝ) 1) :=
    (((seed_mdifferentiable n).continuous.comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  have he (x : ℝ) : weightTwoFunction N n (horocyclePoint x y hy) * phase (-m) x =
      seed n (horocyclePoint x y hy) * phase (-m) x + ∑' q : Modulus N,
        gaussianModulusBlock n 0 q (horocyclePoint x y hy) * phase (-m) x := by
    simp only [weightTwoFunction, groupedGaussianSeries, neg_zero, zero_div, Real.exp_zero,
      Complex.ofReal_one, mul_one, add_mul, tsum_mul_right]
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_congr_ae (Filter.Eventually.of_forall he), integral_add hseed hsum, ← hs]
  congr 1
  · rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp_rw [seed_eq_maass]
    exact integral_seed_phase n m _ hy
  · apply tsum_congr
    intro q
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fourierCoefficient_gaussianModulusBlock_zero n q m hy

lemma integral_geometricKernel_nonpositive {w : ℕ} (hw : 1 ≤ w) (n : ℕ) (m : ℤ)
    {c y : ℝ} (hc : c ≠ 0) (hy : 0 < y) (hm : m ≤ 0) :
    (∫ t : ℝ, geometricKernel w n m c hc hy t) = 0 := by
  simp_rw [geometricKernel_eq_exponential]
  rw [integral_const_mul,
    integral_exponential_reciprocal_nonpositive (by omega : 2 ≤ 2 * w) _ hy
      (by exact_mod_cast hm), mul_zero]

theorem fourierCoefficient_weightTwoFunction_nonpositive {N n : ℕ} (hn : 0 < n)
    (m : ℤ) {y : ℝ} (hy : 0 < y) (hm : m ≤ 0) :
    fourierCoefficient (weightTwoFunction N n) m hy = 0 := by
  rw [fourierCoefficient_weightTwoFunction_geometric hn m hy]
  have hmn : m ≠ (n : ℤ) := by omega
  simp only [hmn, ite_false, zero_add,
    integral_geometricKernel_nonpositive (by decide : 1 ≤ 1) n m _ hy hm, mul_zero, tsum_zero]

theorem fourierCoefficient_weightTwoFunction_bessel_trace {N n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (weightTwoFunction N n) m hy =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * weightTwoCoefficient N n m := by
  classical
  rw [fourierCoefficient_weightTwoFunction_geometric hn m hy, weightTwoCoefficient,
    if_neg (Nat.ne_of_gt hm)]
  have he : (if (m : ℤ) = n then (Real.exp (-2 * Real.pi * n * y) : ℂ) else 0) =
      (Real.exp (-2 * Real.pi * m * y) : ℂ) * (if m = n then 1 else 0) := by
    by_cases hmn : m = n
    · subst m; simp
    · simp [hmn, show (m : ℤ) ≠ n by exact_mod_cast hmn]
  rw [he, mul_add]
  congr 1
  calc
    _ = ∑' q : Modulus N, (Real.exp (-2 * Real.pi * m * y) : ℂ) *
        (kloostermanSum q.val m n * traceKernel 2 n m q.val) := by
      apply tsum_congr
      intro q
      have hq : (0 : ℝ) < q.val := by exact_mod_cast q.property.1
      have hh := integral_geometricKernel_eq_traceKernel (w := 1) (by decide) hn
        (by exact_mod_cast hm : (0 : ℤ) < m) hq hy
      simp only [Nat.reduceMul, Int.cast_natCast] at hh
      rw [hh]
      ring
    _ = _ := tsum_mul_left

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EndpointQExpansion.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped Real

lemma weightTwoFunction_periodic {N n : ℕ} (hn : 0 < n) :
    Function.Periodic (weightTwoFunction N n ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex
    (weightTwoSlashInvariantForm (N := N) hn) (one_mem_strictPeriods N)

lemma qExpansion_endpoint_coeff_fourier {N n : ℕ} (hn : 0 < n) (m : ℕ)
    {y : ℝ} (hy : 0 < y) :
    (qExpansion 1 (weightTwoFunction N n)).coeff m =
      (Real.exp (2 * Real.pi * m * y) : ℂ) *
        fourierCoefficient (weightTwoFunction N n) m hy := by
  have hh := qExpansion_coeff_eq_exp_mul_fourierCoeffOn zero_lt_one
    (weightTwoFunction_periodic (N := N) hn) (weightTwoFunction_mdifferentiable hn)
    (weightTwoFunction_isZeroAtImInfty hn).isBoundedAtImInfty hy m
  rw [fourierCoeffOn_eq_integral] at hh
  simp only [div_one, sub_zero, one_div_one, one_smul, smul_eq_mul,
    fourier_coe_apply, Complex.ofReal_one] at hh
  rw [hh, fourierCoefficient]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  have hp : (⟨(x : ℂ) + y * UpperHalfPlane.I, by simpa using hy⟩ : UpperHalfPlane) =
      horocyclePoint x y hy := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [horocyclePoint]
  rw [hp]
  have he : Complex.exp (2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * x) =
      phase (-(m : ℤ)) x := by
    unfold phase
    congr 1
    push_cast
    ring
  rw [he, mul_comm]

theorem qExpansion_endpoint_coeff {N n : ℕ} (hn : 0 < n) (m : ℕ) :
    (qExpansion 1 (weightTwoFunction N n)).coeff m = weightTwoCoefficient N n m := by
  rw [qExpansion_endpoint_coeff_fourier hn m (by norm_num : (0 : ℝ) < 1)]
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero]
    rw [fourierCoefficient_weightTwoFunction_nonpositive hn 0
      (by norm_num : (0 : ℝ) < 1) le_rfl]
    simp [weightTwoCoefficient]
  · rw [fourierCoefficient_weightTwoFunction_bessel_trace hn (Nat.pos_of_ne_zero hm)]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
    simp

theorem hasSum_weightTwo_qExpansion {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    HasSum (fun m : ℕ => weightTwoCoefficient N n m * seed m z) (weightTwoFunction N n z) := by
  have hh := hasSum_qExpansion zero_lt_one (weightTwoFunction_periodic (N := N) hn)
    (weightTwoFunction_mdifferentiable hn) (weightTwoFunction_isZeroAtImInfty hn).isBoundedAtImInfty z
  simpa only [qExpansion_endpoint_coeff hn, smul_eq_mul, seed_eq_qParam_pow] using hh

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EndpointGrowth.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare

lemma weightTwoCoefficientConstant_nonneg (n : ℕ) : 0 ≤ weightTwoCoefficientConstant n := by
  unfold weightTwoCoefficientConstant
  positivity [weightTwoKernelConstant_pos]

lemma norm_weightTwoCoefficient_le_all {N n : ℕ} (hn : 0 < n) (m : ℕ) :
    ‖weightTwoCoefficient N n m‖ ≤
      weightTwoCoefficientConstant n * (m : ℝ) ^ (7 / 8 : ℝ) := by
  by_cases hm : m = 0
  · subst m; simp [weightTwoCoefficient]
  · exact norm_weightTwoCoefficient_le hn (Nat.pos_of_ne_zero hm)

theorem norm_weightTwoFunction_le_gamma {N n : ℕ} (hn : 0 < n) (z : UpperHalfPlane) :
    ‖weightTwoFunction N n z‖ ≤ weightTwoCoefficientConstant n *
      (Real.exp (2 * Real.pi * z.im) * (1 / (2 * Real.pi * z.im)) ^ (15 / 8 : ℝ) *
        Real.Gamma (15 / 8)) := by
  have hc : 0 < 2 * Real.pi * z.im := by positivity
  have henv := (fractionalExp_summable hc).mul_left (weightTwoCoefficientConstant n)
  have hb (m : ℕ) : ‖weightTwoCoefficient N n m * seed m z‖ ≤
      weightTwoCoefficientConstant n *
        ((m : ℝ) ^ (7 / 8 : ℝ) * Real.exp (-(2 * Real.pi * z.im * m))) := by
    rw [norm_mul, norm_seed]
    have he : -2 * Real.pi * m * z.im = -(2 * Real.pi * z.im * m) := by ring
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_weightTwoCoefficient_le_all hn m) (Real.exp_pos _).le
  have hnrm : Summable (fun m : ℕ => ‖weightTwoCoefficient N n m * seed m z‖) :=
    henv.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [← (hasSum_weightTwo_qExpansion hn z).tsum_eq]
  apply (norm_tsum_le_tsum_norm hnrm).trans
  apply (hnrm.tsum_le_tsum hb henv).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_fractionalExp_le hc)
    (weightTwoCoefficientConstant_nonneg n)

def weightTwoGrowthConstant (n : ℕ) : ℝ :=
  weightTwoCoefficientConstant n * Real.exp (2 * Real.pi) * Real.Gamma (15 / 8)

lemma weightTwoGrowthConstant_nonneg (n : ℕ) : 0 ≤ weightTwoGrowthConstant n := by
  unfold weightTwoGrowthConstant
  exact mul_nonneg (mul_nonneg (weightTwoCoefficientConstant_nonneg n) (Real.exp_pos _).le)
    (Real.Gamma_pos_of_pos (by norm_num)).le

theorem norm_weightTwoFunction_le_subquadratic {N n : ℕ} (hn : 0 < n)
    (z : UpperHalfPlane) (hy : z.im ≤ 1) :
    ‖weightTwoFunction N n z‖ ≤ weightTwoGrowthConstant n * z.im ^ (-15 / 8 : ℝ) := by
  apply (norm_weightTwoFunction_le_gamma hn z).trans
  have he : Real.exp (2 * Real.pi * z.im) ≤ Real.exp (2 * Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hi : 1 / (2 * Real.pi * z.im) ≤ 1 / z.im := by
    apply one_div_le_one_div_of_le z.im_pos
    nlinarith [Real.pi_gt_three, z.im_pos]
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1 / (2 * Real.pi * z.im)) hi
    (by norm_num : (0 : ℝ) ≤ 15 / 8)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul he hp (by positivity) (Real.exp_pos _).le)
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 15 / 8)).le)
    (weightTwoCoefficientConstant_nonneg n)
  apply hh.trans_eq
  rw [one_div, Real.inv_rpow z.im_pos.le, ← Real.rpow_neg z.im_pos.le]
  unfold weightTwoGrowthConstant
  ring

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/WeightTwoCuspForm.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open UpperHalfPlane MaassPoincare Filter Set
open scoped MatrixGroups ModularForm Topology

def weightTwoPrincipalTranslatedForm {N n : ℕ} (hn : 0 < n) (a : SL(2, ℤ)) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := weightTwoFunction N n ∣[(2 : ℤ)] a
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    have hconj := (CongruenceSubgroup.Gamma_normal N).conj_mem g hg a
    have hlevel : a * g * a⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
      (CongruenceSubgroup.Gamma_mem.mp hconj).2.2.1
    have he : a * g = (a * g * a⁻¹) * a := by group
    change (weightTwoFunction N n ∣[(2 : ℤ)] a) ∣[(2 : ℤ)] g = _
    rw [← SlashAction.slash_mul, he, SlashAction.slash_mul]
    exact congrArg (fun f => f ∣[(2 : ℤ)] a)
      (weightTwoFunction_slash_invariant hn ⟨a * g * a⁻¹, hlevel⟩)

lemma weightTwo_slash_tendsto_verticalStrip {N n : ℕ} (hn : 0 < n)
    (a : SL(2, ℤ)) (hc : a 1 0 ≠ 0) {A : ℝ} (hA : 0 ≤ A) :
    Tendsto (weightTwoFunction N n ∣[(2 : ℤ)] a)
      (atImInfty ⊓ 𝓟 (verticalStrip A 1)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (show Tendsto (fun z : UpperHalfPlane => z.im) atImInfty atTop from tendsto_comap)
  have hb := ht.const_mul (weightTwoGrowthConstant n * cuspDenominatorConstant a A ^ (7 / 4 : ℝ))
  simp only [mul_zero] at hb
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _
    (hb.mono_left inf_le_left)
  apply Filter.mem_inf_of_right
  rw [Filter.mem_principal]
  intro z hz
  simpa only [Function.comp_apply, neg_div, Set.mem_setOf_eq] using
    subquadratic_slash_bound (weightTwoGrowthConstant_nonneg n)
      (norm_weightTwoFunction_le_subquadratic (N := N) hn) a hc hA z hz.1 hz.2

theorem weightTwo_slash_isZeroAtImInfty {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : SL(2, ℤ)) : IsZeroAtImInfty (weightTwoFunction N n ∣[(2 : ℤ)] a) := by
  by_cases hc : a 1 0 = 0
  · exact (weightTwoFunction_isZeroAtImInfty hn).slash _
      (by change ((a 1 0 : ℤ) : ℝ) = 0; exact_mod_cast hc)
  have hh := weightTwo_slash_tendsto_verticalStrip (N := N) hn a hc (Nat.cast_nonneg N)
  rw [Metric.tendsto_nhds] at hh
  rw [IsZeroAtImInfty, ZeroAtFilter, Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_inf_principal.mp (hh ε hε)
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hev
  apply (atImInfty_mem _).mpr
  refine ⟨max B 1, fun z hz => ?_⟩
  obtain ⟨m, hm⟩ := ModularGroup_T_zpow_mem_verticalStrip z hN
  have him : (ModularGroup.T ^ ((N : ℤ) * m) • z).im = z.im := by
    rw [modular_T_zpow_smul, vadd_im]
  have hBm : B ≤ (ModularGroup.T ^ ((N : ℤ) * m) • z).im := by
    rw [him]
    exact (le_max_left B 1).trans hz
  have hmem : ModularGroup.T ^ ((N : ℤ) * m) • z ∈ verticalStrip (N : ℝ) 1 :=
    ⟨hm.1, by rw [him]; exact (le_max_right B 1).trans hz⟩
  have hvalue := hB _ hBm hmem
  have hperiod := SlashInvariantForm.T_zpow_width_invariant N (2 : ℤ) m
    (weightTwoPrincipalTranslatedForm (N := N) hn a) z
  change (weightTwoFunction N n ∣[(2 : ℤ)] a)
    (ModularGroup.T ^ ((N : ℤ) * m) • z) = _ at hperiod
  rwa [hperiod] at hvalue

def weightTwoCuspForm {N n : ℕ} [NeZero N] (hn : 0 < n) : HolomorphicSieve.Forms N 2 where
  __ := weightTwoSlashInvariantForm hn
  holo' := weightTwoFunction_mdifferentiable hn
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun a _ => weightTwo_slash_isZeroAtImInfty (NeZero.pos N) hn a

@[simp] lemma weightTwoCuspForm_apply {N n : ℕ} [NeZero N] (hn : 0 < n)
    (z : UpperHalfPlane) : weightTwoCuspForm (N := N) hn z = weightTwoFunction N n z := rfl

theorem qCoefficient_weightTwoCuspForm {N n : ℕ} [NeZero N] (hn : 0 < n) (m : ℕ) :
    HolomorphicSieve.qCoefficient (weightTwoCuspForm (N := N) hn) m =
      weightTwoCoefficient N n m := qExpansion_endpoint_coeff hn m

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/GaussianDomination.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Set Filter
open scoped MatrixGroups ModularForm Topology ComplexConjugate

lemma gaussianPairingMajorant_tendsto_cells {N : ℕ} [NeZero N] (n : ℕ) (f : Forms N 2)
    (a : SL(2, ℤ)) : Tendsto (fun z => gaussianPairingMajorant n f (a • z))
      (atImInfty ⊓ 𝓟 (verticalStrip 1 1)) (𝓝 0) := by
  let C : ℝ := 1 + Real.pi * completionMass N n +
    4 * Real.pi ^ 2 * n * completionMass N n * cuspDenominatorConstant a 1 ^ 4 +
    6 * Real.pi * completionMass N n * cuspDenominatorConstant a 1 ^ 2
  have ht := (nAtive_slash_polynomial_decay f a (3 : ℕ)).const_mul C
  simp only [Real.rpow_natCast, mul_zero, Nat.cast_ofNat] at ht
  have hr (z : UpperHalfPlane) : z.im ^ (3 : ℝ) = z.im ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast z.im 3
  simp_rw [hr] at ht
  apply squeeze_zero' (Filter.Eventually.of_forall (fun z => gaussianPairingMajorant_nonneg n f (a • z))) _
    (ht.mono_left inf_le_left)
  apply Filter.mem_inf_of_right
  rw [Filter.mem_principal]
  intro z hz
  simpa only [Set.mem_setOf_eq, Function.comp_apply, C] using
    gaussianPairingMajorant_slash_bound n f a z hz.1 hz.2

theorem gaussianPairingMajorant_bounded {N : ℕ} [NeZero N] (n : ℕ) (f : Forms N 2) :
    ∃ C : ℝ, ∀ z ∈ congruenceDomain N, gaussianPairingMajorant n f z ≤ C :=
  exists_bound_congruenceDomain_of_tendsto_cells (gaussianPairingMajorant_continuous n f)
    (gaussianPairingMajorant_tendsto_cells n f)

theorem integral_petersson_gaussianSeries_tendsto {N n : ℕ} [NeZero N] (hn : 0 < n)
    (f : Forms N 2) :
    Tendsto (fun ε : ℝ => ∫ z in congruenceDomain N,
      petersson 2 (gaussianSeries N n ε) f z) (𝓝[>] 0)
      (𝓝 (∫ z in congruenceDomain N, petersson 2 (weightTwoCuspForm (N := N) hn) f z)) := by
  letI : IsFiniteMeasure (volume.restrict (congruenceDomain N)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_congruenceDomain_lt_top N⟩
  obtain ⟨C, hC⟩ := gaussianPairingMajorant_bounded n f
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => max C 0)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (petersson_continuous 2 (gaussianSeries_continuous n hε)
      (ModularFormClass.continuous f)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (isOpen_congruenceDomain N).measurableSet] with z hz
    have he : gaussianSeries N n ε = groupedGaussianSeries N n ε :=
      funext (gaussianSeries_eq_grouped n hε)
    rw [he]
    exact (norm_petersson_groupedGaussianSeries_le hn hε.le f z).trans
      ((hC z hz).trans (le_max_left C 0))
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun z => by
      have hh := (((Complex.continuous_conj.tendsto (weightTwoFunction N n z)).comp
        (gaussianSeries_tendsto_endpoint (N := N) hn z)).mul_const (f z)).mul_const
        ((z.im : ℂ) ^ (2 : ℤ))
      simpa only [petersson, weightTwoCuspForm_apply, Function.comp_apply] using hh)

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/WeightTwoPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve Filter
open scoped Topology

theorem petersson_weightTwoCuspForm_eq_qCoefficient {N n : ℕ} [NeZero N] (hn : 0 < n)
    (f : Forms N 2) :
    (∫ z in congruenceDomain N, petersson 2 (weightTwoCuspForm (N := N) hn) f z) =
      ((4 * Real.pi * n)⁻¹ : ℝ) * qCoefficient f n := by
  have hL := integral_petersson_gaussianSeries_tendsto hn f
  have hR := ((Complex.continuous_ofReal.tendsto _).comp (gaussianRadial_tendsto hn)).mul_const
    (qCoefficient f n)
  have he : (fun ε : ℝ => ∫ z in congruenceDomain N,
      petersson 2 (gaussianSeries N n ε) f z) =ᶠ[𝓝[>] 0]
        (fun ε => (gaussianRadial n ε : ℂ) * qCoefficient f n) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [petersson_gaussianSeries_unfold hn hε f, integral_petersson_gaussianSeed hn hε f]
  exact tendsto_nhds_unique (hL.congr' he) hR

theorem peterssonVector_inner_weightTwo_eq_qCoefficient {N n : ℕ} [NeZero N]
    (hn : 0 < n) (f : Forms N 2) :
    inner ℂ (peterssonVector (weightTwoCuspForm (N := N) hn)) (peterssonVector f) =
      ((4 * Real.pi * n)⁻¹ : ℝ) * qCoefficient f n := by
  rw [peterssonVector_inner]
  simp only [Nat.cast_ofNat]
  exact petersson_weightTwoCuspForm_eq_qCoefficient hn f

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/EvenWeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve

def evenWeightCuspForm {N w n : ℕ} [NeZero N] (hw : 1 ≤ w) (hn : 0 < n) :
    Forms N (2 * w) :=
  if h : w = 1 then by subst w; exact weightTwoCuspForm hn
  else cuspForm (by omega : 2 ≤ w) hn

theorem qCoefficient_evenWeightCuspForm {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (evenWeightCuspForm (N := N) hw hn) m =
      (if m = n then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val m n * traceKernel (2 * w) n m q.val := by
  by_cases h : w = 1
  · subst w
    change qCoefficient (weightTwoCuspForm (N := N) hn) m = _
    rw [qCoefficient_weightTwoCuspForm hn, weightTwoCoefficient, if_neg (Nat.ne_of_gt hm)]
  · rw [evenWeightCuspForm, dif_neg h]
    exact qCoefficient_cuspForm_bessel_trace (by omega) hn hm

theorem peterssonVector_inner_evenWeight_eq_qCoefficient {N w n : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (f : Forms N (2 * w)) :
    inner ℂ (peterssonVector (evenWeightCuspForm (N := N) hw hn)) (peterssonVector f) =
      (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
        qCoefficient f n := by
  by_cases h : w = 1
  · subst w
    change inner ℂ (peterssonVector (weightTwoCuspForm (N := N) hn)) (peterssonVector f) = _
    simp only [Nat.reduceMul, Nat.sub_self, Nat.factorial_zero, Nat.reduceSub, pow_one,
      Nat.cast_one, one_div]
    simpa only [Complex.ofReal_inv] using peterssonVector_inner_weightTwo_eq_qCoefficient hn f
  · rw [evenWeightCuspForm, dif_neg h]
    exact peterssonVector_inner_eq_qCoefficient (by omega) hn f

theorem peterssonVector_gram_evenWeight_bessel_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    inner ℂ (peterssonVector (evenWeightCuspForm (N := N) hw hn))
      (peterssonVector (evenWeightCuspForm (N := N) hw hm)) =
        (((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1) : ℝ) *
          ((if n = m then 1 else 0) + ∑' q : Modulus N,
            kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) := by
  rw [peterssonVector_inner_evenWeight_eq_qCoefficient hw hn,
    qCoefficient_evenWeightCuspForm hw hm hn]

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/SpectralTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate

def peterssonCoefficientScale (w n : ℕ) : ℝ :=
  ((2 * w - 2).factorial : ℝ) / (4 * Real.pi * n) ^ (2 * w - 1)

lemma peterssonCoefficientScale_pos {w n : ℕ} (hw : 1 ≤ w) (hn : 0 < n) :
    0 < peterssonCoefficientScale w n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold peterssonCoefficientScale
  positivity

theorem NativeSpectralBasis.hasSum_qCoefficient_trace {N w n m : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (2 * w)) (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale w m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (B.forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) := by
  let Pn := evenWeightCuspForm (N := N) hw hn
  let Pm := evenWeightCuspForm (N := N) hw hm
  have hpair (i : B.index) : inner ℂ (peterssonVector Pn) (peterssonVector (B.forms i)) =
      (peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n :=
    peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (B.forms i)
  have hpair' (i : B.index) : inner ℂ (peterssonVector (B.forms i)) (peterssonVector Pm) =
      (peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (B.forms i) m) := by
    rw [← inner_conj_symm (peterssonVector (B.forms i)) (peterssonVector Pm),
      peterssonVector_inner_evenWeight_eq_qCoefficient hw hm (B.forms i)]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  have hh := B.hasSum_inner Pn Pm
  have hgram := peterssonVector_gram_evenWeight_bessel_trace (N := N) hw hn hm
  change inner ℂ (peterssonVector Pn) (peterssonVector Pm) = _ at hgram
  rw [hgram] at hh
  simp_rw [hpair, hpair'] at hh
  have hh' := hh.mul_left (peterssonCoefficientScale w n : ℂ)⁻¹
  have hnonzero : (peterssonCoefficientScale w n : ℂ) ≠ 0 := by
    exact_mod_cast (peterssonCoefficientScale_pos hw hn).ne'
  have he (i : B.index) : (peterssonCoefficientScale w n : ℂ)⁻¹ *
      ((peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n *
        ((peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (B.forms i) m))) =
      (peterssonCoefficientScale w m : ℂ) *
        (qCoefficient (B.forms i) n * conj (qCoefficient (B.forms i) m)) := by
    field_simp
  convert hh' using 1
  · funext i
    exact (he i).symm
  · change _ = (peterssonCoefficientScale w n : ℂ)⁻¹ *
      ((peterssonCoefficientScale w n : ℂ) * _)
    rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

theorem holomorphic_petersson_spectral_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i : (nAtiveSpectralBasis N (2 * w)).index =>
      (peterssonCoefficientScale w m : ℂ) *
        (qCoefficient ((nAtiveSpectralBasis N (2 * w)).forms i) n *
          conj (qCoefficient ((nAtiveSpectralBasis N (2 * w)).forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) :=
  (nAtiveSpectralBasis N (2 * w)).hasSum_qCoefficient_trace hw hn hm

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/NormalizedSpectralTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare HolomorphicSieve
open scoped ComplexConjugate

theorem NativeSpectralBasis.hasSum_normalized_petersson_trace {N w n m : ℕ} [NeZero N]
    (B : NativeSpectralBasis N (2 * w)) (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => ((2 * w - 2).factorial : ℂ) *
      (spectralCoefficient (B.forms i) n * conj (spectralCoefficient (B.forms i) m)))
      ((if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let R : ℂ := (((m : ℝ) / n) ^ (((2 * w - 1 : ℕ) : ℝ) / 2) : ℝ)
  have hh := (B.hasSum_qCoefficient_trace hw hn hm).mul_left R
  have hgeo : R * ((if n = m then 1 else 0) + ∑' q : Modulus N,
      kloostermanSum q.val n m * traceKernel (2 * w) m n q.val) =
      (if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val := by
    rw [mul_add, ← tsum_mul_left]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · by_cases hnm : n = m
      · subst m
        simp [R, hnR.ne']
      · simp [hnm]
    · apply tsum_congr
      intro q
      dsimp only [R]
      have he := traceKernel_normalization (2 * w) hnR hmR (q.val : ℝ)
      calc
        _ = kloostermanSum q.val n m *
            (((((m : ℝ) / n) ^ (((2 * w - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
              traceKernel (2 * w) m n q.val) := by ring
        _ = _ := by rw [he]
  rw [hgeo] at hh
  convert hh using 1
  funext i
  have he := spectralCoefficient_normalization (B.forms i) hn hm
    ((2 * w - 2).factorial : ℝ)
  simp only [Complex.ofReal_natCast] at he
  rw [he]
  unfold peterssonCoefficientScale
  dsimp only [R]
  ring

theorem holomorphic_petersson_trace {N w n m : ℕ} [NeZero N]
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    (∑' i : (nAtiveSpectralBasis N (2 * w)).index,
      ((2 * w - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis N (2 * w)).forms i) n *
          conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * w)).forms i) m))) =
      (if n = m then 1 else 0) + ∑' q : Modulus N,
        kloostermanSum q.val n m * normalizedBesselKernel (2 * w) n m q.val :=
  ((nAtiveSpectralBasis N (2 * w)).hasSum_normalized_petersson_trace hw hn hm).tsum_eq

end

end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannPetersson.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
def neumannPeterssonWeight {Y : ℝ} (g : LogTest Y) (k : ℕ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) / (Real.pi : ℂ) * (-Complex.I) ^ (2 * (k + 1)) *
    holomorphicTransform g.physical (2 * k + 1)

set_option maxHeartbeats 1800000 in
lemma norm_neumannPeterssonWeight_le {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ (2 * k + 1) /
        ((2 * k + 1).factorial : ℝ) := by
  have hD := derivativeBudget_nonneg g
  have hn : ((2 * k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := 2 * k + 1)).le
  rw [neumannPeterssonWeight, norm_mul, norm_mul, norm_div, norm_pow,
    Complex.norm_natCast, norm_neg, Complex.norm_I, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (((2 * k + 1 : ℕ) : ℝ) / Real.pi) *
        (2 * derivativeBudget g * (1 / 100 : ℝ) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by
      gcongr
      exact holomorphicTransform_upper g _
    _ ≤ ((2 : ℝ) ^ (2 * k + 1) / Real.pi) *
        (2 * derivativeBudget g * (1 / 100 : ℝ) ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ)) := by gcongr
    _ = _ := by simp only [div_pow, one_pow]; ring

set_option maxHeartbeats 1800000 in
theorem summable_norm_neumannPeterssonWeight {Y : ℝ} (g : LogTest Y) :
    Summable (fun k : ℕ => ‖neumannPeterssonWeight g k‖) := by
  have hs : Summable (fun n : ℕ => (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ n /
      (n.factorial : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (2 / 100)).mul_left
      (2 * derivativeBudget g / Real.pi)
  have hh := hs.comp_injective (by
    intro a b h
    change 2 * a + 1 = 2 * b + 1 at h
    omega)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_neumannPeterssonWeight_le g) hh

set_option maxHeartbeats 1800000 in
lemma neumannPeterssonWeight_mul_kernel {Y : ℝ} (g : LogTest Y) {N : ℕ}
    (n m k : ℕ) (q : Modulus N) :
    neumannPeterssonWeight g k *
      (kloostermanSum q.val n m * normalizedBesselKernel (2 * (k + 1)) n m q.val) =
      neumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.property.1.ne'
  unfold neumannPeterssonWeight normalizedBesselKernel neumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (kloostermanSum q.val n m / (q.val : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (q.val : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

set_option maxHeartbeats 1800000 in
def neumannHolomorphicSpectrum {Y : ℝ} (g : LogTest Y) (N n m : ℕ) [NeZero N] : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))

set_option maxHeartbeats 1800000 in
def neumannDiagonal {Y : ℝ} (g : LogTest Y) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k

set_option maxHeartbeats 1800000 in
theorem neumannHolomorphicSpectrum_eq {Y : ℝ} (g : LogTest Y) {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    neumannHolomorphicSpectrum g N n m =
      (if n = m then neumannDiagonal g else 0) +
        ∑' q : Modulus N, kloostermanSum q.val n m / (q.val : ℂ) *
          neumannProjection g (((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℂ) / (q.val : ℂ)) := by
  classical
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  have hdiag : Summable (fun k : ℕ => neumannPeterssonWeight g k *
      (if n = m then (1 : ℂ) else 0)) :=
    (summable_norm_neumannPeterssonWeight g).of_norm.mul_right _
  unfold neumannHolomorphicSpectrum
  have he (k : ℕ) := holomorphic_petersson_trace (N := N)
    (by omega : 1 ≤ k + 1) hn hm
  trans ∑' k : ℕ, (neumannPeterssonWeight g k * (if n = m then (1 : ℂ) else 0) +
    ∑' q : Modulus N, neumannArithmeticTerm g n m k q)
  · apply tsum_congr
    intro k
    rw [he k, mul_add]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_kernel g n m k q)
  rw [hdiag.tsum_add hs.prod, neumannArithmeticTerm_tsum_comm g n m hm]
  congr 1
  by_cases hnm : n = m <;> simp [hnm, neumannDiagonal]

end

end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/KuznetsovRadial/SameSignNeumannDiagonal.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter BesselTransform
open scoped Topology


set_option maxHeartbeats 1300000 in
def diagonalLogTest {Y : ℝ} (g : LogTest Y) : LogTest Y where
  profile u := (Real.exp u : ℂ) * g.profile u
  smooth := (Complex.ofRealCLM.contDiff.comp contDiff_id.exp).mul g.smooth
  compact := g.compact.mul_left
  window u hu := g.window u (by intro hh; exact hu (by simp only [hh, mul_zero]))

set_option maxHeartbeats 1300000 in
lemma besselIntegral_inverse_diagonal {Y : ℝ} (g : LogTest Y) (ν : ℂ) :
    besselIntegral (inversePhysicalLogTest (diagonalLogTest g)) ν = besselIntegral g ν := by
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [inversePhysicalLogTest, diagonalLogTest]
  have he : (Real.exp (-u) : ℂ) * (Real.exp u : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [← mul_assoc (Real.exp (-u) : ℂ), he, one_mul]

set_option maxHeartbeats 1300000 in
lemma besselIntegral_odd_diagonal_recurrence {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    (2 * ((2 * k + 1 : ℕ) : ℂ)) * besselIntegral g ((2 * k + 1 : ℕ) : ℂ) =
      besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ) +
        besselIntegral (diagonalLogTest g) ((2 * k + 2 : ℕ) : ℂ) := by
  have hh := besselIntegral_order_recurrence (diagonalLogTest g) ((2 * k : ℕ) : ℂ)
  rw [besselIntegral_inverse_diagonal,
    show ((2 * k : ℕ) : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    show ((2 * k : ℕ) : ℂ) + 2 = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring] at hh
  linear_combination -hh

set_option maxHeartbeats 1300000 in
def neumannDiagonalTail {Y : ℝ} (g : LogTest Y) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k + 1) / (2 * Real.pi : ℂ) *
    besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)

set_option maxHeartbeats 1300000 in
lemma neumannPeterssonWeight_eq_tail_sub {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    neumannPeterssonWeight g k = neumannDiagonalTail g k - neumannDiagonalTail g (k + 1) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : (-Complex.I) ^ (2 * (k + 1)) = (-1 : ℂ) ^ (k + 1) := by
    rw [pow_mul]
    norm_num
  have hn : 2 * (k + 1) = 2 * k + 2 := by omega
  have hh := besselIntegral_odd_diagonal_recurrence g k
  unfold neumannPeterssonWeight neumannDiagonalTail
  rw [hp, holomorphicTransform_eq_logIntegral]
  change ((2 * k + 1 : ℕ) : ℂ) / Real.pi * (-1 : ℂ) ^ (k + 1) *
      besselIntegral g ((2 * k + 1 : ℕ) : ℂ) = _
  rw [hn, show (-1 : ℂ) ^ (k + 1 + 1) = -((-1 : ℂ) ^ (k + 1)) by rw [pow_succ]; ring]
  field_simp
  linear_combination hh

set_option maxHeartbeats 1300000 in
lemma norm_neumannDiagonalTail_le {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannDiagonalTail g k‖ ≤ (derivativeBudget (diagonalLogTest g) / Real.pi) * (1 / 100 : ℝ) ^ k := by
  have hh := holomorphicTransform_upper (diagonalLogTest g) (2 * k)
  rw [holomorphicTransform_eq_logIntegral] at hh
  change ‖besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)‖ ≤ _ at hh
  have hf : (1 : ℝ) ≤ (2 * k).factorial := by exact_mod_cast Nat.factorial_pos (2 * k)
  have hp : (1 / 100 : ℝ) ^ (2 * k) ≤ (1 / 100 : ℝ) ^ k := by
    rw [show 2 * k = k + k by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hD := derivativeBudget_nonneg (diagonalLogTest g)
  have hi : ‖besselIntegral (diagonalLogTest g) ((2 * k : ℕ) : ℂ)‖ ≤
      2 * derivativeBudget (diagonalLogTest g) * (1 / 100 : ℝ) ^ k :=
    hh.trans ((div_le_self (by positivity) hf).trans (mul_le_mul_of_nonneg_left hp (by positivity)))
  rw [neumannDiagonalTail, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / (2 * Real.pi))).trans_eq
  ring

set_option maxHeartbeats 1300000 in
lemma tendsto_neumannDiagonalTail {Y : ℝ} (g : LogTest Y) :
    Tendsto (neumannDiagonalTail g) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1)).const_mul
      (derivativeBudget (diagonalLogTest g) / Real.pi)
  simp only [mul_zero] at hh
  exact squeeze_zero_norm (norm_neumannDiagonalTail_le g) hh

set_option maxHeartbeats 1300000 in
lemma neumannDiagonal_eq_tail_zero {Y : ℝ} (g : LogTest Y) :
    neumannDiagonal g = neumannDiagonalTail g 0 := by
  have he (N : ℕ) : (∑ k ∈ Finset.range N, neumannPeterssonWeight g k) =
      neumannDiagonalTail g 0 - neumannDiagonalTail g N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, neumannPeterssonWeight_eq_tail_sub]
      ring
  have ht := (summable_norm_neumannPeterssonWeight g).of_norm.hasSum.tendsto_sum_nat
  have hz := (tendsto_const_nhds : Tendsto (fun _ : ℕ => neumannDiagonalTail g 0)
    atTop (𝓝 (neumannDiagonalTail g 0))).sub (tendsto_neumannDiagonalTail g)
  simp only [sub_zero] at hz
  exact tendsto_nhds_unique ht (by simpa only [he] using hz)

set_option maxHeartbeats 1300000 in
lemma besselIntegral_diagonal_zero_eq_hankel {Y : ℝ} (g : LogTest Y) :
    besselIntegral (diagonalLogTest g) 0 = hankelSourceTransform g 1 := by
  rw [hankelSourceTransform]
  simp only [Complex.ofReal_one, one_mul]
  rw [← integral_comp_exp (fun x : ℝ => nAtiveJNat 0 x * g.physical x)]
  unfold besselIntegral
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only [diagonalLogTest]
  rw [LogTest.physical, ite_eq_left (Real.exp_pos u), Real.log_exp, Complex.real_smul]
  simp only [nAtiveJNat, Nat.cast_zero]
  ring

set_option maxHeartbeats 1300000 in
theorem neumannDiagonal_eq_hankelSource {Y : ℝ} (g : LogTest Y) :
    neumannDiagonal g = -hankelSourceTransform g 1 / (2 * Real.pi : ℂ) := by
  rw [neumannDiagonal_eq_tail_zero, neumannDiagonalTail]
  norm_num only [zero_add, pow_one, mul_zero, Nat.cast_zero]
  rw [besselIntegral_diagonal_zero_eq_hankel]
  ring

end
end Erdos287.KuznetsovRadial
end

-- Source: Erdos287/SpectralProbe/HolomorphicWeightBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform


lemma neumannPeterssonWeight_geometric {Y : ℝ} (g : LogTest Y) (k : ℕ) :
    ‖neumannPeterssonWeight g k‖ ≤
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ k := by
  have hc : 0 ≤ 2 * derivativeBudget g / Real.pi := by
    exact div_nonneg (mul_nonneg (by norm_num) (derivativeBudget_nonneg g)) Real.pi_pos.le
  have hf : (1 : ℝ) ≤ (2 * k + 1).factorial := by
    exact_mod_cast Nat.factorial_pos (2 * k + 1)
  have hp : (2 / 100 : ℝ) ^ (2 * k + 1) ≤ (2 / 100 : ℝ) ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  exact (norm_neumannPeterssonWeight_le g k).trans
    ((div_le_self (by positivity) hf).trans (mul_le_mul_of_nonneg_left hp hc))

lemma tsum_norm_neumannPeterssonWeight_le {Y : ℝ} (g : LogTest Y) :
    (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) ≤ derivativeBudget g := by
  have hs : Summable (fun k : ℕ =>
      (2 * derivativeBudget g / Real.pi) * (2 / 100 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 100)
      (by norm_num : (2 / 100 : ℝ) < 1)).mul_left _
  apply ((summable_norm_neumannPeterssonWeight g).tsum_le_tsum
    (neumannPeterssonWeight_geometric g) hs).trans
  rw [tsum_mul_left, tsum_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 / 100) (by norm_num : (2 / 100 : ℝ) < 1)]
  norm_num only [show (1 - (2 / 100 : ℝ))⁻¹ = 50 / 49 by norm_num]
  have hD := derivativeBudget_nonneg g
  have hπ := Real.pi_gt_three
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  calc
    Real.pi * (2 * derivativeBudget g / Real.pi * (50 / 49)) =
        (100 / 49 : ℝ) * derivativeBudget g := by field_simp; ring
    _ ≤ Real.pi * derivativeBudget g := by nlinarith

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/HolomorphicBilinear.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform HolomorphicPoincare
open scoped ComplexConjugate


set_option maxHeartbeats 900000 in
def neumannColumnTerm {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (k : ℕ) : ℂ :=
  neumannPeterssonWeight g k *
    ∑' j : (nAtiveSpectralBasis N (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        ((∑ n ∈ I, a n * spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms j) n) *
          conj (∑ n ∈ I, b n * spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms j) n))

set_option maxHeartbeats 900000 in
def neumannColumnPairing {Y : ℝ} (g : LogTest Y) (N : ℕ) [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) : ℂ := ∑' k : ℕ, neumannColumnTerm g N I a b k

set_option maxHeartbeats 900000 in
lemma norm_neumannColumnTerm_le {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) (k : ℕ) :
    ‖neumannColumnTerm g N I a b k‖ ≤ ‖neumannPeterssonWeight g k‖ *
      (400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)) := by
  unfold neumannColumnTerm
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  exact (nAtiveSpectralBasis N (2 * k + 2)).norm_factorial_columnPairing_le I a b hP hn hnP

set_option maxHeartbeats 900000 in
lemma summable_norm_neumannColumnTerm {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    Summable (fun k : ℕ => ‖neumannColumnTerm g N I a b k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_neumannColumnTerm_le g I a b hP hn hnP)
    ((summable_norm_neumannPeterssonWeight g).mul_right _)

set_option maxHeartbeats 900000 in
theorem neumannColumnPairing_bound {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖neumannColumnPairing g N I a b‖ ≤
      400 * derivativeBudget g * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  let C : ℝ := 400 * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
    Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs := summable_norm_neumannColumnTerm (N := N) g I a b hP hn hnP
  calc
    _ ≤ ∑' k : ℕ, ‖neumannColumnTerm g N I a b k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, ‖neumannPeterssonWeight g k‖ * C :=
      hs.tsum_le_tsum (norm_neumannColumnTerm_le g I a b hP hn hnP)
        ((summable_norm_neumannPeterssonWeight g).mul_right C)
    _ = (∑' k : ℕ, ‖neumannPeterssonWeight g k‖) * C := tsum_mul_right
    _ ≤ derivativeBudget g * C :=
      mul_le_mul_of_nonneg_right (tsum_norm_neumannPeterssonWeight_le g) hC
    _ = _ := by dsimp [C]; ring

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/SpectralProbe/HolomorphicMatrixBound.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.SpectralProbe

noncomputable section

open KuznetsovRadial BesselTransform HolomorphicPoincare
open scoped ComplexConjugate


set_option maxHeartbeats 1300000 in
lemma summable_neumannSpectralTerm {Y : ℝ} (g : LogTest Y) {N n m : ℕ} [NeZero N]
    (hn : 0 < n) (hm : 0 < m) :
    Summable (fun k : ℕ => neumannPeterssonWeight g k *
      ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
        ((2 * (k + 1) - 2).factorial : ℂ) *
          (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
            conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))) := by
  have hs := (summable_norm_neumannArithmeticTerm g (N := N) n m hm).of_norm
  have hd := (summable_norm_neumannPeterssonWeight g).of_norm.mul_right
    (if n = m then (1 : ℂ) else 0)
  apply (hd.add hs.prod).congr
  intro k
  rw [holomorphic_petersson_trace (N := N) (by omega : 1 ≤ k + 1) hn hm, mul_add]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr (fun q => (neumannPeterssonWeight_mul_kernel g n m k q).symm)

set_option maxHeartbeats 1300000 in
lemma neumannColumnTerm_eq_matrix {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (hn : ∀ n ∈ I, 0 < n) (k : ℕ) :
    neumannColumnTerm g N I a b k =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * (neumannPeterssonWeight g k *
        ∑' i : (nAtiveSpectralBasis N (2 * (k + 1))).index,
          ((2 * (k + 1) - 2).factorial : ℂ) *
            (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) n *
              conj (spectralCoefficient ((nAtiveSpectralBasis N (2 * (k + 1))).forms i) m))) := by
  classical
  let B := nAtiveSpectralBasis N (2 * (k + 1))
  let f : ℂ := (2 * (k + 1) - 2).factorial
  let ρ : B.index → ℕ → ℂ := fun i n => spectralCoefficient (B.forms i) n
  have hs (n : ℕ) (hnI : n ∈ I) (m : ℕ) (hmI : m ∈ I) :
      Summable (fun i : B.index => f * (ρ i n * conj (ρ i m))) :=
    (B.hasSum_normalized_petersson_trace (by omega : 1 ≤ k + 1) (hn n hnI) (hn m hmI)).summable
  have hexp (i : B.index) :
      f * ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n)) =
        ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * (f * (ρ i n * conj (ρ i m))) := by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hnI
    apply Finset.sum_congr rfl
    intro m hmI
    ring
  have hi : (∑' i : B.index, f *
      ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n))) =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) *
        ∑' i : B.index, f * (ρ i n * conj (ρ i m)) := by
    calc
      _ = ∑' i : B.index, ∑ n ∈ I, ∑ m ∈ I,
          (a n * conj (b m)) * (f * (ρ i n * conj (ρ i m))) := tsum_congr hexp
      _ = _ := by
        rw [Summable.tsum_finsetSum (s := I) (fun n hnI =>
          summable_sum (fun m hmI => (hs n hnI m hmI).mul_left _))]
        apply Finset.sum_congr rfl
        intro n hnI
        rw [Summable.tsum_finsetSum (s := I) (fun m hmI => (hs n hnI m hmI).mul_left _)]
        simp only [tsum_mul_left]
  unfold neumannColumnTerm
  change neumannPeterssonWeight g k * (∑' i : B.index, f *
      ((∑ n ∈ I, a n * ρ i n) * conj (∑ n ∈ I, b n * ρ i n))) = _
  rw [hi]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnI
  apply Finset.sum_congr rfl
  intro m hmI
  dsimp only [B, f, ρ]
  ring

set_option maxHeartbeats 1300000 in
lemma neumannColumnPairing_eq_matrix {Y : ℝ} (g : LogTest Y) {N : ℕ} [NeZero N]
    (I : Finset ℕ) (a b : ℕ → ℂ) (hn : ∀ n ∈ I, 0 < n) :
    neumannColumnPairing g N I a b =
      ∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * neumannHolomorphicSpectrum g N n m := by
  unfold neumannColumnPairing neumannHolomorphicSpectrum
  simp_rw [neumannColumnTerm_eq_matrix g I a b hn]
  rw [Summable.tsum_finsetSum (s := I) (fun n hnI =>
    summable_sum (fun m hmI =>
      (summable_neumannSpectralTerm g (N := N) (hn n hnI) (hn m hmI)).mul_left _))]
  apply Finset.sum_congr rfl
  intro n hnI
  rw [Summable.tsum_finsetSum (s := I) (fun m hmI =>
    (summable_neumannSpectralTerm g (N := N) (hn n hnI) (hn m hmI)).mul_left _)]
  simp only [tsum_mul_left]

set_option maxHeartbeats 1300000 in
theorem neumannHolomorphicSpectrum_bilinear_bound {Y : ℝ} (g : LogTest Y)
    {N : ℕ} [NeZero N] (I : Finset ℕ) (a b : ℕ → ℂ) {P : ℝ} (hP : 0 < P)
    (hn : ∀ n ∈ I, 0 < n) (hnP : ∀ n ∈ I, (n : ℝ) ≤ 2 * P) :
    ‖∑ n ∈ I, ∑ m ∈ I, (a n * conj (b m)) * neumannHolomorphicSpectrum g N n m‖ ≤
      400 * derivativeBudget g * (1 + P / N) * Real.sqrt (∑ n ∈ I, ‖a n‖ ^ 2) *
        Real.sqrt (∑ n ∈ I, ‖b n‖ ^ 2) := by
  rw [← neumannColumnPairing_eq_matrix g I a b hn]
  exact neumannColumnPairing_bound g I a b hP hn hnP

end
end Erdos287.SpectralProbe
end

-- Source: Erdos287/HolomorphicPoincare/MixedEndpointBlockFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare Finset


theorem mixedGaussianModulusBlock_zero_eq {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v)
    (z : UpperHalfPlane) :
    mixedGaussianModulusBlock hu n 0 q z = (1 / (mixedRealModulus q : ℂ) ^ 2) *
      ∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
        shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) z := by
  have hc := mixedRealModulus_ne_zero hu q
  have hterm (j : ℕ) (k : ℤ) :
      gaussianLineKernel n (mixedRealModulus q) 0 z.im ((z.re + k) + (j : ℝ) / (v * q.val : ℕ)) =
        shiftedLineKernel n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) k z := by
    rw [shiftedLineKernel_eq]
    simp [gaussianLineKernel]
  unfold mixedGaussianModulusBlock reciprocalBlock
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun (j : ℕ) _ =>
    (shiftedLineKernel_summable n hc ((j : ℝ) / (v * q.val : ℕ)) z).mul_left
      (Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val))))]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact tsum_mul_left

theorem mixedGaussianModulusBlock_zero_continuous {u v : ℕ} (hu : 0 < u) (n : ℕ) (q : MixedModulus u v) :
    Continuous (mixedGaussianModulusBlock hu n 0 q) := by
  have hc : Continuous (fun z : UpperHalfPlane => (1 / (mixedRealModulus q : ℂ) ^ 2) *
      ∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
        shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ)) z) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j hj
    exact continuous_const.mul (shiftedLineSeries_mdifferentiable n (mixedRealModulus_ne_zero hu q) _).continuous
  convert hc using 1
  funext z
  exact mixedGaussianModulusBlock_zero_eq hu n q z

lemma sum_mixed_reciprocalPhase_phase {u v : ℕ} (n : ℕ) (q : MixedModulus u v) (m : ℤ) :
    (∑ j ∈ range (v * q.val), Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val)) *
      phase m ((j : ℝ) / (v * q.val : ℕ))) = mixedKloostermanSum q n m := by
  have hh := sum_unit_reciprocal_eq_range (v * q.val) (mixedReciprocalFrequency n q) (phase m) 0 0
  simp only [Int.cast_zero, add_zero, zero_add, reciprocalBlock] at hh
  rw [← hh]
  simp_rw [← mixedRowOfUnit_reciprocalPhase n q]
  exact sum_mixedRowOfUnit_phase u v q.val q.property.2 n m

theorem fourierCoefficient_mixedGaussianModulusBlock_zero {u v : ℕ} (hu : 0 < u) (n : ℕ)
    (q : MixedModulus u v) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (mixedGaussianModulusBlock hu n 0 q) m hy =
      mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero hu q) hy t := by
  have hc := mixedRealModulus_ne_zero hu q
  have hcC : (mixedRealModulus q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  let W : ℕ → ℂ := fun j => Kloosterman.reciprocalPhase (v * q.val) (mixedReciprocalFrequency n q) (j : ZMod (v * q.val))
  let G : ℕ → UpperHalfPlane → ℂ := fun j => shiftedLineSeries n (mixedRealModulus q) ((j : ℝ) / (v * q.val : ℕ))
  have hi (j : ℕ) : IntervalIntegrable
      (fun x => W j * (G j (horocyclePoint x y hy) * phase (-m) x)) volume 0 1 :=
    (continuous_const.mul (((shiftedLineSeries_mdifferentiable n hc _).continuous.comp
      (horocyclePoint_continuous hy)).mul (phase_continuous _))).intervalIntegrable 0 1
  have he (x : ℝ) : mixedGaussianModulusBlock hu n 0 q (horocyclePoint x y hy) * phase (-m) x =
      (1 / (mixedRealModulus q : ℂ) ^ 2) * ∑ j ∈ range (v * q.val), W j * (G j (horocyclePoint x y hy) * phase (-m) x) := by
    rw [mixedGaussianModulusBlock_zero_eq]
    simp only [W, G, mul_assoc, Finset.sum_mul]
  rw [fourierCoefficient, intervalIntegral.integral_congr (fun x _ => he x), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  simp_rw [intervalIntegral.integral_const_mul]
  change (1 / (mixedRealModulus q : ℂ) ^ 2) * (∑ j ∈ range (v * q.val), W j * fourierCoefficient (G j) m hy) = _
  simp_rw [G, fourierCoefficient_shiftedLineSeries n hc,
    integral_shifted_holomorphicLineKernel_phase n (mixedRealModulus q) _ m hy]
  have hH : (∫ t : ℝ, holomorphicLineKernel n (mixedRealModulus q) y t * phase (-m) t) =
      (mixedRealModulus q : ℂ) ^ 2 * ∫ t : ℝ, geometricKernel 1 n m (mixedRealModulus q) hc hy t := by
    simp_rw [holomorphicLineKernel_phase_eq_geometric n hc hy]
    rw [integral_const_mul]
  rw [hH]
  simp only [← mul_assoc, ← Finset.sum_mul, W, sum_mixed_reciprocalPhase_phase]
  field_simp

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedGaussianEndpoint.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set Filter UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped Topology MatrixGroups ModularForm


theorem weightTwoFunction_slash_eq_mixedGrouped {u v n : ℕ} (w : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hn : 0 < n) (z : UpperHalfPlane) :
    (weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w (by omega)) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n 0 z := by
  let hu0 : 0 < u := by omega
  let c : ℂ := ((w.element hu0 1 0 : ℂ) * (z : ℂ) + (w.element hu0 1 1 : ℂ)) ^ (-(2 : ℤ))
  have hL := (gaussianSeries_tendsto_endpoint (N := u * v) hn (w.element hu0 • z)).mul_const c
  have hSL : Tendsto (fun ε : ℝ => (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z)
      (𝓝[>] 0) (𝓝 ((weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w hu0) z)) := by
    simpa only [normalizerGL, real_slash_apply, c] using hL
  have he : (fun ε : ℝ => (gaussianSeries (u * v) n ε ∣[(2 : ℤ)] normalizerGL w hu0) z) =ᶠ[𝓝[>] 0]
      (fun ε => mixedGroupedGaussianSeries (v := v) hu0 n ε z) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact gaussianSeries_slash_eq_mixedGrouped w hu hv n hε z
  exact tendsto_nhds_unique (hSL.congr' he) (mixedGroupedGaussianSeries_tendsto hu0 hv hn z)

theorem weightTwoCuspForm_cuspTranslate_eq_mixedGrouped {u v n : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (z : UpperHalfPlane) :
    cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn) z =
      mixedGroupedGaussianSeries (v := v) (by omega : 0 < u) n 0 z := by
  change (weightTwoFunction (u * v) n ∣[(2 : ℤ)] normalizerGL w (by omega)) z = _
  exact weightTwoFunction_slash_eq_mixedGrouped w hu hv hn z

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedEndpointFourier.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory Set UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve


lemma summable_integral_norm_mixedEndpointBlock {u v n : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : 0 < n)
    (m : ℤ) {y : ℝ} (hy : 0 < y) :
    Summable (fun q : MixedModulus u v => ∫ x in Ioc (0 : ℝ) 1,
      ‖mixedGaussianModulusBlock hu n 0 q (horocyclePoint x y hy) * phase (-m) x‖) := by
  have hs : Summable (fun q : MixedModulus u v =>
      gaussianLineBudget n y * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2)) := by
    simpa only [Function.comp_def, mixedArithmeticModulus] using
      (((summable_completionBudget_div_sq (N := 1) hn).comp_injective
        (mixedArithmeticModulus_injective (u := u) hv)).mul_left (gaussianLineBudget n y))
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro q
  have hc := (((mixedGaussianModulusBlock_zero_continuous hu n q).comp
    (horocyclePoint_continuous hy)).mul (phase_continuous (-m))).norm
  calc
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, gaussianLineBudget n y * (completionBudget (v * q.val) n / (v * q.val : ℕ) ^ 2) := by
      apply setIntegral_mono_on hc.integrableOn_Ioc (integrable_const _) measurableSet_Ioc
      intro x hx
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, norm_phase, mul_one]
      exact norm_mixedGaussianModulusBlock_le hu n (le_refl (0 : ℝ)) hy q _ (by simp)
    _ = _ := by simp

theorem fourierCoefficient_cuspTranslate_weightTwo_geometric {u v n : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (m : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoefficient (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m hy =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * ∫ t : ℝ,
        geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q) hy t := by
  let hu0 : 0 < u := by omega
  letI : Countable (MixedModulus u v) := by unfold MixedModulus; infer_instance
  have hi (q : MixedModulus u v) : IntegrableOn
      (fun x => mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x) (Ioc (0 : ℝ) 1) :=
    (((mixedGaussianModulusBlock_zero_continuous hu0 n q).comp (horocyclePoint_continuous hy)).mul
      (phase_continuous _)).integrableOn_Ioc
  have hs := integral_tsum_of_summable_integral_norm hi (summable_integral_norm_mixedEndpointBlock hu0 hv hn m hy)
  rw [fourierCoefficient, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, ∑' q : MixedModulus u v,
        mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [weightTwoCuspForm_cuspTranslate_eq_mixedGrouped w hu hv hn, mixedGroupedGaussianSeries, tsum_mul_right]
    _ = ∑' q : MixedModulus u v, ∫ x in Ioc (0 : ℝ) 1,
        mixedGaussianModulusBlock hu0 n 0 q (horocyclePoint x y hy) * phase (-m) x := hs.symm
    _ = _ := by
      apply tsum_congr
      intro q
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact fourierCoefficient_mixedGaussianModulusBlock_zero hu0 n q m hy

theorem qCoefficient_weightTwo_cuspTranslate_bessel_trace {u v n m : ℕ} [NeZero (u * v)] (w : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * traceKernel 2 n m (mixedRealModulus q) := by
  let E : ℂ := Real.exp (-2 * Real.pi * m)
  have hE : E ≠ 0 := by dsimp only [E]; exact_mod_cast Real.exp_ne_zero _
  have hnativ := fourierCoefficient_nAtive (cuspTranslate w (by omega) (weightTwoCuspForm (N := u * v) hn)) m
    (by norm_num : (0 : ℝ) < 1)
  simp only [mul_one] at hnativ
  have hgeo := fourierCoefficient_cuspTranslate_weightTwo_geometric w hu hv hn (m : ℤ)
    (by norm_num : (0 : ℝ) < 1)
  have hkernel (q : MixedModulus u v) :
      (∫ t : ℝ, geometricKernel 1 n m (mixedRealModulus q) (mixedRealModulus_ne_zero (by omega) q)
        (by norm_num : (0 : ℝ) < 1) t) = traceKernel 2 n m (mixedRealModulus q) * E := by
    have hq : 0 < mixedRealModulus q := lt_of_lt_of_le zero_lt_one (mixedRealModulus_one_le (by omega : 0 < u) q)
    simpa only [Int.cast_natCast, mul_one, E] using integral_geometricKernel_eq_traceKernel
      (by decide : 1 ≤ 1) hn (by exact_mod_cast hm : (0 : ℤ) < m) hq (by norm_num : (0 : ℝ) < 1)
  apply mul_left_cancel₀ hE
  rw [← hnativ, hgeo]
  simp_rw [hkernel]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  ac_rfl

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedEvenWeight.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve


theorem qCoefficient_evenWeightCuspTranslate_bessel_trace {u v k n m : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    qCoefficient (cuspTranslate A (by omega) (evenWeightCuspForm (N := u * v) hk hn)) m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q n m * traceKernel (2 * k) n m (mixedRealModulus q) := by
  by_cases h : k = 1
  · subst k
    change qCoefficient (cuspTranslate A (by omega) (weightTwoCuspForm (N := u * v) hn)) m = _
    exact qCoefficient_weightTwo_cuspTranslate_bessel_trace A hu hv hn hm
  · rw [evenWeightCuspForm, dif_neg h]
    exact qCoefficient_cuspTranslate_bessel_trace A hu hv (by omega) hn hm

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicSieve/CuspInverse.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.HolomorphicSieve

noncomputable section

open MeasureTheory UpperHalfPlane CuspNormalizer
open scoped MatrixGroups ModularForm

variable {u v : ℕ} (w : Data u v) (hu : 0 < u)

theorem normalizerGL_inverse : normalizerGL w.inverse hu = (normalizerGL w hu)⁻¹ := by
  rw [normalizerGL, Data.element_inverse, map_inv]
  rfl

theorem cuspTranslate_inverse_right {k : ℕ} (f : Forms (u * v) k) :
    cuspTranslate w hu (cuspTranslate w.inverse hu f) = f := by
  apply DFunLike.ext
  intro z
  simp only [cuspTranslate_coe, ← SlashAction.slash_mul, normalizerGL_inverse,
    inv_mul_cancel, SlashAction.slash_one]

theorem peterssonVector_inner_cuspTranslate_left {k : ℕ} [NeZero (u * v)] (f g : Forms (u * v) k) :
    inner ℂ (peterssonVector (cuspTranslate w hu f)) (peterssonVector g) =
      inner ℂ (peterssonVector f) (peterssonVector (cuspTranslate w.inverse hu g)) := by
  have he := peterssonVector_inner_cuspTranslate w hu f (cuspTranslate w.inverse hu g)
  rw [cuspTranslate_inverse_right] at he
  exact he

end
end Erdos287.HolomorphicSieve
end
end

-- Source: Erdos287/HolomorphicPoincare/MixedPairing.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped ComplexConjugate


theorem NativeSpectralBasis.hasSum_cusp_qCoefficient_trace {u v w n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * w)) (A : Data u v) (hu : 0 < u)
    (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale w m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (cuspTranslate A.inverse hu (B.forms i)) m)))
      (qCoefficient (cuspTranslate A hu (evenWeightCuspForm (N := u * v) hw hm)) n) := by
  let Pn := evenWeightCuspForm (N := u * v) hw hn
  let Pm := evenWeightCuspForm (N := u * v) hw hm
  have hpair (i : B.index) : inner ℂ (peterssonVector Pn) (peterssonVector (B.forms i)) =
      (peterssonCoefficientScale w n : ℂ) * qCoefficient (B.forms i) n :=
    peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (B.forms i)
  have hpair' (i : B.index) : inner ℂ (peterssonVector (B.forms i)) (peterssonVector (cuspTranslate A hu Pm)) =
      (peterssonCoefficientScale w m : ℂ) * conj (qCoefficient (cuspTranslate A.inverse hu (B.forms i)) m) := by
    have he := peterssonVector_inner_cuspTranslate_left A hu Pm (B.forms i)
    rw [peterssonVector_inner_evenWeight_eq_qCoefficient hw hm] at he
    rw [← inner_conj_symm (peterssonVector (B.forms i)) (peterssonVector (cuspTranslate A hu Pm)), he]
    simp only [map_mul, Complex.conj_ofReal]
    rfl
  have hh := B.hasSum_inner Pn (cuspTranslate A hu Pm)
  have hgram := peterssonVector_inner_evenWeight_eq_qCoefficient hw hn (cuspTranslate A hu Pm)
  change inner ℂ (peterssonVector Pn) (peterssonVector (cuspTranslate A hu Pm)) = _ at hgram
  rw [hgram] at hh
  simp_rw [hpair, hpair'] at hh
  have hh' := hh.mul_left (peterssonCoefficientScale w n : ℂ)⁻¹
  have hnonzero : (peterssonCoefficientScale w n : ℂ) ≠ 0 := by
    exact_mod_cast (peterssonCoefficientScale_pos hw hn).ne'
  convert hh' using 1
  · funext i
    field_simp
  · change _ = (peterssonCoefficientScale w n : ℂ)⁻¹ * ((peterssonCoefficientScale w n : ℂ) * _)
    rw [← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/HolomorphicPoincare/MixedSpectralTrace.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.HolomorphicPoincare

noncomputable section

open MeasureTheory UpperHalfPlane MaassPoincare CuspNormalizer HolomorphicSieve
open scoped ComplexConjugate


theorem NativeSpectralBasis.hasSum_mixed_qCoefficient_trace {u v k n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * k)) (A : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => (peterssonCoefficientScale k m : ℂ) *
      (qCoefficient (B.forms i) n * conj (qCoefficient (cuspTranslate A.inverse (by omega) (B.forms i)) m)))
      (∑' q : MixedModulus u v, mixedKloostermanSum q m n * traceKernel (2 * k) m n (mixedRealModulus q)) := by
  have hh := B.hasSum_cusp_qCoefficient_trace A (by omega) hk hn hm
  rw [qCoefficient_evenWeightCuspTranslate_bessel_trace A hu hv hk hm hn] at hh
  exact hh

theorem NativeSpectralBasis.hasSum_mixed_normalized_petersson_trace {u v k n m : ℕ} [NeZero (u * v)]
    (B : NativeSpectralBasis (u * v) (2 * k)) (A : Data u v) (hu : 1 < u) (hv : 0 < v)
    (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    HasSum (fun i => ((2 * k - 2).factorial : ℂ) *
      (spectralCoefficient (B.forms i) n *
        conj (spectralCoefficient (cuspTranslate A.inverse (by omega) (B.forms i)) m)))
      (∑' q : MixedModulus u v, mixedKloostermanSum q m n *
        normalizedBesselKernel (2 * k) n m (mixedRealModulus q)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let R : ℂ := (((m : ℝ) / n) ^ (((2 * k - 1 : ℕ) : ℝ) / 2) : ℝ)
  have hh := (B.hasSum_mixed_qCoefficient_trace A hu hv hk hn hm).mul_left R
  have hgeo : R * (∑' q : MixedModulus u v,
      mixedKloostermanSum q m n * traceKernel (2 * k) m n (mixedRealModulus q)) =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n * normalizedBesselKernel (2 * k) n m (mixedRealModulus q) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro q
    dsimp only [R]
    have he := traceKernel_normalization (2 * k) hnR hmR (mixedRealModulus q)
    calc
      _ = mixedKloostermanSum q m n *
          (((((m : ℝ) / n) ^ (((2 * k - 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * traceKernel (2 * k) m n (mixedRealModulus q)) := by ring
      _ = _ := by rw [he]
  rw [hgeo] at hh
  convert hh using 1
  funext i
  have he := spectralCoefficient_cross_normalization (B.forms i)
    (cuspTranslate A.inverse (by omega) (B.forms i)) hn hm ((2 * k - 2).factorial : ℝ)
  simp only [Complex.ofReal_natCast] at he
  rw [he]
  unfold peterssonCoefficientScale
  dsimp only [R]
  ring

theorem holomorphic_mixed_petersson_trace {u v k n m : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m) :
    (∑' i : (nAtiveSpectralBasis (u * v) (2 * k)).index, ((2 * k - 2).factorial : ℂ) *
      (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * k)).forms i) n *
        conj (spectralCoefficient (cuspTranslate A.inverse (by omega)
          ((nAtiveSpectralBasis (u * v) (2 * k)).forms i)) m))) =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n * normalizedBesselKernel (2 * k) n m (mixedRealModulus q) :=
  ((nAtiveSpectralBasis (u * v) (2 * k)).hasSum_mixed_normalized_petersson_trace A hu hv hk hn hm).tsum_eq

end
end Erdos287.HolomorphicPoincare
end

-- Source: Erdos287/DoubleHeight/MixedNeumannPetersson.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.DoubleHeight

noncomputable section

open MeasureTheory Set Filter BesselTransform MaassPoincare HolomorphicPoincare KuznetsovRadial HolomorphicSieve CuspNormalizer
open scoped Topology ComplexConjugate


set_option maxHeartbeats 1800000 in
lemma neumannPeterssonWeight_mul_mixed_kernel {u v : ℕ} (hu : 0 < u) {Y : ℝ} (g : LogTest Y)
    (n m k : ℕ) (q : MixedModulus u v) :
    neumannPeterssonWeight g k *
      (mixedKloostermanSum q m n * normalizedBesselKernel (2 * (k + 1)) n m (mixedRealModulus q)) =
        mixedNeumannArithmeticTerm g n m k q := by
  have hphase : (-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1)) = 1 := by
    rw [← pow_add, show 2 * (k + 1) + 2 * (k + 1) = 4 * (k + 1) by omega, pow_mul]
    norm_num
  have hn : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : (mixedRealModulus q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mixedRealModulus_ne_zero hu q)
  unfold neumannPeterssonWeight normalizedBesselKernel mixedNeumannArithmeticTerm neumannTerm
  rw [hn]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  calc
    _ = (2 * ((2 * k + 1 : ℕ) : ℂ)) * holomorphicTransform g.physical (2 * k + 1) *
        (mixedKloostermanSum q m n / (mixedRealModulus q : ℂ)) *
        Complex.besselJ ((2 * k + 1 : ℕ) : ℂ)
          (4 * (Real.pi : ℂ) * (Real.sqrt ((n : ℝ) * m) : ℂ) / (mixedRealModulus q : ℂ)) *
        ((-Complex.I) ^ (2 * (k + 1)) * (-Complex.I) ^ (2 * (k + 1))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hphase]; ring

set_option maxHeartbeats 1800000 in
def mixedNeumannHolomorphicSpectrum {u v : ℕ} [NeZero (u * v)] (A : Data u v) (hu : 0 < u)
    {Y : ℝ} (g : LogTest Y) (n m : ℕ) : ℂ :=
  ∑' k : ℕ, neumannPeterssonWeight g k *
    ∑' i : (nAtiveSpectralBasis (u * v) (2 * (k + 1))).index,
      ((2 * (k + 1) - 2).factorial : ℂ) *
        (spectralCoefficient ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i) n *
          conj (spectralCoefficient (cuspTranslate A.inverse hu
            ((nAtiveSpectralBasis (u * v) (2 * (k + 1))).forms i)) m))

set_option maxHeartbeats 1800000 in
theorem mixedNeumannHolomorphicSpectrum_eq {u v : ℕ} [NeZero (u * v)] (A : Data u v)
    (hu : 1 < u) (hv : 0 < v) {Y : ℝ} (g : LogTest Y) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    mixedNeumannHolomorphicSpectrum A (by omega) g n m =
      ∑' q : MixedModulus u v, mixedKloostermanSum q m n / (mixedRealModulus q : ℂ) *
        neumannProjection g ((((4 * Real.pi * Real.sqrt ((n : ℝ) * m)) : ℝ) : ℂ) / (mixedRealModulus q : ℂ)) := by
  have hs := (summable_norm_mixedNeumannArithmeticTerm (by omega : 0 < u) hv g n m hm).of_norm
  unfold mixedNeumannHolomorphicSpectrum
  trans ∑' k : ℕ, ∑' q : MixedModulus u v, mixedNeumannArithmeticTerm g n m k q
  · apply tsum_congr
    intro k
    rw [holomorphic_mixed_petersson_trace A hu hv (by omega : 1 ≤ k + 1) hn hm, ← tsum_mul_left]
    exact tsum_congr (fun q => neumannPeterssonWeight_mul_mixed_kernel (by omega : 0 < u) g n m k q)
  · rw [← hs.tsum_comm]
    apply tsum_congr
    intro q
    rw [neumannProjection, ← tsum_mul_left]
    rfl

end
end Erdos287.DoubleHeight
end

