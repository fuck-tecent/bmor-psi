import Conjectures.Tfc.Tf010.NewtonInverseEndpoint
import Conjectures.Tfc.Tf010.NewtonKernelPohozaev
import Conjectures.Tfc.Tf010.NewtonKernelRepresentation
import Conjectures.Tfc.Tf010.P2NearNewtonLinearization
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedOrigin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff NNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonCenterSecond TfcTf000.NewtonRadial
open TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelFlux TfcTf000.NewtonKernelIVP

private theorem original_matchedNewtonRay_flux_identity {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {r : ℝ} (hr : 0 ≤ r) (hi : r < w.supportRadius) :
    TfcTf000.NewtonKernelFlux.physicalFlux params.N
        (matchedNewtonRay (params := params) w eta theta) r =
      ∫ s in (0 : ℝ)..r, s ^ (params.N - 1) *
        (matchedJacobiCoefficient (params := params) w theta s *
          matchedNewtonRay (params := params) w eta theta s) := by
  -- Local scope adaptation of NewtonKernelFlux's reviewed physical flux proof.
  let R : ℝ := w.supportRadius
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let a : ℝ → ℝ := matchedJacobiCoefficient (params := params) w theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hC2 : ContDiffOn ℝ 2 Z (Ioo (-R) R) :=
    (original_matchedNewtonRay_regular_origin w hu hp hN ha hEta hRad theta hZero hKernel).1
  have hDZ : ContinuousOn (deriv Z) (Ioo (-R) R) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hD1 : ContDiffOn ℝ 1 (deriv Z) (Ioo (-R) R) :=
    hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hAC : ContinuousOn a (Icc (0 : ℝ) R) :=
    original_matchedJacobiCoefficient_continuousOn w hu hp theta
  have hZC : Continuous Z := original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  have hpow : Continuous (fun s : ℝ => s ^ (params.N - 1)) := by fun_prop
  have hIcc : Icc (0 : ℝ) r ⊆ Ioo (-R) R := by
    intro s hs
    exact ⟨by linarith [hs.1], hs.2.trans_lt hi⟩
  have hFC : ContinuousOn (physicalFlux params.N Z) (Icc (0 : ℝ) r) :=
    hpow.continuousOn.neg.mul (hDZ.mono hIcc)
  have hSource : ContinuousOn (fun s : ℝ => s ^ (params.N - 1) * (a s * Z s))
      (Icc (0 : ℝ) r) :=
    hpow.continuousOn.mul ((hAC.mono (show Icc (0 : ℝ) r ⊆ Icc 0 R from fun _ hs => ⟨hs.1, hs.2.trans hi.le⟩)).mul
      hZC.continuousOn)
  have hFluxD : ∀ s ∈ Ioo (0 : ℝ) r,
      HasDerivAt (physicalFlux params.N Z) (s ^ (params.N - 1) * (a s * Z s)) s := by
    intro s hs
    have hsR : s ∈ Ioo (-R) R := ⟨by linarith [hs.1], hs.2.trans hi⟩
    have hSecond : HasDerivAt (deriv Z) (deriv (deriv Z) s) s :=
      ((hD1.differentiableOn (by norm_num) s hsR).differentiableAt
        (isOpen_Ioo.mem_nhds hsR)).hasDerivAt
    have hn : ((params.N - 1 : ℕ) : ℝ) = (params.N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ params.N), Nat.cast_one]
    have hpowers : s ^ (params.N - 1) = s ^ (params.N - 1 - 1) * s := by
      have hnats : (params.N - 1 - 1) + 1 = params.N - 1 := by omega
      exact (congrArg (fun n : ℕ => s ^ n) hnats).symm.trans
        (pow_succ s (params.N - 1 - 1))
    have hODE : deriv (deriv Z) s + ((params.N : ℝ) - 1) / s * deriv Z s +
        a s * Z s = 0 :=
      original_matchedNewtonRay_jacobi_interior w hu hp hN ha hEta hRad theta hZero
        hKernel hs.1 (hs.2.trans hi)
    have hEq : s * deriv (deriv Z) s + ((params.N : ℝ) - 1) * deriv Z s +
        s * (a s * Z s) = 0 := by
      calc
        _ = s * (deriv (deriv Z) s + ((params.N : ℝ) - 1) / s * deriv Z s +
            a s * Z s) := by field_simp [hs.1.ne'] <;> ring
        _ = 0 := by rw [hODE, mul_zero]
    have hRaw := (((hasDerivAt_id s).pow (params.N - 1)).neg.mul hSecond)
    have hCoefficient :
        -(((params.N - 1 : ℕ) : ℝ) * s ^ (params.N - 1 - 1)) * deriv Z s +
          -(s ^ (params.N - 1)) * deriv (deriv Z) s =
        s ^ (params.N - 1) * (a s * Z s) := by
      rw [hn, hpowers]
      linear_combination -(s ^ (params.N - 1 - 1)) * hEq
    have hTransport := hRaw.congr_deriv (by
      simpa only [Pi.neg_apply, Pi.pow_apply, id_eq, mul_one] using hCoefficient)
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hTransport.hasFDerivAt.isLittleOTVS.congr_left fun t => by
      simp only [physicalFlux, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_def,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFC hFluxD
    (hSource.intervalIntegrable_of_Icc hr)
  have hzero : physicalFlux params.N Z 0 = 0 := by
    simp only [physicalFlux, zero_pow (by omega : params.N - 1 ≠ 0), neg_zero, zero_mul]
  simpa only [hzero, sub_zero] using hFTC.symm

private theorem original_matchedNewtonRay_zero_near_center {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 = 0) :
    ∃ r0 : ℝ, 0 < r0 ∧ r0 < w.supportRadius ∧
      ∀ r ∈ Icc (0 : ℝ) r0, matchedNewtonRay (params := params) w eta theta r = 0 := by
  -- New local adaptation of the reviewed NewtonKernelCenter Volterra proof.
  -- The compact interval and both bounds are derived inside the true support.
  let R : ℝ := w.supportRadius
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let a : ℝ → ℝ := matchedJacobiCoefficient (params := params) w theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hcenter : Z 0 = 0 := hCenter
  have hC2 : ContDiffOn ℝ 2 Z (Ioo (-R) R) :=
    (original_matchedNewtonRay_regular_origin w hu hp hN ha hEta hRad theta hZero hKernel).1
  have hDZ : ContinuousOn (deriv Z) (Ioo (-R) R) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hZC : Continuous Z := original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  have hAC : ContinuousOn a (Icc (0 : ℝ) R) :=
    original_matchedJacobiCoefficient_continuousOn w hu hp theta
  have hn : (0 : ℝ) < params.N := by exact_mod_cast (by omega : 0 < params.N)
  have hsucc : params.N - 1 + 1 = params.N := Nat.sub_add_cancel (by omega : 1 ≤ params.N)
  have hden : ((params.N - 1 : ℕ) : ℝ) + 1 = (params.N : ℝ) := by exact_mod_cast hsucc
  let B : ℝ := R / 2
  have hB : 0 < B := half_pos hR
  have hBR : B < R := by dsimp only [B]; linarith
  obtain ⟨L0, hL0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hAC.mono (fun s hs => ⟨hs.1, hs.2.trans hBR.le⟩) : ContinuousOn a (Icc (0 : ℝ) B))
  let L : ℝ := |L0| + 1
  have hL : 0 ≤ L := by dsimp only [L]; linarith [abs_nonneg L0]
  have hLp : 0 < L + 1 := by linarith
  let r0 : ℝ := min (B / 2) (min 1 (1 / (L + 1)))
  have hr0 : 0 < r0 := lt_min (half_pos hB) (lt_min zero_lt_one (one_div_pos.mpr hLp))
  have hr0B : r0 < B := by
    have h := min_le_left (B / 2) (min 1 (1 / (L + 1)))
    change r0 ≤ B / 2 at h
    linarith
  have hr0R : r0 < R := hr0B.trans hBR
  have hr01 : r0 ≤ 1 :=
    (min_le_right (B / 2) (min 1 (1 / (L + 1)))).trans (min_le_left 1 (1 / (L + 1)))
  have hLR : L * r0 ≤ 1 := by
    have h := (le_div_iff₀ hLp).mp
      ((min_le_right (B / 2) (min 1 (1 / (L + 1)))).trans
        (min_le_right 1 (1 / (L + 1))))
    change r0 * (L + 1) ≤ 1 at h
    nlinarith
  have hsq : r0 ^ 2 ≤ r0 := by nlinarith
  have hsmall : L * r0 ^ 2 ≤ 1 := (mul_le_mul_of_nonneg_left hsq hL).trans hLR
  have hcon : L * r0 ^ 2 / (2 * (params.N : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * params.N)).mpr
    have hn3 : (3 : ℝ) ≤ params.N := by exact_mod_cast hN
    nlinarith
  have hcoef : ∀ s ∈ Icc (0 : ℝ) r0, ‖a s‖ ≤ L := by
    intro s hs
    exact (hL0 s ⟨hs.1, hs.2.trans hr0B.le⟩).trans
      (by dsimp only [L]; linarith [le_abs_self L0])
  have hpow (s : ℝ) : (∫ t in (0 : ℝ)..s, t ^ (params.N - 1)) =
      s ^ params.N / (params.N : ℝ) := by
    simpa only [hsucc, hden, zero_pow (by omega : params.N ≠ 0), sub_zero] using
      (integral_pow (a := (0 : ℝ)) (b := s) (params.N - 1))
  obtain ⟨rMax, hrMax, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hr0.le) (hZC.continuousOn.norm : ContinuousOn (fun s => ‖Z s‖) (Icc 0 r0))
  let M : ℝ := ‖Z rMax‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound : ∀ s ∈ Icc (0 : ℝ) r0, ‖Z s‖ ≤ M := fun _ hs => hMax hs
  have hdbound : ∀ s ∈ Ioc (0 : ℝ) r0, ‖deriv Z s‖ ≤ L * M * s / (params.N : ℝ) := by
    intro s hs
    have hw : 0 < s ^ (params.N - 1) := pow_pos hs.1 _
    have hF : physicalFlux params.N Z s =
        ∫ t in (0 : ℝ)..s, t ^ (params.N - 1) * (a t * Z t) :=
      original_matchedNewtonRay_flux_identity w hu hp hN ha hEta hRad theta hZero hKernel
        hs.1.le (hs.2.trans_lt hr0R)
    have hflux : deriv Z s =
        -(∫ t in (0 : ℝ)..s, t ^ (params.N - 1) * (a t * Z t)) / s ^ (params.N - 1) := by
      apply (eq_div_iff hw.ne').mpr
      calc
        _ = -(physicalFlux params.N Z s) := by simp only [physicalFlux]; ring
        _ = _ := congrArg Neg.neg hF
    have hJ : ‖(∫ t in (0 : ℝ)..s, t ^ (params.N - 1) * (a t * Z t))‖ ≤
        L * M * (s ^ params.N / (params.N : ℝ)) := by
      have hb : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (0 : ℝ) s →
          ‖t ^ (params.N - 1) * (a t * Z t)‖ ≤ L * M * t ^ (params.N - 1) := by
        apply Eventually.of_forall
        intro t ht
        have ht0 : t ∈ Icc (0 : ℝ) r0 := ⟨ht.1.le, ht.2.trans hs.2⟩
        have hsrc : ‖a t * Z t‖ ≤ L * M := by
          rw [norm_mul]
          exact mul_le_mul (hcoef t ht0) (hbound t ht0) (norm_nonneg _) hL
        calc
          _ = t ^ (params.N - 1) * ‖a t * Z t‖ := by
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le _)]
          _ ≤ t ^ (params.N - 1) * (L * M) :=
            mul_le_mul_of_nonneg_left hsrc (pow_nonneg ht.1.le _)
          _ = _ := by ring
      have hib : IntervalIntegrable (fun t : ℝ => L * M * t ^ (params.N - 1)) volume 0 s := by
        apply Continuous.intervalIntegrable
        fun_prop
      have h := intervalIntegral.norm_integral_le_of_norm_le hs.1.le hb hib
      rwa [intervalIntegral.integral_const_mul, hpow s] at h
    have hspow : s ^ params.N = s ^ (params.N - 1) * s :=
      (congrArg (fun n : ℕ => s ^ n) hsucc).symm.trans (pow_succ s (params.N - 1))
    calc
      _ = ‖(∫ t in (0 : ℝ)..s, t ^ (params.N - 1) * (a t * Z t))‖ / s ^ (params.N - 1) := by
        simp only [hflux, norm_div, norm_neg, Real.norm_eq_abs, abs_of_pos hw]
      _ ≤ (L * M * (s ^ params.N / (params.N : ℝ))) / s ^ (params.N - 1) :=
        div_le_div_of_nonneg_right hJ hw.le
      _ = _ := by rw [hspow]; field_simp [hw.ne', hn.ne'] <;> ring
  have hvbound : ∀ s ∈ Icc (0 : ℝ) r0,
      ‖Z s‖ ≤ L * M * s ^ 2 / (2 * (params.N : ℝ)) := by
    intro s hs
    by_cases hsz : s = 0
    · subst s
      simp only [hcenter, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
        zero_div, le_refl]
    · have hIcc : Icc (0 : ℝ) s ⊆ Ioo (-R) R := by
        intro t ht
        exact ⟨by linarith [ht.1], (ht.2.trans hs.2).trans_lt hr0R⟩
      have hFTC : (∫ t in (0 : ℝ)..s, deriv Z t) = Z s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          hZC.continuousOn
          (fun t ht => ((hC2.differentiableOn (by norm_num) t (hIcc ⟨ht.1.le, ht.2.le⟩)).differentiableAt
            (isOpen_Ioo.mem_nhds (hIcc ⟨ht.1.le, ht.2.le⟩))).hasDerivAt)
          ((hDZ.mono hIcc).intervalIntegrable_of_Icc hs.1)
        simpa only [hcenter, sub_zero] using h
      have hb : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (0 : ℝ) s →
          ‖deriv Z t‖ ≤ (L * M / (params.N : ℝ)) * t :=
        Eventually.of_forall (fun t ht => by
          have h := hdbound t ⟨ht.1, ht.2.trans hs.2⟩
          convert h using 1 <;> ring)
      have hib : IntervalIntegrable (fun t : ℝ => (L * M / (params.N : ℝ)) * t) volume 0 s :=
        (continuous_const.mul continuous_id).intervalIntegrable 0 s
      calc
        _ = ‖(∫ t in (0 : ℝ)..s, deriv Z t)‖ := congrArg norm hFTC.symm
        _ ≤ ∫ t in (0 : ℝ)..s, (L * M / (params.N : ℝ)) * t :=
          intervalIntegral.norm_integral_le_of_norm_le hs.1 hb hib
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
          field_simp [hn.ne'] <;> ring
  have hsquare : rMax ^ 2 ≤ r0 ^ 2 := (sq_le_sq₀ hrMax.1 hr0.le).mpr hrMax.2
  have hMc : M ≤ (L * r0 ^ 2 / (2 * (params.N : ℝ))) * M := by
    calc
      _ ≤ L * M * rMax ^ 2 / (2 * (params.N : ℝ)) := hvbound rMax hrMax
      _ ≤ L * M * r0 ^ 2 / (2 * (params.N : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare (mul_nonneg hL hM))
          (by positivity)
      _ = _ := by ring
  have hMz : M = 0 := by nlinarith
  refine ⟨r0, hr0, hr0R, ?_⟩
  intro s hs
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hMz] using hbound s hs) (norm_nonneg _)

private theorem original_matchedNewtonRay_zero_of_inner_cauchy_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    {r0 : ℝ} (hr0 : 0 < r0) (hi0 : r0 < w.supportRadius)
    (hz0 : matchedNewtonRay (params := params) w eta theta r0 = 0)
    (hd0 : deriv (matchedNewtonRay (params := params) w eta theta) r0 = 0) :
    ∀ r ∈ Ioo (0 : ℝ) w.supportRadius,
      matchedNewtonRay (params := params) w eta theta r = 0 := by
  -- Local state proof adapted from NewtonKernelIVP; only its finite Lipschitz
  -- theorem is invoked directly. The time interval stays strictly inside R.
  let R : ℝ := w.supportRadius
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  let a : ℝ → ℝ := matchedJacobiCoefficient (params := params) w theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hC2 : ContDiffOn ℝ 2 Z (Ioo (-R) R) :=
    (original_matchedNewtonRay_regular_origin w hu hp hN ha hEta hRad theta hZero hKernel).1
  have hD1 : ContDiffOn ℝ 1 (deriv Z) (Ioo (-R) R) :=
    hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hDZ : ContinuousOn (deriv Z) (Ioo (-R) R) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hZC : Continuous Z := original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  have hAC : ContinuousOn a (Icc (0 : ℝ) R) :=
    original_matchedJacobiCoefficient_continuousOn w hu hp theta
  intro r hr
  let eps : ℝ := min r r0 / 2
  let U : ℝ := (max r r0 + R) / 2
  have hmin : 0 < min r r0 := lt_min hr.1 hr0
  have heps : 0 < eps := half_pos hmin
  have hmaxR : max r r0 < R := max_lt_iff.mpr ⟨hr.2, hi0⟩
  have hUR : U < R := by dsimp only [U]; linarith
  have hrmem : r ∈ Icc eps U := by
    dsimp only [eps, U]
    constructor <;> linarith [min_le_left r r0, le_max_left r r0]
  have hr0mem : r0 ∈ Ioo eps U := by
    dsimp only [eps, U]
    constructor <;> linarith [min_le_right r r0, le_max_right r r0]
  have hIcc : Icc eps U ⊆ Ioo (-R) R := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2.trans_lt hUR⟩
  have hn : (1 : ℝ) ≤ params.N := by exact_mod_cast (by omega : 1 ≤ params.N)
  have haFinite : ContinuousOn a (Icc eps U) :=
    hAC.mono (fun t ht => ⟨heps.le.trans ht.1, ht.2.trans hUR.le⟩)
  obtain ⟨K, hK⟩ := jacobiField_lipschitzWith_on_interval hn heps haFinite
  have hStateC : ContinuousOn (jacobiState Z) (Icc eps U) :=
    hZC.continuousOn.prodMk (hDZ.mono hIcc)
  have hd : ∀ t ∈ Ioo eps U,
      HasDerivAt (jacobiState Z) (jacobiField (params.N : ℝ) a t (jacobiState Z t)) t := by
    intro t ht
    have htS : t ∈ Ioo (-R) R := hIcc ⟨ht.1.le, ht.2.le⟩
    have hFirst : HasDerivAt Z (deriv Z t) t :=
      ((hC2.differentiableOn (by norm_num) t htS).differentiableAt
        (isOpen_Ioo.mem_nhds htS)).hasDerivAt
    have hSecond : HasDerivAt (deriv Z) (deriv (deriv Z) t) t :=
      ((hD1.differentiableOn (by norm_num) t htS).differentiableAt
        (isOpen_Ioo.mem_nhds htS)).hasDerivAt
    have hODE : deriv (deriv Z) t + ((params.N : ℝ) - 1) / t * deriv Z t +
        a t * Z t = 0 :=
      original_matchedNewtonRay_jacobi_interior w hu hp hN ha hEta hRad theta hZero
        hKernel (heps.trans ht.1) (ht.2.trans hUR)
    have hCoefficient : (deriv Z t, deriv (deriv Z) t) =
        jacobiField (params.N : ℝ) a t (jacobiState Z t) := by
      apply Prod.ext
      · rfl
      · change deriv (deriv Z) t = -((params.N : ℝ) - 1) / t * deriv Z t - a t * Z t
        linear_combination hODE
    have hRaw := hFirst.prodMk hSecond
    have hTransport := hRaw.congr_deriv hCoefficient
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hTransport.hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [jacobiState, ContinuousLinearMap.toSpanSingleton_apply]
  have heq : EqOn (jacobiState Z) (fun _ : ℝ => (0 : ℝ × ℝ)) (Icc eps U) := by
    apply ODE_solution_unique_of_mem_Icc (s := fun _ => (univ : Set (ℝ × ℝ)))
      (fun t ht => (hK t ⟨ht.1.le, ht.2.le⟩).lipschitzOnWith) hr0mem hStateC hd
      (fun _ _ => mem_univ _) continuousOn_const _ (fun _ _ => mem_univ _) _
    · intro t ht
      simpa only [jacobiField, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero,
        Prod.mk_zero_zero] using (hasDerivAt_const t (0 : ℝ × ℝ))
    · change (matchedNewtonRay (params := params) w eta theta r0,
        deriv (matchedNewtonRay (params := params) w eta theta) r0) = (0, 0)
      exact Prod.ext hz0 hd0
  exact congrArg Prod.fst (heq hrmem)

theorem original_matchedNewtonRay_zero_of_center_zero {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 = 0) :
    ∀ r : ℝ, matchedNewtonRay (params := params) w eta theta r = 0 := by
  let R : ℝ := w.supportRadius
  let Z : ℝ → ℝ := matchedNewtonRay (params := params) w eta theta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hZC : Continuous Z := original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  obtain ⟨rSmall, hSmallPos, hSmallR, hSmall⟩ :=
    original_matchedNewtonRay_zero_near_center w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  let s0 : ℝ := rSmall / 2
  have hs0 : 0 < s0 := half_pos hSmallPos
  have hs0Small : s0 < rSmall := by dsimp only [s0]; linarith
  have hs0R : s0 < R := hs0Small.trans hSmallR
  have hz0 : Z s0 = 0 := hSmall s0 ⟨hs0.le, hs0Small.le⟩
  have hNearEq : Z =ᶠ[𝓝 s0] (fun _ : ℝ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show s0 ∈ Ioo (0 : ℝ) rSmall from ⟨hs0, hs0Small⟩)]
      with s hs
    exact hSmall s ⟨hs.1.le, hs.2.le⟩
  have hD : HasDerivAt Z 0 s0 := by
    have hRaw := (hasDerivAt_const s0 (0 : ℝ)).congr_of_eventuallyEq hNearEq
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hRaw.hasFDerivAt.isLittleOTVS
  have hd0 : deriv Z s0 = 0 := hD.deriv
  have hInner : ∀ r ∈ Ioo (0 : ℝ) R, Z r = 0 :=
    original_matchedNewtonRay_zero_of_inner_cauchy_zero w hu hp hN ha hEta hRad theta hZero
      hKernel hs0 hs0R hz0 hd0
  have hLeft : Tendsto Z (𝓝[<] R) (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[<] R) (𝓝 0)).congr'
    have hPos : ∀ᶠ s : ℝ in 𝓝[<] R, s ∈ Ioi (0 : ℝ) :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (isOpen_Ioi.mem_nhds (show R ∈ Ioi (0 : ℝ) from hR))
    filter_upwards [hPos, self_mem_nhdsWithin] with s hs0 hsR
    exact (hInner s ⟨mem_Ioi.mp hs0, mem_Iio.mp hsR⟩).symm
  have hZR : Z R = 0 := tendsto_nhds_unique
    (hZC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hLeft
  have hNonneg : ∀ r : ℝ, 0 ≤ r → Z r = 0 := by
    intro r hr
    by_cases hi : r < R
    · rcases eq_or_lt_of_le hr with hz | hp0
      · simpa only [← hz] using hCenter
      · exact hInner r ⟨hp0, hi⟩
    · have hExt : Z r = Z R * (R / r) ^ ((params.N : ℝ) - 2) :=
        original_matchedNewtonRay_exterior w hu hp hN ha hEta hRad theta (le_of_not_gt hi)
      simpa only [hZR, zero_mul] using hExt
  -- Inline access adaptation of Origin3's exact private evenness value proof.
  -- The complete provider header/body/prelude/hash is bound in the prebody map.
  have hEven : ∀ r : ℝ, Z (-r) = Z r := by
    intro r
    change originalEulerianPotentialJet (params := params) w eta theta.1 ((-r) • theta.1) =
      originalEulerianPotentialJet (params := params) w eta theta.1 (r • theta.1)
    rw [original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta ((-r) • theta.1),
      original_eulerian_eq_matchedNewtonRay w hu hp hN ha hEta hRad theta (r • theta.1)]
    simp only [norm_smul, Real.norm_eq_abs, abs_neg]
  intro r
  rcases le_total (0 : ℝ) r with hr | hr
  · exact hNonneg r hr
  · exact (hEven r).symm.trans (hNonneg (-r) (neg_nonneg.mpr hr))

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff NNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.NewtonRepresentation TfcTf000.NewtonDifferentiation TfcTf000.NewtonInterior
open TfcTf000.NewtonCompact TfcTf000.NewtonReaction TfcTf000.NewtonCenterSecond TfcTf000.NewtonRadial
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonInverseEquation TfcTf000.NewtonInverseEndpoint
open TfcTf000.NewtonPrimitive TfcTf000.NewtonLevelPohozaev
open TfcTf000.NewtonKernelInverse TfcTf000.NewtonKernelPohozaev

def normalizedMatchedNewtonRay {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  matchedNewtonRay (params := params) w eta theta r /
    matchedNewtonRay (params := params) w eta theta 0

def normalizedMatchedNewtonInnerDerivative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (r : ℝ) : ℝ :=
  matchedNewtonFirstDerivative (params := params) w eta theta r /
    matchedNewtonRay (params := params) w eta theta 0

def matchedInverseVariation {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) (t : ℝ) : ℝ :=
  inverseVariation params u theta
    (normalizedMatchedNewtonRay (params := params) w eta theta) t

def matchedInverseVariationSlope {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  inverseJacobiSlope (params.N : ℝ) (inverseRadius params u theta)
    (inverseSpeed params u theta) (sourceReaction params)
    (fun t => normalizedMatchedNewtonRay (params := params) w eta theta
      (inverseRadius params u theta t))
    (fun t => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta
      (inverseRadius params u theta t))

def matchedInverseVariationPohozaev {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (eta : Profile params.N)
    (theta : UnitSphere params.N) : ℝ → ℝ :=
  levelJacobiPohozaev (inverseRadius params u theta) (inverseSpeed params u theta)
    (sourcePrimitive params) (matchedInverseVariation (params := params) w eta theta)
    (matchedInverseVariationSlope (params := params) w eta theta)

theorem original_normalizedMatchedNewtonRay_data {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    Continuous (normalizedMatchedNewtonRay (params := params) w eta theta) ∧
      ContDiffOn ℝ 2 (normalizedMatchedNewtonRay (params := params) w eta theta)
        (Ioo (-w.supportRadius) w.supportRadius) ∧
      normalizedMatchedNewtonRay (params := params) w eta theta 0 = 1 ∧
      HasDerivAt (normalizedMatchedNewtonRay (params := params) w eta theta) 0 0 ∧
      HasDerivAt (deriv (normalizedMatchedNewtonRay (params := params) w eta theta))
        (-matchedJacobiCoefficient (params := params) w theta 0 / (params.N : ℝ)) 0 := by
  let c : ℝ := matchedNewtonRay (params := params) w eta theta 0
  have hc : c ≠ 0 := hCenter
  have hContinuous := original_matchedNewtonRay_continuous w hu hp hN ha hEta theta
  have hOrigin := original_matchedNewtonRay_regular_origin
    w hu hp hN ha hEta hRad theta hZero hKernel
  have hZeroRaw := original_matchedNewtonRay_hasDerivAt_zero
    w hu hp hN ha hEta hRad theta hZero
  have hZeroNormalized : HasDerivAt
      (normalizedMatchedNewtonRay (params := params) w eta theta) 0 0 := by
    have hRaw := hZeroRaw.div_const c
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hRaw.congr_deriv (show (0 : ℝ) / c = 0 by simp only [zero_div])).hasFDerivAt.isLittleOTVS.congr_left
      fun s => by
        simp only [normalizedMatchedNewtonRay, c,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hDerivativeIdentity :
      deriv (normalizedMatchedNewtonRay (params := params) w eta theta) =
        fun r : ℝ => deriv (matchedNewtonRay (params := params) w eta theta) r / c := by
    funext r
    exact deriv_div_const (c := matchedNewtonRay (params := params) w eta theta) (d := c)
  have hCoefficient :
      (-(matchedJacobiCoefficient (params := params) w theta 0 * c) / (params.N : ℝ)) / c =
        -matchedJacobiCoefficient (params := params) w theta 0 / (params.N : ℝ) := by
    field_simp [hc]
    <;> ring
  have hSecond : HasDerivAt
      (deriv (normalizedMatchedNewtonRay (params := params) w eta theta))
      (-matchedJacobiCoefficient (params := params) w theta 0 / (params.N : ℝ)) 0 := by
    rw [hDerivativeIdentity, hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS
      ((hOrigin.2.div_const c).congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS
  refine ⟨?_, ?_, ?_, hZeroNormalized, hSecond⟩
  · change Continuous (fun r : ℝ => matchedNewtonRay (params := params) w eta theta r / c)
    exact hContinuous.div_const c
  · change ContDiffOn ℝ 2
      (fun r : ℝ => matchedNewtonRay (params := params) w eta theta r / c)
      (Ioo (-w.supportRadius) w.supportRadius)
    exact hOrigin.1.div_const c
  · exact div_self hc

theorem original_normalizedMatchedNewtonInnerDerivative_data {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    ContinuousOn (normalizedMatchedNewtonInnerDerivative (params := params) w eta theta)
      (Icc 0 w.supportRadius) ∧
      (∀ r ∈ Ioo (0 : ℝ) w.supportRadius,
        normalizedMatchedNewtonInnerDerivative (params := params) w eta theta r =
          deriv (normalizedMatchedNewtonRay (params := params) w eta theta) r) ∧
      normalizedMatchedNewtonInnerDerivative (params := params) w eta theta w.supportRadius =
        matchedNewtonInnerTrace (params := params) w eta theta /
          matchedNewtonRay (params := params) w eta theta 0 ∧
      HasDerivWithinAt (normalizedMatchedNewtonRay (params := params) w eta theta)
        (normalizedMatchedNewtonInnerDerivative (params := params) w eta theta w.supportRadius)
        (Iic w.supportRadius) w.supportRadius := by
  let R : ℝ := w.supportRadius
  let c : ℝ := matchedNewtonRay (params := params) w eta theta 0
  let d : ℝ := profileRadiusLogJet params.N params.alpha params.p
    (interiorProfile (params := params) w) eta theta.1
  let V : ℝ → ℝ := fun r => potential params u (r • theta.1)
  let P : ℝ → ℝ := perturbationNewtonRay (params := params) w eta theta
  let G : ℝ → ℝ := trialDensity params.p params.q
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hc : c ≠ 0 := hCenter
  have hTheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  -- Exact private access adaptation of the accepted Origin3 value argument.
  -- Only a local wrapper, indentation and the evenProfile qualification change.
  have hPeq : perturbationNewtonRay (params := params) w eta theta =
      TfcTf000.NewtonKernelSpaces.evenProfile
        (perturbationNewtonRay (params := params) w eta theta) := by
    have hTheta : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    funext r
    by_cases hr : r = 0
    · subst r
      simp only [TfcTf000.NewtonKernelSpaces.evenProfile, abs_zero]
    · have hn : ‖r • theta.1‖ = |r| := by
        simp only [norm_smul, Real.norm_eq_abs, hTheta, mul_one]
      have hnAbs : ‖|r| • theta.1‖ = |r| := by
        simp only [norm_smul, Real.norm_eq_abs, abs_abs, hTheta, mul_one]
      have hx : r • theta.1 ≠ 0 := by
        intro hx
        have hz := congrArg norm hx
        rw [hn, norm_zero] at hz
        exact hr (abs_eq_zero.mp hz)
      have hxAbs : |r| • theta.1 ≠ 0 := by
        intro hx
        have hz := congrArg norm hx
        rw [hnAbs, norm_zero] at hz
        exact hr (abs_eq_zero.mp hz)
      change TfcTf000.SmallSetInteraction.densityPotential params.N 2 (perturbationDensity (params := params) w eta)
          (r • theta.1) =
        TfcTf000.SmallSetInteraction.densityPotential params.N 2 (perturbationDensity (params := params) w eta)
          (|r| • theta.1)
      calc
        _ = radialPotential params.N
            (radialPerturbationDensity (params := params) w eta theta) ‖r • theta.1‖ :=
          (original_directionKernel_eq_densityPotential w hu hp hN hEta (r • theta.1)).symm.trans
            (original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hx)
        _ = radialPotential params.N
            (radialPerturbationDensity (params := params) w eta theta) ‖|r| • theta.1‖ := by
          rw [hn, hnAbs]
        _ = _ := (original_directionKernel_eq_radialPotential w hu hp hN hEta hRad theta hxAbs).symm.trans
          (original_directionKernel_eq_densityPotential w hu hp hN hEta (|r| • theta.1))
  have hPData := original_perturbationNewtonRay_even_contDiffTwo
    w hu hp hN hEta hRad theta hZero
  rw [← hPeq] at hPData
  have hPP : Continuous (deriv P) :=
    hPData.1.continuous_deriv (by norm_num)
  have hV : Continuous V :=
    (hu.isSolution.potential_continuous hu.isAdmissible).comp
      (continuous_id.smul continuous_const)
  have hVp : ContinuousOn (deriv V) (Icc 0 R) := by
    intro r hr
    have hAt : ContinuousAt (deriv V) r := by
      by_cases hz : r = 0
      · subst r
        exact (ground_hasDerivAt_deriv_center_reaction hu hN ha w theta).continuousAt
      · exact solution_potential_deriv_continuousAt hu.isSolution hu.isAdmissible
          hN ha w theta (lt_of_le_of_ne hr.1 (Ne.symm hz))
    exact hAt.continuousWithinAt
  have hGV : ContinuousOn (fun r : ℝ => G (V r)) (Icc 0 R) := by
    intro r hr
    have hx : ‖r • theta.1‖ ≤ w.supportRadius := by
      simpa only [norm_smul, Real.norm_eq_abs, hTheta, mul_one,
        abs_of_nonneg hr.1] using hr.2
    have hLevel := ground_potential_ge_level_closed w hu hp hx
    have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le hLevel
    exact ((trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut).continuousAt.comp
      (f := V) (hV.continuousAt)).continuousWithinAt
  have hInnerContinuous : ContinuousOn
      (normalizedMatchedNewtonInnerDerivative (params := params) w eta theta) (Icc 0 R) := by
    change ContinuousOn (fun r : ℝ =>
      ((params.N : ℝ) * d * deriv V r +
        params.p * (jumpValue params.p params.q) ^ params.p * R * deriv P (r / R) +
        d * r * G (V r)) / c) (Icc 0 R)
    exact (((hVp.const_mul ((params.N : ℝ) * d)).add
      ((hPP.comp (continuous_id.div_const R)).continuousOn.const_mul
        (params.p * (jumpValue params.p params.q) ^ params.p * R))).add
      ((continuous_const.mul continuous_id).continuousOn.mul hGV)).div_const c
  have hInterior : ∀ r ∈ Ioo (0 : ℝ) R,
      normalizedMatchedNewtonInnerDerivative (params := params) w eta theta r =
        deriv (normalizedMatchedNewtonRay (params := params) w eta theta) r := by
    intro r hr
    have hRaw := original_matchedNewtonRay_hasDerivAt_interior
      w hu hp hN ha hEta hRad theta hr.1 hr.2
    change matchedNewtonFirstDerivative (params := params) w eta theta r / c =
      deriv (fun s : ℝ => matchedNewtonRay (params := params) w eta theta s / c) r
    rw [deriv_div_const, hRaw.deriv]
  have hBeta : compactLevel params = jumpLevel params.p params.q := by
    simp only [compactLevel, if_neg (ne_of_gt hp), jumpLevel]
  have hVR : V R = jumpLevel params.p params.q := by
    exact (ground_compact_boundary hu w hp.le theta).2.trans hBeta
  have hGLevel : G (jumpLevel params.p params.q) = (jumpValue params.p params.q) ^ params.p := by
    have hInv := trialInverse_eq_jumpInverse hp hu.isAdmissible.q_gt_p (le_refl (jumpLevel params.p params.q))
    have hLeft := branchInverse_left
      (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p)
      (le_refl (jumpValue params.p params.q))
    change (trialInverse params.p params.q (jumpLevel params.p params.q)) ^ params.p = _
    rw [hInv]
    exact congrArg (fun s : ℝ => s ^ params.p) hLeft
  have hValue : matchedNewtonFirstDerivative (params := params) w eta theta R =
      matchedNewtonInnerTrace (params := params) w eta theta := by
    change (params.N : ℝ) * d * deriv V R +
        params.p * (jumpValue params.p params.q) ^ params.p * R * deriv P (R / R) +
        d * R * G (V R) =
      d * deriv V R + params.p * (jumpValue params.p params.q) ^ params.p * R * deriv P 1 -
        d * R * (-((params.N : ℝ) - 1) / R * deriv V R -
          (jumpValue params.p params.q) ^ params.p)
    rw [div_self hR.ne', hVR, hGLevel]
    field_simp [hR.ne']
    <;> ring
  have hEndpoint : normalizedMatchedNewtonInnerDerivative (params := params) w eta theta R =
      matchedNewtonInnerTrace (params := params) w eta theta / c := by
    exact congrArg (fun s : ℝ => s / c) hValue
  have hWithinRaw := (original_matchedNewtonRay_hasDerivWithinAt_left
    w hu hp hN ha hEta hRad theta).div_const c
  have hWithin : HasDerivWithinAt
      (normalizedMatchedNewtonRay (params := params) w eta theta)
      (normalizedMatchedNewtonInnerDerivative (params := params) w eta theta R) (Iic R) R := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_isLittleOTVS
    exact (hWithinRaw.congr_deriv hEndpoint.symm).hasFDerivWithinAt.isLittleOTVS.congr_left
      fun s => by
        simp only [normalizedMatchedNewtonRay, c, R,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact ⟨hInnerContinuous, hInterior, hEndpoint, hWithin⟩

theorem original_matchedInverseVariation_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0)
    {t : ℝ} (ht : compactLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (matchedInverseVariation (params := params) w eta theta)
      (matchedInverseVariationSlope (params := params) w eta theta t) t := by
  let r : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let c : ℝ := matchedNewtonRay (params := params) w eta theta 0
  let Z : ℝ → ℝ := fun s => normalizedMatchedNewtonRay (params := params) w eta theta (r s)
  let D : ℝ → ℝ := fun s => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta (r s)
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have htSource : sourceLevel params < t := by rw [hLevel]; exact ht
  have ht0 := (ground_compact_level_pos hu w hp.le theta).trans ht
  have hr : 0 < r t := ground_inverseRadius_pos hu w theta ht0 htA
  have hi : r t < w.supportRadius := ground_inverseRadius_lt_support hu hN ha w hp.le theta ht htA
  have hW0 : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 htA).ne'
  have hR : HasDerivAt r (-1 / W t) t := ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA
  have hW : HasDerivAt W (((params.N : ℝ) - 1) / r t - sourceReaction params t / W t) t :=
    ground_inverseSpeed_hasDerivAt hu hN ha w theta htSource htA
  have hOuterRaw := (original_matchedNewtonRay_hasDerivAt_interior
    w hu hp hN ha hEta hRad theta hr hi).div_const c
  have hOuter : HasDerivAt (normalizedMatchedNewtonRay (params := params) w eta theta) (D t) (r t) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hOuterRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [normalizedMatchedNewtonRay, normalizedMatchedNewtonInnerDerivative, c, D,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hComp := hOuter.comp (h := r) t hR
  have hCoefficient : D t * (-1 / W t) = -D t / W t := by ring
  have hZ : HasDerivAt Z (-D t / W t) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hComp.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [Z, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hRaw := quotient_variation_hasDerivAt (n := (params.N : ℝ))
    (R := r) (W := W) (F := sourceReaction params) (Z := Z) (D := D) hW0 hW hZ
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
    simp only [matchedInverseVariation, inverseVariation, matchedInverseVariationSlope,
      Z, D, r, W, Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem original_matchedInverseVariationSlope_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0)
    {t : ℝ} (ht : compactLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (matchedInverseVariationSlope (params := params) w eta theta)
      ((-2 * ((params.N : ℝ) - 1) /
          (inverseRadius params u theta t * inverseSpeed params u theta t) +
        3 * sourceReaction params t / (inverseSpeed params u theta t) ^ 2) *
          matchedInverseVariationSlope (params := params) w eta theta t -
        ((params.N : ℝ) - 1) * matchedInverseVariation (params := params) w eta theta t /
          ((inverseRadius params u theta t) ^ 2 * (inverseSpeed params u theta t) ^ 2)) t := by
  let r : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let F : ℝ → ℝ := sourceReaction params
  let c : ℝ := matchedNewtonRay (params := params) w eta theta 0
  let Z : ℝ → ℝ := fun s => normalizedMatchedNewtonRay (params := params) w eta theta (r s)
  let D : ℝ → ℝ := fun s => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta (r s)
  have hc : c ≠ 0 := hCenter
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have htSource : sourceLevel params < t := by rw [hLevel]; exact ht
  have hBeta : compactLevel params = jumpLevel params.p params.q := by
    simp only [compactLevel, if_neg (ne_of_gt hp), jumpLevel]
  have ht0 := (ground_compact_level_pos hu w hp.le theta).trans ht
  have hr : 0 < r t := ground_inverseRadius_pos hu w theta ht0 htA
  have hi : r t < w.supportRadius := ground_inverseRadius_lt_support hu hN ha w hp.le theta ht htA
  have hW0 : W t ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 htA).ne'
  have hR : HasDerivAt r (-1 / W t) t := ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA
  have hW : HasDerivAt W (((params.N : ℝ) - 1) / r t - F t / W t) t :=
    ground_inverseSpeed_hasDerivAt hu hN ha w theta htSource htA
  have hFG : ∀ s : ℝ, compactLevel params ≤ s → F s = trialDensity params.p params.q s := by
    intro s hs
    have hInv := trialInverse_eq_jumpInverse hp hu.isAdmissible.q_gt_p (hBeta ▸ hs)
    simp only [F, sourceReaction, if_neg (not_lt.mpr hp.le), if_neg (ne_of_gt hp),
      trialDensity, branchDensity]
    exact congrArg (fun a : ℝ => a ^ params.p) hInv.symm
  have hFEq : F =ᶠ[𝓝 t] trialDensity params.p params.q := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hFG s hs.le
  have hRight : rayPotential params u theta (r t) = t :=
    (ground_inverseRadius_mem_and_right hu w theta ht0 htA.le).2
  have hA : matchedJacobiCoefficient (params := params) w theta (r t) = deriv F t := by
    change deriv (trialDensity params.p params.q) (rayPotential params u theta (r t)) = deriv F t
    rw [hRight]
    exact hFEq.deriv_eq.symm
  have hF : HasDerivAt F (deriv F t) t := by
    have hRaw := (sourceReaction_contDiffAt hu.isAdmissible htSource).differentiableAt
      (by simp) |>.hasDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    exact HasFDerivAt.of_isLittleOTVS hRaw.hasFDerivAt.isLittleOTVS
  have hOuterRaw := (original_matchedNewtonRay_hasDerivAt_interior
    w hu hp hN ha hEta hRad theta hr hi).div_const c
  have hOuter : HasDerivAt (normalizedMatchedNewtonRay (params := params) w eta theta) (D t) (r t) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact hOuterRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [normalizedMatchedNewtonRay, normalizedMatchedNewtonInnerDerivative, c, D,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hZComp := hOuter.comp (h := r) t hR
  have hZ : HasDerivAt Z (-D t / W t) t := by
    have hCoefficient : D t * (-1 / W t) = -D t / W t := by ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hZComp.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [Z, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hDRaw := (original_matchedNewtonFirstDerivative_hasDerivAt
    w hu hp hN ha hEta hRad theta hZero hKernel hr hi).div_const c
  have hDCoefficient :
      (-((params.N : ℝ) - 1) / r t * matchedNewtonFirstDerivative (params := params) w eta theta (r t) -
        matchedJacobiCoefficient (params := params) w theta (r t) * matchedNewtonRay (params := params) w eta theta (r t)) / c =
      -((params.N : ℝ) - 1) / r t * D t - deriv F t * Z t := by
    rw [hA]
    simp only [D, Z, normalizedMatchedNewtonInnerDerivative, normalizedMatchedNewtonRay]
    field_simp [hc, hr.ne']
    <;> ring
  have hDOuter : HasDerivAt (normalizedMatchedNewtonInnerDerivative (params := params) w eta theta)
      (-((params.N : ℝ) - 1) / r t * D t - deriv F t * Z t) (r t) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hDRaw.congr_deriv hDCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [normalizedMatchedNewtonInnerDerivative, c,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hDComp := hDOuter.comp (h := r) t hR
  have hD : HasDerivAt D
      ((((params.N : ℝ) - 1) / r t * D t + deriv F t * Z t) / W t) t := by
    have hCoefficient :
        (-((params.N : ℝ) - 1) / r t * D t - deriv F t * Z t) * (-1 / W t) =
          (((params.N : ℝ) - 1) / r t * D t + deriv F t * Z t) / W t := by ring
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hDComp.congr_deriv hCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
        simp only [D, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hRaw := inverseJacobiSlope_hasDerivAt (n := (params.N : ℝ)) (Fp := deriv F t)
    (R := r) (W := W) (F := F) (Z := Z) (D := D) hr.ne' hW0 hR hW hF hZ hD
  rw [hasDerivAt_iff_hasFDerivAt]
  apply HasFDerivAt.of_isLittleOTVS
  exact hRaw.hasFDerivAt.isLittleOTVS.congr_left fun s => by
    simp only [matchedInverseVariationSlope, matchedInverseVariation, inverseVariation,
      Z, D, r, W, F, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem original_matchedInverseVariationPohozaev_hasDerivAt {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0)
    {t : ℝ} (ht : compactLevel params < t) (htA : t < potential params u 0) :
    HasDerivAt (matchedInverseVariationPohozaev (params := params) w eta theta)
      (sourceReaction params t / (inverseSpeed params u theta t) ^ 2 *
          matchedInverseVariationPohozaev (params := params) w eta theta t -
        2 * sourceReaction params t * actualInverseY params u theta t /
          inverseSpeed params u theta t *
          matchedInverseVariationSlope (params := params) w eta theta t) t := by
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have htSource : sourceLevel params < t := by rw [hLevel]; exact ht
  have ht0 := (ground_compact_level_pos hu w hp.le theta).trans ht
  have hR0 := (ground_inverseRadius_pos hu w theta ht0 htA).ne'
  have hW0 := (ground_inverseSpeed_pos hu hN ha w theta ht0 htA).ne'
  have hR := ground_inverseRadius_hasDerivAt hu hN ha w theta ht0 htA
  have hW := ground_inverseSpeed_hasDerivAt hu hN ha w theta htSource htA
  have hH := sourcePrimitive_hasDerivAt hu.isAdmissible htSource
  have hh := original_matchedInverseVariation_hasDerivAt
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter ht htA
  have hS := original_matchedInverseVariationSlope_hasDerivAt
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter ht htA
  have hF0 := (sourceReaction_pos hu.isAdmissible htSource).ne'
  have hHK : sourcePrimitive params t = sourceReaction params t * sourceRatio params t := by
    simp only [sourceRatio]
    field_simp [hF0]
  have hRaw := levelJacobiPohozaev_hasDerivAt (n := (params.N : ℝ))
    (R := inverseRadius params u theta) (W := inverseSpeed params u theta)
    (F := sourceReaction params) (H := sourcePrimitive params) (K := sourceRatio params)
    (h := matchedInverseVariation (params := params) w eta theta)
    (S := matchedInverseVariationSlope (params := params) w eta theta)
    hR0 hW0 hR hW hH hh hS hHK
  rw [hasDerivAt_iff_hasFDerivAt]
  exact HasFDerivAt.of_isLittleOTVS hRaw.hasFDerivAt.isLittleOTVS

theorem original_matchedInverseVariation_continuousOn_compact {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0)
    {b : ℝ} (hb : compactLevel params ≤ b) (hbA : b < potential params u 0) :
    ContinuousOn (matchedInverseVariation (params := params) w eta theta)
      (Icc (compactLevel params) b) ∧
      ContinuousOn (matchedInverseVariationSlope (params := params) w eta theta)
        (Icc (compactLevel params) b) ∧
      ContinuousOn (matchedInverseVariationPohozaev (params := params) w eta theta)
        (Icc (compactLevel params) b) := by
  let r : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let Z : ℝ → ℝ := fun s => normalizedMatchedNewtonRay (params := params) w eta theta (r s)
  let D : ℝ → ℝ := fun s => normalizedMatchedNewtonInnerDerivative (params := params) w eta theta (r s)
  let F : ℝ → ℝ := sourceReaction params
  let H : ℝ → ℝ := sourcePrimitive params
  let S : Set ℝ := Icc (compactLevel params) b
  have hBeta0 := ground_compact_level_pos hu w hp.le theta
  have hLevel : sourceLevel params = compactLevel params := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le)]
  have hBeta : compactLevel params = jumpLevel params.p params.q := by
    simp only [compactLevel, if_neg (ne_of_gt hp), jumpLevel]
  have hState := ground_inverseState_continuousOn hu hN ha w hp.le theta hbA
  have hR : ContinuousOn r S := hState.fst
  have hR0 : ∀ s ∈ S, r s ≠ 0 := by
    intro s hs
    exact (ground_inverseRadius_pos hu w theta (hBeta0.trans_le hs.1) (hs.2.trans_lt hbA)).ne'
  have hW0 : ∀ s ∈ S, W s ≠ 0 := by
    intro s hs
    exact (ground_inverseSpeed_pos hu hN ha w theta (hBeta0.trans_le hs.1) (hs.2.trans_lt hbA)).ne'
  have hW : ContinuousOn W S := by
    intro s hs
    exact (ground_inverseSpeed_continuousAt hu hN ha w theta
      (hBeta0.trans_le hs.1) (hs.2.trans_lt hbA)).continuousWithinAt
  have hMap : MapsTo r S (Icc (0 : ℝ) w.supportRadius) := by
    intro s hs
    have hsA := hs.2.trans_lt hbA
    have hs0 := hBeta0.trans_le hs.1
    refine ⟨(ground_inverseRadius_pos hu w theta hs0 hsA).le, ?_⟩
    by_cases he : s = compactLevel params
    · subst s
      exact (ground_inverseRadius_compact_boundary hu hN ha w hp.le theta).le
    · exact (ground_inverseRadius_lt_support hu hN ha w hp.le theta
        (lt_of_le_of_ne hs.1 (Ne.symm he)) hsA).le
  have hZ : ContinuousOn Z S :=
    (original_normalizedMatchedNewtonRay_data
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter).1.continuousOn.comp hR
      (mapsTo_univ r S)
  have hD : ContinuousOn D S :=
    (original_normalizedMatchedNewtonInnerDerivative_data
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter).1.comp hR hMap
  have hF : ContinuousOn F S := by
    have hG : ContinuousOn (trialDensity params.p params.q) S := by
      intro s hs
      have hCut := (trialCutoff_lt_beta hp hu.isAdmissible.q_gt_p).trans_le
        (hBeta ▸ hs.1)
      exact (trialDensity_contDiffAt hp hu.isAdmissible.q_gt_p hCut).continuousAt.continuousWithinAt
    apply hG.congr
    intro s hs
    have hInv := trialInverse_eq_jumpInverse hp hu.isAdmissible.q_gt_p (hBeta ▸ hs.1)
    simp only [F, sourceReaction, if_neg (not_lt.mpr hp.le), if_neg (ne_of_gt hp),
      trialDensity, branchDensity]
    exact congrArg (fun a : ℝ => a ^ params.p) hInv.symm
  have hH : ContinuousOn H S :=
    (sourcePrimitive_continuousOn hu.isAdmissible).mono (by
      intro s hs
      change sourceLevel params ≤ s
      rw [hLevel]
      exact hs.1)
  have hh : ContinuousOn (matchedInverseVariation (params := params) w eta theta) S := by
    change ContinuousOn (fun s : ℝ => Z s / W s) S
    exact hZ.div hW hW0
  have hA : ContinuousOn (fun s : ℝ => ((params.N : ℝ) - 1) / r s - F s / W s) S :=
    ((continuousOn_const.div hR hR0).sub (hF.div hW hW0))
  have hSlope : ContinuousOn (matchedInverseVariationSlope (params := params) w eta theta) S := by
    change ContinuousOn (fun s : ℝ => -(D s + Z s *
      (((params.N : ℝ) - 1) / r s - F s / W s)) / (W s) ^ 2) S
    exact (hD.add (hZ.mul hA)).neg.div (hW.pow 2) (fun s hs => pow_ne_zero 2 (hW0 s hs))
  have hT : ContinuousOn (matchedInverseVariationPohozaev (params := params) w eta theta) S := by
    change ContinuousOn (fun s : ℝ =>
      matchedInverseVariation (params := params) w eta theta s * (W s / 2 + H s / W s) +
        r s * ((W s) ^ 2 / 2 - H s) *
          matchedInverseVariationSlope (params := params) w eta theta s) S
    exact (hh.mul ((hW.div_const 2).add (hH.div hW hW0))).add
      ((hR.mul (((hW.pow 2).div_const 2).sub hH)).mul hSlope)
  exact ⟨hh, hSlope, hT⟩

private theorem original_inverseSpeed_hasDerivWithinAt_compact
    {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) (theta : UnitSphere params.N) :
    HasDerivWithinAt (inverseSpeed params u theta)
      (((params.N : ℝ) - 1) / w.supportRadius -
        sourceReaction params (compactLevel params) /
          inverseSpeed params u theta (compactLevel params))
      (Ici (compactLevel params)) (compactLevel params) := by
  let beta : ℝ := compactLevel params
  let R : ℝ := w.supportRadius
  let r : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let b : ℝ := (beta + potential params u 0) / 2
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hBetaA : beta < potential params u 0 := ground_compact_center_gt_level hu hN ha w hp.le theta
  have hB : beta < b := by dsimp only [b]; linarith
  have hBA : b < potential params u 0 := by dsimp only [b]; linarith
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hRadius : r beta = R := ground_inverseRadius_compact_boundary hu hN ha w hp.le theta
  have hW0 : W beta ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta hBeta hBetaA).ne'
  have hRp : deriv r beta = -1 / W beta :=
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hBeta hBetaA).deriv
  have hRp0 : deriv r beta ≠ 0 := by rw [hRp]; exact div_ne_zero (by norm_num) hW0
  have hSecond := ground_inverseRadius_hasDerivWithinAt_deriv_boundary hu hN ha w hp.le theta
  have hRaw := (hSecond.inv hRp0).neg
  have hCoefficient :
      -(-(((params.N : ℝ) - 1) / r beta * (deriv r beta) ^ 2 +
          sourceReaction params beta * (deriv r beta) ^ 3) / (deriv r beta) ^ 2) =
        ((params.N : ℝ) - 1) / R - sourceReaction params beta / W beta := by
    rw [hRadius, hRp]
    field_simp [hR.ne', hW0]
    <;> ring
  have hEq : W =ᶠ[𝓝[Ici beta] beta] (fun s : ℝ => -(deriv r s)⁻¹) := by
    filter_upwards [Icc_mem_nhdsGE hB] with s hs
    have hs0 := hBeta.trans_le hs.1
    have hsA := hs.2.trans_lt hBA
    have hDs := (ground_inverseRadius_hasDerivAt hu hN ha w theta hs0 hsA).deriv
    have hWs := (ground_inverseSpeed_pos hu hN ha w theta hs0 hsA).ne'
    change inverseSpeed params u theta s = -(deriv r s)⁻¹
    rw [hDs]
    field_simp [hWs]
  have hTransport := (hRaw.congr_deriv hCoefficient).congr_of_eventuallyEq_of_mem hEq
    (show beta ∈ Ici beta from (by change beta ≤ beta; exact le_rfl))
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.of_isLittleOTVS hTransport.hasFDerivWithinAt.isLittleOTVS

theorem original_matchedInverseVariation_hasDerivWithinAt_compact {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    HasDerivWithinAt (matchedInverseVariation (params := params) w eta theta)
      (matchedInverseVariationSlope (params := params) w eta theta (compactLevel params))
      (Ici (compactLevel params)) (compactLevel params) := by
  let beta : ℝ := compactLevel params
  let R : ℝ := w.supportRadius
  let r : ℝ → ℝ := inverseRadius params u theta
  let W : ℝ → ℝ := inverseSpeed params u theta
  let Z : ℝ → ℝ := normalizedMatchedNewtonRay (params := params) w eta theta
  let D : ℝ → ℝ := normalizedMatchedNewtonInnerDerivative (params := params) w eta theta
  let b : ℝ := (beta + potential params u 0) / 2
  let S : Set ℝ := Icc beta b
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hBetaA : beta < potential params u 0 := ground_compact_center_gt_level hu hN ha w hp.le theta
  have hB : beta < b := by dsimp only [b]; linarith
  have hBA : b < potential params u 0 := by dsimp only [b]; linarith
  have hRadius : r beta = R := ground_inverseRadius_compact_boundary hu hN ha w hp.le theta
  have hW0 : W beta ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta hBeta hBetaA).ne'
  have hMap : MapsTo r S (Iic R) := by
    intro s hs
    by_cases he : s = beta
    · subst s
      exact hRadius.le
    · exact (ground_inverseRadius_lt_support hu hN ha w hp.le theta
        (lt_of_le_of_ne hs.1 (Ne.symm he)) (hs.2.trans_lt hBA)).le
  have hZLeft : HasDerivWithinAt Z (D R) (Iic R) R :=
    (original_normalizedMatchedNewtonInnerDerivative_data
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter).2.2.2
  have hRWithin : HasDerivWithinAt r (-1 / W beta) S beta :=
    (ground_inverseRadius_hasDerivAt hu hN ha w theta hBeta hBetaA).hasDerivWithinAt
  have hZComp := hZLeft.comp_of_eq beta hRWithin hMap hRadius.symm
  have hWWithin : HasDerivWithinAt W
      (((params.N : ℝ) - 1) / R - sourceReaction params beta / W beta) S beta :=
    (original_inverseSpeed_hasDerivWithinAt_compact w hu hp hN ha theta).mono Icc_subset_Ici_self
  have hRaw := hZComp.div hWWithin hW0
  have hCoefficient :
      (D R * (-1 / W beta) * W beta -
        Z (r beta) * (((params.N : ℝ) - 1) / R - sourceReaction params beta / W beta)) /
          (W beta) ^ 2 = matchedInverseVariationSlope (params := params) w eta theta beta := by
    change _ = -(D (r beta) + Z (r beta) *
      (((params.N : ℝ) - 1) / r beta - sourceReaction params beta / W beta)) / (W beta) ^ 2
    rw [hRadius]
    field_simp [hW0]
    <;> ring
  have hLocal : HasDerivWithinAt (matchedInverseVariation (params := params) w eta theta)
      (matchedInverseVariationSlope (params := params) w eta theta beta) S beta := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
    apply HasFDerivWithinAt.of_isLittleOTVS
    exact (hRaw.congr_deriv hCoefficient).hasFDerivWithinAt.isLittleOTVS.congr_left fun s => by
      simp only [matchedInverseVariation, inverseVariation, Z, W, r, Pi.div_apply,
        Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact hLocal.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hB)

theorem original_matchedInverseVariationSlope_compact {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    matchedInverseVariationSlope (params := params) w eta theta (compactLevel params) =
      -matchedInverseVariation (params := params) w eta theta (compactLevel params) /
        (((params.N : ℝ) - 2) * compactLevel params) := by
  let beta : ℝ := compactLevel params
  let R : ℝ := w.supportRadius
  let c : ℝ := matchedNewtonRay (params := params) w eta theta 0
  let W : ℝ := inverseSpeed params u theta beta
  let ZR : ℝ := matchedNewtonRay (params := params) w eta theta R
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hBeta0 : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hBetaA : beta < potential params u 0 := ground_compact_center_gt_level hu hN ha w hp.le theta
  have hNReal : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hNm2 : (params.N : ℝ) - 2 ≠ 0 := by linarith
  have hc : c ≠ 0 := hCenter
  have hRadius : inverseRadius params u theta beta = R :=
    ground_inverseRadius_compact_boundary hu hN ha w hp.le theta
  have hW0 : W ≠ 0 := (ground_inverseSpeed_pos hu hN ha w theta hBeta0 hBetaA).ne'
  have hAtR : W = -deriv (fun s : ℝ => potential params u (s • theta.1)) R := by
    change -deriv (rayPotential params u theta) (inverseRadius params u theta beta) = _
    rw [hRadius]
    rfl
  have hFlux : W = ((params.N : ℝ) - 2) * beta / R := by
    rw [hAtR, ground_compact_boundary_flux hu hN ha w hp.le theta]
    ring
  have hBeta : beta = jumpLevel params.p params.q := by
    simp only [beta, compactLevel, if_neg (ne_of_gt hp), jumpLevel]
  have hFLevel : sourceReaction params beta = (jumpValue params.p params.q) ^ params.p := by
    have hLeft := branchInverse_left
      (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp hu.isAdmissible.q_gt_p)
      (le_refl (jumpValue params.p params.q))
    simp only [sourceReaction, if_neg (not_lt.mpr hp.le), if_neg (ne_of_gt hp), branchDensity]
    rw [hBeta]
    exact congrArg (fun s : ℝ => s ^ params.p) hLeft
  have hTheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hKernelPoint := hKernel (x := theta.1) (by
    simpa only [Metric.mem_closedBall, dist_zero_right, hTheta] using (le_refl (1 : ℝ)))
  have hJump := original_matchedNewtonRay_normal_jump w hu hp hN ha hEta theta hZero hKernelPoint
  -- The outer trace is identified only as a right-within derivative of the
  -- actual exterior formula. No full derivative of the matched ray at R.
  let exterior : ℝ → ℝ := fun s => ZR * (R / s) ^ ((params.N : ℝ) - 2)
  have hDivide := (hasDerivAt_const R R).div (hasDerivAt_id R) hR.ne'
  have hPower := hDivide.rpow_const
    (p := (params.N : ℝ) - 2) (Or.inl (by
      change R / R ≠ 0
      rw [div_self hR.ne']
      exact one_ne_zero))
  have hExteriorRaw := hPower.const_mul ZR
  have hExteriorCoefficient :
      ZR * ((0 * R - R * 1) / R ^ 2 * ((params.N : ℝ) - 2) *
        (R / R) ^ ((params.N : ℝ) - 2 - 1)) = -((params.N : ℝ) - 2) * ZR / R := by
    rw [div_self hR.ne', Real.one_rpow]
    field_simp [hR.ne']
    <;> ring
  have hExterior : HasDerivAt exterior (-((params.N : ℝ) - 2) * ZR / R) R := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply HasFDerivAt.of_isLittleOTVS
    exact (hExteriorRaw.congr_deriv hExteriorCoefficient).hasFDerivAt.isLittleOTVS.congr_left fun s => by
      simp only [exterior, Pi.div_apply, id_def,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hExteriorEq : ∀ s ∈ Ici R, matchedNewtonRay (params := params) w eta theta s = exterior s := by
    intro s hs
    exact original_matchedNewtonRay_exterior w hu hp hN ha hEta hRad theta hs
  have hMatchedExterior : HasDerivWithinAt (matchedNewtonRay (params := params) w eta theta)
      (-((params.N : ℝ) - 2) * ZR / R) (Ici R) R :=
    hExterior.hasDerivWithinAt.congr_of_mem hExteriorEq
      (show R ∈ Ici R from (by change R ≤ R; exact le_rfl))
  have hOuter := original_matchedNewtonRay_hasDerivWithinAt_right w hu hp hN ha hEta hRad theta
  have hOuterValue : matchedNewtonOuterTrace (params := params) w eta theta =
      -((params.N : ℝ) - 2) * ZR / R :=
    (hOuter.derivWithin (uniqueDiffWithinAt_Ici R)).symm.trans
      (hMatchedExterior.derivWithin (uniqueDiffWithinAt_Ici R))
  have hInnerValue : matchedNewtonInnerTrace (params := params) w eta theta =
      -((params.N : ℝ) - 2) * ZR / R + sourceReaction params beta * ZR / W := by
    have hj := hJump.2
    rw [hOuterValue, ← hAtR, ← hFLevel] at hj
    change _ - _ = -sourceReaction params beta * ZR / W at hj
    linear_combination -hj
  have hInnerEndpoint := (original_normalizedMatchedNewtonInnerDerivative_data
    w hu hp hN ha hEta hRad theta hZero hKernel hCenter).2.2.1
  change -(normalizedMatchedNewtonInnerDerivative (params := params) w eta theta
      (inverseRadius params u theta beta) +
    normalizedMatchedNewtonRay (params := params) w eta theta (inverseRadius params u theta beta) *
      (((params.N : ℝ) - 1) / inverseRadius params u theta beta - sourceReaction params beta / W)) /
        W ^ 2 = -(normalizedMatchedNewtonRay (params := params) w eta theta
          (inverseRadius params u theta beta) / W) / (((params.N : ℝ) - 2) * beta)
  rw [hRadius, hInnerEndpoint, hInnerValue]
  simp only [normalizedMatchedNewtonRay]
  rw [hFlux]
  field_simp [hc, hR.ne', hBeta0.ne', hNm2]
  <;> ring

theorem original_matchedInverseVariationPohozaev_compact {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    {eta : Profile params.N}
    (hEta : ContinuousOn eta (Metric.closedBall (0 : Space params.N) 1))
    (hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x‖ = ‖y‖ → eta x = eta y)
    (theta : UnitSphere params.N) (hZero : eta theta.1 = 0)
    (hKernel : EqOn eta (matchedProfileDerivative (params := params) w eta theta.1)
      (Metric.closedBall (0 : Space params.N) 1))
    (hCenter : matchedNewtonRay (params := params) w eta theta 0 ≠ 0) :
    matchedInverseVariationPohozaev (params := params) w eta theta (compactLevel params) = 0 := by
  let beta : ℝ := compactLevel params
  let R : ℝ := w.supportRadius
  let W : ℝ := inverseSpeed params u theta beta
  have hR : 0 < R := w.supportRadius_pos hu.isAdmissible hu.isSolution hp
  have hBeta : 0 < beta := ground_compact_level_pos hu w hp.le theta
  have hNReal : (3 : ℝ) ≤ (params.N : ℝ) := by exact_mod_cast hN
  have hNm2 : (params.N : ℝ) - 2 ≠ 0 := by linarith
  have hLevel : sourceLevel params = beta := by
    simp only [sourceLevel, if_neg (not_lt.mpr hp.le), beta]
  have hH : sourcePrimitive params beta = 0 := by
    rw [← hLevel]
    exact sourcePrimitive_at_sourceLevel hu.isAdmissible
  have hRadius : inverseRadius params u theta beta = R :=
    ground_inverseRadius_compact_boundary hu hN ha w hp.le theta
  have hW : W = ((params.N : ℝ) - 2) * beta / R := by
    change -deriv (rayPotential params u theta) (inverseRadius params u theta beta) = _
    rw [hRadius]
    change -deriv (fun s : ℝ => potential params u (s • theta.1)) R = _
    rw [ground_compact_boundary_flux hu hN ha w hp.le theta]
    ring
  have hS : matchedInverseVariationSlope (params := params) w eta theta beta =
      -matchedInverseVariation (params := params) w eta theta beta /
        (((params.N : ℝ) - 2) * beta) :=
    original_matchedInverseVariationSlope_compact
      w hu hp hN ha hEta hRad theta hZero hKernel hCenter
  change matchedInverseVariation (params := params) w eta theta beta *
      (W / 2 + sourcePrimitive params beta / W) +
    inverseRadius params u theta beta * (W ^ 2 / 2 - sourcePrimitive params beta) *
      matchedInverseVariationSlope (params := params) w eta theta beta = 0
  rw [hH, hRadius, hS, hW]
  simp only [zero_div, add_zero, sub_zero]
  field_simp [hR.ne', hBeta.ne', hNm2]
  <;> ring

end TfcTf000.Pgt2NearNewton
end
end
