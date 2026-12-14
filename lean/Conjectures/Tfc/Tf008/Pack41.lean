import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Conjectures.Tfc.Tf008.Pack09
import Conjectures.Tfc.Tf008.Pack27
import Conjectures.Tfc.Tf008.Pack32
import Conjectures.Tfc.Tf008.Pack40

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# The actual fixed Newton interaction on the original subsequence

F043 / TF008, first implication in all-ground-state-compactness (4.3).
The existing kernel/exponent theorem is applied on a smaller moment
interval to make its public closed bounds strict for the original p,q.
This auxiliary parameter tuple is only an exponent-choice input; it is
never used as a solution or ground-state family. Mixed Young integrability
and the quantitative bound are reused. No endpoint equality, nonzero
limit, varying-alpha interaction limit or all-ground capture is assumed.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonFixedInteraction

open TfcTf000.AlphaZero TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters
  TfcTf000.NearNewtonGroundMoments TfcTf000.NearNewtonInteraction

/-- Strict intermediate density powers follow by reusing the already
proved split-exponent package on a smaller moment interval. -/
theorem exists_strict_split_exponents {params : Parameters}
    (hp : params.IsAdmissible) :
    ∃ rn rf tn tf : ℝ,
      (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
        2 < params.p * rn ∧ params.p * rn < params.q ∧
        ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) ∧
      (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
        2 < params.p * rf ∧ params.p * rf < params.q ∧
        (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) := by
  let crit : ℝ := 2 * (params.N : ℝ) / ((params.N : ℝ) + params.alpha)
  obtain ⟨p', hp'lo, hp'p⟩ := exists_between hp.2.2.2.1
  have hp'0 : 0 < p' :=
    (div_pos hp.N_add_alpha_pos hp.N_pos_real).trans hp'lo
  have hchi : crit < params.q / params.p := by
    apply (lt_div_iff₀ hp.p_pos).2
    calc
      crit * params.p = 2 * (params.N : ℝ) * params.p /
          ((params.N : ℝ) + params.alpha) := by dsimp [crit]; ring
      _ < params.q := hp.2.2.2.2
  obtain ⟨b, hcb, hbq⟩ := exists_between hchi
  let aux : Parameters :=
    { N := params.N, alpha := params.alpha, p := p', q := p' * b }
  have haux : aux.IsAdmissible := by
    change 1 ≤ params.N ∧ 0 < params.alpha ∧ params.alpha < (params.N : ℝ) ∧
      ((params.N : ℝ) + params.alpha) / (params.N : ℝ) < p' ∧
      2 * (params.N : ℝ) * p' / ((params.N : ℝ) + params.alpha) < p' * b
    refine ⟨hp.1, hp.alpha_pos, hp.alpha_lt_N, hp'lo, ?_⟩
    calc
      _ = p' * crit := by dsimp [crit]; ring
      _ < p' * b := mul_lt_mul_of_pos_left hcb hp'0
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := haux.exists_split_exponents
  change (1 < rn ∧ rn < 2 ∧ 1 < tn ∧ 2 / rn + 1 / tn = 2 ∧
      2 ≤ p' * rn ∧ p' * rn ≤ p' * b ∧
      ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ)) at hn
  change (1 < rf ∧ rf < 2 ∧ 1 < tf ∧ 2 / rf + 1 / tf = 2 ∧
      2 ≤ p' * rf ∧ p' * rf ≤ p' * b ∧
      (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf) at hf
  have hstrict (r : ℝ) (hr : 1 < r) (hlo : 2 ≤ p' * r)
      (hhi : p' * r ≤ p' * b) : 2 < params.p * r ∧ params.p * r < params.q := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hrb : r ≤ b := (mul_le_mul_iff_of_pos_left hp'0).mp hhi
    refine ⟨hlo.trans_lt (mul_lt_mul_of_pos_right hp'p hr0), ?_⟩
    have hrq : r < params.q / params.p := hrb.trans_lt hbq
    have hmul := (lt_div_iff₀ hp.p_pos).1 hrq
    simpa only [mul_comm] using hmul
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  exact ⟨rn, rf, tn, tf,
    ⟨hn1, hn2, htn, hbn, (hstrict rn hn1 hnlo hnhi).1,
      (hstrict rn hn1 hnlo hnhi).2, hnker⟩,
    ⟨hf1, hf2, htf, hbf, (hstrict rf hf1 hflo hfhi).1,
      (hstrict rf hf1 hflo hfhi).2, hfker⟩⟩

private theorem pairEnergy_difference_eq {N : ℕ} {r t : ℝ} {K f g : Profile N}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    pairEnergy K f f - pairEnergy K g g =
      pairEnergy K (f-g) f + pairEnergy K g (f-g) := by
  have hff : Integrable (pairIntegrand K f f) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hf hf hK
  have hgg : Integrable (pairIntegrand K g g) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hg hg hK
  have hdf : Integrable (pairIntegrand K (f-g) f) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance (hf.sub hg) hf hK
  have hgd : Integrable (pairIntegrand K g (f-g)) ((lebesgue N).prod (lebesgue N)) :=
    YoungEnergy.trilinear_integrable_of_one_lt_t hr ht hbalance hg (hf.sub hg) hK
  unfold pairEnergy
  rw [← integral_sub hff hgg, ← integral_add hdf hgd]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    simp only [Pi.sub_apply, Pi.add_apply, pairIntegrand]
    ring

/-- Genuine fixed-kernel pair-energy continuity from the actual finite
power error. Both norm factors and all mixed integral identities are paid. -/
theorem pairEnergy_tendsto_of_power_error {N : ℕ} {r t : ℝ}
    (hr : 1 ≤ r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    {K : Profile N} {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (herror : Tendsto (fun n => localLq r (f n-v)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => pairEnergy K (f n) (f n)) atTop (𝓝 (pairEnergy K v v)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hrecip : 0 < 1 / r := one_div_pos.mpr hr0
  have hE : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal r) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)) :=
    CriticalProfile.eLpNorm_tendsto_zero_of_power_error hr0
      (Eventually.of_forall fun n => (hf n).sub hv) herror
  have hM := NearNewtonDensityConvergence.power_moment_tendsto_of_eLpNorm hr hf hv hE
  have hErrNorm : Tendsto (fun n => momentNorm r (f n-v)) atTop (𝓝 (0 : ℝ)) := by
    have h := herror.rpow_const (Or.inr hrecip.le)
    simpa only [momentNorm, localLq, absPow, Real.zero_rpow hrecip.ne'] using h
  have hFnNorm : Tendsto (fun n => momentNorm r (f n)) atTop (𝓝 (momentNorm r v)) := by
    simpa only [momentNorm, localLq, absPow] using hM.rpow_const (Or.inr hrecip.le)
  have hbound (n : ℕ) : |pairEnergy K (f n) (f n) - pairEnergy K v v| ≤
      momentNorm r (f n-v) * (momentNorm r (f n) + momentNorm r v) * momentNorm t K := by
    have h1 := NearNewtonYoung.mixed_pairEnergy_abs_bound hr0 ht hbalance
      ((hf n).sub hv) (hf n) hK
    have h2 := NearNewtonYoung.mixed_pairEnergy_abs_bound hr0 ht hbalance
      hv ((hf n).sub hv) hK
    change |pairEnergy K (f n-v) (f n)| ≤
      momentNorm r (f n-v) * momentNorm r (f n) * momentNorm t K at h1
    change |pairEnergy K v (f n-v)| ≤
      momentNorm r v * momentNorm r (f n-v) * momentNorm t K at h2
    calc
      _ = |pairEnergy K (f n-v) (f n) + pairEnergy K v (f n-v)| := by
        rw [pairEnergy_difference_eq hr0 ht hbalance (hf n) hv hK]
      _ ≤ |pairEnergy K (f n-v) (f n)| + |pairEnergy K v (f n-v)| := abs_add_le _ _
      _ ≤ momentNorm r (f n-v) * momentNorm r (f n) * momentNorm t K +
          momentNorm r v * momentNorm r (f n-v) * momentNorm t K := add_le_add h1 h2
      _ = _ := by ring
  have hmajor : Tendsto (fun n =>
      momentNorm r (f n-v) * (momentNorm r (f n) + momentNorm r v) * momentNorm t K)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (hErrNorm.mul (hFnNorm.add tendsto_const_nhds)).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => momentNorm t K) atTop (𝓝 (momentNorm t K)))
  have habs := squeeze_zero (fun n => abs_nonneg _) hbound hmajor
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using habs)

/-- Every original-ground sequence has one subsequence with the literal
fixed Newton interaction limit. No endpoint recovery is inserted. -/
theorem original_ground_fixed_interaction_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hpLower : 1 + 2 / (N : ℝ) < p) (hpUpper : p < 2)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} {u : ℕ → Profile N}
    (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        AdmissibleFunction (nearParameters N p q 2) v ∧
        massL2 v ≤ commonMass N p q 2 ∧ localLq q v ≤ commonLocal N p q 2 ∧
        Tendsto (fun n => interaction (nearParameters N p q 2) (u (sigma n)))
          atTop (𝓝 (interaction (nearParameters N p q 2) v)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hdensity⟩ :=
    NearNewtonDensityConvergence.original_ground_density_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have hvad : AdmissibleFunction (nearParameters N p q 2) v := ⟨hv2, hvq⟩
  have huad (n : ℕ) : AdmissibleFunction (nearParameters N p q 2) (u (sigma n)) := by
    have hraw : AdmissibleFunction (nearParameters N p q (alpha (sigma n)))
        (u (sigma n)) := (hu (sigma n)).isPohozaevCompetitor.1
    exact hraw
  obtain ⟨rn, rf, tn, tf, hn, hf⟩ := exists_strict_split_exponents hp2
  rcases hn with ⟨hn1, hn2, htn, hbn, hnlo, hnhi, hnker⟩
  rcases hf with ⟨hf1, hf2, htf, hbf, hflo, hfhi, hfker⟩
  have hnear : MemLp (rieszNearKernel N 2) (ENNReal.ofReal tn) (lebesgue N) :=
    rieszNearKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htn) hnker
  have hfar : MemLp (rieszFarKernel N 2) (ENNReal.ofReal tf) (lebesgue N) :=
    rieszFarKernel_memLp hp2.1 hp2.alpha_pos hp2.alpha_lt_N (zero_lt_one.trans htf) hfker
  obtain ⟨hvNear, hNearError, hNearLpError⟩ := hdensity rn hn1.le hnlo hnhi
  obtain ⟨hvFar, hFarError, hFarLpError⟩ := hdensity rf hf1.le hflo hfhi
  have huNear (n : ℕ) : MemLp (absPow p (u (sigma n))) (ENNReal.ofReal rn) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
  have huFar (n : ℕ) : MemLp (absPow p (u (sigma n))) (ENNReal.ofReal rf) (lebesgue N) :=
    (huad n).density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
  have hNearLim := pairEnergy_tendsto_of_power_error hn1.le htn hbn
    huNear hvNear hnear hNearError
  have hFarLim := pairEnergy_tendsto_of_power_error hf1.le htf hbf
    huFar hvFar hfar hFarError
  have hsplit (a : Profile N) (ha : AdmissibleFunction (nearParameters N p q 2) a) :
      interaction (nearParameters N p q 2) a =
        pairEnergy (rieszNearKernel N 2) (absPow p a) (absPow p a) +
          pairEnergy (rieszFarKernel N 2) (absPow p a) (absPow p a) := by
    have han := ha.density_memLp hp2 (zero_lt_one.trans hn1) hnlo.le hnhi.le
    have haf := ha.density_memLp hp2 (zero_lt_one.trans hf1) hflo.le hfhi.le
    have hiN : Integrable (pairIntegrand (rieszNearKernel N 2) (absPow p a) (absPow p a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hn1) htn hbn han han hnear
    have hiF : Integrable (pairIntegrand (rieszFarKernel N 2) (absPow p a) (absPow p a))
        ((lebesgue N).prod (lebesgue N)) :=
      YoungEnergy.trilinear_integrable_of_one_lt_t (zero_lt_one.trans hf1) htf hbf haf haf hfar
    rw [interaction_eq_pairEnergy hp2 ha]
    change pairEnergy (rieszKernel N 2) (absPow p a) (absPow p a) = _
    unfold pairEnergy
    rw [← integral_add hiN hiF]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [pairIntegrand, Pi.add_apply]
      rw [congrFun (rieszKernel_eq_near_add_far N 2) (z.1-z.2)]
      ring
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hvad, hvA, hvB, ?_⟩
  have hfun : (fun n => interaction (nearParameters N p q 2) (u (sigma n))) =
      fun n => pairEnergy (rieszNearKernel N 2) (absPow p (u (sigma n))) (absPow p (u (sigma n))) +
        pairEnergy (rieszFarKernel N 2) (absPow p (u (sigma n))) (absPow p (u (sigma n))) := by
    funext n
    exact hsplit (u (sigma n)) (huad n)
  rw [hfun, hsplit v hvad]
  exact hNearLim.add hFarLim

end TfcTf000.NearNewtonFixedInteraction
end S01

section S02
/-!
# The actual original Newton compact derivative and bounded inverse

F043 / TF008, weighted-map Section 4. Compactness is obtained by composing
the literal Gamma compact map with the proved Nemytskii derivative. A fixed
vector supplies, by restriction to a genuinely derived unit ray, the exact
weighted continuous radial class and signed integral equation of the
accepted original F041 weak kernel theorem. Its zero conclusion excludes
eigenvalue one. The complete real-Banach Fredholm dichotomy then yields
an actual continuous linear equivalence for Id-DT, hence a bounded inverse.
No compactness, invertibility, density tail or kernel-exclusion input is
inserted into the original consumer. The actual original ground-state
anchor is explicit; its existence and nearby all-ground capture are not
asserted by this conditional linearization file.
-/

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace TfcTf000.NearNewtonLinearization

open TfcTf000.NearNewtonSpace TfcTf000.NearNewtonScalar TfcTf000.NearNewtonNemytskii
open TfcTf000.NearNewtonNonlinearMap TfcTf000.NearNewtonRieszMap TfcTf000.NearNewtonRieszCompact
open TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonRepresentation
open TfcTf000.NewtonKernelSpaces TfcTf000.NewtonKernelDensity TfcTf000.NewtonKernelIntegral
open TfcTf000.SmallSetInteraction TfcTf000.ReflectionCenter

/-- The actual compact Gamma operator and the actual bounded Nemytskii
 derivative pay compactness for every real weighted input V. -/
theorem nonlinearDerivative_isCompactOperator
    {params : Parameters} (hp : params.IsAdmissible) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 ≤ sigma) {alpha : ℝ}
    (ha : 0 < alpha) (haN : alpha < (params.N : ℝ))
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + alpha < (params.N : ℝ)) (V : WeightedRadial params.N sigma) :
    IsCompactOperator (nonlinearDerivative hp hp2 sigma hs ha haN hd hσ.le V) := by
  change IsCompactOperator ((rieszMap (sigma := sigma) hp.1 ha haN hd hσ.le) ∘
    (derivativeMap params hp hp2 sigma hs V))
  exact (rieszMap_isCompactOperator hp.1 ha haN hd hσ).comp_clm
    (derivativeMap params hp hp2 sigma hs V)

/-- An actual fixed vector of the original Newton derivative has no extra
C2 or derivative-tail hypotheses: the F041 weaker integral corollary applies. -/
theorem ground_newton_derivative_fixedPoint_eq_zero
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 < sigma)
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u)
    (Z : WeightedRadial params.N sigma)
    (hfix : nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z = Z) :
    Z = 0 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  have htheta : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  let z : ℝ → ℝ := fun r => physical sigma Z (r • theta.1)
  have hzProfile : ∀ x : Space params.N, z ‖x‖ = physical sigma Z x := by
    intro x
    change physical sigma Z (‖x‖ • theta.1) = physical sigma Z x
    apply physical_radial sigma Z
    simp only [norm_smul, Real.norm_eq_abs, htheta, abs_of_nonneg (norm_nonneg x), mul_one]
  have hray : Continuous (fun r : ℝ => r • theta.1) := by fun_prop
  have hz : WeightedContinuousVariation sigma z := by
    refine ⟨((physical_continuous sigma Z).comp hray).continuousOn,
      ‖Z‖, norm_nonneg Z, ?_⟩
    intro r hr
    have hnorm : ‖r • theta.1‖ = r := by
      simp only [norm_smul, Real.norm_eq_abs, htheta, abs_of_nonneg hr, mul_one]
    simpa only [weight, hnorm, z] using weighted_abs_le_norm sigma Z (r • theta.1)
  have hsm : sigma < (params.N : ℝ) - 2 := by linarith
  have hk : 1 < sourceDensityExponent params := densityExponent_gt_one hu.isAdmissible hp2
  have hgap : 0 < ((params.N : ℝ) - 2 - sigma) * (sourceDensityExponent params - 1) :=
    mul_pos (sub_pos.mpr hsm) (sub_pos.mpr hk)
  have hgamma : (params.N : ℝ) < sigma + ((params.N : ℝ) - 2) *
      (sourceDensityExponent params - 1) := by nlinarith [hd, hgap]
  have hsource : signedSpatialDensity params u z =
      (fun y => signedReactionDerivative params (physical sigma V y) * physical sigma Z y) := by
    funext y
    rw [signedSpatialDensity, hzProfile y, hV,
      signedReactionDerivative_of_pos params (hu.isSolution.potential_pos hu.isAdmissible y)]
  have hIntegral : ∀ x : Space params.N, z ‖x‖ =
      densityPotential params.N 2 (signedSpatialDensity params u z) x := by
    intro x
    rw [hzProfile x, hsource]
    simpa only [hfix] using congrFun
      (physical_nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
        (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z) x
  have hzero := ground_integral_kernel_trivial hu hN ha w hp2 hs hsm hgamma hz hIntegral
  apply physical_injective sigma
  funext x
  simp only [physical_zero, Pi.zero_apply]
  rw [← hzProfile x]
  exact hzero ‖x‖ (norm_nonneg x)

/-- The actual source compact derivative has no eigenvalue one, so the real
Banach Fredholm dichotomy proves that Id-DT is an operator unit. -/
theorem ground_newton_linearization_isUnit
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 < sigma)
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    IsUnit (1 - nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V) := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hcompact : IsCompactOperator K := nonlinearDerivative_isCompactOperator hu.isAdmissible
    hp2 sigma hs.le (by norm_num) (by exact_mod_cast (by omega : 2 < params.N)) hd hσ V
  rcases hcompact.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with heig | hres
  · obtain ⟨Z, hZ⟩ := heig.exists_hasEigenvector
    have hfix : K Z = Z := by
      simpa only [ContinuousLinearMap.coe_coe, one_smul] using hZ.apply_eq_smul
    have hz : Z = 0 := ground_newton_derivative_fixedPoint_eq_zero hu hN ha w hp2 sigma hs hd hσ
      V hV Z hfix
    exact False.elim (hZ.2 hz)
  · change IsUnit (1 - K)
    simpa only [map_one] using spectrum.mem_resolventSet_iff.mp hres

/-- The resulting original linearization is an actual real continuous
linear equivalence. Its inverse is bounded by construction, not a premise. -/
theorem ground_newton_linearization_equiv
    {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (sigma : ℝ) (hs : 0 < sigma)
    (hd : (params.N : ℝ) < sourceDensityExponent params * sigma)
    (hσ : sigma + 2 < (params.N : ℝ))
    (V : WeightedRadial params.N sigma) (hV : physical sigma V = potential params u) :
    ∃ E : WeightedRadial params.N sigma ≃L[ℝ] WeightedRadial params.N sigma,
      ∀ Z, E Z = Z - nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
        (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V Z := by
  let K : WeightedRadial params.N sigma →L[ℝ] WeightedRadial params.N sigma :=
    nonlinearDerivative (alpha := 2) hu.isAdmissible hp2 sigma hs.le (by norm_num)
      (by exact_mod_cast (by omega : 2 < params.N)) hd hσ.le V
  have hunit : IsUnit (1 - K) :=
    ground_newton_linearization_isUnit hu hN ha w hp2 sigma hs hd hσ V hV
  have hbij : Function.Bijective (1 - K : WeightedRadial params.N sigma →L[ℝ]
      WeightedRadial params.N sigma) := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let E := ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨E, ?_⟩
  intro Z
  change (1 - K) Z = Z - K Z
  simp only [ContinuousLinearMap.sub_apply, one_apply_eq_self]

end TfcTf000.NearNewtonLinearization
end S02
