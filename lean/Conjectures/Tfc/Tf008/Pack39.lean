import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf008.Pack30
import Conjectures.Tfc.Tf008.Pack35
import Conjectures.Tfc.Tf008.Pack36
import Conjectures.Tfc.Tf008.Pack38

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

noncomputable section

section S01
/-!
# Actual nonunit original intermediate-power radial convergence

F043 / TF008, all-ground-state-compactness Section 4. The actual q-moment
envelope is integrable near zero for s<q; the actual L2 envelope is
integrable at infinity for s>2. The existing generic power-integrability
and eLpNorm transport proofs are consumed at these precise scopes.
One spatial AE subsequence works at EVERY 2<s<q. Endpoint recovery,
nonzero/ground status, existence and weighted capture remain unpaid.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonIntermediate

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments
open TfcTf000.NearNewtonRadialExtraction

private theorem momentEnvelope_rpow {N : ℕ} {a s M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) :
    momentEnvelope N a M R ^ s =
      M ^ (s / a) * CriticalProfile.radialEnvelope N a R ^ s := by
  have hb : 0 < R ^ N * AlphaZero.unitVolume N :=
    mul_pos (pow_pos hR _) (AlphaZero.unitVolume_pos N)
  have he : (1 / a) * s = s / a := by ring
  calc
    _ = (M / (R ^ N * AlphaZero.unitVolume N)) ^ (s / a) := by
      unfold momentEnvelope
      rw [← Real.rpow_mul (div_nonneg hM hb.le), he]
    _ = (M * (1 / (R ^ N * AlphaZero.unitVolume N))) ^ (s / a) := by
      congr 1
      ring
    _ = M ^ (s / a) * (1 / (R ^ N * AlphaZero.unitVolume N)) ^ (s / a) :=
      Real.mul_rpow hM (one_div_pos.mpr hb).le
    _ = _ := by
      unfold CriticalProfile.radialEnvelope
      rw [← Real.rpow_mul (one_div_pos.mpr hb).le, he]

private theorem coreMomentEnvelope_integrable {N : ℕ} {a s M : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hsa : s < a) (hM : 0 ≤ M) :
    Integrable ((Metric.ball (0 : Space N) 2).indicator
      (fun x => momentEnvelope N a M ‖x‖ ^ s)) (lebesgue N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (0 : ℝ) < N := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hfrac : s / a < 1 := (div_lt_iff₀ ha).mpr (by simpa only [one_mul] using hsa)
  have he : -(N : ℝ) < -(N : ℝ) * (s / a) := by
    nlinarith [mul_lt_mul_of_pos_left hfrac hNr]
  have hi := (CriticalProfile.corePower_integrable hN he).const_mul
    (M ^ (s / a) * AlphaZero.unitVolume N ^ (-(s / a)))
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  apply hi.congr
  filter_upwards [hne] with x hxne
  by_cases hx : x ∈ Metric.ball (0 : Space N) 2
  · simp only [indicator_of_mem hx]
    rw [momentEnvelope_rpow hM (norm_pos_iff.mpr hxne),
      CriticalProfile.radialEnvelope_rpow (norm_pos_iff.mpr hxne)]
    ring
  · simp only [indicator_of_notMem hx, mul_zero]

private theorem exteriorMomentEnvelope_integrable {N : ℕ} {a s M : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (has : a < s) (hM : 0 ≤ M) :
    Integrable ((CriticalProfile.exteriorSet N 1).indicator
      (fun x => momentEnvelope N a M ‖x‖ ^ s)) (lebesgue N) := by
  have hi := (CriticalProfile.exteriorEnvelopePower_integrable hN ha has).const_mul
    (M ^ (s / a))
  apply hi.congr
  filter_upwards with x
  by_cases hx : x ∈ CriticalProfile.exteriorSet N 1
  · have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    simpa only [indicator_of_mem hx] using (momentEnvelope_rpow hM hxpos).symm
  · simp only [indicator_of_notMem hx, mul_zero]

private theorem weakRadial_ae_momentEnvelope {N : ℕ} {a M : ℝ} {f : Profile N}
    (hN : 1 ≤ N) (ha : 0 < a)
    (hf : MemLp f (ENNReal.ofReal a) (lebesgue N))
    (w : WeakRadialWitness f) (hM : localLq a f ≤ M) :
    ∀ᵐ x ∂lebesgue N, x ≠ 0 → ‖f x‖ ≤ momentEnvelope N a M ‖x‖ := by
  filter_upwards [w.ae_eq] with x hx hxne
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  rw [hx, Real.norm_eq_abs, abs_of_nonneg (w.nonnegative _ hxpos)]
  exact radial_le_momentEnvelope hN ha hxpos hf w hM

/-- Paid nonunit q/L2 envelopes give actual whole-space power convergence.
The two endpoint bounds remain inequalities rather than assumed equalities. -/
theorem radial_intermediate_power_tendsto {N : ℕ} {q s M2 Mq : ℝ}
    (hN : 1 ≤ N) (hs2 : 2 < s) (hsq : s < q)
    {u : ℕ → Profile N} {v : Profile N}
    (w : ∀ n, WeakRadialWitness (u n)) (wv : WeakRadialWitness v)
    (hu2 : ∀ n, MemLp (u n) 2 (lebesgue N))
    (huq : ∀ n, MemLp (u n) (ENNReal.ofReal q) (lebesgue N))
    (hv2 : MemLp v 2 (lebesgue N))
    (hvq : MemLp v (ENNReal.ofReal q) (lebesgue N))
    (hM2 : ∀ n, massL2 (u n) ≤ M2) (hMq : ∀ n, localLq q (u n) ≤ Mq)
    (hvM2 : massL2 v ≤ M2) (hvMq : localLq q v ≤ Mq)
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq s (u n - v)) atTop (𝓝 (0 : ℝ)) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hs2
  have hq : 0 < q := hs.trans hsq
  have hM2nn : 0 ≤ M2 := (massL2_nonneg (u 0)).trans (hM2 0)
  have hMqnn : 0 ≤ Mq := (localLq_nonneg q (u 0)).trans (hMq 0)
  let A : Profile N := (Metric.ball (0 : Space N) 2).indicator
    (fun x => momentEnvelope N q Mq ‖x‖ ^ s)
  let B : Profile N := (CriticalProfile.exteriorSet N 1).indicator
    (fun x => momentEnvelope N 2 M2 ‖x‖ ^ s)
  let bound : Profile N := fun x => 2 * (A x + B x)
  let F : ℕ → Profile N := fun n => absPow s (u n - v)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |u n x - v x| ^ s) (lebesgue N)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hu2 n).sub hv2).aestronglyMeasurable.norm.aemeasurable.pow_const s).aestronglyMeasurable
  have hI : Integrable bound (lebesgue N) := by
    exact (((coreMomentEnvelope_integrable hN hq hsq hMqnn).add
      (exteriorMomentEnvelope_integrable hN (by norm_num) hs2 hM2nn)).const_mul 2).congr
        (Eventually.of_forall fun x => rfl)
  have hAnn (x : Space N) : 0 ≤ A x := by
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · simp only [A, indicator_of_mem hx]
      exact Real.rpow_nonneg (Real.rpow_nonneg
        (div_nonneg hMqnn (mul_nonneg (pow_nonneg (norm_nonneg x) _)
          (AlphaZero.unitVolume_pos N).le)) _) _
    · simp only [A, indicator_of_notMem hx, le_refl]
  have hBnn (x : Space N) : 0 ≤ B x := by
    by_cases hx : x ∈ CriticalProfile.exteriorSet N 1
    · simp only [B, indicator_of_mem hx]
      exact Real.rpow_nonneg (Real.rpow_nonneg
        (div_nonneg hM2nn (mul_nonneg (pow_nonneg (norm_nonneg x) _)
          (AlphaZero.unitVolume_pos N).le)) _) _
    · simp only [B, indicator_of_notMem hx, le_refl]
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  have hM2r (n : ℕ) : localLq 2 (u n) ≤ M2 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hM2 n
  have hvM2r : localLq 2 v ≤ M2 := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hvM2
  have henvq (n : ℕ) := weakRadial_ae_momentEnvelope hN hq (huq n) (w n) (hMq n)
  have henv2 (n : ℕ) := weakRadial_ae_momentEnvelope hN (by norm_num) (hu2r n) (w n) (hM2r n)
  have hvenvq := weakRadial_ae_momentEnvelope hN hq hvq wv hvMq
  have hvenv2 := weakRadial_ae_momentEnvelope hN (by norm_num) hv2r wv hvM2r
  have hbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖F n x‖ ≤ bound x := by
    filter_upwards [hne, (w n).ae_eq, wv.ae_eq,
      henvq n, henv2 n, hvenvq, hvenv2] with x hxne hueq hveq huqenv hu2env hvqenv hv2env
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hux : 0 ≤ u n x := by rw [hueq]; exact (w n).nonnegative _ hxpos
    have hvx : 0 ≤ v x := by rw [hveq]; exact wv.nonnegative _ hxpos
    have hFnorm : ‖F n x‖ = |u n x - v x| ^ s := by
      change ‖(|u n x - v x| ^ s : ℝ)‖ = |u n x - v x| ^ s
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hFnorm]
    have hdiff := CriticalProfile.nonnegative_power_difference_le hs.le hux hvx
    by_cases hx : x ∈ Metric.ball (0 : Space N) 2
    · have hup : u n x ^ s ≤ momentEnvelope N q Mq ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hux _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hux] using huqenv hxne
      have hvp : v x ^ s ≤ momentEnvelope N q Mq ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hvx _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hvx] using hvqenv hxne
      have hAval : A x = momentEnvelope N q Mq ‖x‖ ^ s := indicator_of_mem hx _
      change |u n x - v x| ^ s ≤ 2 * (A x + B x)
      rw [hAval]
      linarith [hBnn x]
    · have hnorm : 2 ≤ ‖x‖ := by
        exact le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
      have hxe : x ∈ CriticalProfile.exteriorSet N 1 := by change 1 < ‖x‖; linarith
      have hup : u n x ^ s ≤ momentEnvelope N 2 M2 ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hux _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hux] using hu2env hxne
      have hvp : v x ^ s ≤ momentEnvelope N 2 M2 ‖x‖ ^ s := by
        apply Real.rpow_le_rpow hvx _ hs.le
        simpa only [Real.norm_eq_abs, abs_of_nonneg hvx] using hv2env hxne
      have hBval : B x = momentEnvelope N 2 M2 ‖x‖ ^ s := indicator_of_mem hxe _
      change |u n x - v x| ^ s ≤ 2 * (A x + B x)
      rw [hBval]
      linarith [hAnn x]
  have hpowcont : Continuous (fun z : ℝ => |z| ^ s) :=
    continuous_abs.rpow_const (fun _ => Or.inr hs.le)
  have hlim : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hpoint] with x hx
    have hz : Tendsto (fun n => u n x - v x) atTop (𝓝 (0 : ℝ)) := by
      simpa only [sub_self] using hx.sub_const (v x)
    simpa only [F, absPow, Pi.sub_apply, Function.comp_def, abs_zero, Real.zero_rpow hs.ne'] using
      (hpowcont.tendsto (0 : ℝ)).comp hz
  have hi := tendsto_integral_of_dominated_convergence bound hF hI hbound hlim
  simpa only [localLq, F, integral_zero] using hi

/-- The same original-ground Helly subsequence converges at every strict
intermediate exponent. No original family or endpoint equality is assumed. -/
theorem original_ground_intermediate_subsequence {N : ℕ} {p q : ℝ}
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
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ commonMass N p q 2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 ∧
        ∀ s : ℝ, 2 < s → s < q →
          MemLp v (ENNReal.ofReal s) (lebesgue N) ∧
          Tendsto (fun n => localLq s (u (sigma n) - v)) atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (u (sigma n) - v) (ENNReal.ofReal s) (lebesgue N))
            atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB⟩ :=
    original_ground_ae_subsequence hN hpLower hpUpper hq halpha hu w
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAcommon : Tendsto (fun n => commonMass N p q (alpha n)) atTop
      (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N p q (alpha n)) atTop
      (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  obtain ⟨M2, hM2⟩ := hA.bddAbove_range
  obtain ⟨Mq, hMq⟩ := hB.bddAbove_range
  have hAupper : commonMass N p q 2 ≤ M2 :=
    le_of_tendsto' hA (fun n => hM2 ⟨n, rfl⟩)
  have hBupper : commonLocal N p q 2 ≤ Mq :=
    le_of_tendsto' hB (fun n => hMq ⟨n, rfl⟩)
  have hu2 (n : ℕ) : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  have hu2r (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hv2r : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hv2
  refine ⟨sigma, hsigma, v, wv, hvnonneg, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro s hs2 hsq
  have hs : 0 < s := lt_trans (by norm_num : (0 : ℝ) < 2) hs2
  have hv_s := CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
    hs2.le hsq.le hv2r hvq
  have hu_s (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal s) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hs2.le hsq.le (hu2r (sigma n)) (huq (sigma n))
  have hlimit := radial_intermediate_power_tendsto (by omega : 1 ≤ N) hs2 hsq
    (fun n => w (sigma n)) wv (fun n => hu2 (sigma n)) (fun n => huq (sigma n)) hv2 hvq
    (fun n => hM2 ⟨sigma n, rfl⟩) (fun n => hMq ⟨sigma n, rfl⟩)
    (hvA.trans hAupper) (hvB.trans hBupper) hpoint
  refine ⟨hv_s, hlimit, ?_⟩
  exact CriticalProfile.eLpNorm_tendsto_zero_of_power_error hs
    (Eventually.of_forall fun n => (hu_s n).sub hv_s) hlimit

end TfcTf000.NearNewtonIntermediate
end S01

section S02
/-!
# Original radial Newton differential kernel exclusion

F041 / TF007, D0-D6. Center normalization, the actual sign comparison and
both actual integral obstructions are already proved independently of this
consumer. Positive X contradicts its literal zero value. No full kernel or
nonlinear uniqueness conclusion is inserted as an input.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.NewtonKernelDifferential

open TfcTf000.NewtonRepresentation TfcTf000.NewtonReaction TfcTf000.NewtonPrimitive
open TfcTf000.NewtonInverseRadius TfcTf000.NewtonSourceAsymptotics TfcTf000.NewtonKernelSpaces
open TfcTf000.NewtonKernelCoefficient TfcTf000.NewtonKernelCenter TfcTf000.NewtonKernelSign
open TfcTf000.NewtonKernelObstruction

private theorem normalized_X_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z)
    (hcenter : z 0 = 1) :
    0 < ∫ r in Ioi (0 : ℝ), jacobiXIntegrand params u theta z r := by
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < jacobiXIntegrand params u theta z r := by
    intro r hr
    have hr0 := mem_Ioi.mp hr
    have hV : 0 < rayPotential params u theta r := hu.isSolution.potential_pos hu.isAdmissible _
    have hsl : sourceLevel params < rayPotential params u theta r := by
      simpa only [sourceLevel, if_pos hp2] using hV
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr0 _)
      (sourceReaction_pos hu.isAdmissible hsl))
      (ground_normalized_jacobi_pos hu hN ha w hp2 theta hz hODE hcenter hr0.le)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] jacobiXIntegrand params u theta z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (hpos r hr).le
  have hsupp : Function.support (jacobiXIntegrand params u theta z) ∩ Ioi (0 : ℝ) = Ioi 0 := by
    ext r
    constructor
    · exact fun hr => hr.2
    · exact fun hr => ⟨(hpos r hr).ne', hr⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (ground_jacobi_moment_integrability hu hN ha w hp2 theta hz).1).mpr
  rw [hsupp]
  simp

/-- The physical weighted C2 Jacobi kernel is trivial in every unchanged
strict original low-p Newton regime. -/
theorem ground_weighted_jacobi_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {z : ℝ → ℝ}
    (hz : WeightedC2Variation ((params.N : ℝ) - 2) z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) z) :
    ∀ r ≥ 0, z r = 0 := by
  intro r hr
  by_contra hzr
  obtain ⟨c, _hc, hcz, hcODE, hcenter⟩ := ground_jacobi_exists_normalized hu hN hp2 theta hz hODE ⟨r, hr, hzr⟩
  have hpositive := normalized_X_pos hu hN ha w hp2 theta hcz hcODE hcenter
  have hzero := (ground_jacobi_integral_obstructions hu hN ha w hp2 theta hcz hcODE).1
  rw [hzero] at hpositive
  exact (lt_irrefl (0 : ℝ)) hpositive

/-- Literal TF007 differential conclusion for the original radial ambient
C2 variation class and its regular even physical profile. -/
theorem ground_original_radial_jacobi_kernel_trivial {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation params.N ((params.N : ℝ) - 2) Z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z)) :
    ∀ r ≥ 0, Z r = 0 := by
  have heven := ground_weighted_jacobi_kernel_trivial hu hN ha w hp2 theta (hZ.toWeighted theta) hODE
  intro r hr
  simpa only [evenProfile_of_nonneg Z hr] using heven r hr

/-- The same original differential conclusion as equality of the actual
radial functions on the unchanged full Euclidean space. -/
theorem ground_original_radial_jacobi_eq_zero {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) (hp2 : params.p < 2)
    (theta : UnitSphere params.N) {Z : ℝ → ℝ}
    (hZ : OriginalRadialVariation params.N ((params.N : ℝ) - 2) Z)
    (hODE : JacobiEquation (params.N : ℝ) (radialJacobiCoefficient params u theta) (evenProfile Z)) :
    (fun x : Space params.N => Z ‖x‖) = (fun _ => 0) := by
  funext x
  exact ground_original_radial_jacobi_kernel_trivial hu hN ha w hp2 theta hZ hODE ‖x‖ (norm_nonneg x)

end TfcTf000.NewtonKernelDifferential
end S02

section S03
/-!
# Fixed-coefficient original Newton ground-state uniqueness

The centered consumer completes source TF-002: all N>=3, alpha=2 and the
unchanged strict admissible p/q regimes in the original own-P domain.
The separate all-ground consumer composes that result with the frozen
original symmetry theorem, returning the actual translation quotient.
No symmetry, origin regularity, prescribed mass or existence is assumed
in the all-ground conclusion. Neither scale nor amplitude is quotiented.
-/


open MeasureTheory

namespace TfcTf000.NewtonUniqueness

open TfcTf000.NewtonRepresentation TfcTf000.NewtonCompactUniqueness TfcTf000.NewtonSubcriticalUniqueness
open TfcTf000.RadialBoundary TfcTf000.OriginalSymmetry TfcTf000.ReflectionCenter

/-- Literal original centered weak-radial TF-002 uniqueness, with no
auxiliary unit-ray premise in the public interface. -/
theorem ground_eq_ae_weakRadial {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (w1 : WeakRadialWitness u1) (w2 : WeakRadialWitness u2) :
    u1 =ᵐ[lebesgue params.N] u2 := by
  let i : Fin params.N := ⟨0, by omega⟩
  let theta : UnitSphere params.N := ⟨axis i, by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis_norm i⟩
  rcases lt_or_ge params.p 2 with hp2 | hp2
  · exact ground_eq_ae_subcritical hu1 hu2 hN ha w1 w2 hp2 theta theta
  · exact ground_eq_ae_compact hu1 hu2 hN ha w1 w2 hp2 theta theta

/-- The same fixed-coefficient centered result for the frozen typed
all-radii radial predicate. Its bridge does not assume an origin bound. -/
theorem radialGroundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : RadialGroundStateUniqueness params := by
  intro u1 u2 hu1 hu2 hr1 hr2
  obtain ⟨w1⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr1 hu1.isSolution.2.1
  obtain ⟨w2⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hr2 hu2.isSolution.2.1
  exact ground_eq_ae_weakRadial hu1 hu2 hN ha w1 w2

/-- Portfolio consequence of literal TF-002 and the separately proved
original-ground symmetry theorem: actual original translation equivalence.
No solution existence, scale or amplitude equivalence is concluded. -/
theorem ground_translationEquivalent {params : Parameters} {u1 u2 : Profile params.N}
    (hu1 : IsGroundState params u1) (hu2 : IsGroundState params u2)
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : TranslationEquivalent u1 u2 := by
  obtain ⟨v1, hv1, htrans1, hw1⟩ := original_ground_has_translated_weakRadialWitness hu1
  obtain ⟨v2, hv2, htrans2, hw2⟩ := original_ground_has_translated_weakRadialWitness hu2
  obtain ⟨w1⟩ := hw1
  obtain ⟨w2⟩ := hw2
  have hae : v1 =ᵐ[lebesgue params.N] v2 := ground_eq_ae_weakRadial hv1 hv2 hN ha w1 w2
  have htrans : TranslationEquivalent v1 v2 := by
    refine ⟨(0 : Space params.N), ?_⟩
    rw [translate_zero]
    exact hae
  exact htrans1.trans (htrans.trans htrans2.symm)

/-- The literal fixed-coefficient original U-GLOBAL predicate at alpha=2.
This composes two existing result families and assumes no ground exists. -/
theorem groundStateUniqueness {params : Parameters}
    (hN : 3 ≤ params.N) (ha : params.alpha = 2) : GroundStateUniqueness params := by
  intro u1 u2 hu1 hu2
  exact ground_translationEquivalent hu1 hu2 hN ha

end TfcTf000.NewtonUniqueness
end S03
