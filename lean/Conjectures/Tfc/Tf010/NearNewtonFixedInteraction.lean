import Conjectures.Tfc.Tf010.CriticalProfileIntermediateCompactness
import Conjectures.Tfc.Tf010.NearNewtonInteraction
import Conjectures.Tfc.Tf010.NearNewtonRadialExtraction
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Actual nonunit original intermediate-power radial convergence

F043 / TF008, all-ground-state-compactness Section 4. The actual q-moment
envelope is integrable near zero for s<q; the actual L2 envelope is
integrable at infinity for s>2. The existing generic power-integrability
and eLpNorm transport proofs are consumed at these precise scopes.
One spatial AE subsequence works at EVERY 2<s<q. Endpoint recovery,
nonzero/ground status, existence and weighted capture remain unpaid.
-/

noncomputable section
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
      (((hu2 n).aestronglyMeasurable.sub hv2.aestronglyMeasurable).norm.aemeasurable.pow_const s).aestronglyMeasurable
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
end
end


section

/-!
# Actual density limits from the original intermediate-power subsequence

F043 / TF008, original all-ground-state-compactness Section 4. Literal Lp
norm continuity pays the true varying power moments. The source's min
argument gives finite variable-moment strong convergence for r>=1; the
fixed unit-moment result is not applied to nonunit original grounds.
The same extracted subsequence works for every 1<=r with 2<p*r<q.
No endpoint equality, nonzero/ground limit or weighted capture is assumed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonDensityConvergence

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

private theorem nonnegative_power_error_le {r a b : ℝ}
    (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a-b| ^ r ≤ |a ^ r - b ^ r| := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  by_cases hab : b ≤ a
  · have hpow : b ^ r ≤ a ^ r := Real.rpow_le_rpow hb hab hr0
    rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hab) hb hr
    simp only [sub_add_cancel] at hsum
    linarith
  · have hba : a ≤ b := le_of_not_ge hab
    have hpow : a ^ r ≤ b ^ r := Real.rpow_le_rpow ha hba hr0
    rw [abs_sub_comm a b, abs_sub_comm (a ^ r) (b ^ r),
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hpow)]
    have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hba) ha hr
    simp only [sub_add_cancel] at hsum
    linarith

private theorem localPower_eq_norm_toLp_rpow {N : ℕ} {r : ℝ} {f : Profile N}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (lebesgue N)) :
    localLq r f = ‖hf.toLp f‖ ^ r := by
  have hi := hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] at hi
  change eLpNorm f (ENNReal.ofReal r) (lebesgue N) =
    ENNReal.ofReal ((localLq r f) ^ r⁻¹) at hi
  rw [Lp.norm_toLp f hf, hi,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r f) _)]
  exact (Real.rpow_inv_rpow (localLq_nonneg r f) hr.ne').symm

private theorem density_memLp_of_power {N : ℕ} {p r : ℝ} {f : Profile N}
    (hp : 0 < p) (hr : 0 < r)
    (hf : MemLp f (ENNReal.ofReal (p*r)) (lebesgue N)) :
    MemLp (absPow p f) (ENNReal.ofReal r) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow p f) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |f x| ^ p) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).mp
  apply (CriticalProfile.finite_power_integrable (mul_pos hp hr) hf).congr
  filter_upwards with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Literal density moments, with the original absolute-value convention. -/
theorem density_moment_eq {N : ℕ} (p r : ℝ) (f : Profile N) :
    localLq r (absPow p f) = localLq (p*r) f := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (f x))]

/-- Actual Lp norm continuity pays the power moment, rather than assuming it. -/
theorem power_moment_tendsto_of_eLpNorm {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal r) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞))) :
    Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  letI : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr⟩
  let F : ℕ → Lp ℝ (ENNReal.ofReal r) (lebesgue N) := fun n => (hf n).toLp (f n)
  let V : Lp ℝ (ENNReal.ofReal r) (lebesgue N) := hv.toLp v
  have hdist : Tendsto (fun n => dist (F n) V) atTop (𝓝 (0 : ℝ)) := by
    have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herror
    simpa only [F, V, Lp.dist_edist, Lp.edist_toLp_toLp,
      ENNReal.toReal_zero, Function.comp_def] using hreal
  have hLp : Tendsto F atTop (𝓝 V) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnorm := hLp.norm.rpow_const (Or.inr hr0.le)
  simpa only [F, V, ← localPower_eq_norm_toLp_rpow hr0] using hnorm

/-- The original min/Scheffe passage retains converging finite moments,
including nonunit and varying input moments, at every r>=1. -/
theorem variable_power_error_tendsto {N : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {f : ℕ → Profile N} {v : Profile N}
    (hfn : ∀ n, NonnegativeAE (f n)) (hvn : NonnegativeAE v)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal r) (lebesgue N))
    (hmoment : Tendsto (fun n => localLq r (f n)) atTop (𝓝 (localLq r v)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (f n-v)) atTop (𝓝 (0 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hFi (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 (hf n)
  have hVi : Integrable (absPow r v) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr0 hv
  let G : ℕ → Profile N := fun n x => min (absPow r (f n) x) (absPow r v x)
  let H : ℕ → Profile N := fun n x => |absPow r (f n) x - absPow r v x|
  have hGmeas (n : ℕ) : AEStronglyMeasurable (G n) (lebesgue N) :=
    ((hFi n).aemeasurable.min hVi.aemeasurable).aestronglyMeasurable
  have hGbound (n : ℕ) : ∀ᵐ x ∂lebesgue N, ‖G n x‖ ≤ absPow r v x := by
    filter_upwards with x
    have hnn : 0 ≤ G n x := le_min
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact min_le_right _ _
  have hGi (n : ℕ) : Integrable (G n) (lebesgue N) := hVi.mono' (hGmeas n) (hGbound n)
  have hGpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => G n x) atTop (𝓝 (absPow r v x)) := by
    filter_upwards [hpoint] with x hx
    have hpx : Tendsto (fun n => absPow r (f n) x) atTop (𝓝 (absPow r v x)) :=
      hx.abs.rpow_const (Or.inr hr0.le)
    simpa only [G, min_self] using hpx.min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => absPow r v x) atTop (𝓝 (absPow r v x)))
  have hGlim := tendsto_integral_of_dominated_convergence (absPow r v)
    hGmeas hVi hGbound hGpoint
  change Tendsto (fun n => ∫ x, G n x ∂lebesgue N) atTop (𝓝 (localLq r v)) at hGlim
  have hHi (n : ℕ) : Integrable (H n) (lebesgue N) := by
    exact ((hFi n).sub hVi).norm.congr (Eventually.of_forall fun x => by
      simp only [H, Pi.sub_apply, Real.norm_eq_abs])
  have hmin (a b : ℝ) : |a-b| = a+b-2*min a b := by
    by_cases hab : a ≤ b
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have hba : b ≤ a := le_of_not_ge hab
      rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  have hHint (n : ℕ) : (∫ x, H n x ∂lebesgue N) =
      localLq r (f n) + localLq r v - 2*(∫ x, G n x ∂lebesgue N) := by
    have hsum : Integrable (fun x => absPow r (f n) x + absPow r v x) (lebesgue N) :=
      ((hFi n).add hVi).congr (Eventually.of_forall fun x => rfl)
    calc
      _ = ∫ x, (absPow r (f n) x + absPow r v x) - 2 * G n x ∂lebesgue N := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => hmin _ _
      _ = _ := by
        rw [integral_sub hsum ((hGi n).const_mul 2),
          integral_add (hFi n) hVi, integral_const_mul]
        rfl
  have hHlim : Tendsto (fun n => ∫ x, H n x ∂lebesgue N) atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun n => localLq r (f n) + localLq r v -
        2 * (∫ x, G n x ∂lebesgue N)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [two_mul, sub_self] using
        (hmoment.add_const (localLq r v)).sub (hGlim.const_mul 2)
    exact ht.congr (fun n => (hHint n).symm)
  have hupper (n : ℕ) : localLq r (f n-v) ≤ ∫ x, H n x ∂lebesgue N := by
    apply integral_mono_ae (CriticalProfile.finite_power_integrable hr0 ((hf n).sub hv)) (hHi n)
    filter_upwards [hfn n, hvn] with x hfx hvx
    simpa only [absPow, Pi.sub_apply, H, abs_of_nonneg hfx, abs_of_nonneg hvx] using
      nonnegative_power_error_le hr hfx hvx
  exact squeeze_zero (fun n => localLq_nonneg r (f n-v)) hupper hHlim

/-- Intermediate raw strong convergence pays both actual density norm limits.
This supporting statement introduces no positivity assumption on raw profiles. -/
theorem density_power_error_tendsto {N : ℕ} {p r : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r) (hpr : 1 ≤ p*r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal (p*r)) (lebesgue N))
    (hv : MemLp v (ENNReal.ofReal (p*r)) (lebesgue N))
    (herror : Tendsto (fun n => eLpNorm (f n-v) (ENNReal.ofReal (p*r)) (lebesgue N))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => localLq r (absPow p (f n)-absPow p v)) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n => eLpNorm (absPow p (f n)-absPow p v)
      (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hfd (n : ℕ) := density_memLp_of_power hp hr0 (hf n)
  have hvd := density_memLp_of_power hp hr0 hv
  have hm : Tendsto (fun n => localLq r (absPow p (f n))) atTop
      (𝓝 (localLq r (absPow p v))) := by
    simpa only [density_moment_eq] using power_moment_tendsto_of_eLpNorm hpr hf hv herror
  have hpd : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => absPow p (f n) x) atTop (𝓝 (absPow p v x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.abs.rpow_const (Or.inr hp.le)
  have hlim := variable_power_error_tendsto hr
    (fun n => Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hfd hvd hm hpd
  exact ⟨hlim, CriticalProfile.eLpNorm_tendsto_zero_of_power_error hr0
    (Eventually.of_forall fun n => (hfd n).sub hvd) hlim⟩

/-- EVERY original-ground sequence has one actual density subsequence at
all strict intermediate power exponents, before any endpoint recovery. -/
theorem original_ground_density_subsequence {N : ℕ} {p q : ℝ}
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
        ∀ r : ℝ, 1 ≤ r → 2 < p*r → p*r < q →
          MemLp (absPow p v) (ENNReal.ofReal r) (lebesgue N) ∧
          Tendsto (fun n => localLq r (absPow p (u (sigma n))-absPow p v))
            atTop (𝓝 (0 : ℝ)) ∧
          Tendsto (fun n => eLpNorm (absPow p (u (sigma n))-absPow p v)
            (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, hmiddle⟩ :=
    NearNewtonIntermediate.original_ground_intermediate_subsequence
      hN hpLower hpUpper hq halpha hu w
  have hp2 := newton_admissible hN hpLower hq
  have hu2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    have hraw : MemLp (u n) 2 (lebesgue N) := (hu n).isPohozaevCompetitor.1.1
    simpa only [ENNReal.ofReal_ofNat] using hraw
  have huq (n : ℕ) : MemLp (u n) (ENNReal.ofReal q) (lebesgue N) :=
    (hu n).isPohozaevCompetitor.1.2
  refine ⟨sigma, hsigma, v, wv, hvn, hvmeas, hpoint, hv2, hvA, hvq, hvB, ?_⟩
  intro r hr hpr2 hprq
  obtain ⟨hvpr, hIpr, hEpr⟩ := hmiddle (p*r) hpr2 hprq
  have hupr (n : ℕ) : MemLp (u (sigma n)) (ENNReal.ofReal (p*r)) (lebesgue N) :=
    CriticalProfile.memLp_between_finite_powers (by norm_num : (0 : ℝ) < 2)
      hpr2.le hprq.le (hu2 (sigma n)) (huq (sigma n))
  have hlim := density_power_error_tendsto hp2.p_pos hr (by linarith : 1 ≤ p*r)
    hupr hvpr hEpr hpoint
  exact ⟨density_memLp_of_power hp2.p_pos (zero_lt_one.trans_le hr) hvpr, hlim.1, hlim.2⟩

end TfcTf000.NearNewtonDensityConvergence
end
end


section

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

noncomputable section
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
end
end
