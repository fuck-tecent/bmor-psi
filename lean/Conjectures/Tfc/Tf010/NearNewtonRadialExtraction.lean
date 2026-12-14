import Conjectures.Tfc.Tf010.CriticalProfileHelly
import Conjectures.Tfc.Tf010.CriticalProfilePowerConvergence
import Conjectures.Tfc.Tf010.CriticalProfileRadialEnvelope
import Conjectures.Tfc.Tf010.NearNewtonGroundMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original arbitrary-q radial extraction with the actual two Fatou bounds

F043 / TF008, all-ground-state-compactness Section 4. The paid original
ground moments give convergent scalar moment sequences, hence real bounds
at every positive radius. The frozen positive-radius Helly theorem and
countable-sphere nullity are consumed unchanged. The necessary Fatou delta
retains varying finite original moments instead of imposing unit moments.
No positive mass, strong limit, endpoint recovery, original limit ground,
existence or weighted capture is assumed or concluded by this milestone.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.NearNewtonRadialExtraction

open TfcTf000.RadialBoundary TfcTf000.NearNewtonParameters TfcTf000.NearNewtonGroundMoments

def momentEnvelope (N : ℕ) (r M R : ℝ) : ℝ :=
  (M / (R ^ N * AlphaZero.unitVolume N)) ^ (1 / r)

/-- The original ball integral pays the nonunit positive-radius envelope. -/
theorem radial_le_momentEnvelope {N : ℕ} {r M R : ℝ} {u : Profile N}
    (hN : 1 ≤ N) (hr : 0 < r) (hR : 0 < R)
    (hu : MemLp u (ENNReal.ofReal r) (lebesgue N))
    (w : WeakRadialWitness u) (hM : localLq r u ≤ M) :
    w.radial R ≤ momentEnvelope N r M R := by
  have hvol := CriticalProfile.ball_real_pos (N := N) hR
  have hbound := CriticalProfile.radial_power_integral_bound hN hr hR hu
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  have hpower : w.radial R ^ r ≤ M / (lebesgue N).real (Metric.ball (0 : Space N) R) :=
    (le_div_iff₀ hvol).mpr (hbound.trans hM)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (w.nonnegative R hR) r)
    hpower (inv_nonneg.mpr hr.le)
  simpa only [one_div, Real.rpow_rpow_inv (w.nonnegative R hR) hr.ne',
    CriticalProfile.ball_real_eq hR, momentEnvelope] using hroot

/-- Actual finite moment convergence supplies Fatou's limiting bound; the
entire varying sequence is retained, with no unit normalization assumption. -/
theorem power_moment_fatou_of_tendsto {N : ℕ} {r M : ℝ} (hr : 0 < r)
    {f : ℕ → Profile N} {v : Profile N}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) (lebesgue N))
    (hM : Tendsto (fun n => localLq r (f n)) atTop (𝓝 M))
    (hpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => f n x) atTop (𝓝 (v x))) :
    MemLp v (ENNReal.ofReal r) (lebesgue N) ∧ localLq r v ≤ M := by
  let B : ℕ → Space N → ℝ≥0∞ := fun n x => ENNReal.ofReal (absPow r (f n) x)
  have hI (n : ℕ) : Integrable (absPow r (f n)) (lebesgue N) :=
    CriticalProfile.finite_power_integrable hr (hf n)
  have hB : ∀ n, AEMeasurable (B n) (lebesgue N) := fun n =>
    (hI n).aemeasurable.ennreal_ofReal
  have hBint (n : ℕ) : (∫⁻ x, B n x ∂lebesgue N) = ENNReal.ofReal (localLq r (f n)) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hIntlim : Tendsto (fun n => ∫⁻ x, B n x ∂lebesgue N) atTop (𝓝 (ENNReal.ofReal M)) :=
    (ENNReal.tendsto_ofReal hM).congr (fun n => (hBint n).symm)
  have hMnonneg : 0 ≤ M := ge_of_tendsto' hM (fun n => localLq_nonneg r (f n))
  have hpowcont : Continuous (fun z : ℝ => |z| ^ r) :=
    continuous_abs.rpow_const (fun _ => Or.inr hr.le)
  have hBpoint : ∀ᵐ x ∂lebesgue N, Tendsto (fun n => B n x) atTop
      (𝓝 (ENNReal.ofReal (absPow r v x))) := by
    filter_upwards [hpoint] with x hx
    simpa only [B, absPow, Function.comp_def] using
      ENNReal.tendsto_ofReal ((hpowcont.tendsto (v x)).comp hx)
  have heq : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) =
      ∫⁻ x, liminf (fun n => B n x) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hBpoint] with x hx
    exact hx.liminf_eq.symm
  have hbound : (∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N) ≤ ENNReal.ofReal M := by
    rw [heq]
    exact (lintegral_liminf_le' (u := atTop) hB).trans_eq hIntlim.liminf_eq
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hf n).aestronglyMeasurable) hpoint
  have hpmeas : AEStronglyMeasurable (absPow r v) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |v x| ^ r) (lebesgue N)
    simpa only [Real.norm_eq_abs] using (hmeas.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have hnorm : (∫⁻ x, ENNReal.ofReal ‖absPow r v x‖ ∂lebesgue N) =
      ∫⁻ x, ENNReal.ofReal (absPow r v x) ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun x => by
      change ENNReal.ofReal |(|v x| ^ r)| = ENNReal.ofReal (|v x| ^ r)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hint : Integrable (absPow r v) (lebesgue N) := by
    refine ⟨hpmeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [hnorm]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  constructor
  · apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
      ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |v x| ^ r) (lebesgue N) at hint
    simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using hint
  · change (∫ x, absPow r v x ∂lebesgue N) ≤ M
    rw [integral_eq_lintegral_of_nonneg_ae (f := absPow r v)
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hpmeas]
    simpa only [ENNReal.toReal_ofReal hMnonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

/-- Every bounded original radial sequence has one actual spatial AE limit;
its two endpoint moments are only Fatou bounds at this stage. -/
theorem radial_sequence_ae_subsequence {N : ℕ} {q M2 Mq : ℝ}
    (hN : 1 ≤ N) (hq : 0 < q) {u : ℕ → Profile N}
    (w : ∀ n, WeakRadialWitness (u n))
    (hu2 : ∀ n, MemLp (u n) 2 (lebesgue N))
    (huq : ∀ n, MemLp (u n) (ENNReal.ofReal q) (lebesgue N))
    (hM2 : Tendsto (fun n => massL2 (u n)) atTop (𝓝 M2))
    (hMq : Tendsto (fun n => localLq q (u n)) atTop (𝓝 Mq)) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ v : Profile N,
      ∃ wv : WeakRadialWitness v, NonnegativeAE v ∧
        AEStronglyMeasurable v (lebesgue N) ∧
        (∀ᵐ x ∂lebesgue N,
          Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
        MemLp v 2 (lebesgue N) ∧ massL2 v ≤ M2 ∧
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ Mq := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨M, hM⟩ := hM2.bddAbove_range
  have hmem2 (n : ℕ) : MemLp (u n) (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2 n
  have hmoment2 (n : ℕ) : localLq 2 (u n) ≤ M := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hM ⟨n, rfl⟩
  have hbound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ n, (w n).radial R ≤ C :=
    ⟨momentEnvelope N 2 M R, fun n =>
      radial_le_momentEnvelope hN (by norm_num) hR (hmem2 n) (w n) (hmoment2 n)⟩
  obtain ⟨sigma, hsigma, F, hFanti, hFnonneg, hcountable, hlim⟩ :=
    CriticalProfile.positive_radius_helly_subsequence
      (fun n => (w n).antitone) (fun n => (w n).nonnegative) hbound
  let v : Profile N := OriginalRearrangement.radialRepresentative (N := N) F
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have heq : ∀ᵐ x ∂lebesgue N, ∀ n, u n x = (w n).radial ‖x‖ :=
    ae_all_iff.mpr (fun n => (w n).ae_eq)
  have hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hne, heq, CriticalProfile.ae_norm_not_mem_countable hN hcountable]
      with x hxne hxeq hxgood
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hc : ContinuousWithinAt F (Ioi 0) ‖x‖ := by
      by_contra hn
      exact hxgood ⟨hxpos, hn⟩
    have htarget : v x = F ‖x‖ := by
      simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
    rw [htarget]
    exact (hlim ‖x‖ hxpos hc).congr (fun n => (hxeq (sigma n)).symm)
  have hrepr : v =ᵐ[lebesgue N] fun x => F ‖x‖ := by
    filter_upwards [hne] with x hxne
    simp only [v, OriginalRearrangement.radialRepresentative, if_neg hxne]
  let wv : WeakRadialWitness v := ⟨F, hFanti, hFnonneg, hrepr⟩
  have hnonnegative : NonnegativeAE v := Eventually.of_forall
    (OriginalRearrangement.radialRepresentative_nonnegative hFnonneg)
  have hmeas : AEStronglyMeasurable v (lebesgue N) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu2 (sigma n)).aestronglyMeasurable) hpoint
  have hM2sub : Tendsto (fun n => localLq 2 (u (sigma n))) atTop (𝓝 M2) := by
    simpa only [localLq, absPow, Real.rpow_two, massL2, Function.comp_def] using
      hM2.comp hsigma.tendsto_atTop
  have hMqsub : Tendsto (fun n => localLq q (u (sigma n))) atTop (𝓝 Mq) :=
    hMq.comp hsigma.tendsto_atTop
  have hfatou2 := power_moment_fatou_of_tendsto (by norm_num : (0 : ℝ) < 2)
    (fun n => hmem2 (sigma n)) hM2sub hpoint
  have hfatouq := power_moment_fatou_of_tendsto hq
    (fun n => huq (sigma n)) hMqsub hpoint
  refine ⟨sigma, hsigma, v, wv, hnonnegative, hmeas, hpoint, ?_, ?_, hfatouq.1, hfatouq.2⟩
  · simpa only [ENNReal.ofReal_ofNat] using hfatou2.1
  · simpa only [localLq, absPow, Real.rpow_two, massL2] using hfatou2.2

/-- No favorable ground family is selected: the actual common moments pay
the extraction inputs for every original weak-radial ground sequence. -/
theorem original_ground_ae_subsequence {N : ℕ} {p q : ℝ}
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
        MemLp v (ENNReal.ofReal q) (lebesgue N) ∧ localLq q v ≤ commonLocal N p q 2 := by
  have hp2 := newton_admissible hN hpLower hq
  obtain ⟨hAc, hBc, hDc⟩ := common_moments_continuousAt_two hN hpLower hpUpper hq
  have hAcommon : Tendsto (fun n => commonMass N p q (alpha n)) atTop
      (𝓝 (commonMass N p q 2)) := hAc.tendsto.comp halpha
  have hBcommon : Tendsto (fun n => commonLocal N p q (alpha n)) atTop
      (𝓝 (commonLocal N p q 2)) := hBc.tendsto.comp halpha
  have hA : Tendsto (fun n => massL2 (u n)) atTop (𝓝 (commonMass N p q 2)) :=
    hAcommon.congr (fun n => (ground_moments_eq_common (hu n)).1.symm)
  have hB : Tendsto (fun n => localLq q (u n)) atTop (𝓝 (commonLocal N p q 2)) :=
    hBcommon.congr (fun n => (ground_moments_eq_common (hu n)).2.1.symm)
  exact radial_sequence_ae_subsequence (by omega) hp2.q_pos w
    (fun n => (hu n).isPohozaevCompetitor.1.1)
    (fun n => (hu n).isPohozaevCompetitor.1.2) hA hB

end TfcTf000.NearNewtonRadialExtraction
