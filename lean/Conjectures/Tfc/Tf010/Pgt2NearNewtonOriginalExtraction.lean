import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf010.NearNewtonRadialExtraction
import Conjectures.Tfc.Tf010.Pgt2NearNewtonSharpMoments

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonOriginalExtraction

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary

/-! The fixed original-ground moment and jump providers are reused unchanged.
This module only supplies their common-radius and same-subsequence callers. -/

private theorem original_q_gt_p {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) : p < q := by
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp0 : 0 < p := by linarith
  have hden : 0 < (N : ℝ) + 2 := by linarith
  have hprod : 0 < ((N : ℝ) - 2) * p :=
    mul_pos (by linarith) hp0
  have hthreshold : p < 2 * (N : ℝ) * p / ((N : ℝ) + 2) :=
    (lt_div_iff₀ hden).2 (by nlinarith [hprod])
  exact hthreshold.trans hq

private theorem momentEnvelope_two_tendsto_zero {N : ℕ}
    (hN : 1 ≤ N) (M : ℝ) :
    Tendsto (fun R : ℝ =>
      NearNewtonRadialExtraction.momentEnvelope N 2 M R) atTop (𝓝 0) := by
  have hNne : N ≠ 0 := by omega
  have hpow : Tendsto (fun R : ℝ => R ^ N) atTop atTop :=
    Filter.tendsto_pow_atTop hNne
  have hden : Tendsto (fun R : ℝ =>
      R ^ N * AlphaZero.unitVolume N) atTop atTop :=
    hpow.atTop_mul_const (AlphaZero.unitVolume_pos N)
  have hquot : Tendsto (fun R : ℝ =>
      M / (R ^ N * AlphaZero.unitVolume N)) atTop (𝓝 0) :=
    hden.const_div_atTop M
  simpa only [NearNewtonRadialExtraction.momentEnvelope] using
    hquot.rpow_const_nhds_zero (by norm_num : 0 < (1 : ℝ) / 2)

private theorem ae_zero_of_eventually_supported_limit {N : ℕ}
    {z : ℕ → Profile N} {v : Profile N} {R : ℝ}
    (hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun n => z n x) atTop (𝓝 (v x)))
    (hsupport : ∀ᶠ n in atTop,
      ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → z n x = 0) :
    ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → v x = 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 hsupport
  have hall : ∀ᵐ x ∂lebesgue N,
      ∀ n : ℕ, k ≤ n → R ≤ ‖x‖ → z n x = 0 := by
    apply ae_all_iff.2
    intro n
    by_cases hn : k ≤ n
    · filter_upwards [hk n hn] with x hx
      intro _ hRx
      exact hx hRx
    · exact Filter.Eventually.of_forall (fun _ hn' => (hn hn').elim)
  filter_upwards [hpoint, hall] with x hx hxall
  intro hRx
  have hzero : (fun n : ℕ => z n x) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) :=
    eventually_atTop.2 ⟨k, fun n hn => hxall n hn hRx⟩
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  have hzlim : Tendsto (fun n => z n x) atTop (𝓝 0) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hzero) hconst
  exact tendsto_nhds_unique hx hzlim

private theorem original_jumpValue_pos {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    0 < BoundaryScalar.jumpValue p q := by
  have hp0 : 0 < p := by linarith
  have hqp : p < q := original_q_gt_p hN hp hq
  have hq0 : 0 < q := hp0.trans hqp
  unfold BoundaryScalar.jumpValue
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos hq0 (sub_pos.mpr hp))
      (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hqp))) _

private theorem support_bound_of_mass_envelope {N : ℕ}
    {p q alpha M R : ℝ} {u : Profile N}
    (hN : 1 ≤ N) (hp : 2 < p)
    (hadm : (nearParameters N p q alpha).IsAdmissible)
    (hu : IsGroundState (nearParameters N p q alpha) u)
    (w : WeakRadialWitness u) (hR : 0 < R)
    (hmass : massL2 u ≤ M)
    (henv : NearNewtonRadialExtraction.momentEnvelope N 2 M R <
      BoundaryScalar.jumpValue p q) :
    w.supportRadius ≤ R ∧
      (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u x = 0) := by
  have hsupport : 0 < w.supportRadius :=
    w.supportRadius_pos (params := nearParameters N p q alpha) hadm hu.2.1 hp
  have hjump : w.innerTrace w.supportRadius = BoundaryScalar.jumpValue p q :=
    (w.jump_law_of_groundState (params := nearParameters N p q alpha) hu hp).2.1
  have hu2Nat : MemLp u 2 (lebesgue N) := by
    have hraw : MemLp u 2 (lebesgue (nearParameters N p q alpha).N) :=
      hu.2.1.1.1
    dsimp only [nearParameters] at hraw
    exact hraw
  have hu2 : MemLp u (ENNReal.ofReal (2 : ℝ)) (lebesgue N) := by
    simpa only [ENNReal.ofReal_ofNat] using hu2Nat
  have hmassTwo : localLq 2 u ≤ M := by
    simpa only [localLq, absPow, Real.rpow_two, massL2] using hmass
  have hRsupport : w.supportRadius ≤ R := by
    by_contra hnot
    have hinside : R < w.supportRadius := lt_of_not_ge hnot
    have henvelope : w.radial R ≤
        NearNewtonRadialExtraction.momentEnvelope N 2 M R :=
      NearNewtonRadialExtraction.radial_le_momentEnvelope
        (N := N) (r := 2) (M := M) (R := R) (u := u)
        hN (by norm_num) hR hu2 w hmassTwo
    have hjumpLe : BoundaryScalar.jumpValue p q ≤ w.radial R := by
      rw [← hjump]
      exact w.innerTrace_le_radial hsupport hR hinside
    exact (not_lt_of_ge (le_trans hjumpLe henvelope)) henv
  refine ⟨hRsupport, ?_⟩
  filter_upwards [w.ae_zero_outside_ball
    (params := nearParameters N p q alpha) hadm hu.2.1 hp] with x hx
  intro hRx
  exact hx (le_trans hRsupport hRx)

theorem original_ground_uniform_support_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon R : ℝ, 0 < epsilon ∧ 0 < R ∧
      ∀ alpha : ℝ, |alpha - 2| < epsilon →
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          ∀ w : WeakRadialWitness u,
            w.supportRadius ≤ R ∧
              (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u x = 0) := by
  have hN1 : 1 ≤ N := by omega
  have hL : 0 < BoundaryScalar.jumpValue p q :=
    original_jumpValue_pos (N := N) (p := p) (q := q) hN hp hq
  obtain ⟨epsilon, lower, upper, hepsilon, _hlower, _hupper, hwindow⟩ :=
    Pgt2NearNewtonSharpMoments.ground_moment_bounds_window
      (N := N) (p := p) (q := q) hN hp hq
  have hsmall : ∀ᶠ R : ℝ in atTop,
      NearNewtonRadialExtraction.momentEnvelope N 2 upper R <
        BoundaryScalar.jumpValue p q :=
    (momentEnvelope_two_tendsto_zero (N := N) hN1 upper).eventually
      (gt_mem_nhds hL)
  obtain ⟨R, hR, henv⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  refine ⟨epsilon, R, hepsilon, hR, ?_⟩
  intro alpha halpha u hu w
  obtain ⟨hadm, hbounds⟩ := hwindow alpha halpha
  have hmass : massL2 u ≤ upper := (hbounds u hu).2.1
  exact support_bound_of_mass_envelope
    (N := N) (p := p) (q := q) (alpha := alpha) (M := upper) (R := R) (u := u)
    hN1 hp hadm hu w hR hmass henv

theorem original_ground_ae_subsequence_with_uniform_support {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 2))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n)) :
    ∃ R : ℝ, 0 < R ∧
      ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
        ∃ v : Profile N, ∃ wv : WeakRadialWitness v,
          NonnegativeAE v ∧ AEStronglyMeasurable v (lebesgue N) ∧
          (∀ᵐ x ∂lebesgue N,
            Tendsto (fun n => u (sigma n) x) atTop (𝓝 (v x))) ∧
          MemLp v 2 (lebesgue N) ∧
          MemLp v (ENNReal.ofReal q) (lebesgue N) ∧
          (∀ᶠ n in atTop, (w (sigma n)).supportRadius ≤ R ∧
            (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
              u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0)) ∧
          (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
            v x = 0 ∧ absPow p v x = 0) := by
  have hN1 : 1 ≤ N := by omega
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans (original_q_gt_p hN hp hq)
  have hcommon :=
    Pgt2NearNewtonSharpMoments.common_moments_continuousAt_two hN hp hq
  have hM2 : Tendsto (fun n => massL2 (u n)) atTop
      (𝓝 (NearNewtonGroundMoments.commonMass N p q 2)) := by
    have heq : (fun n : ℕ => massL2 (u n)) =
        (fun n : ℕ => NearNewtonGroundMoments.commonMass N p q (alpha n)) := by
      funext n
      exact (NearNewtonGroundMoments.ground_moments_eq_common (hu n)).1
    rw [heq]
    exact hcommon.1.tendsto.comp halpha
  have hMq : Tendsto (fun n => localLq q (u n)) atTop
      (𝓝 (NearNewtonGroundMoments.commonLocal N p q 2)) := by
    have heq : (fun n : ℕ => localLq q (u n)) =
        (fun n : ℕ => NearNewtonGroundMoments.commonLocal N p q (alpha n)) := by
      funext n
      exact (NearNewtonGroundMoments.ground_moments_eq_common (hu n)).2.1
    rw [heq]
    exact hcommon.2.1.tendsto.comp halpha
  obtain ⟨sigma, hsigma, v, wv, hvnon, hvmeas, hpoint, hv2, _hvmass, hvq, _hvlocal⟩ :=
    NearNewtonRadialExtraction.radial_sequence_ae_subsequence hN1 hq0 w
      (fun n => (hu n).2.1.1.1) (fun n => (hu n).2.1.1.2) hM2 hMq
  obtain ⟨epsilon, R, hepsilon, hR, hwindow⟩ :=
    original_ground_uniform_support_window hN hp hq
  have hselected : Tendsto (fun n => alpha (sigma n)) atTop (𝓝 2) :=
    halpha.comp hsigma.tendsto_atTop
  have hclose : ∀ᶠ n in atTop, |alpha (sigma n) - 2| < epsilon := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      hselected.eventually (Metric.ball_mem_nhds (2 : ℝ) hepsilon)
  have hstateSupport : ∀ᶠ n in atTop,
      (w (sigma n)).supportRadius ≤ R ∧
        (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → u (sigma n) x = 0) := by
    filter_upwards [hclose] with n hn
    exact hwindow (alpha (sigma n)) hn (u (sigma n)) (hu (sigma n)) (w (sigma n))
  have hstateDensitySupport : ∀ᶠ n in atTop,
      (w (sigma n)).supportRadius ≤ R ∧
        (∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
          u (sigma n) x = 0 ∧ absPow p (u (sigma n)) x = 0) := by
    filter_upwards [hstateSupport] with n hn
    refine ⟨hn.1, ?_⟩
    filter_upwards [hn.2] with x hx
    intro hRx
    have hz : u (sigma n) x = 0 := hx hRx
    refine ⟨hz, ?_⟩
    simp only [absPow, hz, abs_zero, Real.zero_rpow hp0.ne']
  have hlimitSupport : ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ → v x = 0 :=
    ae_zero_of_eventually_supported_limit hpoint
      (hstateSupport.mono (fun _ hn => hn.2))
  have hlimitDensitySupport : ∀ᵐ x ∂lebesgue N, R ≤ ‖x‖ →
      v x = 0 ∧ absPow p v x = 0 := by
    filter_upwards [hlimitSupport] with x hx
    intro hRx
    have hz : v x = 0 := hx hRx
    refine ⟨hz, ?_⟩
    simp only [absPow, hz, abs_zero, Real.zero_rpow hp0.ne']
  exact ⟨R, hR, sigma, hsigma, v, wv, hvnon, hvmeas, hpoint,
    hv2, hvq, hstateDensitySupport, hlimitDensitySupport⟩

end TfcTf000.Pgt2NearNewtonOriginalExtraction
