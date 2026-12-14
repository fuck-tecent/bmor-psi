import Conjectures.Tfc.Tf028.AlphaZeroCorrelation
import Conjectures.Tfc.Tf028.AlphaZeroCriticalFarConvergence
import Conjectures.Tfc.Tf028.CriticalProfileFar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine L2 translation and correlation continuity

F042 / TF029, original proof Section 4. The functions here are the literal
Euclidean translation error and autocorrelation. Continuity is derived from
Mathlib's continuous measure-preserving Lp composition and actual AE transports;
it is not a supplied compactness, regularity or correlation-limit premise.
This supports, but does not assert, the original origin-concentration exclusion.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The real integral defining mass is the squared Hilbert norm of its
actual L2 representative, including all AE identifications. -/
theorem lp_massL2 {N : ℕ} (F : Lp ℝ 2 (lebesgue N)) :
    massL2 (fun x => F x) = ‖F‖ ^ 2 := by
  calc
    massL2 (fun x => F x) = ∫ x, inner ℝ (F x) (F x) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [massL2, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F

/-- Genuine continuity for every L2 function; no radiality, boundedness,
compact support or differentiability is assumed. -/
theorem continuous_translationError {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.translationError f) := by
  letI : (lebesgue N).InnerRegularCompactLTTop := by
    unfold lebesgue
    infer_instance
  letI : IsLocallyFiniteMeasure (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let F : Lp ℝ 2 (lebesgue N) := hf.toLp f
  let g : C(Space N, C(Space N, Space N)) :=
    (⟨(fun zx : Space N × Space N => zx.2 - zx.1),
      continuous_snd.sub continuous_fst⟩ : C(Space N × Space N, Space N)).curry
  have hgm (z : Space N) :
      MeasurePreserving (g z) (lebesgue N) (lebesgue N) := by
    change MeasurePreserving (fun x : Space N => x - z) (lebesgue N) (lebesgue N)
    exact measurePreserving_translate z
  let S : Space N → Lp ℝ 2 (lebesgue N) :=
    fun z => Lp.compMeasurePreserving (g z) (hgm z) F
  have hS : Continuous S :=
    (continuous_const : Continuous (fun _ : Space N => F)).compMeasurePreservingLp
      g.continuous hgm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hF : (fun x => F x) =ᵐ[lebesgue N] f := hf.coeFn_toLp
  have hSae (z : Space N) : (fun x => S z x) =ᵐ[lebesgue N] translate z f := by
    calc
      (fun x => S z x) =ᵐ[lebesgue N] translate z (fun x => F x) :=
        Lp.coeFn_compMeasurePreserving F (hgm z)
      _ =ᵐ[lebesgue N] translate z f := translate_ae_eq z hF
  have heq (z : Space N) : AlphaZero.translationError f z = ‖F - S z‖ ^ 2 := by
    calc
      AlphaZero.translationError f z = massL2 (fun x => (F - S z) x) := by
        apply massL2_congr_ae
        filter_upwards [hF, hSae z, Lp.coeFn_sub F (S z)] with x hx hxz hsub
        change f x - translate z f x = (F - S z) x
        rw [hsub, Pi.sub_apply, hx, hxz]
      _ = ‖F - S z‖ ^ 2 := lp_massL2 (F - S z)
  have hc : Continuous (fun z : Space N => ‖F - S z‖ ^ 2) :=
    (continuous_const.sub hS).norm.pow 2
  exact hc.congr (fun z => (heq z).symm)

/-- The actual error tends to zero as the displacement tends to zero. -/
theorem tendsto_translationError_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.translationError f) (𝓝 0) (𝓝 0) := by
  have hz : AlphaZero.translationError f 0 = 0 := by
    rw [AlphaZero.translationError_eq hf, AlphaZero.correlation_zero]
    ring
  simpa only [hz] using (continuous_translationError hf).tendsto (0 : Space N)

/-- Actual correlation is continuous for every L2 density or signed function. -/
theorem continuous_correlation {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.correlation f) := by
  have hc : Continuous (fun z : Space N =>
      massL2 f - AlphaZero.translationError f z / 2) :=
    continuous_const.sub ((continuous_translationError hf).div_const 2)
  exact hc.congr (fun z => (AlphaZero.correlation_eq_error hf z).symm)

/-- This is the literal limit used after extraction in source Section 4. -/
theorem tendsto_correlation_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.correlation f) (𝓝 0) (𝓝 (massL2 f)) := by
  simpa only [AlphaZero.correlation_zero] using
    (continuous_correlation hf).tendsto (0 : Space N)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual whole far convergence before recovery of the Lm moment

F042 / TF029, original Section 4 before (4.2). A limit with recovered
unit L2 but only Lm moment <= 1 is NOT passed to the full unit class API.
Nonnegative Fatou transfers the ACTUAL common fixed-kernel far-tail bound
from the original full-class sequence to that actual strong-L2 limit.
The genuine moving-alpha cap DCT and the same tail radius then prove
whole far convergence. No limiting Lm equality or far-limit oracle is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- This actual correlation limit is paid by the frozen displacement-uniform
L2 error estimate, including the displacement zero. -/
theorem unit_correlation_tendsto {N : ℕ} {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N) ∧ massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) (z : Space N) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
  have h := AlphaZero.uniform_correlation_of_unit_density_limit
    (Eventually.of_forall hf) hrho hM hstrong
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [h epsilon hepsilon] with n hn
  simpa only [Real.dist_eq] using hn z

/-- The SAME uniform actual tails are transferred by Fatou to the actual
limit, without asserting its Lm moment is one. All p>1 sectors are reused. -/
theorem actual_limit_far_tail_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) (hnonnegative : NonnegativeAE rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0))
    {a alpha R : ℝ} (ha : 0 < a) (haN : a < (N : ℝ))
    (hac : a < (N : ℝ) * (p - 1)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation rho z) (lebesgue N) ∧
    |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| ≤ AlphaZero.criticalTailCost N p a R := by
  let F : ℕ → Space N → ℝ := fun n z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation (f n) z
  let H : Profile N := fun z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation rho z
  let B : ℝ := AlphaZero.criticalTailCost N p a R
  have hdata (n : ℕ) := full_class_far_tail_bound hN hp (hclass n) ha haN hac halpha hR
  have hFI (n : ℕ) : Integrable (F n) (lebesgue N) := (hdata n).1
  have hFn (n : ℕ) (z : Space N) : 0 ≤ F n z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg (hclass n).nonnegative z)
  have hF : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (F n z)) (lebesgue N) := fun n =>
    (hFI n).aemeasurable.ennreal_ofReal
  have hFB (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hFn n))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hdata n).2)
  have hpoint (z : Space N) : Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
      (𝓝 (ENNReal.ofReal (H z))) := by
    have hc := unit_correlation_tendsto
      (fun n => ⟨(hclass n).memLp_two, (hclass n).moment_two⟩) hrho hM hstrong z
    exact ENNReal.tendsto_ofReal (hc.const_mul (AlphaZero.criticalTailKernel N alpha R z))
  have heq : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) =
      ∫⁻ z, liminf (fun n => ENNReal.ofReal (F n z)) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => (hpoint z).liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [heq]
    refine (lintegral_liminf_le' (u := atTop) hF).trans ?_
    have hliminf : liminf (fun n => ∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
      liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hFB)
    simpa only [liminf_const] using hliminf
  have hHmeas : Measurable H :=
    (AlphaZero.criticalTailKernel_measurable N alpha R).mul (continuous_correlation hrho).measurable
  have hHnonneg (z : Space N) : 0 ≤ H z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg hnonnegative z)
  have hHI : Integrable H (lebesgue N) :=
    ⟨hHmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hHnonneg)).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans (hdata 0).2
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal hBnonneg] at hreal
  refine ⟨hHI, ?_⟩
  change |∫ z, H z ∂lebesgue N| ≤ B
  rw [abs_of_nonneg (integral_nonneg hHnonneg),
    integral_eq_lintegral_of_nonneg_ae (f := H) (Eventually.of_forall hHnonneg) hHmeas.aestronglyMeasurable]
  exact hreal

/-- Genuine finite-ball cap DCT for an arbitrary actual unit-L2 limit,
with domination required only eventually in alpha. No ball-limit premise. -/
theorem unit_far_cap_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N) ∧ massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N)) := by
  have hF (n : ℕ) : AEStronglyMeasurable (AlphaZero.cappedFarIntegrand (alpha n) R (f n))
      (lebesgue N) :=
    ((AlphaZero.criticalFarKernel_measurable N (alpha n)).mul
      (continuous_correlation (hf n).1).measurable).aestronglyMeasurable.indicator measurableSet_ball
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.cappedFarIntegrand (alpha n) R (f n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    filter_upwards [ha.eventually (gt_mem_nhds hNr)] with n hn
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := AlphaZero.criticalFarKernel_abs_le_one hn.le z
      have hC := AlphaZero.correlation_abs_le (hf n).1 z
      rw [(hf n).2] at hC
      simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => AlphaZero.cappedFarIntegrand (alpha n) R (f n) z) atTop
      (𝓝 (AlphaZero.cappedFarIntegrand 0 R rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simpa only [AlphaZero.cappedFarIntegrand, indicator_of_mem hz] using
        (AlphaZero.criticalFarKernel_tendsto ha z).mul (unit_correlation_tendsto hf hrho hM hstrong z)
    · simp only [AlphaZero.cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence (TfcTf000.ballIndicator N R)
    (Eventually.of_forall hF) hbound
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)) hpoint

/-- The actual full far integral converges with a radius selected before n.
The limit before mass recovery is NEVER mislabeled as a full unit-Lm DensityClass. -/
theorem actual_unit_class_far_tendsto {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) (hnonnegative : NonnegativeAE rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    Tendsto (fun n => AlphaZero.farCorrelationIntegral (alpha n) (f n)) atTop
      (𝓝 (AlphaZero.farCorrelationIntegral 0 rho)) := by
  let a := AlphaZero.alphaZeroWindow N p
  have ha0 : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have haN : a < (N : ℝ) := AlphaZero.alphaZeroWindow_lt_N hN hp
  have hac : a < (N : ℝ) * (p - 1) := AlphaZero.alphaZeroWindow_lt_critical hN hp
  have hsmallAlpha : ∀ᶠ n in atTop, alpha n ≤ a :=
    (ha.eventually (gt_mem_nhds ha0)).mono (fun _ hn => hn.le)
  have htailLimit (R : ℝ) (hR : 1 ≤ R) := actual_limit_far_tail_bound hN hp hclass
    hrho hM hnonnegative hstrong ha0 haN hac ha0.le hR
  have hfarLimit : Integrable (fun z => AlphaZero.criticalFarKernel N 0 z *
      AlphaZero.correlation rho z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using (htailLimit 1 le_rfl).1
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hquarter : 0 < epsilon / 4 := div_pos hepsilon (by norm_num)
  have hcost := AlphaZero.criticalTailCost_tendsto hN hp ha0 haN hac
  obtain ⟨R, hR, hcostR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hcost.eventually (gt_mem_nhds hquarter))).exists
  have hcap := unit_far_cap_tendsto hN ha
    (fun n => ⟨(hclass n).memLp_two, (hclass n).moment_two⟩) hrho hM hstrong R
  have hcapSmall : ∀ᶠ n in atTop,
      |(∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N) -
        (∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) (half_pos hepsilon)
  have htailRho : |∫ z, AlphaZero.criticalTailKernel N 0 R z * AlphaZero.correlation rho z
      ∂lebesgue N| < epsilon / 4 := (htailLimit R hR).2.trans_lt hcostR
  filter_upwards [hsmallAlpha, hcapSmall] with n hn hcn
  have htailN := full_class_far_tail_bound hN hp (hclass n) ha0 haN hac hn hR
  have hfarN : Integrable (fun z => AlphaZero.criticalFarKernel N (alpha n) z *
      AlphaZero.correlation (f n) z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using
      (full_class_far_tail_bound hN hp (hclass n) ha0 haN hac hn (le_rfl : (1 : ℝ) ≤ 1)).1
  have htailNsmall : |∫ z, AlphaZero.criticalTailKernel N (alpha n) R z *
      AlphaZero.correlation (f n) z ∂lebesgue N| < epsilon / 4 := htailN.2.trans_lt hcostR
  let cn : ℝ := ∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N
  let c0 : ℝ := ∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N
  let tn : ℝ := ∫ z, AlphaZero.criticalTailKernel N (alpha n) R z * AlphaZero.correlation (f n) z ∂lebesgue N
  let t0 : ℝ := ∫ z, AlphaZero.criticalTailKernel N 0 R z * AlphaZero.correlation rho z ∂lebesgue N
  have htriangle : |(cn + tn) - (c0 + t0)| ≤ |cn - c0| + |tn| + |t0| := by
    calc
      _ = |((cn - c0) + tn) + (-t0)| := by congr 1; ring
      _ ≤ |(cn - c0) + tn| + |-t0| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add (abs_add_le (cn - c0) tn) (le_refl (|t0|))
  rw [Real.dist_eq, AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarN,
    AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarLimit]
  change |(cn + tn) - (c0 + t0)| < epsilon
  have hsum : |cn - c0| + |tn| + |t0| < epsilon := by
    change |cn - c0| < epsilon / 2 at hcn
    change |tn| < epsilon / 4 at htailNsmall
    change |t0| < epsilon / 4 at htailRho
    linarith
  exact htriangle.trans_lt hsum

end TfcTf000.CriticalProfile
end
end
