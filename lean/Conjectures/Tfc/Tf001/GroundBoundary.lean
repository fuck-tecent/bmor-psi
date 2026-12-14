import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.PotentialRegularity
import Conjectures.Tfc.Tf001.ShellAverages
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# Actual support and traces for weak radial original solutions

Claim TfcTf000-F023. This consumer retains the frozen weak positive-radius radial
foundation. The original profile may be unbounded at the origin. It proves
finite positive support, positive finite inner trace, the actual core boundary
equation at every sphere point, and uniform inner/outer potential traces.

The only solution data are the original IsSolution and an a.e. weak radial
representative. No support, boundedness, integral cost jet, or boundary trace
is assumed. The witness-existence/source normalization question is separate.

The root coordinator contributed the positive-branch lower bound and the
positive-exponent divided-equation limit route. Both authors remain recorded.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.BoundaryScalar TfcTf000.ShellAverages

/-- Genuine pointwise row integrability at every nonzero point. -/
theorem WeakRadialWitness.potential_row_integrable {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ≠ 0) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
      (lebesgue params.N) :=
  PotentialRegularity.densityPotential_row_integrable hp.1 hp.alpha_pos hp.alpha_lt_N
    (density_integrable hp hu hp2) (w.density_locally_bounded hp.p_pos.le hx)

/-- Canonical potential continuity away from zero, with no global density bound. -/
theorem WeakRadialWitness.potential_continuousAt {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : x ≠ 0) :
    ContinuousAt (potential params u) x := by
  change ContinuousAt
    (SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u)) x
  exact PotentialRegularity.densityPotential_continuousAt hp.1 hp.alpha_pos hp.alpha_lt_N
    (density_integrable hp hu hp2) (w.density_locally_bounded hp.p_pos.le hx)

/-- The actual generic density decay theorem consumes the proved radial tail. -/
theorem WeakRadialWitness.potential_tendsto_zero {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) (hp2 : 2 < params.p) :
    Tendsto (potential params u) (cocompact (Space params.N)) (𝓝 0) := by
  have hrho := density_integrable hp hu hp2
  change Tendsto
    (SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u))
    (cocompact (Space params.N)) (𝓝 0)
  exact PotentialRegularity.densityPotential_tendsto_zero hp.1 hp.alpha_pos hp.alpha_lt_N
    hrho (w.density_tail_small hp.1 hp.p_pos.le hrho)

theorem WeakRadialWitness.exists_positive_radius {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) (hu : NonzeroAE u) :
    ∃ r > 0, 0 < w.radial r := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_contra h
  push Not at h
  have hz : ∀ r > 0, w.radial r = 0 := by
    intro r hr
    exact le_antisymm (h r hr) (w.nonnegative r hr)
  apply hu
  filter_upwards [w.ae_eq, hne] with x hx hxne
  change u x = 0
  rw [hx, hz ‖x‖ (norm_pos_iff.mpr hxne)]

/-- A radius beyond which the weak radial profile vanishes follows from actual
decay and the positive scalar branch, using equation-valid annular points. -/
theorem WeakRadialWitness.exists_outer_zero {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∃ A > 0, ∀ r > A, w.radial r = 0 := by
  have hdecay := w.potential_tendsto_zero hp hu.1 hp2
  have hsmall : ∀ᶠ x in cocompact (Space params.N), potential params u x < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ :=
    Metric.closedBall_compl_subset_of_mem_cocompact hsmall (0 : Space params.N)
  let A : ℝ := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro r hr
  have hrpos : 0 < r := hA.trans hr
  by_contra hzero
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hrpos) (fun h => hzero h.symm)
  let delta : ℝ := (r - A) / 2
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdeltaR : delta < r := by dsimp [delta]; linarith
  have hP : ∀ᵐ x ∂lebesgue params.N,
      u x = w.radial ‖x‖ ∧
        u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  obtain ⟨x, hxstrip, hxP⟩ :=
    ShellAverages.exists_mem_innerStrip_of_ae hp.1 hrpos hdelta hdeltaR hP
  have hxlow : r - delta < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxA : A < ‖x‖ := by dsimp [delta] at hxlow; linarith
  have hxpos : 0 < ‖x‖ := hA.trans hxA
  have hup : 0 < u x := by
    rw [hxP.1]
    exact hpositive.trans_le (w.antitone hxpos hrpos hxhigh.le)
  have hxout : x ∈ (Metric.closedBall (0 : Space params.N) B)ᶜ := by
    have : B < ‖x‖ := (le_max_left B 1).trans_lt hxA
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using this
  have hVlt : potential params u x < 1 := hB hxout
  have hVeq := boundaryNonlinearity_of_equation hup hxP.2
  have hVge : 1 ≤ potential params u x := by
    rw [hVeq]
    exact one_le_boundaryNonlinearity hp2 hp.q_gt_p hup
  linarith

def WeakRadialWitness.positivityRadii {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) : Set ℝ :=
  {r | 0 < r ∧ 0 < w.radial r}

/-- A genuine finite radius is a supremum only after nonemptiness and an actual
upper bound are proved below. -/
def WeakRadialWitness.supportRadius {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) : ℝ :=
  sSup w.positivityRadii

theorem WeakRadialWitness.positivityRadii_nonempty {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) (hu : NonzeroAE u) :
    w.positivityRadii.Nonempty := by
  obtain ⟨r, hr, hpositive⟩ := w.exists_positive_radius hN hu
  exact ⟨r, hr, hpositive⟩

theorem WeakRadialWitness.positivityRadii_bddAbove {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    BddAbove w.positivityRadii := by
  obtain ⟨A, hA, hzero⟩ := w.exists_outer_zero hp hu hp2
  refine ⟨A, ?_⟩
  intro r hr
  by_contra h
  have hrA : A < r := lt_of_not_ge h
  have := hzero r hrA
  exact hr.2.ne' this

theorem WeakRadialWitness.supportRadius_pos {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.supportRadius := by
  obtain ⟨r, hr, hpositive⟩ := w.exists_positive_radius hp.1 hu.2.2.1
  have hle : r ≤ w.supportRadius :=
    le_csSup (w.positivityRadii_bddAbove hp hu hp2) ⟨hr, hpositive⟩
  exact hr.trans_le hle

theorem WeakRadialWitness.radial_positive_inside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    0 < w.radial r := by
  obtain ⟨s, hs, hrs⟩ :=
    exists_lt_of_lt_csSup (w.positivityRadii_nonempty hp.1 hu.2.2.1) hrR
  exact hs.2.trans_le (w.antitone hr hs.1 hrs.le)

theorem WeakRadialWitness.radial_zero_outside {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {r : ℝ} (hRr : w.supportRadius < r) :
    w.radial r = 0 := by
  have hr : 0 < r := (w.supportRadius_pos hp hu hp2).trans hRr
  by_contra hzero
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hr) (fun h => hzero h.symm)
  have hle : r ≤ w.supportRadius :=
    le_csSup (w.positivityRadii_bddAbove hp hu hp2) ⟨hr, hpositive⟩
  exact (not_le_of_gt hRr) hle

theorem WeakRadialWitness.ae_zero_outside_ball {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∀ᵐ x ∂lebesgue params.N, w.supportRadius ≤ ‖x‖ → u x = 0 := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := w.supportRadius_pos hp hu hp2
  have hnull : lebesgue params.N
      (Metric.sphere (0 : Space params.N) w.supportRadius) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (lebesgue params.N) 0 hR.ne'
  have hne : ∀ᵐ x ∂lebesgue params.N, x ∉
      Metric.sphere (0 : Space params.N) w.supportRadius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [w.ae_eq, hne] with x hx hxne hxR
  have hxneq : ‖x‖ ≠ w.supportRadius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxne
  rw [hx]
  exact w.radial_zero_outside hp hu hp2 (lt_of_le_of_ne hxR hxneq.symm)


private theorem rpow_sub_two_mul {a s : ℝ} (hs : 0 < s) :
    s ^ (a - 2) * s = s ^ (a - 1) := by
  calc
    s ^ (a - 2) * s = s ^ (a - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = s ^ ((a - 2) + 1) := (Real.rpow_add hs _ _).symm
    _ = s ^ (a - 1) := by congr 1; ring

/-- Division of the actual positive core equation uses only positive scalars. -/
theorem divided_equation_of_positive {p q s V : ℝ} (hs : 0 < s)
    (heq : s + s ^ (q - 1) = V * s ^ (p - 1)) :
    1 + s ^ (q - 2) = V * s ^ (p - 2) := by
  apply mul_right_cancel₀ hs.ne'
  calc
    (1 + s ^ (q - 2)) * s = s + s ^ (q - 1) := by
      rw [add_mul, one_mul, rpow_sub_two_mul hs]
    _ = V * s ^ (p - 1) := heq
    _ = (V * s ^ (p - 2)) * s := by
      rw [mul_assoc, rpow_sub_two_mul hs]

/-- A positive sequence satisfying the original equation cannot have zero trace
when p>2 and q>p. Passing to the divided equation avoids negative powers at zero. -/
theorem positive_boundary_trace_of_sequence {p q lam V : ℝ}
    (hp2 : 2 < p) (hpq : p < q) (hlam : 0 ≤ lam)
    {s W : ℕ → ℝ} (hspos : ∀ n, 0 < s n)
    (hs : Tendsto s atTop (𝓝 lam)) (hW : Tendsto W atTop (𝓝 V))
    (heq : ∀ n, s n + s n ^ (q - 1) = W n * s n ^ (p - 1)) :
    0 < lam ∧ V = boundaryNonlinearity p q lam := by
  have hq2 : 0 < q - 2 := by linarith
  have hp2' : 0 < p - 2 := by linarith
  have hleft : Tendsto (fun n => 1 + s n ^ (q - 2))
      atTop (𝓝 (1 + lam ^ (q - 2))) :=
    tendsto_const_nhds.add (hs.rpow_const (Or.inr hq2.le))
  have hright : Tendsto (fun n => W n * s n ^ (p - 2))
      atTop (𝓝 (V * lam ^ (p - 2))) :=
    hW.mul (hs.rpow_const (Or.inr hp2'.le))
  have hsame : Tendsto (fun n => 1 + s n ^ (q - 2))
      atTop (𝓝 (V * lam ^ (p - 2))) :=
    Filter.Tendsto.congr'
      (Eventually.of_forall fun n => (divided_equation_of_positive (hspos n) (heq n)).symm)
      hright
  have hlim : 1 + lam ^ (q - 2) = V * lam ^ (p - 2) :=
    tendsto_nhds_unique hleft hsame
  have hlampos : 0 < lam := by
    by_contra h
    have hzero : lam = 0 := le_antisymm (le_of_not_gt h) hlam
    rw [hzero, Real.zero_rpow hq2.ne', Real.zero_rpow hp2'.ne'] at hlim
    norm_num at hlim
  refine ⟨hlampos, boundaryNonlinearity_of_equation hlampos ?_⟩
  calc
    lam + lam ^ (q - 1) = (1 + lam ^ (q - 2)) * lam := by
      rw [add_mul, one_mul, rpow_sub_two_mul hlampos]
    _ = (V * lam ^ (p - 2)) * lam := congrArg (fun t : ℝ => t * lam) hlim
    _ = V * lam ^ (p - 1) := by rw [mul_assoc, rpow_sub_two_mul hlampos]

/-- At every positive-radius boundary point, equation-valid interior points
approach the point and the genuine scalar inner limit. The potential has the
same value on the entire sphere, without assuming its radial symmetry. -/
theorem WeakRadialWitness.boundary_trace_at_point {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    0 < w.innerTrace w.supportRadius ∧
      potential params u x =
        boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) := by
  classical
  have hR := w.supportRadius_pos hp hu hp2
  have hhalf : 0 < w.supportRadius / 2 := half_pos hR
  have hhalfR : w.supportRadius / 2 < w.supportRadius := half_lt_self hR
  have hP : ∀ᵐ y ∂lebesgue params.N,
      u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  have hex : ∀ n : ℕ, ∃ y,
      y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩
        innerStrip params.N w.supportRadius (w.supportRadius / 2) ∧
      (u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1)) := by
    intro n
    exact exists_mem_ball_inter_innerStrip_of_ae hR hx hhalf hhalfR
      (by positivity) hP
  choose y hy hyP using hex
  have hdist : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg)
      (fun n => (Metric.mem_ball.mp (hy n).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hyT : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnormT : Tendsto (fun n => ‖y n‖) atTop (𝓝 w.supportRadius) := by
    simpa only [hx] using hyT.norm
  have hnormL : Tendsto (fun n => ‖y n‖) atTop (𝓝[<] w.supportRadius) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnormT, Eventually.of_forall fun n => (hy n).2.2⟩
  have hradT : Tendsto (fun n => w.radial ‖y n‖) atTop
      (𝓝 (w.innerTrace w.supportRadius)) :=
    (w.tendsto_innerTrace hR).comp hnormL
  have huT : Tendsto (fun n => u (y n)) atTop (𝓝 (w.innerTrace w.supportRadius)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => (hyP n).1.symm) hradT
  have hxne : x ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith
  have hVT : Tendsto (fun n => potential params u (y n)) atTop (𝓝 (potential params u x)) :=
    (w.potential_continuousAt hp hu.1 hp2 hxne).tendsto.comp hyT
  have hupos : ∀ n, 0 < u (y n) := by
    intro n
    rw [(hyP n).1]
    have hnlow : w.supportRadius - w.supportRadius / 2 < ‖y n‖ := (hy n).2.1
    have hnpos : 0 < ‖y n‖ := by linarith
    exact w.radial_positive_inside hp hu hp2 hnpos (hy n).2.2
  exact positive_boundary_trace_of_sequence hp2 hp.q_gt_p
    (w.innerTrace_nonnegative hR) hupos huT hVT (fun n => (hyP n).2)

/-- The original nonzero weak radial solution has a strictly positive finite
inner trace at its actual finite positive support radius. -/
theorem WeakRadialWitness.support_innerTrace_pos {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.innerTrace w.supportRadius := by
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (Space params.N) (w.supportRadius_pos hp hu hp2).le
  exact (w.boundary_trace_at_point hp hu hp2 hx).1

theorem WeakRadialWitness.potential_eq_on_support_sphere {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    ∀ x, ‖x‖ = w.supportRadius →
      potential params u x =
        boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) :=
  fun _ hx => (w.boundary_trace_at_point hp hu hp2 hx).2

/-- Genuine a.e. profile trace, derived from the proved one-sided radial limit. -/
theorem WeakRadialWitness.uniform_inner_profile_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (innerShell params.N w.supportRadius) u
      (w.innerTrace w.supportRadius) :=
  uniform_innerTrace_of_radial w.ae_eq
    (w.tendsto_innerTrace (w.supportRadius_pos hp hu hp2))

theorem WeakRadialWitness.uniform_inner_potential_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (innerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  apply uniform_innerTrace_of_boundary_continuous (w.supportRadius_pos hp hu hp2)
  · intro x hx
    apply w.potential_continuousAt hp hu.1 hp2
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith [w.supportRadius_pos hp hu hp2]
  · exact w.potential_eq_on_support_sphere hp hu hp2

/-- This is the actual uniform outer potential trace required by the outer
insertion consumer; continuity at only one sphere point would not suffice. -/
theorem WeakRadialWitness.uniform_outer_potential_trace {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    UniformShellTrace (outerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  apply uniform_outerTrace_of_boundary_continuous (w.supportRadius_pos hp hu hp2)
  · intro x hx
    apply w.potential_continuousAt hp hu.1 hp2
    intro hzero
    rw [hzero, norm_zero] at hx
    linarith [w.supportRadius_pos hp hu hp2]
  · exact w.potential_eq_on_support_sphere hp hu hp2

/-- Complete S0 data for the original weak radial solution. Every support and
trace assertion is a proved conclusion, not an added ground-state hypothesis. -/
theorem WeakRadialWitness.original_boundary_data {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : 2 < params.p) :
    0 < w.supportRadius ∧
    0 < w.innerTrace w.supportRadius ∧
    (∀ᵐ x ∂lebesgue params.N,
      x ∉ Metric.ball (0 : Space params.N) w.supportRadius → u x = 0) ∧
    UniformShellTrace (innerShell params.N w.supportRadius) u
      (w.innerTrace w.supportRadius) ∧
    UniformShellTrace (innerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) ∧
    UniformShellTrace (outerShell params.N w.supportRadius) (potential params u)
      (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)) := by
  refine ⟨w.supportRadius_pos hp hu hp2, w.support_innerTrace_pos hp hu hp2, ?_,
    w.uniform_inner_profile_trace hp hu hp2, w.uniform_inner_potential_trace hp hu hp2,
    w.uniform_outer_potential_trace hp hu hp2⟩
  filter_upwards [w.ae_zero_outside_ball hp hu hp2] with x hx hxout
  apply hx
  simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxout

end TfcTf000.RadialBoundary
