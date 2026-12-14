import Conjectures.Tfc.Tf000.RieszSplitLp
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf000.BoundaryScalar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Weak positive-radius radial inputs for the original TfcTf000 boundary

Claim TfcTf000-F023. A radial witness is antitone only on positive radii. No finite
upper bound at the origin is assumed, and no change is made to IsGroundState
or to its full real L2/Lq own-P competitor class.

This first initial segment proves original density L1, local density bounds, a genuine
essential tail condition, and the scalar positive-branch facts. Actual support,
trace and boundary consumers are added only with proved PotentialRegularity
and ShellAverages interfaces. There are no citation axioms.
-/

noncomputable section


open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open TfcTf000.BoundaryScalar

/-- Source radial data on positive radii. The unconstrained value at zero does
not bound the function as the radius decreases to zero. -/
structure WeakRadialWitness {N : ℕ} (u : Profile N) where
  radial : ℝ → ℝ
  antitone : AntitoneOn radial (Ioi 0)
  nonnegative : ∀ r : ℝ, 0 < r → 0 ≤ radial r
  ae_eq : u =ᵐ[lebesgue N] fun x => radial ‖x‖

/-- Original p>2 density L1 follows from the existing L2/Lq interpolation. -/
theorem density_integrable {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u)
    (hp2 : 2 < params.p) :
    Integrable (absPow params.p u) (lebesgue params.N) :=
  hu.absPow_integrable_between hp hp2.le hp.q_gt_p.le

/-- A weak radial witness controls the density outside any positive radius. -/
theorem WeakRadialWitness.density_bound_tail {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) :
    ∀ᵐ x ∂lebesgue N, r ≤ ‖x‖ → ‖absPow p u x‖ ≤ w.radial r ^ p := by
  filter_upwards [w.ae_eq] with x hx hxr
  have hxpos : 0 < ‖x‖ := hr.trans_le hxr
  have hxnonneg := w.nonnegative ‖x‖ hxpos
  have hle : w.radial ‖x‖ ≤ w.radial r :=
    w.antitone hr hxpos hxr
  calc
    ‖absPow p u x‖ = |u x| ^ p := by
      rw [Real.norm_eq_abs, absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    _ = w.radial ‖x‖ ^ p := by rw [hx, abs_of_nonneg hxnonneg]
    _ ≤ w.radial r ^ p := Real.rpow_le_rpow hxnonneg hle hp

/-- This is local boundedness away from zero, with no origin assumption. -/
theorem WeakRadialWitness.density_locally_bounded {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {p : ℝ} (hp : 0 ≤ p)
    {x0 : Space N} (hx0 : x0 ≠ 0) :
    ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball x0 R → ‖absPow p u y‖ ≤ K := by
  have hnorm : 0 < ‖x0‖ := norm_pos_iff.mpr hx0
  have hR : 0 < ‖x0‖ / 2 := half_pos hnorm
  refine ⟨‖x0‖ / 2, hR, w.radial (‖x0‖ / 2) ^ p,
    Real.rpow_nonneg (w.nonnegative _ hR) _, ?_⟩
  filter_upwards [w.density_bound_tail hp hR] with y hy hball
  apply hy
  have hdist : ‖y - x0‖ < ‖x0‖ / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have htriangle := norm_le_norm_add_norm_sub y x0
  linarith

/-- A nonzero positive constant cannot be dominated a.e. by an L1 density on
the nontrivial Euclidean space. This proves an actual radial tail premise. -/
theorem WeakRadialWitness.exists_radius_density_lt {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) {p : ℝ}
    (hrho : Integrable (absPow p u) (lebesgue N))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, w.radial r ^ p < ε := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  by_contra h
  push Not at h
  have hdom : ∀ᵐ x ∂lebesgue N, ‖(fun _ : Space N => ε) x‖ ≤ ‖absPow p u x‖ := by
    filter_upwards [w.ae_eq, hne] with x hx hxne
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hxnonneg := w.nonnegative ‖x‖ hxpos
    rw [Real.norm_eq_abs, abs_of_pos hε, Real.norm_eq_abs, absPow,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hx, abs_of_nonneg hxnonneg]
    exact h ‖x‖ hxpos
  have hc : Integrable (fun _ : Space N => ε) (lebesgue N) :=
    hrho.norm.mono' aestronglyMeasurable_const hdom
  have hf : IsFiniteMeasure (lebesgue N) :=
    (integrable_const_iff_isFiniteMeasure hε.ne').mp hc
  letI : IsFiniteMeasure (lebesgue N) := hf
  have htop : lebesgue N (univ : Set (Space N)) = ∞ :=
    measure_univ_of_isAddLeftInvariant (lebesgue N)
  exact (ne_of_lt (IsFiniteMeasure.measure_univ_lt_top (μ := lebesgue N))) htop

/-- Exact essential tail condition consumed by PotentialRegularity's decay
theorem. The original profile need not be bounded near the origin. -/
theorem WeakRadialWitness.density_tail_small {N : ℕ} (hN : 1 ≤ N)
    {u : Profile N} (w : WeakRadialWitness u) {p : ℝ} (hp : 0 ≤ p)
    (hrho : Integrable (absPow p u) (lebesgue N)) :
    ∀ ε > 0, ∃ R > 0,
      ∀ᵐ y ∂lebesgue N, R ≤ ‖y‖ → ‖absPow p u y‖ ≤ ε := by
  intro ε hε
  obtain ⟨R, hR, hsmall⟩ := w.exists_radius_density_lt hN hrho hε
  refine ⟨R, hR, ?_⟩
  filter_upwards [w.density_bound_tail hp hR] with y hy htail
  exact (hy htail).trans hsmall.le

/-- The positive branch has a fixed positive lower bound. No global profile
bound is needed to combine this fact with a potential tending to zero. -/
theorem one_le_boundaryNonlinearity {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : 0 < s) :
    1 ≤ boundaryNonlinearity p q s := by
  unfold boundaryNonlinearity
  by_cases hs1 : s ≤ 1
  · have hpow : 1 ≤ s ^ (2 - p) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg hs.le _))
  · have hpow : 1 ≤ s ^ (q - p) :=
      Real.one_le_rpow (le_of_not_ge hs1) (sub_nonneg.mpr hpq.le)
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hs.le _))

/-- Divide the literal core equation only at a strictly positive scalar. -/
theorem boundaryNonlinearity_of_equation {p q s V : ℝ} (hs : 0 < s)
    (heq : s + s ^ (q - 1) = V * s ^ (p - 1)) :
    V = boundaryNonlinearity p q s := by
  have hpow : s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  apply mul_right_cancel₀ hpow
  unfold boundaryNonlinearity
  calc
    V * s ^ (p - 1) = s + s ^ (q - 1) := heq.symm
    _ = (s ^ (2 - p) + s ^ (q - p)) * s ^ (p - 1) := by
      rw [add_mul, ← Real.rpow_add hs, ← Real.rpow_add hs]
      have h1 : (2 - p) + (p - 1) = 1 := by ring
      have hq : (q - p) + (p - 1) = q - 1 := by ring
      rw [h1, hq, Real.rpow_one]

/-- Truncation below a positive radius is used only to apply scalar one-sided
limit APIs. It does not replace the original weak radial profile. -/
private theorem radial_cut_antitone {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {a : ℝ} (ha : 0 < a) :
    Antitone (fun r : ℝ => w.radial (max a r)) := by
  intro r s hrs
  exact w.antitone (ha.trans_le (le_max_left _ _))
    (ha.trans_le (le_max_left _ _)) (max_le_max_left _ hrs)

/-- The finite scalar inner limit is taken after a local radial truncation
strictly below the positive boundary radius. -/
def WeakRadialWitness.innerTrace {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (R : ℝ) : ℝ :=
  Function.leftLim (fun r : ℝ => w.radial (max (R / 2) r)) R

/-- A weak positive-radius antitone profile has a genuine finite inner limit at
each positive radius, even if the profile is unbounded near zero. -/
theorem WeakRadialWitness.tendsto_innerTrace {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    Tendsto w.radial (𝓝[<] R) (𝓝 (w.innerTrace R)) := by
  have hcut := radial_cut_antitone w (half_pos hR)
  have hlim :
      Tendsto (fun r : ℝ => w.radial (max (R / 2) r))
        (𝓝[<] R) (𝓝 (w.innerTrace R)) := hcut.tendsto_leftLim R
  have hnear : Ioi (R / 2) ∈ 𝓝[<] R :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self hR))
  apply Filter.Tendsto.congr' ?_ hlim
  filter_upwards [hnear] with r hr
  rw [max_eq_right (le_of_lt hr)]

theorem WeakRadialWitness.innerTrace_nonnegative {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    0 ≤ w.innerTrace R := by
  have hcut := radial_cut_antitone w (half_pos hR)
  have hlim :
      Tendsto (fun r : ℝ => w.radial (max (R / 2) r))
        (𝓝[<] R) (𝓝 (w.innerTrace R)) := hcut.tendsto_leftLim R
  apply ge_of_tendsto' hlim
  intro r
  exact w.nonnegative _ ((half_pos hR).trans_le (le_max_left _ _))

/-- Every positive interior radial value dominates the genuine inner limit. -/
theorem WeakRadialWitness.innerTrace_le_radial {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hrR : r < R) :
    w.innerTrace R ≤ w.radial r := by
  have hcut := radial_cut_antitone w (half_pos hR)
  calc
    w.innerTrace R ≤ w.radial (max (R / 2) r) := hcut.leftLim_le hrR
    _ ≤ w.radial r :=
      w.antitone hr ((half_pos hR).trans_le (le_max_left _ _)) (le_max_right _ _)

theorem WeakRadialWitness.innerTrace_le_midpoint {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) {R : ℝ} (hR : 0 < R) :
    w.innerTrace R ≤ w.radial (R / 2) :=
  w.innerTrace_le_radial hR (half_pos hR) (half_lt_self hR)

end TfcTf000.RadialBoundary
