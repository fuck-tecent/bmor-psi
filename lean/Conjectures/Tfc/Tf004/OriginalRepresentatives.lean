import Conjectures.Tfc.Tf004.OriginalInverse
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Analysis.Normed.Module.RCLike.Real

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Canonical original ground representatives in the finite-support regimes

All public original consumers retain the original IsGroundState and its
full real own-P comparison class. The actual support, positive region,
p=2 zero trace, p>2 jump value, and continuous potential have been proved.
No desired support or inverse selection premise is accepted.

The canonical representative assigns zero on and outside the support sphere.
For p=2 this choice is globally continuous. For p>2 continuity is stated only
inside the support, preserving the actual jump. Weak witness values at radius
zero are unconstrained; radial pointwise identities use positive radii only.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TfcTf000.OriginalPositiveInverse

open BoundaryScalar RadialBoundary

private theorem le_on_open_of_ae {N : ℕ} {f g : Profile N} {s : Set (Space N)}
    (hf : Continuous f) (hg : Continuous g) (hs : IsOpen s)
    (hae : ∀ᵐ x ∂lebesgue N, x ∈ s → f x ≤ g x) :
    ∀ x ∈ s, f x ≤ g x := by
  classical
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  let S : Set (Space N) := {x | f x ≤ g x} ∪ sᶜ
  have hS : IsClosed S := (isClosed_le hf hg).union hs.isClosed_compl
  have ha : S =ᵐ[lebesgue N] univ := by
    filter_upwards [hae] with x hx
    change (f x ≤ g x ∨ x ∉ s) ↔ True
    apply iff_true_intro
    by_cases hxs : x ∈ s
    · exact Or.inl (hx hxs)
    · exact Or.inr hxs
  have he : S = univ := hS.ae_eq_univ_iff_eq.mp ha
  intro x hx
  have hxS : x ∈ S := he.symm ▸ mem_univ x
  rcases hxS with h | h
  · exact h
  · exact False.elim (h hx)

/-- A.e. divided equations and weak radial monotonicity give the actual
potential value at every positive interior radius. There is no origin value
or pre-existing continuity assumption on the weak radial function. -/
private theorem potential_eq_boundary_of_radial_positive {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) {R lower : ℝ}
    (hpos : ∀ r > 0, r < R → 0 < w.radial r)
    (hcap : ∀ r > 0, r < R → lower ≤ w.radial r)
    (hm : StrictMonoOn (boundaryNonlinearity params.p params.q) (Ici lower))
    {x : Space params.N} (hx0 : 0 < ‖x‖) (hxR : ‖x‖ < R) :
    potential params u x = boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hlow : ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) ‖x‖ →
        boundaryNonlinearity params.p params.q (w.radial ‖x‖) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyx : ‖y‖ < ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hyR := hyx.trans hxR
    have hup : 0 < u y := by rw [hy]; exact hpos ‖y‖ hy0 hyR
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (hcap ‖x‖ hx0 hxR) (hcap ‖y‖ hy0 hyR)
      (w.antitone hy0 hx0 hyx.le)
  have hlowall := le_on_open_of_ae continuous_const (hu.potential_continuous hp)
    Metric.isOpen_ball hlow
  have hxcl : x ∈ closure (Metric.ball (0 : Space params.N) ‖x‖) := by
    rw [closure_ball (0 : Space params.N) hx0.ne']
    simp only [Metric.mem_closedBall, dist_zero_right, le_refl]
  have hle : boundaryNonlinearity params.p params.q (w.radial ‖x‖) ≤ potential params u x := by
    let L := boundaryNonlinearity params.p params.q (w.radial ‖x‖)
    have hclosed : IsClosed {y : Space params.N | L ≤ potential params u y} :=
      isClosed_le continuous_const (hu.potential_continuous hp)
    have hsub : Metric.ball (0 : Space params.N) ‖x‖ ⊆ {y | L ≤ potential params u y} :=
      fun _ hy => hlowall _ hy
    exact closure_minimal hsub hclosed hxcl
  let O : Set (Space params.N) :=
    (Metric.closedBall (0 : Space params.N) ‖x‖)ᶜ ∩ Metric.ball (0 : Space params.N) R
  have hopen : IsOpen O := Metric.isClosed_closedBall.isOpen_compl.inter Metric.isOpen_ball
  have hhigh : ∀ᵐ y ∂lebesgue params.N, y ∈ O →
      potential params u y ≤ boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
    filter_upwards [w.ae_eq, hu.2.2.2] with y hy heq hym
    have hxy : ‖x‖ < ‖y‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, mem_compl_iff, not_le] using hym.1
    have hyR : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hym.2
    have hy0 := hx0.trans hxy
    have hup : 0 < u y := by rw [hy]; exact hpos ‖y‖ hy0 hyR
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (hcap ‖y‖ hy0 hyR) (hcap ‖x‖ hx0 hxR)
      (w.antitone hx0 hy0 hxy.le)
  have hhighall := le_on_open_of_ae (hu.potential_continuous hp) continuous_const hopen hhigh
  have hxclO : x ∈ closure O := by
    have hxclout : x ∈ closure ((Metric.closedBall (0 : Space params.N) ‖x‖)ᶜ) := by
      rw [closure_compl, interior_closedBall (0 : Space params.N) hx0.ne']
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, le_refl]
    apply mem_closure_iff.mpr
    intro S hS hxS
    have hxb : x ∈ Metric.ball (0 : Space params.N) R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hxR
    obtain ⟨y, hyS, hyout⟩ := mem_closure_iff.mp hxclout
      (S ∩ Metric.ball (0 : Space params.N) R) (hS.inter Metric.isOpen_ball) ⟨hxS, hxb⟩
    exact ⟨y, hyS.1, hyout, hyS.2⟩
  have hge : potential params u x ≤ boundaryNonlinearity params.p params.q (w.radial ‖x‖) := by
    let L := boundaryNonlinearity params.p params.q (w.radial ‖x‖)
    have hclosed : IsClosed {y : Space params.N | potential params u y ≤ L} :=
      isClosed_le (hu.potential_continuous hp) continuous_const
    have hsub : O ⊆ {y | potential params u y ≤ L} := fun _ hy => hhighall _ hy
    exact closure_minimal hsub hclosed hxclO
  exact le_antisymm hge hle

theorem ground_radial_inverse_p_lt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p < 2)
    {x : Space params.N} (hx : 0 < ‖x‖) :
    w.radial ‖x‖ = branchInverse params.p params.q 0 (potential params u x) := by
  have hp := hu.isAdmissible
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hpos := ground_radial_positive_p_lt_two w hu hp2
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    (R := ‖x‖ + 1) (fun r hr _ => hpos r hr)
    (fun r hr _ => (hpos r hr).le) hm hx (by linarith)
  rw [heq]
  exact (branchInverse_left hm (hpos ‖x‖ hx).le).symm

theorem ground_radial_inverse_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : 0 < ‖x‖) (hxR : ‖x‖ < w.supportRadius) :
    w.radial ‖x‖ = quadraticInverse params.q (potential params u x) := by
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    hsupport.2.1 (fun r hr hrR => (hsupport.2.1 r hr hrR).le) hm hx hxR
  rw [hp2] at heq
  rw [heq]
  exact (quadraticInverse_left hp.q_gt_two (w.nonnegative ‖x‖ hx)).symm

/-- Actual level separation includes the center, although the arbitrary weak
witness value at radius zero remains untouched. -/
theorem ground_potential_gt_one_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {x : Space params.N} (hx : ‖x‖ < w.supportRadius) : 1 < potential params u x := by
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  let r : ℝ := (‖x‖ + w.supportRadius) / 2
  have hr : 0 < r := by dsimp [r]; have h := norm_nonneg x; linarith
  have hxr : ‖x‖ < r := by dsimp [r]; linarith
  have hrR : r < w.supportRadius := by dsimp [r]; linarith
  have hwr := hsupport.2.1 r hr hrR
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hlow : ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball (0 : Space params.N) r →
      boundaryNonlinearity 2 params.q (w.radial r) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.isSolution.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyr : ‖y‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hyR := hyr.trans hrR
    have hup : 0 < u y := by rw [hy]; exact hsupport.2.1 ‖y‖ hy0 hyR
    have hbound := hm.monotoneOn hwr.le (hsupport.2.1 ‖y‖ hy0 hyR).le
      (w.antitone hy0 hr hyr.le)
    rw [← hy, ← boundaryNonlinearity_of_equation hup heq, hp2] at hbound
    exact hbound
  have hxball : x ∈ Metric.ball (0 : Space params.N) r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hxr
  have hbound := le_on_open_of_ae continuous_const (hu.isSolution.potential_continuous hp)
    Metric.isOpen_ball hlow x hxball
  have hgt : 1 < boundaryNonlinearity 2 params.q (w.radial r) := by
    simp only [boundaryNonlinearity, sub_self, Real.rpow_zero, lt_add_iff_pos_right]
    exact Real.rpow_pos_of_pos hwr _
  exact hgt.trans_le hbound

/-- The source p=2 canonical representative chooses the derived positive
branch inside the actual ball and zero outside, including its boundary. -/
def quadraticGroundRepresentative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  (Metric.ball (0 : Space params.N) w.supportRadius).indicator
    (fun x => quadraticInverse params.q (potential params u x))

private theorem quadraticInverse_right {q t : ℝ} (hq : 2 < q) (ht : 1 < t) :
    boundaryNonlinearity 2 q (quadraticInverse q t) = t := by
  have hd : 0 < t - 1 := sub_pos.mpr ht
  simp only [quadraticInverse, max_eq_left hd.le, boundaryNonlinearity,
    sub_self, Real.rpow_zero, Real.rpow_inv_rpow hd.le (sub_pos.mpr hq).ne']
  ring

theorem ground_canonical_p_eq_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2) :
    u =ᵐ[lebesgue params.N] quadraticGroundRepresentative (params := params) w ∧
    Continuous (quadraticGroundRepresentative (params := params) w) ∧
    (∀ x, 0 < quadraticGroundRepresentative (params := params) w x ↔ ‖x‖ < w.supportRadius) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      boundaryNonlinearity params.p params.q (quadraticGroundRepresentative (params := params) w x) =
        potential params u x) := by
  classical
  have hp := hu.isAdmissible
  have hsupport := ground_support_p_eq_two w hu hp2
  have hbase : Continuous (fun x => quadraticInverse params.q (potential params u x)) :=
    (quadraticInverse_continuous hp.q_gt_two).comp (hu.isSolution.potential_continuous hp)
  have hnonzero : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [w.ae_eq, hsupport.2.2.2.1, hnonzero] with x hx hz hxne
    by_cases hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
    · rw [quadraticGroundRepresentative, Set.indicator_of_mem hxb, hx]
      exact ground_radial_inverse_p_eq_two w hu hp2 (norm_pos_iff.mpr hxne)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hxb)
    · rw [quadraticGroundRepresentative, Set.indicator_of_notMem hxb, hz hxb]
  · apply hbase.indicator
    intro x hx
    have hxnorm : ‖x‖ = w.supportRadius := by
      simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hx
    rw [hsupport.2.2.2.2.2 x hxnorm]
    exact quadraticInverse_at_one hp.q_gt_two
  · intro x
    by_cases hx : ‖x‖ < w.supportRadius
    · have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [quadraticGroundRepresentative, Set.indicator_of_mem hxball]
      have ht := ground_potential_gt_one_p_eq_two w hu hp2 hx
      have hv : 0 < quadraticInverse params.q (potential params u x) := by
        rw [quadraticInverse, max_eq_left (sub_pos.mpr ht).le]
        exact Real.rpow_pos_of_pos (sub_pos.mpr ht) _
      exact ⟨fun _ => hx, fun _ => hv⟩
    · have hxball : x ∉ Metric.ball (0 : Space params.N) w.supportRadius := by
        simpa only [Metric.mem_ball, dist_zero_right] using hx
      rw [quadraticGroundRepresentative, Set.indicator_of_notMem hxball]
      exact ⟨fun h => False.elim ((lt_irrefl 0) h), fun h => False.elim (hx h)⟩
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [quadraticGroundRepresentative, Set.indicator_of_mem hxball, hp2]
    exact quadraticInverse_right hp.q_gt_two (ground_potential_gt_one_p_eq_two w hu hp2 hx)

private theorem jump_cap_inside {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) :
    jumpValue params.p params.q ≤ w.radial r := by
  rw [← (w.jump_law_of_groundState hu hp2).2.1]
  exact w.innerTrace_le_radial (w.supportRadius_pos hu.isAdmissible hu.isSolution hp2) hr hrR

theorem ground_radial_inverse_p_gt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : 0 < ‖x‖) (hxR : ‖x‖ < w.supportRadius) :
    w.radial ‖x‖ = branchInverse params.p params.q (jumpValue params.p params.q)
      (potential params u x) := by
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have heq := potential_eq_boundary_of_radial_positive w hu.isSolution hp
    (fun _ hr hrR => w.radial_positive_inside hp hu.isSolution hp2 hr hrR)
    (fun _ hr hrR => jump_cap_inside w hu hp2 hr hrR) hm hx hxR
  rw [heq]
  exact (branchInverse_left hm (jump_cap_inside w hu hp2 hx hxR)).symm

/-- The true lower potential level is derived at every ball point, including
its center, from the captured positive branch and continuity. -/
theorem ground_potential_ge_jump_level {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p)
    {x : Space params.N} (hx : ‖x‖ < w.supportRadius) :
    boundaryNonlinearity params.p params.q (jumpValue params.p params.q) ≤ potential params u x := by
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  have hlow : ∀ᵐ y ∂lebesgue params.N,
      y ∈ Metric.ball (0 : Space params.N) w.supportRadius →
        boundaryNonlinearity params.p params.q (jumpValue params.p params.q) ≤ potential params u y := by
    filter_upwards [w.ae_eq, hu.isSolution.2.2.2, hne] with y hy heq hyne hym
    have hy0 := norm_pos_iff.mpr hyne
    have hyR : ‖y‖ < w.supportRadius := by simpa only [Metric.mem_ball, dist_zero_right] using hym
    have hpositive := w.radial_positive_inside hp hu.isSolution hp2 hy0 hyR
    have hup : 0 < u y := by rw [hy]; exact hpositive
    rw [boundaryNonlinearity_of_equation hup heq, hy]
    exact hm.monotoneOn (show jumpValue params.p params.q ≤ jumpValue params.p params.q from le_rfl)
      (jump_cap_inside w hu hp2 hy0 hyR) (jump_cap_inside w hu hp2 hy0 hyR)
  exact le_on_open_of_ae continuous_const (hu.isSolution.potential_continuous hp)
    Metric.isOpen_ball hlow x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

def jumpGroundRepresentative {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) : Profile params.N :=
  (Metric.ball (0 : Space params.N) w.supportRadius).indicator
    (fun x => branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x))

/-- Canonical p>2 branch selection preserves the original jump. Global
continuity and strict decrease of the potential are not asserted here. -/
theorem ground_canonical_p_gt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : 2 < params.p) :
    u =ᵐ[lebesgue params.N] jumpGroundRepresentative (params := params) w ∧
    ContinuousOn (jumpGroundRepresentative (params := params) w)
      (Metric.ball (0 : Space params.N) w.supportRadius) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      jumpValue params.p params.q ≤ jumpGroundRepresentative (params := params) w x) ∧
    (∀ x, ‖x‖ < w.supportRadius →
      boundaryNonlinearity params.p params.q (jumpGroundRepresentative (params := params) w x) =
        potential params u x) := by
  classical
  have hp := hu.isAdmissible
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp2 hp.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q)
      (Ici (jumpValue params.p params.q)) := by
    intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp2 hp.q_gt_p).trans_le hs)).continuousAt.continuousWithinAt
  have hzero := w.ae_zero_outside_ball hp hu.isSolution hp2
  have hne : ∀ᵐ y ∂lebesgue params.N, y ≠ 0 := by
    letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [w.ae_eq, hzero, hne] with x hx hz hxne
    by_cases hxb : x ∈ Metric.ball (0 : Space params.N) w.supportRadius
    · rw [jumpGroundRepresentative, Set.indicator_of_mem hxb, hx]
      exact ground_radial_inverse_p_gt_two w hu hp2 (norm_pos_iff.mpr hxne)
        (by simpa only [Metric.mem_ball, dist_zero_right] using hxb)
    · rw [jumpGroundRepresentative, Set.indicator_of_notMem hxb]
      exact hz (by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxb)
  · have hmap : MapsTo (potential params u)
        (Metric.ball (0 : Space params.N) w.supportRadius)
        (Ici (boundaryNonlinearity params.p params.q (jumpValue params.p params.q))) := by
      intro x hx
      exact ground_potential_ge_jump_level w hu hp2
        (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hcont : ContinuousOn
        (fun x => branchInverse params.p params.q (jumpValue params.p params.q) (potential params u x))
        (Metric.ball (0 : Space params.N) w.supportRadius) :=
      (jump_branch_continuousOn hp2 hp.q_gt_p).comp
        (hu.isSolution.potential_continuous hp).continuousOn hmap
    apply hcont.congr
    intro x hx
    exact Set.indicator_of_mem hx _
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [jumpGroundRepresentative, Set.indicator_of_mem hxball]
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p
      (ground_potential_ge_jump_level w hu hp2 hx)).1
  · intro x hx
    have hxball : x ∈ Metric.ball (0 : Space params.N) w.supportRadius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [jumpGroundRepresentative, Set.indicator_of_mem hxball]
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p
      (ground_potential_ge_jump_level w hu hp2 hx)).2

end TfcTf000.OriginalPositiveInverse
