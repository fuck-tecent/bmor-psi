import Conjectures.Tfc.Tf004.OriginalSupport
import Conjectures.Tfc.Tf004.EndpointEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Hom.Set

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Actual scalar inverse branches used by the original Newton regimes

The inverse is constructed on the stated ray by `Function.invFunOn`.
Its arbitrary values outside that ray carry no mathematical claim.
All continuity, smoothness, identities, and density derivatives below use
actual proved injectivity and range of the literal original nonlinearity.

EndpointEquation contributes only its proved p>2 upper-branch derivative
positivity and strict monotonicity. It is targeted-machine accepted and
independently reviewed, pending the enlarged aggregate proof audit.
No original profile, potential, or support premise is added.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.OriginalPositiveInverse

open BoundaryScalar RadialBoundary

/-- The actual inverse on `[lower,infinity)`. Statements restrict the input
ray; no claim uses its classical default outside the actual image. -/
def branchInverse (p q lower : ℝ) : ℝ → ℝ :=
  Function.invFunOn (boundaryNonlinearity p q) (Ici lower)

def branchDensity (p q lower : ℝ) (t : ℝ) : ℝ :=
  (branchInverse p q lower t) ^ p

theorem boundaryNonlinearity_contDiffAt {p q s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ ∞ (boundaryNonlinearity p q) s := by
  exact (Real.contDiffAt_rpow_const_of_ne hs.ne').add
    (Real.contDiffAt_rpow_const_of_ne hs.ne')

theorem boundaryNonlinearity_tendsto_atTop {p q : ℝ} (hpq : p < q) :
    Tendsto (boundaryNonlinearity p q) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun s : ℝ => s ^ (q - p)) ?_
    (tendsto_rpow_atTop (sub_pos.mpr hpq))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  exact le_add_of_nonneg_left (Real.rpow_nonneg hs (2 - p))

theorem branchInverse_left {p q lower s : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower)) (hs : lower ≤ s) :
    branchInverse p q lower (boundaryNonlinearity p q s) = s :=
  hm.injOn.leftInvOn_invFunOn hs

theorem branchInverse_mem_and_right {p q lower t : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (ht : boundaryNonlinearity p q lower ≤ t) :
    lower ≤ branchInverse p q lower t ∧
      boundaryNonlinearity p q (branchInverse p q lower t) = t := by
  have hi := hc.image_Ici_of_monotoneOn hm.monotoneOn
    (boundaryNonlinearity_tendsto_atTop hpq)
  have hmem : t ∈ boundaryNonlinearity p q '' Ici lower := by rw [hi]; exact ht
  exact Function.invFunOn_pos hmem

theorem branchInverse_gt {p q lower t : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (ht : boundaryNonlinearity p q lower < t) :
    lower < branchInverse p q lower t := by
  obtain ⟨hs, heq⟩ := branchInverse_mem_and_right hm hc hpq ht.le
  apply (hm.lt_iff_lt (self_mem_Ici : lower ∈ Ici lower) hs).mp
  rwa [heq]

/-- Ray inverse continuity also includes the actual endpoint. The order
isomorphism is between two closed rays, so its inherited order topologies
are the actual subspace topologies. -/
theorem branchInverse_continuousOn {p q lower : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q) :
    ContinuousOn (branchInverse p q lower)
      (Ici (boundaryNonlinearity p q lower)) := by
  let f := boundaryNonlinearity p q
  have hi : f '' Ici lower = Ici (f lower) :=
    hc.image_Ici_of_monotoneOn hm.monotoneOn (boundaryNonlinearity_tendsto_atTop hpq)
  let e : Ici lower ≃o Ici (f lower) :=
    (hm.orderIso f (Ici lower)).trans (OrderIso.setCongr _ _ hi)
  have he : Continuous (fun y : Ici (f lower) => (e.symm y : ℝ)) :=
    continuous_subtype_val.comp e.symm.continuous
  apply continuousOn_iff_continuous_restrict.mpr
  convert he using 1
  funext y
  apply hm.injOn
    ((branchInverse_mem_and_right hm hc hpq y.property).1) (e.symm y).property
  have heq : f (e.symm y : ℝ) = y := by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  exact (branchInverse_mem_and_right hm hc hpq y.property).2.trans heq.symm

private theorem contDiffAt_of_eventual_left_inverse {f g : ℝ → ℝ} {s d : ℝ}
    (hf : ContDiffAt ℝ ∞ f s) (hd : HasDerivAt f d s) (hd0 : d ≠ 0)
    (hg : ∀ᶠ x in 𝓝 s, g (f x) = x) : ContDiffAt ℝ ∞ g (f s) := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0)
  have he : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) s := hd.hasFDerivAt_equiv hd0
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' he hn
  exact (hf.to_localInverse he hn).congr_of_eventuallyEq (hs.localInverse_unique hg)

theorem branchInverse_contDiffAt_image {p q lower s : ℝ}
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hs : lower < s) (hs0 : 0 < s)
    (hd : deriv (boundaryNonlinearity p q) s ≠ 0) :
    ContDiffAt ℝ ∞ (branchInverse p q lower) (boundaryNonlinearity p q s) := by
  have hf := boundaryNonlinearity_contDiffAt (p := p) (q := q) hs0
  apply contDiffAt_of_eventual_left_inverse hf
    (hasDerivAt_boundaryNonlinearity hs0).differentiableAt.hasDerivAt hd
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact branchInverse_left hm (Set.mem_Ioi.mp hx).le

theorem branchInverse_contDiffAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    ContDiffAt ℝ ∞ (branchInverse p q lower) t := by
  have hs := branchInverse_gt hm hc hpq ht
  have h := branchInverse_contDiffAt_image hm hs (hlower.trans_lt hs) (hd _ hs).ne'
  rwa [(branchInverse_mem_and_right hm hc hpq ht.le).2] at h

theorem branchInverse_hasDerivAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    HasDerivAt (branchInverse p q lower)
      (deriv (boundaryNonlinearity p q) (branchInverse p q lower t))⁻¹ t := by
  have hs := branchInverse_gt hm hc hpq ht
  have hs0 := hlower.trans_lt hs
  have hf := boundaryNonlinearity_contDiffAt (p := p) (q := q) hs0
  have hstrict := hf.hasStrictDerivAt' (hasDerivAt_boundaryNonlinearity hs0).differentiableAt.hasDerivAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hg : ∀ᶠ x in 𝓝 (branchInverse p q lower t),
      branchInverse p q lower (boundaryNonlinearity p q x) = x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact branchInverse_left hm (Set.mem_Ioi.mp hx).le
  have h := (hstrict.to_local_left_inverse (hd _ hs).ne' hg).hasDerivAt
  rwa [(branchInverse_mem_and_right hm hc hpq ht.le).2] at h

theorem branchDensity_contDiffAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    ContDiffAt ℝ ∞ (branchDensity p q lower) t :=
  (branchInverse_contDiffAt hlower hm hc hpq hd ht).rpow_const_of_ne
    (hlower.trans_lt (branchInverse_gt hm hc hpq ht)).ne'

theorem branchDensity_hasDerivAt {p q lower t : ℝ}
    (hlower : 0 ≤ lower)
    (hm : StrictMonoOn (boundaryNonlinearity p q) (Ici lower))
    (hc : ContinuousOn (boundaryNonlinearity p q) (Ici lower)) (hpq : p < q)
    (hd : ∀ s > lower, 0 < deriv (boundaryNonlinearity p q) s)
    (ht : boundaryNonlinearity p q lower < t) :
    HasDerivAt (branchDensity p q lower)
      (p * (branchInverse p q lower t) ^ (p - 1) /
        deriv (boundaryNonlinearity p q) (branchInverse p q lower t)) t := by
  change HasDerivAt (fun y => branchInverse p q lower y ^ p) _ t
  convert (branchInverse_hasDerivAt hlower hm hc hpq hd ht).rpow_const (p := p)
    (Or.inl (hlower.trans_lt (branchInverse_gt hm hc hpq ht)).ne') using 1
  simp only [div_eq_mul_inv]
  ring

theorem boundary_strictMonoOn_le_two {p q : ℝ} (hp2 : p ≤ 2) (hpq : p < q) :
    StrictMonoOn (boundaryNonlinearity p q) (Ici 0) := by
  intro s hs t ht hst
  exact add_lt_add_of_le_of_lt
    (Real.rpow_le_rpow hs hst.le (sub_nonneg.mpr hp2))
    (Real.rpow_lt_rpow hs hst (sub_pos.mpr hpq))

theorem boundary_continuous_le_two {p q : ℝ} (hp2 : p ≤ 2) (hpq : p < q) :
    Continuous (boundaryNonlinearity p q) := by
  exact (continuous_id.rpow_const fun _ => Or.inr (sub_nonneg.mpr hp2)).add
    (continuous_id.rpow_const fun _ => Or.inr (sub_pos.mpr hpq).le)

theorem boundary_zero_p_lt_two {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    boundaryNonlinearity p q 0 = 0 := by
  simp only [boundaryNonlinearity, Real.zero_rpow (sub_pos.mpr hp2).ne',
    Real.zero_rpow (sub_pos.mpr hpq).ne', add_zero]

theorem boundary_derivative_pos_le_two {p q s : ℝ} (hp2 : p ≤ 2) (hpq : p < q)
    (hs : 0 < s) : 0 < deriv (boundaryNonlinearity p q) s := by
  rw [(hasDerivAt_boundaryNonlinearity hs).deriv]
  exact mul_pos (Real.rpow_pos_of_pos hs _) (add_pos_of_nonneg_of_pos
    (by linarith : 0 ≤ -(p - 2))
    (mul_pos (sub_pos.mpr hpq) (Real.rpow_pos_of_pos hs _)))

/-- The canonical original p<2 representative is obtained from the ACTUAL
continuous positive potential. Raw u keeps its original a.e. semantics. -/
def positiveGroundRepresentative (params : Parameters) (u : Profile params.N) : Profile params.N :=
  fun x => branchInverse params.p params.q 0 (potential params u x)

theorem ground_canonical_p_lt_two {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p < 2) :
    u =ᵐ[lebesgue params.N] positiveGroundRepresentative params u ∧
    Continuous (positiveGroundRepresentative params u) ∧
    (∀ x, 0 < positiveGroundRepresentative params u x) ∧
    (∀ x, boundaryNonlinearity params.p params.q (positiveGroundRepresentative params u x) =
      potential params u x) := by
  have hp := hu.isAdmissible
  have hm := boundary_strictMonoOn_le_two hp2.le hp.q_gt_p
  have hc : ContinuousOn (boundaryNonlinearity params.p params.q) (Ici 0) :=
    (boundary_continuous_le_two hp2.le hp.q_gt_p).continuousOn
  have hzero := boundary_zero_p_lt_two hp2 hp.q_gt_p
  have ht : ∀ x, boundaryNonlinearity params.p params.q 0 < potential params u x := by
    intro x; rw [hzero]; exact hu.isSolution.potential_pos hp x
  have hgC := branchInverse_continuousOn hm hc hp.q_gt_p
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [ground_positiveAE_p_lt_two w hu hp2, hu.isSolution.2.2.2] with x hpos heq
    change u x = branchInverse params.p params.q 0 (potential params u x)
    rw [boundaryNonlinearity_of_equation hpos heq]
    exact (branchInverse_left hm hpos.le).symm
  · apply continuous_iff_continuousAt.mpr
    intro x
    exact (hgC.continuousAt (Ici_mem_nhds (ht x))).comp
      (hu.isSolution.potential_continuous hp).continuousAt
  · intro x
    exact branchInverse_gt hm hc hp.q_gt_p (ht x)
  · intro x
    exact (branchInverse_mem_and_right hm hc hp.q_gt_p (ht x).le).2

/-- For p=2 the inverse above the level one is explicit. This identity does
not force a possibly dead-core ordinary solution to choose that branch. -/
def quadraticInverse (q t : ℝ) : ℝ := (max (t - 1) 0) ^ (q - 2)⁻¹

theorem quadraticInverse_continuous {q : ℝ} (hq : 2 < q) :
    Continuous (quadraticInverse q) := by
  exact ((continuous_id.sub continuous_const).max continuous_const).rpow_const
    fun _ => Or.inr (inv_pos.mpr (sub_pos.mpr hq)).le

theorem quadraticInverse_at_one {q : ℝ} (hq : 2 < q) : quadraticInverse q 1 = 0 := by
  simp only [quadraticInverse, sub_self, max_self,
    Real.zero_rpow (inv_pos.mpr (sub_pos.mpr hq)).ne']

theorem quadraticInverse_left {q s : ℝ} (hq : 2 < q) (hs : 0 ≤ s) :
    quadraticInverse q (boundaryNonlinearity 2 q s) = s := by
  have hr : 0 ≤ s ^ (q - 2) := Real.rpow_nonneg hs _
  simp only [quadraticInverse, boundaryNonlinearity, sub_self, Real.rpow_zero,
    max_eq_left hr, add_sub_cancel_left]
  exact Real.rpow_rpow_inv hs (sub_pos.mpr hq).ne'

theorem quadraticInverse_contDiffAt {q t : ℝ} (hq : 2 < q) (ht : 1 < t) :
    ContDiffAt ℝ ∞ (quadraticInverse q) t := by
  have hf : ContDiffAt ℝ ∞ (fun y : ℝ => (y - 1) ^ (q - 2)⁻¹) t :=
    (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr ht).ne'
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with y hy
  have hy' : 1 < y := Set.mem_Ioi.mp hy
  simp only [quadraticInverse, max_eq_left (sub_pos.mpr hy').le]

/-- Exact already-proved upper branch; its lower endpoint is the original
J-STRICT jump value, never the low branch or lambda-star. -/
theorem jump_branch_continuousOn {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    ContinuousOn (branchInverse p q (jumpValue p q))
      (Ici (boundaryNonlinearity p q (jumpValue p q))) := by
  apply branchInverse_continuousOn (Endpoint.boundary_strictMonoOn_jump_branch hp hpq) _ hpq
  intro s hs
  exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt

theorem jump_branch_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (jumpValue p q) < t) :
    ContDiffAt ℝ ∞ (branchInverse p q (jumpValue p q)) t := by
  apply branchInverse_contDiffAt (Endpoint.jumpValue_pos hp hpq).le
    (Endpoint.boundary_strictMonoOn_jump_branch hp hpq) _ hpq _ ht
  · intro s hs
    exact (hasDerivAt_boundaryNonlinearity ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt
  · intro s hs
    exact Endpoint.boundary_derivative_pos_on_jump_branch hp hpq hs.le

theorem jump_branchDensity_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (jumpValue p q) < t) :
    ContDiffAt ℝ ∞ (branchDensity p q (jumpValue p q)) t := by
  exact (jump_branch_contDiffAt hp hpq ht).rpow_const_of_ne
    ((Endpoint.jumpValue_pos hp hpq).trans_le
      ((branchInverse_mem_and_right (Endpoint.boundary_strictMonoOn_jump_branch hp hpq)
        (fun s hs => (hasDerivAt_boundaryNonlinearity
          ((Endpoint.jumpValue_pos hp hpq).trans_le hs)).continuousAt.continuousWithinAt) hpq ht.le).1)).ne'

theorem jump_branch_at_boundary {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    branchInverse p q (jumpValue p q) (boundaryNonlinearity p q (jumpValue p q)) = jumpValue p q ∧
    branchDensity p q (jumpValue p q) (boundaryNonlinearity p q (jumpValue p q)) = (jumpValue p q) ^ p := by
  have h := branchInverse_left (Endpoint.boundary_strictMonoOn_jump_branch hp hpq)
    (show jumpValue p q ≤ jumpValue p q from le_rfl)
  exact ⟨h, congrArg (fun s : ℝ => s ^ p) h⟩

end TfcTf000.OriginalPositiveInverse
