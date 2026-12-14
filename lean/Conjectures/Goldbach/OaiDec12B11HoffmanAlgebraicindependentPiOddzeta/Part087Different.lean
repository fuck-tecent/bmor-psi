import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part022PathTopology
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part070UltraLift
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part080Frame

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MumfordTate.M.RHRadial
section

/-!
# Moderate growth from regular singularity

For multivalued solutions of a linear ODE in a punctured disk, we need
moderate growth *along some choice among the solution branches at each
point*. In fact we don't require such a choice to be continuous etc.
This file proves the estimate by Gronwall along each radial line, starting
on a fixed circle inside the disk. Rather than assuming a specific ODE,
we assume its consequence, a suitable bound for the derivative.

Branches are given by path classes in a punctured plane. We allow a
reparametrization of the domain, e.g., to work at infinity.
-/

section
noncomputable section

open Filter Asymptotics Set
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

variable {E : Type*} [NormedAddCommGroup E]

/-- At most polynomial growth in `‖z - a‖⁻¹` as `z` approaches `a`. -/
def Moderate (f : ℂ → E) (a : ℂ) : Prop :=
  ∃ n : ℕ, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n)

variable {a : ℂ}

namespace Moderate

variable {f g : ℂ → E}

theorem congr (hf : Moderate f a) (e : f =ᶠ[𝓝[≠] a] g) : Moderate g a :=
  hf.imp fun _ h => h.congr' e .rfl

theorem of_isBigO {F : Type*} [NormedAddCommGroup F] {k : ℂ → F}
    (hf : Moderate f a) (h : k =O[𝓝[≠] a] f) : Moderate k a :=
  hf.imp fun _ => h.trans

theorem of_continuousAt (h : ContinuousAt f a) : Moderate f a :=
  ⟨0, by simpa using (h.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ⟩

protected theorem const (y : E) : Moderate (fun _ => y) a := of_continuousAt continuousAt_const

theorem eventually (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, f =O[𝓝[≠] a] (fun z => (z - a)⁻¹ ^ n) := by
  obtain ⟨m, hm⟩ := hf
  filter_upwards [eventually_ge_atTop m] with n hn
  refine hm.trans (.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a zero_lt_one)] with z hz hz'
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hl := (mem_ball_iff_norm.mp hz').le
  rw [one_mul, norm_pow, norm_pow, norm_inv]
  exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hl) hn

theorem add (hf : Moderate f a) (hg : Moderate g a) :
    Moderate (fun z => f z + g z) a := by
  obtain ⟨n, hn, hn'⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨n, hn.add hn'⟩

theorem neg (hf : Moderate f a) : Moderate (fun z => -f z) a :=
  hf.imp fun _ h => h.neg_left

theorem mul {F : Type*} [NormedRing F] {u v : ℂ → F}
    (hu : Moderate u a) (hv : Moderate v a) : Moderate (fun z => u z * v z) a := by
  obtain ⟨m, hm⟩ := hu
  obtain ⟨n, hn⟩ := hv
  exact ⟨m + n, by simpa only [pow_add] using hm.mul hn⟩

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E}
    (h : ∀ i ∈ s, Moderate (u i) a) : Moderate (fun z => ∑ i ∈ s, u i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Moderate

/-- Polynomial Gronwall along an outward-running parameter. -/
lemma power_bound [NormedSpace ℝ E] {f : ℝ → E} {K R C : ℝ} {n : ℕ}
    (h : ∀ t, R ≤ t → ∃ d, HasDerivAt f d t ∧ t * ‖d‖ ≤ K * ‖f t‖)
    (hR : 0 < R) (hC : 0 < C) (h0 : ‖f R‖ ≤ C * R ^ n) (hn : K < n) :
    ∀ u, R ≤ u → ‖f u‖ ≤ C * u ^ n := by
  intro u hu
  have d (t : ℝ) (ht : R ≤ t) : HasDerivAt f (deriv f t) t := by
    obtain ⟨y, hy, -⟩ := h t ht
    rw [hy.deriv]
    exact hy
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (fun t ht => (d t ht.1).continuousAt.continuousWithinAt)
    (f' := deriv f)
    (fun t ht => (d t ht.1).hasDerivWithinAt)
    (B := fun t => C * t ^ n) (B' := fun t => C * (n * t ^ (n - 1))) h0
    (fun t => (hasDerivAt_pow n t).const_mul C) ?_
    (right_mem_Icc.mpr hu)
  intro t ht he
  have hp := hR.trans_le ht.1
  obtain ⟨y, hy, hy'⟩ := h t ht.1
  rw [hy.deriv, ← mul_lt_mul_iff_right₀ hp]
  apply hy'.trans_lt
  rw [he]
  apply (mul_lt_mul_of_pos_right hn (mul_pos hC (pow_pos hp n))).trans_eq
  cases n with
  | zero => simp
  | succ n => rw [pow_succ, Nat.add_sub_cancel]; ring

variable {S : Finset ℂ} {x : U S}

open Path.Homotopic.Quotient Metric in
/-- Continue a path class over a convex parameter domain. -/
lemma continue_on_convex [NormedSpace ℝ E] {s : Set E} {y : E → U S} {u : E}
    (hs : Convex ℝ s) (ho : IsOpen s) (hy : ContinuousOn y s)
    (hu : u ∈ s) (p : πpath x (y u)) :
    ∃ q : ∀ t, πpath x (y t), q u = p ∧
      ∀ t ∈ s, ∀ᶠ t' in 𝓝 t, q t' = (q t).trans (direct (y t) (y t')) := by
  classical
  let Y : C(s, U S) := ⟨fun t => y t, hy.domRestrict⟩
  let path (t t' : s) := segPath t t' (hs.segment_subset t.prop t'.prop)
  let q (t : E) : πpath x (y t) := if ht : t ∈ s then
    p.trans ((path ⟨u, hu⟩ ⟨t, ht⟩).map Y) else direct x _
  refine ⟨q, ?_, fun t ht => ?_⟩
  · simp [q, hu, path]
    exact trans_refl p
  obtain ⟨r, hr, hr'⟩ := isOpen_iff.mp (isOpen_U S) _ (y t).prop
  have h := (continuous_subtype_val.continuousAt.comp
    (hy.continuousAt (ho.mem_nhds ht))).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ho.mem_nhds ht, ball_mem_nhds t hδ] with t' ht' ht'δ
  have e : (path ⟨t, ht⟩ ⟨t', ht'⟩).map Y = direct (y t) (y t') := by
    dsimp only [path]
    rw [segPath, ← mk_map]
    refine eq_direct (convex_ball ..) hr' fun b => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) ht'δ
      (segPathRep_mem (x := (⟨t, ht⟩ : s)) (y := ⟨t', ht'⟩) _ b))
  dsimp only [q]
  rw [dite_eq_left ht, dite_eq_left ht', ← e, trans_assoc, ← πpath.map_trans]
  congr 2
  exact πpath.allEq_of_convex hs _ _

variable {y : ℂ → U S} {f : ∀ z, πpath x (y z) → E}

lemma compact_branch_bound {s : Set ℂ} (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ p : πpath x (y z),
      ContinuousAt (fun w => f w (p.trans (direct (y z) (y w)))) z) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ s, ∃ p, ‖f z p‖ ≤ M := by
  refine hs.induction_on (p := fun t => ∃ M : ℝ, 0 < M ∧ ∀ z ∈ t, ∃ p, ‖f z p‖ ≤ M)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro u v huv ⟨M, hM, hb⟩
    exact ⟨M, hM, fun z hz => hb z (huv hz)⟩
  · rintro u v ⟨M, hM, hu⟩ ⟨N, _, hv⟩
    refine ⟨max M N, lt_max_of_lt_left hM, ?_⟩
    rintro z (hz|hz)
    · exact (hu z hz).imp fun _ => le_max_of_le_left
    exact (hv z hz).imp fun _ => le_max_of_le_right
  · intro z hz
    obtain ⟨p, hp⟩ := h z hz
    obtain ⟨M, hM⟩ := exists_gt ‖f z (p.trans (direct (y z) (y z)))‖
    exact ⟨_, hp.norm.continuousWithinAt.preimage_mem_nhdsWithin (gt_mem_nhds hM),
      M, (norm_nonneg _).trans_lt hM, fun _ hw => ⟨_, le_of_lt hw⟩⟩

open Metric

variable [NormedSpace ℂ E]

/-- Some choice of branches gives moderate growth if we have a
regular-singular type estimate on derivatives. -/
theorem moderate_branch {K : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] a, ContinuousAt y z ∧ ∀ p : πpath x (y z), ∃ d,
      HasDerivAt (fun w => f w (p.trans (direct (y z) (y w)))) d z ∧
      ‖z - a‖ * ‖d‖ ≤ K * ‖f z p‖) :
    ∃ p : ∀ z, πpath x (y z), Moderate (fun z => f z (p z)) a := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨n, hn⟩ := exists_nat_gt K
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp h
  have hrp := inv_pos.mpr hr
  obtain ⟨R, hR⟩ := exists_gt r⁻¹
  have hRp := hrp.trans hR
  have hδ := inv_pos.mpr hRp
  obtain ⟨M, hM, hM'⟩ := compact_branch_bound (f := f) (isCompact_sphere a R⁻¹) (by
    intro z hz
    have hz' : z ∈ ball a r ∩ {a}ᶜ := by
      rw [mem_sphere] at hz
      refine ⟨?_, dist_pos.mp (hδ.trans_eq hz.symm)⟩
      rwa [mem_ball, hz, inv_lt_comm₀ hRp hr]
    obtain ⟨d, hd, -⟩ := (hr' hz').2 (direct x _)
    exact ⟨_, hd.continuousAt⟩)
  let C := M / R ^ n
  have hC : 0 < C := div_pos hM (pow_pos hRp n)
  have hC' : C * R ^ n = M := div_mul_cancel₀ M (pow_pos hRp n).ne'
  suffices bound : ∀ z ∈ ball a R⁻¹ ∩ {a}ᶜ, ∃ p, ‖f z p‖ ≤ C * ‖z - a‖⁻¹ ^ n by
    let : ∀ z, Nonempty (πpath x (y z)) := fun _ => ⟨direct _ _⟩
    choose! p hp using bound
    refine ⟨p, n, .of_bound C (Metric.mem_nhdsWithin_iff.mpr ⟨_, hδ, fun z hz => ?_⟩)⟩
    simpa only [Set.mem_ofPred_eq, norm_pow, norm_inv] using hp z hz
  intro z hz
  -- Radial path
  let u := ‖z - a‖⁻¹
  have hz' : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hu : R ≤ u := ((lt_inv_comm₀ hRp hz').mpr (mem_ball_iff_norm.mp hz.1)).le
  let v := u • (z - a)
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (hRp.le.trans hu)]
    exact inv_mul_cancel₀ hz'.ne'
  let w (t : ℝ) := a + t⁻¹ • v
  have hwu : w u = z := by
    dsimp only [w, v]
    rw [inv_smul_smul₀ (hRp.trans_le hu).ne', add_sub_cancel]
  have rad {t : ℝ} (ht : 0 < t) : ‖w t - a‖ = t⁻¹ := by
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, hv, mul_one]
    exact Real.norm_of_nonneg (inv_pos.mpr ht).le
  have der {t : ℝ} (ht : 0 < t) :
      HasDerivAt w ((-(t ^ 2)⁻¹) • v) t :=
    ((hasDerivAt_inv ht.ne').smul_const v).const_add a
  have disk {t : ℝ} (ht : r⁻¹ < t) : w t ∈ ball a r ∩ {a}ᶜ := by
    have ht' := hrp.trans ht
    constructor
    · rwa [mem_ball_iff_norm, rad ht', inv_lt_comm₀ ht' hr]
    exact dist_pos.mp (by rw [dist_eq_norm, rad ht']; exact inv_pos.mpr ht')
  have sphereR : w R ∈ sphere a R⁻¹ := mem_sphere_iff_norm.mpr (rad hRp)
  obtain ⟨p, hp⟩ := hM' _ sphereR
  have cont : ContinuousOn (fun t => y (w t)) (Ioi r⁻¹) :=
    fun _ ht => ((hr' (disk ht)).1.comp (der (hrp.trans ht)).continuousAt).continuousWithinAt
  obtain ⟨q, hqR, hq⟩ := continue_on_convex (convex_Ioi _) isOpen_Ioi cont hR p
  suffices ∃ p, ‖f (w u) p‖ ≤ C * u ^ n by rwa [hwu] at this
  refine ⟨q u, power_bound (f := fun t => f (w t) (q t)) ?_ hRp hC
    (by rwa [hqR, hC']) hn _ hu⟩
  intro t ht
  have ht1 := hR.trans_le ht
  have ht0 := hrp.trans ht1
  obtain ⟨d, hd, hd'⟩ := (hr' (disk ht1)).2 (q t)
  refine ⟨_, (hd.scomp _ (der ht0)).congr_of_eventuallyEq ?_, ?_⟩
  · exact (hq _ ht1).mono fun t' ht' => congrArg (f (w t')) ht'
  rw [norm_smul, norm_smul, hv, mul_one, norm_neg, norm_inv, Real.norm_of_nonneg (sq_nonneg t),
    ← mul_assoc, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  rwa [rad ht0] at hd'

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Liouville
section

/-!
# Entire functions of polynomial growth are polynomials
-/

section
noncomputable section

open Bornology Filter Asymptotics Polynomial

namespace Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

/-- **Liouville's theorem**, polynomial-growth version: an entire function
that grows at most polynomially at infinity is a polynomial. -/
theorem exists_sum_of_isBigO_pow {f : ℂ → E} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range (n + 1), z ^ i • c i := by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    obtain ⟨C, hC⟩ := hb.bound
    simp only [pow_zero, norm_one, mul_one] at hC
    obtain ⟨s, hs, ho⟩ := mem_cocompact.mp hC
    obtain ⟨D, hD⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
    have b : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C D, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ s
      · exact le_max_of_le_right (hD z hz)
      exact le_max_of_le_left (ho hz)
    exact ⟨fun _ => f 0, fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact h.differentiableOn
    have b : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      obtain ⟨C, hC⟩ := hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖, ?_⟩
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz h1
      replace h1 : 1 ≤ ‖z‖ := h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1), ← norm_smul]
      have e := sub_smul_dslope f 0 z
      rw [sub_zero] at e
      rw [e, mul_left_comm, ← norm_mul, ← pow_succ', add_mul]
      apply (norm_sub_le ..).trans
      refine add_le_add hz (le_mul_of_one_le_right (norm_nonneg _) ?_)
      rw [norm_pow]
      exact one_le_pow₀ h1
    obtain ⟨c, hc⟩ := ih d b
    refine ⟨(Nat.casesOn · (f 0) c), fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', mul_smul, ← Finset.smul_sum, pow_zero, one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1), z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))

/-- **Liouville's theorem**, polynomial-growth version. -/
theorem exists_polynomial_of_isBigO {f : ℂ → ℂ} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  obtain ⟨c, hc⟩ := h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1), monomial i (c i), ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

end Differentiable

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV
section

/-!
# A ring of multivalued functions

Setup for paper 1 measurements. We consider algebras of multivalued
functions on a punctured plane; they are to be analytic and of moderate
growth (on chosen branches), derivative-stable and rational at a
rational basepoint. In such an algebra a single-valued function, after
multiplication by a high enough power of the denominator of the line,
is given by a rational polynomial (`PV.cleared`).
-/

section
noncomputable section

open Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

/-- Routes of analytic continuation on the punctured plane. -/
structure Route (B : L.Base) where
  x : B.plane
  path : πpath B.anchor x

variable {B : L.Base}

namespace Route

abbrev z (r : Route B) : ℂ := r.x

/-- Basepoint route. -/
abbrev base : Route B := ⟨_, .refl _⟩

/-- Route followed by a direct continuation. -/
def near (r : Route B) (w : ℂ) : Route B :=
  ⟨toU _ w, r.path.trans (direct _ _)⟩

@[simp] lemma near_self (r : Route B) : r.near r.z = r := by
  rw [near, toU_coe r.x, direct_refl, Path.Homotopic.Quotient.trans_refl]

lemma eventually_z_near (r : Route B) : ∀ᶠ w in 𝓝 r.z, (r.near w).z = w :=
  eventually_coe_toU r.x

end Route

/-- Evaluation of rational polynomials. -/
abbrev evQ (z : ℂ) : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) z

lemma evQ_eq (z : ℂ) (p : ℚ[X]) : evQ z p = (p.map (algebraMap ℚ ℂ)).eval z :=
  (eval_map ..).symm

lemma pole_iff (z : ℂ) : z ∈ B.poles ↔ evQ z B.line.d = 0 :=
  B.line.mem_poles ..

lemma plane_iff (z : ℂ) : z ∈ B.plane ↔ evQ z B.line.d ≠ 0 :=
  not_congr (pole_iff z)

namespace Route

/-- Evaluation at a route endpoint. -/
abbrev ev (r : Route B) := evQ r.z

/-- Denominator value, nonvanishing. -/
abbrev d (r : Route B) := r.ev B.line.d

theorem d_ne (r : Route B) : r.d ≠ 0 :=
  (plane_iff _).mp r.x.prop

end Route

/-- Single-valued. -/
def Single {E : Type*} (f : Route B → E) : Prop :=
  ∀ r s : Route B, r.z = s.z → f r = f s

/-- Derivative along analytic continuations. -/
def HasD {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] (f f' : Route B → E) : Prop :=
  ∀ r : Route B, HasDerivAt (fun w => f (r.near w)) (f' r) r.z

namespace HasD

theorem eval (p : ℂ[X]) :
    HasD (B := B) (fun r => p.eval r.z) (fun r => (derivative p).eval r.z) :=
  fun r => (p.hasDerivAt _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (p.eval ·) e)

theorem ev (p : ℚ[X]) :
    HasD (B := B) (fun r => r.ev p) (fun r => r.ev (derivative p)) :=
  fun r => (p.hasDerivAt_aeval _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (fun z => evQ z p) e)

end HasD

/-- Ring properties used for single-valued descent. -/
structure PV (S : Subalgebra ℚ (Route B → ℂ)) : Prop where
  poly (p : ℚ[X]) : (fun r => r.ev p) ∈ S
  rat : ∀ f ∈ S, f .base ∈ Set.range (algebraMap ℚ ℂ)
  diff : ∀ f ∈ S, ∃ g ∈ S, HasD f g
  growth : ∀ a ∈ B.poles, ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] a, (s z).z = z) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) a
  growthInv : ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] (0 : ℂ), (s z).z = z⁻¹) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) 0

namespace PV

variable {S : Subalgebra ℚ (Route B → ℂ)} (h : PV S)
include h

/-- Polynomial descent by Taylor expansion at the basepoint. -/
theorem rational {p : ℂ[X]} (hp : (fun r => p.eval r.z) ∈ S) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℂ) = p := by
  have hd (n : ℕ) : (fun r => (derivative^[n] p).eval r.z) ∈ S := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨g, hg, hg'⟩ := h.diff _ ih
      have e := funext fun r => (hg' r).unique (HasD.eval _ r)
      rw [e] at hg
      simpa only [Function.iterate_succ_apply'] using hg
  let b := algebraMap ℚ ℂ B.a
  have lift : taylor b p ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [taylor_coeff]
    obtain ⟨c, hc⟩ := h.rat _ (hd n)
    change algebraMap ℚ ℂ c = (evalRingHom b) (derivative^[n] p) at hc
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul] at hc
    refine ⟨c / n.factorial, ?_⟩
    rw [map_div₀, hc, map_natCast, nsmul_eq_mul, mul_div_cancel_left₀]
    · rfl
    exact_mod_cast n.factorial_ne_zero
  obtain ⟨q, hq⟩ := (lifts_iff_set_range _).mp lift
  refine ⟨taylor (-B.a) q, ?_⟩
  rw [map_taylor, hq, taylor_taylor, map_neg, neg_add_cancel]
  simp

open Asymptotics Bornology

omit h in
private lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
    (hd : DifferentiableAt ℂ d a) (h0 : d a = 0) (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, DifferentiableAt ℂ (fun z => d z ^ n * f z) a := by
  have dd : d =O[𝓝[≠] a] (· - a) := by
    simpa only [h0, sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F := fun z => d z ^ (n + 2) * f z
  have F0 : F a = 0 := by simp [F, h0]
  have sf : slope F a =O[𝓝[≠] a] (· - a) := by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module, F0, sub_zero, smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr hz
      rw [add_comm n, pow_add, mul_assoc _ ((z - a)^n), ← mul_pow, mul_inv_cancel₀ this,
        one_pow, mul_one, sq, inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {a}ᶜ) (a := a) tendsto_id).sub_const a

/-- Single-valued functions descend. -/
theorem cleared {f : Route B → ℂ} (hf : f ∈ S) (hs : Single f) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℚ[X], ∀ r : Route B, r.ev q = r.d ^ n * f r := by
  let f0 (z : ℂ) := f ((Route.base (B := B)).near z)
  have f0_eq (r : Route B) : f0 r.z = f r := hs _ _ (coe_toU r.x.prop)
  let d (z : ℂ) := evQ z B.line.d
  have dd (z : ℂ) : DifferentiableAt ℂ d z :=
    (B.line.d.hasDerivAt_aeval z).differentiableAt
  let G (n : ℕ) (z : ℂ) := d z ^ n * f0 z
  have Gz (n) (r : Route B) : G n r.z = r.d ^ n * f r :=
    congrArg (_ * ·) (f0_eq r)
  have aux : ∀ᶠ n in atTop, ∀ a ∈ B.poles, DifferentiableAt ℂ (G n) a := by
    refine (eventually_all_finite B.poles.finite_toSet).mpr fun a ha => ?_
    obtain ⟨s, he, hm⟩ := h.growth a ha
    exact pole_extend (dd a) ((pole_iff _).mp ha)
      ((hm f hf).congr (he.mono fun z hz => ((f0_eq (s z)).symm.trans (congrArg f0 hz))))
  filter_upwards [aux] with n hn
  have hG : (fun r => G n r.z) ∈ S := by
    simp_rw [Gz]
    exact S.mul_mem (S.pow_mem (h.poly _) n) hf
  have ent : Differentiable ℂ (G n) := by
    intro z
    by_cases hz : z ∈ B.poles
    · exact hn z hz
    let r : Route B := ⟨⟨z, hz⟩, direct _ _⟩
    obtain ⟨_, _, h'⟩ := h.diff _ hG
    exact ((h' r).congr_of_eventuallyEq
      (r.eventually_z_near.mono fun _ e => congrArg (G n) e.symm)).differentiableAt
  obtain ⟨s, he, hm⟩ := h.growthInv
  have inv : Moderate (fun z => G n z⁻¹) 0 :=
    (hm _ hG).congr (he.mono fun _ e => congrArg (G n) e)
  obtain ⟨k, hk⟩ := inv
  have big : G n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨p, -, hp⟩ := ent.exists_polynomial_of_isBigO big
  simp_rw [hp] at hG
  obtain ⟨q, hq⟩ := h.rational hG
  exact ⟨q, fun r => by rw [Route.ev, evQ_eq, hq, ← hp, Gz]⟩

end PV

open Asymptotics in
theorem Moderate.of_meromorphicAt {a : ℂ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (h : MeromorphicAt f a) : Moderate f a := by
  obtain ⟨n, hn⟩ := h
  have hb := ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n, ((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _

lemma meromorphic_evQ {a : ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicAt f a) (p : ℚ[X]) :
    MeromorphicAt (fun z => evQ (f z) p) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | monomial n c =>
    simp_rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [evQ, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact (MeromorphicAt.const _ _).mul (hf.pow _)

lemma ev_base (p : ℚ[X]) :
    (Route.base (B := B)).ev p = algebraMap ℚ ℂ (p.eval B.a) := by
  rw [← eval₂_at_apply]
  rfl

/-- Algebra generated by coordinate, reciprocal denominator, and a given set. -/
def generated (s : Set (Route B → ℂ)) : Subalgebra ℚ (Route B → ℂ) :=
  Algebra.adjoin ℚ (insert (fun r => r.d⁻¹)
    ((Set.range fun p => fun r => r.ev p) ∪ s))

namespace generated

variable (s : Set (Route B → ℂ))

lemma mem {f : Route B → ℂ} (hf : f ∈ s) : f ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inr hf))

lemma poly (p : ℚ[X]) : (fun r => r.ev p) ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inl ⟨p, rfl⟩))

lemma denom : (fun r => r.d⁻¹) ∈ generated s :=
  Algebra.subset_adjoin (.inl rfl)

lemma rat (h : ∀ f ∈ s, f .base ∈ Set.range (algebraMap ℚ ℂ)) :
    ∀ f ∈ generated s, f .base ∈ Set.range (algebraMap ℚ ℂ) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact ⟨_, (map_inv₀ ..).trans (congrArg Inv.inv (ev_base _).symm)⟩
    · exact ⟨_, (ev_base _).symm⟩
    exact h f hf
  | algebraMap c => exact ⟨c, rfl⟩
  | add f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.add_mem hf hg
  | mul f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.mul_mem hf hg

lemma diff (h : ∀ f ∈ s, ∃ g ∈ generated s, HasD f g) :
    ∀ f ∈ generated s, ∃ g ∈ generated s, HasD f g := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · refine ⟨_, (generated s).mul_mem ((generated s).neg_mem
        (poly s (derivative B.line.d))) ((generated s).pow_mem (denom s) 2), fun r => ?_⟩
      have k := (HasD.ev B.line.d r).inv (r.near r.z).d_ne
      rw [r.near_self, div_eq_mul_inv, ← inv_pow] at k
      exact k
    · exact ⟨_, poly s _, HasD.ev _⟩
    exact h _ hf
  | algebraMap c =>
    exact ⟨0, (generated s).zero_mem, fun _ => hasDerivAt_const _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    exact ⟨_, (generated s).add_mem hf' hg', fun r => (hf'' r).add (hg'' r)⟩
  | mul f g h1 h2 hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    refine ⟨_, (generated s).add_mem ((generated s).mul_mem hf' h2)
      ((generated s).mul_mem h1 hg'), fun r => ?_⟩
    have k := (hf'' r).mul (hg'' r)
    rw [r.near_self] at k
    exact k

lemma growth {a : ℂ} {t : ℂ → Route B} (ht : MeromorphicAt (fun z => (t z).z) a)
    (h : ∀ f ∈ s, Moderate (fun z => f (t z)) a) :
    ∀ f ∈ generated s, Moderate (fun z => f (t z)) a := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact .of_meromorphicAt (meromorphic_evQ ht _).inv
    · exact .of_meromorphicAt (meromorphic_evQ ht _)
    exact h f hf
  | algebraMap c => exact .const _
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg

end generated

lemma cofinite_plane (B : L.Base) : ∀ᶠ z in cofinite, z ∈ B.plane :=
  mem_cofinite.mpr (by simpa only [Set.ofPred_mem_eq, L.Base.plane, U, compl_compl]
    using B.poles.finite_toSet)

lemma simple_pole {a : ℂ} (ha : a ∈ B.poles) : evQ a (derivative B.line.d) ≠ 0 :=
  B.sep.aeval_derivative_ne_zero ((pole_iff _).mp ha)

lemma cofinite_evQ_ne {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in cofinite, evQ z p ≠ 0 :=
  mem_cofinite.mpr (by
    by_contra hinf
    exact Polynomial.map_ne_zero hp (eq_zero_of_infinite_isRoot
      (p.map (algebraMap ℚ ℂ)) ((show Set.Infinite _ from hinf).mono fun z hz =>
        (evQ_eq z p).symm.trans (not_not.mp hz))))

lemma eq_of_routes (B : L.Base) {p q : ℚ[X]} (h : ∀ r : Route B, r.ev p = r.ev q) :
    p = q := by
  by_contra he
  obtain ⟨z, hz, hz'⟩ := ((cofinite_plane B).and (cofinite_evQ_ne (sub_ne_zero.mpr he))).exists
  rw [map_sub] at hz'
  exact hz' (sub_eq_zero.mpr (h ⟨⟨z, hz⟩, direct _ _⟩))

/-- Evaluation in line coordinate ring. -/
abbrev Route.evR (r : Route B) : B.line.R →+* ℂ :=
  (B.line.eval (algebraMap ℚ ℂ) r.z r.d_ne.isUnit).toRingHom

lemma Route.evR_poly (r : Route B) (p : ℚ[X]) :
    r.evR (algebraMap ℚ[X] B.line.R p) = r.ev p := by
  erw [evR, Sol.coe_toRingHom, Line.sol_poly, Line.eval_t]
  rfl

lemma meromorphic_evR {a : ℂ} {t : ℂ → Route B}
    (ht : MeromorphicAt (fun z => (t z).z) a) (p : B.line.R) :
    MeromorphicAt (fun z => (t z).evR p) a := by
  obtain ⟨n, q, h⟩ := IsLocalization.Away.surj B.line.d p
  refine ((meromorphic_evQ ht q).div ((meromorphic_evQ ht B.line.d).pow n)).congr
    (Eventually.of_forall fun z => ?_)
  have e := congrArg (t z).evR h
  rw [map_mul, map_pow, Route.evR_poly, Route.evR_poly] at e
  exact (div_eq_of_eq_mul (pow_ne_zero n (t z).d_ne) e.symm)

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH

end
end
end

-- OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp
section

/-!
# Formal cusp

By default the line algebra embeds in Laurent series at 0.
No `Algebra k k⸨X⸩` instance is pinned here;
in particular lemmas use `HahnSeries.C` for constants.
Avoid local instances specializing `L.R` to `k` here (this would
give a competing way to infer scalar multiplication on series).

Also defines the bounded-global-denominator predicate for Laurent series.
-/

section
noncomputable section

open scoped LaurentSeries Polynomial
open Module TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Canonical algebra of the formal punctured disk. -/
instance cuspAlgebra : Algebra L.R k⸨X⸩ :=
  let h : IsUnit (algebraMap k[X] k⸨X⸩ L.d) :=
    ((map_ne_zero_iff _ (Polynomial.algebraMap_hahnSeries_injective ℤ)).mpr L.ne).isUnit
  (IsLocalization.Away.lift L.d h).toAlgebra

theorem cusp_poly (f : k[X]) :
    algebraMap L.R k⸨X⸩ (algebraMap k[X] L.R f) = algebraMap k[X] k⸨X⸩ f :=
  IsLocalization.Away.lift_eq ..

theorem cusp_t :
    algebraMap L.R k⸨X⸩ L.t = HahnSeries.single 1 (1:k) := by
  rw [t, cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X,
    HahnSeries.ofPowerSeries_X]

theorem cusp_const (a : k) :
    algebraMap L.R k⸨X⸩ (algebraMap k L.R a) = HahnSeries.C a := by
  rw [IsScalarTower.algebraMap_apply k k[X] L.R, Polynomial.algebraMap_eq,
    cusp_poly, Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
    HahnSeries.ofPowerSeries_C]

theorem cusp_injective : Function.Injective (algebraMap L.R k⸨X⸩) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  obtain ⟨⟨f,s⟩, h⟩ := IsLocalization.surj (Submonoid.powers L.d) a
  change a * algebraMap _ _ s.val = algebraMap _ _ f at h
  have : algebraMap k[X] k⸨X⸩ f = 0 := by
    rw [← cusp_poly L, ← h, map_mul, ha, zero_mul]
  have hf : f = 0 := Polynomial.algebraMap_hahnSeries_injective ℤ (by simpa using this)
  rw [hf, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units L.R s).ne_zero

end Line

namespace Cover

variable {L : Line k}

/-- Cover algebra over the formal punctured disk. -/
abbrev Cusp (A : Cover L) := k⸨X⸩ ⊗[L.R] A

variable (A : Cover L)

def cusp : A →ₐ[L.R] A.Cusp := Algebra.TensorProduct.includeRight

variable {A}
variable {ι : Type*}

namespace Cusp

/-- Coordinates of a section at the formal cusp, for a given basis of the cover. -/
def coord (s : A.Cusp) (b : Basis ι L.R A) (i : ι) : k⸨X⸩ :=
  (b.baseChange k⸨X⸩).repr s i

theorem sum_tmul_coord [Fintype ι] (s : A.Cusp) (b : Basis ι L.R A) :
    ∑ i, s.coord b i ⊗ₜ[L.R] b i = s := by
  simpa [coord, TensorProduct.smul_tmul'] using (b.baseChange k⸨X⸩).sum_repr s

/-- Multiplication matrices at the formal cusp. -/
def mulMat [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A) :
    A.Cusp →ₐ[k⸨X⸩] Matrix ι ι k⸨X⸩ :=
  Algebra.leftMulMatrix (b.baseChange k⸨X⸩)

theorem mulMat_apply [Fintype ι] [DecidableEq ι] (b : Basis ι L.R A)
    (s : A.Cusp) (i j : ι) :
    mulMat b s i j = coord (s * A.cusp (b j)) b i := by
  rw [mulMat, Algebra.leftMulMatrix_eq_repr_mul, Basis.baseChange_apply]
  rfl

section

variable {R : Type*} [CommRing R] (f : k⸨X⸩ →+* R) (g : A →+* R)

/-- Evaluate a cusp section in an arbitrary ring. -/
def eval
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k))) :
    A.Cusp →+* R :=
  let sol : Sol (f.comp HahnSeries.C) A := ⟨g, hc⟩
  let rel : Sol (f.comp (algebraMap L.R k⸨X⸩)) A :=
    ⟨g, by
      let y : Sol (f.comp HahnSeries.C) L.R :=
        ⟨f.comp (algebraMap L.R k⸨X⸩), fun c => by simp [Line.cusp_const]⟩
      have : A.res sol = y := by
        refine L.sol_ext ?_
        change g A.t = f _
        rw [L.cusp_t, ht]
      intro r
      exact DFunLike.congr_fun this r⟩
  Sol.extendTensor rel |>.toRingHom

@[simp] theorem eval_tmul
    (hc : ∀ c, g (algebraMap k A c) = f (HahnSeries.C c))
    (ht : g A.t = f (HahnSeries.single 1 (1:k)))
    (s : k⸨X⸩) (a : A) :
    eval f g hc ht (s ⊗ₜ[L.R] a) = f s * g a := by
  simp only [eval, Sol.coe_toRingHom, Sol.extendTensor_tmul]
  rfl

end

end Cusp
end Cover
end OAI.NumberTheory.Transcendence.Curves

namespace LaurentSeries

/-- Bounded global denominator, i.e. all coefficients integral after a
single rational rescaling. -/
def HasDenom {k : Type} [Field k] (s : k⸨X⸩) : Prop :=
  ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ ((d:k) * s.coeff i)

end LaurentSeries

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Cover.Different
section

/-!
# Tame different bounds

At a finite point, a frame evaluates on branches to give a matrix with
regular entries; when all branches defined, we prove its inverse has entries of order >−1. Similarly
at infinity after the frame weight shift. Orders here are relative to the base
coordinate: multiply by the ramification index in Laurent series.

The key is that the reduction of the evaluation matrix modulo the local
base parameter is injective on **constant** vectors by our frame properties.
Averaging rotations then lets us recognize constant terms of regular vectors,
controlling the inverse matrix.

Multiplying the trace-dual basis by d therefore makes it regular at all
finite points, with a controlled twist at infinity. This forces each weight
to be at most deg d.
We apply the results locally at zero to the cusp algebra, in particular
to show integrality of idempotents against any frame. Then we analyze
differentiation: a primitive whose derivative has at most a simple pole
is regular, in a sense normalized to the punctured line. The resulting
dimension count will give a lower bound on the number of independent periods.

* `Frame.traceDual_some`, `Frame.traceDual_none`,
  `Frame.d_traceDual_W`, `Frame.wt_le`
* `Frame.local_order_iff`, `Frame.branch_order_iff`
* `Cusp.evalBranch`, `Frame.order_cusp_iff`, `Frame.mulMat_idempotent`
* `LaurentSeries.euler` log-parameter derivative
* `Branch.euler_apply`, `d_delta_mem`, `smul_delta_mem_iff`,
  `finrank_W_sub`, `irregularity_le`
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open HahnSeries LaurentSeries

namespace LocalBounds
variable {k : Type} [Field k] {e : ℕ+}

private theorem average {u : kˣ} (hu : IsPrimitiveRoot (u : k) (e : ℕ))
    {s : k⸨X⸩} (hs : HasOrder s 0) :
    HasOrder (C ((e : ℕ) * s.coeff 0) -
      ∑ i ∈ Finset.range e, rescale (u^i) s) e := by
  refine hasOrder_iff.mpr fun j hj => ?_
  simp only [coeff_sub, coeff_sum, coeff_rescale]
  rcases lt_trichotomy j 0 with h|rfl|h
  · simp [hs.coeff_eq_zero h, h.ne]
  · simp
  lift j to ℕ using h.le
  have hj' := hu.pow_ne_one_of_pos_of_lt (by omega) (Int.ofNat_lt.mp hj)
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  simp_rw [pow_right_comm _ _ j]
  rw [geom_sum_eq hj', pow_right_comm, hu.pow_eq_one]
  simp [show j ≠ 0 by omega]

variable [CharZero k] [IsAlgClosed k] {P I : Type} [Fintype I]
  (B : P → I → k⸨X⸩)
  (hB : ∀ p i, HasOrder (B p i) 0)
  (hrot : ∀ p (u : kˣ), u^(e:ℕ) = 1 → ∃ q, ∀ i, rescale u (B q i) = B p i)
  (hred : ∀ c : I → k, (∀ p, HasOrder (∑ i, C (c i) * B p i) e) → ∀ i, c i = 0)
include hB hrot hred

theorem detect (v : I → k⸨X⸩) (hv : ∀ i, HasOrder (v i) 0)
    (h : ∀ p, HasOrder (∑ i, v i * B p i) e)
    (i : I) : (v i).coeff 0 = 0 := by
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (e:ℕ)
  let u := Units.mk0 x (hx.ne_zero e.ne_zero)
  have hu : IsPrimitiveRoot (u : k) (e : ℕ) := hx
  have hpow : u^(e:ℕ) = 1 := Units.ext (by simp [hu.pow_eq_one])
  refine (mul_eq_zero.mp (hred (fun i => (e:ℕ) * (v i).coeff 0) ?_ i)).resolve_left (by simp)
  intro p
  have ha : HasOrder (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i) e := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine hasOrder_sum fun j _ => ?_
    obtain ⟨q,hq⟩ := hrot p (u^j) (by rw [pow_right_comm, hpow, one_pow])
    simpa only [map_sum, map_mul, hq] using (h q).rescale (u^j)
  rw [← sub_add_cancel (∑ i, C ((e:ℕ) * (v i).coeff 0) * B p i)
    (∑ i, (∑ j ∈ Finset.range e, rescale (u^j) (v i)) * B p i)]
  refine HasOrder.add ?_ ha
  rw [← Finset.sum_sub_distrib]
  refine hasOrder_sum fun i _ => ?_
  rw [← sub_mul]
  exact ((average hu (hv i)).mul (hB p i)).mono (by omega)

theorem bound (v : I → k⸨X⸩) {n : ℤ}
    (h : ∀ p, HasOrder (∑ i, v i * B p i) n) :
    ∀ i, HasOrder (v i) (n + (1-e)) := by
  suffices ∀ m, (∀ i, HasOrder (v i) m) → ∀ i, HasOrder (v i) (n + (1-e)) by
    obtain ⟨m,hm⟩ := exists_forall_hasOrder v
    exact this m hm
  intro m
  induction m using (measure (fun m => (n + (1-e) - m).toNat)).wf.induction with
  | h m ih =>
    intro hm
    rcases le_or_gt (n + (1-e)) m with hm'|hm'
    · exact fun i => (hm i).mono hm'
    have hlt : (n + (1-e) - (m+1)).toNat < (n + (1-e) - m).toNat := by omega
    refine ih (m+1) hlt (fun i => hasOrder_iff.mpr fun j hj => ?_)
    rcases lt_or_eq_of_le (show j ≤ m by omega) with hj'|rfl
    · exact (hm i).coeff_eq_zero hj'
    have hzero := detect B hB hrot hred (fun i => single (-j) 1 * v i)
      (fun i => hasOrder_single_one_mul_iff.mpr (by simpa using hm i)) (by
        intro p
        simp only [mul_assoc, ← Finset.mul_sum, hasOrder_single_one_mul_iff]
        exact (h p).mono (by omega)) i
    simpa only [coeff_single_mul, one_mul, zero_sub, neg_neg] using hzero

end LocalBounds
open Polynomial hiding C expand
variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {I : Type}

theorem Branch.ordinary {x : K} {e : ℕ+}
    (p : A.Branch ι (some x) e)
    (hx : L.d.eval₂ ι x ≠ 0) (a : A) :
    HasOrder (p.val a) 0 := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg a
  have h := p.hasOrder_some hn
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul] at h
  refine cancel_order (mt (L.subst_poly_eq_zero ..).mp (pow_ne_zero _ L.ne)) h ?_
  rw [Line.order_subst_some, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot, eval_map, eval₂_pow]
    exact pow_ne_zero _ hx
namespace Frame

variable (F : A.Frame I) {x : Option K} {e : ℕ+}

/-- Relative pole at the local point for the given basis vector. -/
def shift (x : Option K) (i : I) : ℤ :=
  match x with
  | some _ => 0
  | none => F.wt i

def localEntry (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (F.shift x i * e) 1 * p.val (F i)

theorem regular_localEntry (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localEntry p i) 0 := by
  rw [localEntry, hasOrder_single_one_mul_iff]
  cases x with
  | some x => simpa [shift] using p.hasOrder_some (F.mem_reg i)
  | none => simpa [shift] using p.hasOrder_none (F.mem_W i)

theorem rescale_localEntry (p : A.Branch ι x e) (i : I) (u : Kˣ)
    (hu : u^(e:ℕ) = 1) :
    rescale u (F.localEntry p i) =
      F.localEntry (p.rescale u hu) i := by
  rw [localEntry, localEntry, map_mul, rescale_single, zpow_mul', zpow_natCast, hu]
  simp

def localDual (p : A.Branch ι x e) (i : I) : K⸨X⸩ :=
  single (-(F.shift x i * e)) 1 * p.val (A.traceDual F.toBasis i)

theorem local_dot [Fintype I] [DecidableEq (A.Branch ι x e)]
    (he : A.Unwinds ι x e) (p q : A.Branch ι x e) :
    ∑ i, F.localDual q i * F.localEntry p i = if p = q then 1 else 0 := by
  rw [← he.isSplitting.dot F.toBasis p q]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [localDual, localEntry, mul_mul_mul_comm, single_mul_single, neg_add_cancel, mul_one,
    show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul, mul_comm]

private theorem repr_sum [Fintype I] (r : I → L.R) (i : I) :
    F.repr (∑ j, r j • F j) i = r i := by
  classical
  simp [Finsupp.single_apply]
section Closed

variable [CharZero k] [IsAlgClosed k] [Fintype I]

private theorem red_some (x : k) (hx : L.d.eval x = 0)
    (he : A.Unwinds (.id k) (some x) e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) (some x) e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  let a := ∑ j, algebraMap k[X] L.R (Polynomial.C (c j)) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  obtain ⟨b,hb,hba⟩ := divide_at_puncture hx he ha (by
    intro p
    simp only [a, map_sum, Branch.smul, Line.subst_poly, eval₂_C]
    simpa [localEntry,shift] using h p)
  have hpol : Polynomial.C (c i) = (X - Polynomial.C x) * F.coordPoly i b := by
    apply L.injective
    rw [map_mul, F.algebraMap_coordPoly hb, ← smul_eq_mul, ← Finsupp.smul_apply,
      ← map_smul, IsScalarTower.algebraMap_smul, hba]
    unfold a
    rw [repr_sum]
  simpa using congrArg (eval x) hpol
omit [IsAlgClosed k] in
private theorem red_none
    (he : A.Unwinds (.id k) none e) (c : I → k)
    (h : ∀ p : A.Branch (.id k) none e,
      HasOrder (∑ i, C (c i) * F.localEntry p i) e)
    (i : I) : c i = 0 := by
  obtain ⟨n,hn⟩ := (Set.finite_range F.wt).bddAbove
  have hn (j) : F.wt j ≤ n := hn ⟨j,rfl⟩
  let f (j) := Polynomial.C (c j) * X ^ (n - F.wt j)
  let a := ∑ j, algebraMap k[X] L.R (f j) • F j
  have ha : a ∈ A.reg := A.reg.sum_mem fun j _ => by
    rw [IsScalarTower.algebraMap_smul]
    exact A.reg.smul_mem (F.mem_reg j) _
  have hp (p : A.Branch (.id k) none e) :
      p.val a = single (-(n : ℤ)*e) 1 * ∑ j, C (c j) * F.localEntry p j := by
    simp only [a, map_sum, Branch.smul, Line.subst_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, localEntry, shift, single_pow, hn, ← mul_assoc, single_mul_single,
      show -(((n : ℤ)-F.wt j)*e) = -((n:ℤ)*e)+F.wt j*e by ring]
  have hw : a ∈ A.W ((n : ℤ)-1) := he.mem_W_iff.mpr ⟨ha,fun p => by
    rw [hp, hasOrder_single_one_mul_iff]
    exact (h p).mono (le_of_eq (by ring))⟩
  have hi := F.mem_W_iff.mp hw i
  unfold a at hi
  rw [F.repr_sum, Line.algebraMap_mem_Bdd] at hi
  by_contra hz
  have hc : Polynomial.C (c i) ≠ 0 := C_ne_zero.mpr hz
  specialize hi (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))
  unfold f at hi
  rw [natDegree_mul hc (pow_ne_zero _ X_ne_zero), natDegree_C, natDegree_X_pow] at hi
  omega
private theorem localDual_closed_split (x : Option k)
    (he : A.Unwinds (.id k) x e) (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have : DecidableEq (A.Branch (.id k) x e) := Classical.typeDecidableEq _
  by_cases hreg : ∃ y, x = some y ∧ L.d.eval y ≠ 0
  · obtain ⟨y,rfl,hy⟩ := hreg
    rw [localDual, hasOrder_single_one_mul_iff]
    exact (p.ordinary hy _).mono (by simp [shift]; have := e.pos; omega)
  rw [← zero_add ((1:ℤ)-e)]
  refine LocalBounds.bound F.localEntry F.regular_localEntry ?_ ?_ (F.localDual p)
    (fun q : A.Branch (.id k) x e => ?_) i
  · intro q u hu
    obtain ⟨r,rfl⟩ := (Branch.rescale_bijective u hu).surjective q
    exact ⟨r,fun _ => F.rescale_localEntry ..⟩
  · cases x with
    | none => exact F.red_none he
    | some x => exact F.red_some x (by_contra fun h => hreg ⟨x,rfl,h⟩) he
  · rw [F.local_dot he]
    split
    · exact hasOrder_one
    · exact hasOrder_zero _

omit [CharZero k] [IsAlgClosed k] in
theorem hasOrder_of_expand_strict {d : ℕ+} {n : ℤ} {s : k⸨X⸩}
    (h : HasOrder (expand d s) (d*n + 1)) :
    HasOrder s (n+1) := by
  refine hasOrder_iff.mpr fun j hj => ?_
  rw [← coeff_expand_mul d]
  exact h.coeff_eq_zero (Int.lt_add_one_iff.mpr
    (mul_le_mul_of_nonneg_left (by omega) (by positivity)))

private theorem localDual_closed {x : Option k}
    (p : A.Branch (.id k) x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  obtain ⟨d,hd⟩ := A.exists_unwinds (.id k) x
  rw [show (1:ℤ)-e = - (e:ℤ)+1 by ring]
  apply hasOrder_of_expand_strict (d := d)
  have hh := F.localDual_closed_split x (hd.of_dvd (dvd_mul_right d e)) (p.expand d) i
  simpa [localDual, mul_assoc, mul_left_comm, sub_eq_add_neg, add_comm] using hh

end Closed
variable [CharZero k]

theorem bound_localDual (p : A.Branch ι x e) (i : I) :
    HasOrder (F.localDual p i) (1-e) := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  let g := algebraMap K (AlgebraicClosure K)
  let u := A.change (g.comp ι)
  have := charZero_of_injective_ringHom (g.comp ι).injective
  rw [← hasOrder_mapHom_iff g.injective]
  have hh := (u.frame F).localDual_closed
    ((u.branch (.id _) _ _).symm (p.map g)) i
  have he : (u.frame F).shift (x.map g) i = F.shift x i := by
    cases x <;> rfl
  rw [localDual, he, u.frame_toBasis, u.traceDual, u.basis_apply,
    u.branch_symm_apply, Branch.map_apply] at hh
  rwa [localDual, map_mul, mapHom_single, map_one]

theorem traceDual_some {x : K} (p : A.Branch ι (some x) e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (1-e) := by
  simpa [localDual,shift] using F.bound_localDual p i

theorem traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (A.traceDual F.toBasis i)) (((F.wt i : ℤ)-1)*e + 1) := by
  have h := F.bound_localDual p i
  rw [localDual, hasOrder_single_one_mul_iff, shift] at h
  exact h.mono (le_of_eq (by ring))

theorem d_traceDual_reg (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.reg := by
  let g := algebraMap k (AlgebraicClosure k)
  refine reg_of_branch (ι := g) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds g (some y)
  refine ⟨e,he,fun p => ?_⟩
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  refine ((hasOrder_order _).mul (F.traceDual_some p i)).mono ?_
  have h : 1 ≤ rootMultiplicity y (L.d.map g) :=
    (rootMultiplicity_pos (Polynomial.map_ne_zero L.ne)).mpr
      (by rw [IsRoot, eval_map]; exact hy)
  have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (show 0 ≤ (e : ℤ) by positivity)
  rw [Line.order_subst_some]
  omega

theorem d_traceDual_none (p : A.Branch ι none e) (i : I) :
    HasOrder (p.val (L.d • A.traceDual F.toBasis i))
      (-((L.d.natDegree : ℤ)+1-F.wt i)*e + 1) := by
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R, Branch.smul]
  exact ((hasOrder_order _).mul (F.traceDual_none p i)).mono (le_of_eq (by
    rw [Line.order_subst_none]; ring))

theorem d_traceDual_W (i : I) :
    L.d • A.traceDual F.toBasis i ∈ A.W ((L.d.natDegree : ℤ)+1-F.wt i) :=
  Cover.mem_W_iff.mpr ⟨F.d_traceDual_reg i,
    fun _ _ _ _ p => (F.d_traceDual_none p i).mono (by omega)⟩

theorem wt_le (i : I) : F.wt i ≤ L.d.natDegree := by
  by_contra! h
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) none
  have hh : 0 ≤ -((L.d.natDegree : ℤ)+1-F.wt i)*e :=
    mul_nonneg (by omega) (by positivity)
  have hz := he.zero (F.d_traceDual_reg i)
    (fun p => (F.d_traceDual_none p i).mono (by omega))
  rw [← IsScalarTower.algebraMap_smul (R := k[X]) L.R] at hz
  exact (A.traceDual F.toBasis).ne_zero i
    (L.d_unit.smul_left_cancel.mp (hz.trans (smul_zero _).symm))

variable [Fintype I]

omit [CharZero k] [Fintype I] in
theorem local_inner [DecidableEq I] (he : A.Unwinds ι x e) (i j : I) :
    ∑ p : A.Branch ι x e, F.localEntry p i * F.localDual p j =
      if i = j then 1 else 0 := by
  simp only [localEntry,localDual]
  simp_rw [mul_mul_mul_comm (single _ _) _ (single _ _)]
  rw [← Finset.mul_sum, he.isSplitting.coord]
  split
  · subst j
    rw [single_mul_single, add_neg_cancel,mul_one,mul_one]
    rfl
  · rw [mul_zero]

omit [CharZero k] in
theorem recover_local_coordinates (he : A.Unwinds ι x e)
    (v : I → K⸨X⸩) (j : I) :
    ∑ p : A.Branch ι x e, (∑ i, v i * F.localEntry p i) * F.localDual p j =
      v j := by
  classical
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, F.local_inner he]
  simp

/-- Unramified frame coordinates (appropriately shifted at infinity)
are integral iff the values on branches are. -/
theorem local_order_iff (he : A.Unwinds ι x e) (v : I → K⸨X⸩) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (∑ i, expand e (v i) * F.localEntry p i) (e*n)) ↔
      (∀ i, HasOrder (v i) n) := by
  refine ⟨fun h i => ?_, fun h p => ?_⟩
  · rw [← sub_add_cancel n 1]
    apply hasOrder_of_expand_strict (d := e)
    rw [← F.recover_local_coordinates he (fun j => expand e (v j)) i]
    exact hasOrder_sum fun p _ =>
      ((h p).mul (F.bound_localDual p i)).mono (le_of_eq (by ring))
  · exact hasOrder_sum fun i _ =>
      (((h i).expand e).mul (F.regular_localEntry p i)).mono (by simp)

/-- Local order criterion in terms of ordinary frame coefficients. -/
theorem branch_order_iff (he : A.Unwinds ι x e) (a : A) {n : ℤ} :
    (∀ p : A.Branch ι x e, HasOrder (p.val a) (e*n)) ↔
      (∀ i, HasOrder (L.subst ι x 1 (F.repr a i)) (n + F.shift x i)) := by
  let v (i) := single (-(F.shift x i)) 1 * L.subst ι x 1 (F.repr a i)
  have h (p : A.Branch ι x e) :
      ∑ i, expand e (v i) * F.localEntry p i = p.val a := by
    conv_rhs => rw [← F.toBasis.sum_repr a, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localEntry, Branch.smul]
    dsimp [v]
    rw [map_mul, expand_single, L.expand_subst, mul_one,
      mul_mul_mul_comm, single_mul_single, mul_neg, mul_comm (e:ℤ),
      neg_add_cancel, mul_one,
      show single 0 (1:K) = (1:K⸨X⸩) from rfl, one_mul]
  simp_rw [← h]
  rw [F.local_order_iff he]
  simp only [v, hasOrder_single_one_mul_iff, sub_neg_eq_add]

end Frame
open TensorProduct Module
variable {e : ℕ+}

namespace Cusp

def overfield (ι : k →+* K) (e : ℕ+) : k⸨X⸩ →+* K⸨X⸩ :=
  (expand e).toRingHom.comp (mapHom ι)

@[simp] theorem overfield_apply (v : k⸨X⸩) :
    overfield ι e v = expand e (mapHom ι v) := rfl

/-- Evaluate cusp elements on ramified branches. -/
def evalBranch (p : A.Branch ι (some 0) e) : Sol (overfield ι e) A.Cusp :=
  ⟨eval (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]), fun v => by
    rw [Algebra.TensorProduct.algebraMap_apply, eval_tmul]
    simp⟩

theorem evalBranch_tmul (p : A.Branch ι (some 0) e) (v : k⸨X⸩) (a : A) :
    evalBranch p (v ⊗ₜ[L.R] a) = overfield ι e v * p.val a :=
  eval_tmul (overfield ι e) p.val.toRingHom (by simp) (by simp [p.t]) v a

@[simp] theorem evalBranch_cusp (p : A.Branch ι (some 0) e) (a : A) :
    evalBranch p (A.cusp a) = p.val a := by
  change evalBranch p (1 ⊗ₜ[L.R] a) = _
  rw [evalBranch_tmul, map_one, one_mul]
theorem splitting (he : A.Unwinds ι (some 0) e) :
    Sol.IsSplitting (fun p : A.Branch ι (some 0) e => evalBranch p) :=
  .of_basis (A.basis.baseChange k⸨X⸩) (he.isSplitting.basis A.basis)
    (fun i p => by
      simp [evalBranch_tmul]
      exact he.isSplitting.basis_apply A.basis i p)

theorem evalBranch_coord [Fintype I] (b : Basis I L.R A)
    (p : A.Branch ι (some 0) e) (v : A.Cusp) :
    evalBranch p v =
      ∑ i, expand e (mapHom ι (v.coord b i)) * p.val (b i) := by
  conv_lhs => rw [← v.sum_tmul_coord b, map_sum]
  simp [evalBranch_tmul]

end Cusp

namespace Frame
variable [CharZero k] (F : A.Frame I)

theorem order_cusp_iff (he : A.Unwinds ι (some 0) e) (v : A.Cusp) (n : ℤ) :
    (∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n)) ↔
      ∀ i, HasOrder (v.coord F.toBasis i) n := by
  have := F.finiteIndex
  let := Fintype.ofFinite I
  simp_rw [Cusp.evalBranch_coord F.toBasis]
  simpa [localEntry, shift, hasOrder_mapHom_iff ι.injective] using
    F.local_order_iff he (fun i => mapHom ι (v.coord F.toBasis i)) (n := n)

theorem mulMat_order [Fintype I] [DecidableEq I]
    (he : A.Unwinds ι (some 0) e) {v : A.Cusp} {n : ℤ}
    (h : ∀ p : A.Branch ι (some 0) e, HasOrder (Cusp.evalBranch p v) (e*n))
    (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) n := by
  rw [Cusp.mulMat_apply]
  refine (F.order_cusp_iff he _ n).mp (fun p => ?_) i
  rw [map_mul, Cusp.evalBranch_cusp]
  exact ((h p).mul (p.hasOrder_some (F.mem_reg j))).mono (by omega)

theorem mulMat_idempotent [Fintype I] [DecidableEq I]
    {v : A.Cusp} (h : IsIdempotentElem v) (i j : I) :
    HasOrder (Cusp.mulMat F.toBasis v i j) 0 := by
  obtain ⟨e,he⟩ := A.exists_unwinds (algebraMap k (AlgebraicClosure k)) (some 0)
  refine F.mulMat_order he (fun p => ?_) i j
  rw [mul_zero]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (Cusp.evalBranch p)) with h|h
  · rw [h]; exact hasOrder_zero _
  · rw [h]; exact hasOrder_one

end Frame

end OAI.NumberTheory.Transcendence.Curves.Cover

namespace LaurentSeries
open HahnSeries

variable {R : Type*} [CommRing R]

/-- X times the Laurent derivative. -/
def euler : R⸨X⸩ →ₗ[R] R⸨X⸩ :=
  LinearMap.mulLeft R (single 1 1) ∘ₗ derivative R

theorem euler_apply (s : R⸨X⸩) : euler s = single 1 1 * derivative R s := rfl

@[simp] theorem coeff_euler (s : R⸨X⸩) (i : ℤ) :
    (euler s).coeff i = (i : R) * s.coeff i := by
  rw [euler_apply, coeff_single_mul]
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

@[simp] theorem euler_single (i : ℤ) (r : R) :
    euler (single i r) = single i ((i : R)*r) := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp] theorem euler_C (r : R) : euler (C r) = 0 := by simp

theorem HasOrder.euler {s : R⸨X⸩} {i : ℤ} (h : HasOrder s i) : HasOrder (euler s) i :=
  hasOrder_iff.mpr fun _ hj => by simp [h.coeff_eq_zero hj]

theorem hasOrder_euler_iff [CharZero R] [IsDomain R] {s : R⸨X⸩} {i : ℤ} (hi : i ≤ 0) :
    HasOrder (euler s) i ↔ HasOrder s i := by
  refine ⟨fun h => hasOrder_iff.mpr fun j hj => ?_, HasOrder.euler⟩
  have h' := h.coeff_eq_zero hj
  simpa [(hj.trans_le hi).ne] using h'

theorem euler_mul (s t : R⸨X⸩) : euler (s*t) = euler s*t + s*euler t := by
  ext i
  have hs := hasOrder_order s
  have ht := hasOrder_order t
  rw [coeff_euler, coeff_add, hs.coeff_mul ht, hs.euler.coeff_mul ht, hs.coeff_mul ht.euler,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_euler, coeff_euler, Int.cast_sub]
  ring

theorem derivative_leibniz (s t : R⸨X⸩) :
    derivative R (s*t) = derivative R s*t + s*derivative R t := by
  apply (isUnit_single_one 1).mul_right_inj.mp
  rw [mul_add, ← mul_assoc, mul_left_comm _ s]
  exact euler_mul s t

end LaurentSeries

namespace OAI.NumberTheory.Transcendence.Curves.Cover
open HahnSeries LaurentSeries
open Polynomial hiding C expand

variable {k K : Type} [Field k] [Field K] {L : Line k} {A : Cover L}
  {ι : k →+* K} {x : Option K} {e : ℕ+}

theorem Branch.euler_apply (p : A.Branch ι x e) (a : A) :
    euler (p.val a) = p.val (A.δ a) * euler (Line.coord x e) := by
  simpa only [p.t] using A.derivation_at p.val (fun b => euler (p.val b)) (by simp)
    (by intros; simp only [map_mul, euler_mul]; ring)
    (by simp) a

private theorem order_mul_iff {s t : K⸨X⸩} (hs : s ≠ 0) (n : ℤ) :
    HasOrder (s*t) n ↔ HasOrder t (n-s.order) := by
  refine ⟨fun h => cancel_order hs h (by omega), fun h => ?_⟩
  exact ((hasOrder_order s).mul h).mono (by omega)

variable [CharZero K] {a : A} {q : k[X]}

private theorem coord_euler (x : Option K) (e : ℕ+) :
    euler (Line.coord x e) ≠ 0 ∧
      (euler (Line.coord x e)).order = x.elim (-(e:ℤ)) (fun _ => e) := by
  cases x <;> simp [order_single]
theorem Branch.order_smul_delta_some {y : K} (p : A.Branch ι (some y) e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a))
      (n + ((rootMultiplicity y (q.map ι) : ℤ)-1)*e) ↔
        HasOrder (euler (p.val a)) n := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_some, Option.elim_some]
  ring_nf

theorem Branch.order_smul_delta_none (p : A.Branch ι none e)
    (hq : q ≠ 0) (n : ℤ) :
    HasOrder (p.val (q • A.δ a)) (-(n+q.natDegree-1)*e) ↔
      HasOrder (euler (p.val a)) (-n*e) := by
  rw [p.euler_apply, mul_comm (p.val _), order_mul_iff (coord_euler ..).1, (coord_euler ..).2,
    ← IsScalarTower.algebraMap_smul (R := k[X]) L.R, p.smul,
    order_mul_iff (mt (L.subst_poly_eq_zero ..).mp hq), Line.order_subst_none, Option.elim_none]
  ring_nf

variable {n : ℤ}

theorem smul_delta_mem [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → q.eval₂ ι y = 0)
    (ha : a ∈ A.W n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) := by
  have := ι.charZero
  obtain ⟨e,he⟩ := A.exists_unwinds ι none
  refine he.mem_W_iff.mpr ⟨?_,
    fun p => (p.order_smul_delta_none hq _).mpr (p.hasOrder_none ha).euler⟩
  refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
  obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
  have m := (rootMultiplicity_pos (p := q.map ι) (Polynomial.map_ne_zero hq)).mpr
    (by rw [IsRoot, eval_map]; exact hz y hy)
  exact ⟨e,he,fun p =>
    ((p.order_smul_delta_some hq _).mpr (p.hasOrder_some ha.1).euler).mono (by
      rw [zero_add]; exact mul_nonneg (by omega) (by positivity))⟩

theorem d_delta_mem [CharZero k] (ha : a ∈ A.W n) :
    L.d • A.δ a ∈ A.W (n+L.d.natDegree-1) :=
  smul_delta_mem (ι := algebraMap k (AlgebraicClosure k)) L.ne (by simp) ha

theorem smul_delta_mem_iff [IsAlgClosed K] (hq : q ≠ 0)
    (hz : ∀ y : K, L.d.eval₂ ι y = 0 → rootMultiplicity y (q.map ι) = 1)
    (hn : 0 ≤ n) :
    q • A.δ a ∈ A.W (n+q.natDegree-1) ↔ a ∈ A.W n := by
  have := ι.charZero
  constructor
  · intro h
    obtain ⟨e,he⟩ := A.exists_unwinds ι none
    refine he.mem_W_iff.mpr ⟨?_,fun p =>
      (hasOrder_euler_iff (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))).mp
        ((p.order_smul_delta_none hq n).mp (p.hasOrder_none h))⟩
    refine reg_of_branch (ι := ι) (IsAlgClosed.splits _) fun y hy => ?_
    obtain ⟨e,he⟩ := A.exists_unwinds ι (some y)
    refine ⟨e,he,fun p =>
      (hasOrder_euler_iff le_rfl).mp ((p.order_smul_delta_some hq 0).mp ?_)⟩
    simpa [hz y hy] using p.hasOrder_some h.1
  · refine smul_delta_mem (ι := ι) hq fun y hy => ?_
    rw [← eval_map]
    exact (rootMultiplicity_pos (Polynomial.map_ne_zero hq)).mp (by rw [hz y hy]; decide)

variable [CharZero k] (A)
open Module

theorem finrank_W_sub {m n : ℤ} (hm : L.d.natDegree ≤ m+1) (hn : L.d.natDegree ≤ n+1) :
    (finrank k (A.W m) : ℤ) - finrank k (A.W n) = A.deg * (m-n) := by
  rw [A.frame.finrank_W m, A.frame.finrank_W n, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  have he : (A.deg : ℤ) * (m-n) = ∑ _ : Fin A.deg, (m-n) := by simp [mul_sub]
  rw [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.frame.wt_le i
  omega
variable [IsAlgClosed k] [Nontrivial A]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Lower bound for the dimension of periods, given a linear test whose
vanishing only happens for differentials of functions. -/
theorem irregularity_le (S : Finset k) (hS : ∀ y, y ∈ S ↔ L.d.eval y = 0)
    (f : A →ₗ[k] V) (hf : ∀ a, f a = 0 → ∃ b, A.δ b = a) :
    1 + A.deg * ((S.card : ℤ) - 1) ≤ finrank k V := by
  classical
  let q := ∏ y ∈ S, (X - Polynomial.C y)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _
  have hc : q.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hu : IsUnit (algebraMap k[X] A q) := by
    rw [IsScalarTower.algebraMap_apply k[X] L.R A]
    refine IsUnit.map _ ?_

    unfold q
    rw [map_prod]
    exact IsUnit.prod_iff.mpr fun y hy => isUnit_of_dvd_unit
      (map_dvd _ (dvd_iff_isRoot.mpr ((hS y).mp hy))) L.d_unit
  have hz : ∀ y, L.d.eval₂ (.id k) y = 0 → rootMultiplicity y (q.map (.id k)) = 1 := by
    intro y hy
    rw [Polynomial.map_id, ← count_roots, roots_prod_X_sub_C]
    exact Multiset.count_eq_one_of_mem S.2 ((hS y).mpr hy)
  let n : ℤ := L.d.natDegree
  let m := n + q.natDegree - 1
  have hn : 0 ≤ n := by omega
  let d : A.W n →ₗ[k] A.W m :=
    (LinearMap.mulLeft k (algebraMap k[X] A q) ∘ₗ A.δ.toLinearMap).restrict
      (fun a ha => by
        change algebraMap k[X] A q * A.δ a ∈ _
        rw [← Algebra.smul_def]
        exact (smul_delta_mem_iff hq hz hn).mpr ha)
  have hker : d.ker ≠ ⊥ := by
    let x : A.W n := ⟨1,A.W_mono hn A.one_mem_W⟩
    have hx : x ∈ d.ker := LinearMap.mem_ker.mpr (Subtype.ext (by
      change _ * A.δ 1 = 0
      simp))
    intro he
    rw [he, Submodule.mem_bot] at hx
    exact one_ne_zero (congrArg (fun x : A.W n => (x:A)) hx)
  let g := (hu.unit⁻¹ : Aˣ)
  let p : A.W m →ₗ[k] V := f ∘ₗ LinearMap.mulLeft k (g:A) ∘ₗ (A.W m).subtype
  have hp : p.ker ≤ d.range := by
    intro a ha
    obtain ⟨b,hb⟩ := hf ((g:A) * a) ha
    have he : algebraMap k[X] A q * A.δ b = a := by
      rw [hb, ← mul_assoc, ← hu.unit_spec]
      simp [g]
    exact ⟨⟨b,(smul_delta_mem_iff hq hz hn).mp (by rw [Algebra.smul_def, he]; exact a.2)⟩,
      Subtype.ext he⟩
  have := A.finite_W n
  have := A.finite_W m
  rw [show (S.card : ℤ)-1 = m-n by omega, ← A.finrank_W_sub (by omega) (by omega),
    ← p.finrank_range_add_finrank_ker, ← d.finrank_range_add_finrank_ker]
  have h1 := Submodule.finrank_mono hp
  have h2 := p.range.finrank_le
  have h3 : finrank k d.ker ≠ 0 := fun h => hker (Submodule.finrank_eq_zero.mp h)
  omega

end OAI.NumberTheory.Transcendence.Curves.Cover

end
end
end
