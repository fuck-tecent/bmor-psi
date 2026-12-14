import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Euclidean.Angle.Bisector
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Order.Compact
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Erdos.P1087.Weights

-- Adapted for 4.36.0 from Ghuffy1/erdos-1087, f71c1c7f6772d55f3c9d67a0206aa3445d3d70fc.
-- Howe, Huffman, Kohlmeyer and Kruer, with earlier results and code from
-- OpenAI, ChironTheCentaur and The Formal Conjectures Authors.
-- Apache License, Version 2.0. See credits in P1087 and the linked source notices.

-- Erdos1087.TiltAverage
noncomputable section
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)
lemma cap_nn (n : ℕ) (e : ℝ) : 0 ≤ cap n e := by
  unfold cap decay
  positivity
def signedR (C : Finset V) := ∑ i, A.w i * (T.p i).discr (T.q i) C
lemma same_eq (C : Finset V) :
    T.same C = T.signedR C + 2 * box T.joint C C := by
  rw [signedR,T.box_eq,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Law.discr D E u v
  ring
lemma abs_eq (C : Finset V) :
    T.absR C = T.signedR C + 2 * T.negR C := by
  rw [absR,signedR,negR,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm (2:ℝ),← mul_add]
  apply congrArg (A.w i * ·)
  change |T.D i C + T.E i C - 2 * T.u i C * T.v i C| = _
  by_cases hh : 0 ≤ 2 * T.u i C * T.v i C - T.D i C - T.E i C
  · rw [negPart,max_eq_left hh, abs_of_nonpos (by linarith)]
    change _ = T.D i C + T.E i C - 2 * T.u i C * T.v i C + _
    ring
  · rw [negPart,max_eq_right (le_of_not_ge hh),abs_of_nonneg (by linarith),mul_zero,add_zero]
    rfl
lemma abs_nn (C : Finset V) : 0 ≤ T.absR C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (abs_nonneg _)
lemma neg_nn (C : Finset V) : 0 ≤ T.negR C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i) (le_max_right _ _)
lemma same_nn (hs : cap (Fintype.card V) d ≤ 1/2) (C : Finset V) :
    0 ≤ T.same C :=
  sum_nonneg fun i _ => mul_nonneg (A.nn i)
    (add_nonneg ((T.p i).distinct_bounds hs C).1 ((T.q i).distinct_bounds hs C).1)
end
end Erdos1087.AxisFamily.Tilt
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)
lemma signed_est (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.signedR ≤ 12*M * cap (Fintype.card m.Q) d := by
  let s := cap (Fintype.card m.Q) d
  have hs0 : 0 ≤ s := AxisFamily.Tilt.cap_nn _ _
  have hM : 0 ≤ M := by linarith [h.bound]
  have hsx (i : I) :
      weightedIntegral m.weight ((T.p i).discr (T.q i)) ≤
        4*s * ∑ x, ((T.p i).w x + (T.q i).w x) * m.potential x := by
    simp only [add_mul,sum_add_distrib]
    exact (le_abs_self _).trans ((T.p i).signed_comparison (T.q i) hs _
      m.offset m.potential m.potential_nonneg m.weighted_identity (T.sep i))
  have hg : ∑ x, T.single x * m.potential x ≤ 3*M * m.meanPotential := by
    rw [meanPotential,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (T.marginal h x) (m.potential_nonneg x)
  unfold AxisFamily.Tilt.signedR
  rw [m.avg_weighted A.w (fun i => (T.p i).discr (T.q i))]
  simp only [avg,← mul_div_assoc,← sum_div]
  apply (div_le_iff₀ m.scale_pos).mpr
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsx i) (A.nn i)) ?_
  simp only [mul_left_comm (A.w _) (4*s),← mul_sum]
  have he : (∑ i, A.w i * ∑ x, ((T.p i).w x + (T.q i).w x) * m.potential x) =
      ∑ x, T.single x * m.potential x := by
    simp only [AxisFamily.Tilt.single,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul_of_nonneg_left m.mean_le_scale (by positivity))) (by positivity : 0 ≤ 4*s)) ?_
  exact le_of_eq (by unfold s; ring)
lemma avg_abs_le (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.absR ≤ 12*M * cap (Fintype.card m.Q) d + 2 * m.avg T.negR := by
  have he : T.absR = fun C => T.signedR C + 2 * T.negR C := funext T.abs_eq
  rw [he,m.avg_add,m.avg_mul]
  exact add_le_add_left (m.signed_est T h hs) _
lemma avg_same_le (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2) :
    m.avg T.same ≤ 12*M := by
  have he : T.same = fun C => T.signedR C + 2 * box T.joint C C := funext T.same_eq
  rw [he,m.avg_add,m.avg_mul]
  have hg := m.avg_joint T.joint (3*M) (by linarith [h.bound]) T.diag T.total
    (fun x => (T.marginal_eq x).trans_le (T.marginal h x))
  nlinarith [m.signed_est T h hs,h.bound]
def lightPart (τ ε : ℝ) (C : Finset m.Q) : ℝ :=
  if dens C ≤ τ then ∑ i, A.w i * (if T.u i C ≤ ε then T.u i C * T.v i C else 0) else 0
lemma light_nn (τ ε : ℝ) (C : Finset m.Q) : 0 ≤ m.lightPart T τ ε C := by
  rw [lightPart]
  split
  · refine sum_nonneg fun i _ => mul_nonneg (A.nn i) ?_
    split
    · exact mul_nonneg (T.u0 i C) (T.v0 i C)
    · exact le_rfl
  · exact le_rfl
lemma neg_large (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    (C : Finset m.Q) :
    T.negR C ≤ cap (Fintype.card m.Q) d * (3*M*dens C) := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.cell_marginal h C) hs0)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  rw [mul_left_comm (cap _ _)]
  exact mul_le_mul_of_nonneg_left (negative_estimate hs0 (T.u0 i C) (T.v0 i C)
    hp.1 hq.1 hp.2.1 hq.2.1).2 (A.nn i)
lemma neg_light (hs : cap (Fintype.card m.Q) d ≤ 1/2) {τ ε : ℝ}
    (hε : 0 < ε) (he : 2 * cap (Fintype.card m.Q) d ≤ ε) (C : Finset m.Q)
    (hc : dens C ≤ τ) :
    T.negR C ≤ (4 * cap (Fintype.card m.Q) d / ε) * T.same C + 2*m.lightPart T τ ε C := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  rw [lightPart,ite_eq_left hc,AxisFamily.Tilt.same,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  rw [mul_left_comm (_ / ε),mul_left_comm (2:ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  split
  · refine le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (add_nonneg hp.1 hq.1)) ?_
    rw [← mul_assoc]
    exact (negative_estimate hs0 (T.u0 i C) (T.v0 i C) hp.1 hq.1 hp.2.1 hq.2.1).1
  · rw [mul_zero, add_zero,div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm _ ε]
    exact negative_large hs0 he (T.u0 i C) (T.v0 i C) hp.1 hq.1 hp.2.1 hq.2.1
      ((le_of_not_ge ‹¬ T.u i C ≤ ε›).trans (le_max_left _ _))
theorem tilt_bound (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    {τ ε : ℝ} (ht : 0 < τ) (hε : 0 < ε) (he : 2 * cap (Fintype.card m.Q) d ≤ ε) :
    m.avg T.absR ≤ 12*M * cap (Fintype.card m.Q) d +
      2 * ((4 * cap (Fintype.card m.Q) d / ε) * (12*M) + 2 * m.avg (m.lightPart T τ ε) +
        (cap (Fintype.card m.Q) d * (3*M)) * (2/τ)) := by
  have hs0 := AxisFamily.Tilt.cap_nn (Fintype.card m.Q) d
  have hM : 0 ≤ M := by linarith [h.bound]
  refine (m.avg_abs_le T h hs).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
    (by norm_num)))
  let s := cap (Fintype.card m.Q) d
  have hp : m.avg T.negR ≤ m.avg (fun C =>
      (4*s/ε*T.same C + 2*m.lightPart T τ ε C) +
        s*(3*M)*(if τ ≤ dens C then dens C else 0)) := by
    refine m.avg_mono fun C _ => ?_
    have hn : 0 ≤ s := hs0
    rcases le_total (dens C) τ with hc|hc
    · refine le_add_of_le_of_nonneg (m.neg_light T hs hε he C hc) ?_
      apply mul_nonneg (by positivity)
      split
      · exact dens_nonneg _
      · exact le_rfl
    · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity) (T.same_nn hs C))
        (mul_nonneg (by norm_num) (m.light_nn T τ ε C))) ?_
      rw [ite_eq_left hc,mul_assoc]
      exact m.neg_large T h hs C
  rw [m.avg_add,m.avg_add,m.avg_mul,m.avg_mul,m.avg_mul] at hp
  refine hp.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (m.avg_same_le T h hs)
    (by positivity)) le_rfl) (mul_le_mul_of_nonneg_left (m.avg_large ht) (by positivity)))
def largeWeight (τ : ℝ) (C : Finset m.Q) : ℝ :=
  if τ ≤ dens C then m.weight C / m.scale else 0
lemma largeWeight_nn (τ : ℝ) (C : Finset m.Q) : 0 ≤ m.largeWeight τ C := by
  unfold largeWeight
  split
  · exact div_nonneg (m.weight_nonneg C) m.scale_pos.le
  · exact le_rfl
lemma largeWeight_total {τ : ℝ} (ht : 0 < τ) : ∑ C, m.largeWeight τ C ≤ 2/τ^2 := by
  simpa only [avg,weightedIntegral,largeWeight,sum_div,mul_ite,mul_one,mul_zero,ite_div,
    zero_div] using m.avg_const_large ht
lemma largeWeight_eval (τ : ℝ) (f : Finset m.Q → ℝ) :
    ∑ C, m.largeWeight τ C * f C = m.avg (fun C => if τ ≤ dens C then f C else 0) := by
  simp only [avg,weightedIntegral,largeWeight,sum_div,ite_mul,zero_mul,mul_ite,mul_zero,
    ite_div,zero_div,div_mul_eq_mul_div]
lemma variance_bound (h : A.Regular d M) (hs : cap (Fintype.card m.Q) d ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    (∑ C, m.largeWeight η C * T.variance C) ≤ m.avg T.absR +
      (cap (Fintype.card m.Q) d * (3*M)) * (2/η) := by
  let s := cap (Fintype.card m.Q) d
  have hs0 : 0 ≤ s := AxisFamily.Tilt.cap_nn _ _
  have hM : 0 ≤ M := by linarith [h.bound]
  rw [m.largeWeight_eval]
  have hp : m.avg (fun C => if η ≤ dens C then T.variance C else 0) ≤
      m.avg (fun C => T.absR C + s*(3*M)*(if η ≤ dens C then dens C else 0)) := by
    refine m.avg_mono fun C _ => ?_
    split
    · rw [mul_assoc]
      refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (T.cell_marginal h C) hs0))
      rw [AxisFamily.Tilt.absR,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm s,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (A.nn i)
      have hp : T.u i C ^ 2 - s * T.u i C ≤ T.D i C := ((T.p i).distinct_bounds hs C).2.1
      have hq : T.v i C ^ 2 - s * T.v i C ≤ T.E i C := ((T.q i).distinct_bounds hs C).2.1
      change _ ≤ |T.D i C + T.E i C - 2*T.u i C*T.v i C| + _
      linarith [le_abs_self (T.D i C + T.E i C - 2*T.u i C*T.v i C)]
    · rw [mul_zero,add_zero]
      exact T.abs_nn C
  rw [m.avg_add,m.avg_mul] at hp
  exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (m.avg_large hη) (by positivity)))
end
end Erdos1087.Model
end

-- Erdos1087.Marked
noncomputable section
open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087.Marked
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P]
def active (d : Depth P) (p v : P → ℝ) (x : P) (τ lam r : ℝ) : ℝ := by
  classical
  exact if ¬d.sourceGiant x r ∧ dens (d.cell r x) ≤ τ ∧ mass p (d.cell r x) < lam
    then mass v (d.cell r x) else 0
def out (d : Depth P) (v : P → ℝ) (t : ℝ) : ℝ := ∑ y, v y * d.outsideIndicator t y
omit [DecidableEq P] in
lemma active_measurable (d : Depth P) (p v : P → ℝ) (x : P) (τ lam : ℝ) :
    Measurable (active d p v x τ lam) := by
  classical
  let f : Finset P → ℝ := fun C => if ¬Fintype.card P < 2*C.card ∧ dens C ≤ τ ∧ mass p C < lam
      then mass v C else 0
  have h := (measurable_of_finite f).comp (d.measurable_cell x)
  have he : active d p v x τ lam = f ∘ (fun r => d.cell r x) := by
    funext r
    by_cases hg : Fintype.card P < 2*(d.cell r x).card
    · simp [active,f,Depth.sourceGiant,hg]
    · simp [active,f,Depth.sourceGiant,hg,Nat.not_lt.mp hg]
  rw [he]
  exact h
omit [Fintype P] [DecidableEq P] in
lemma mass_dom {p v : P → ℝ} (hvp : ∀ y, v y ≤ p y) (C : Finset P) :
    mass v C ≤ mass p C := sum_le_sum fun y _ => hvp y
omit [DecidableEq P] in
lemma active_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) (x : P) (hx : p x = 0)
    (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y)
    (τ lam : ℝ) : Integrable (active d p v x τ lam) := by
  classical
  apply (nongiantMass_integrable d hn p hp h1 x hx).mono'
    (active_measurable d p v x τ lam).aestronglyMeasurable
  filter_upwards with r
  unfold active nongiantMass
  split_ifs <;> simp_all [abs_of_nonneg (mass_nonneg hv (d.cell r x)),mass_nonneg hp,mass_dom hvp]
lemma out_integrable (d : Depth P) (hn : 2 ≤ Fintype.card P) (v : P → ℝ) :
    Integrable (out d v) :=
  integrable_finsetSum _ fun y _ => (d.integrable_outsideIndicator hn y).const_mul _
lemma out_integral (d : Depth P) (hn : 2 ≤ Fintype.card P) (v : P → ℝ) :
    ∫ t, out d v t = ∑ y, v y * d.potential y := by
  unfold out
  rw [integral_finsetSum _ (fun y _ => (d.integrable_outsideIndicator hn y).const_mul _)]
  simp only [integral_const_mul,Depth.potential]
lemma diff_out (d : Depth P) (x : P) (v : P → ℝ) (hv : ∀ y, 0 ≤ v y)
    (C : Finset P) (t : ℝ) (hg : d.sourceGiant x t) :
    mass v (C \ d.cell t x) ≤ out d v t := by
  classical
  rw [mass_as_sum]
  refine sum_le_sum fun y _ => ?_
  split
  · rename_i hy
    have hc : d.cell t x ∈ d.giants t := (d.mem_giants t _).mpr ⟨d.cell_mem_cells t x,hg⟩
    have he : (d.giants t).Nonempty := ⟨_,hc⟩
    have hyo : y ∉ d.giant t := by rw [d.giant_eq hc]; exact (mem_sdiff.mp hy).2
    simp [Depth.outsideIndicator,he,hyo]
  · exact mul_nonneg (hv y) (d.outsideIndicator_bounds t y).1
lemma active_level (d d' : Depth P) (p : P → ℝ) (hp : ∀ y, 0 ≤ p y)
    (h1 : ∑ y, p y = 1) (x : P) (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y)
    (h H T lam r : ℝ) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    active d p v x T lam r ≤
      2*lam*nongiantMass d' p x (h-r-H) + lam*straddle d' x h H r +
      minusError d d' p x h H r + plusError d d' p x h H r +
      out d' v (h-r+H) := by
  classical
  have hminus : 0 ≤ minusError d d' p x h H r := mass_nonneg hp _
  have hplus : 0 ≤ plusError d d' p x h H r := mass_nonneg hp _
  have hnbr : 0 ≤ out d' v (h-r+H) :=
    sum_nonneg fun y _ => mul_nonneg (hv y) (d'.outsideIndicator_bounds _ y).1
  have hng := nongiantMass_nonneg d' p hp x (h-r-H)
  have hstr : 0 ≤ straddle d' x h H r := by unfold straddle; split_ifs <;> norm_num
  unfold active
  split_ifs with ha
  · have hm := mass_dom hvp (d.cell r x)
    by_cases hg : d'.sourceGiant x (h-r-H)
    · by_cases hg' : d'.sourceGiant x (h-r+H)
      · have hd := diff_out d' x v hv (d.cell r x) (h-r+H) hg'
        have he := mass_diff_inter v (d.cell r x) (d'.cell (h-r+H) x)
        have hi : mass v (d.cell r x ∩ d'.cell (h-r+H) x) ≤ plusError d d' p x h H r :=
          mass_dom hvp _
        linarith [mul_nonneg hlam hstr,mul_nonneg hlam hng]
      · have hs : straddle d' x h H r = 1 := by simp [straddle,hg,hg']
        rw [hs]
        linarith [ha.2.2,mul_nonneg hlam hng]
    · have hone := small_case_one p hp h1 (d.cell r x) (d'.cell (h-r-H) x) lam hlam hlam2 ha.2.2.le
      have hnge : nongiantMass d' p x (h-r-H) = mass p (d'.cell (h-r-H) x) := by
        simp [nongiantMass,hg]
      rw [hnge]
      change mass p (d.cell r x) ≤ _ + minusError d d' p x h H r at hone
      linarith [mul_nonneg hlam hstr]
  · positivity
lemma active_bound (d d' : Depth P) (hn : 2 ≤ Fintype.card P)
    (p : P → ℝ) (hp : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1)
    (x : P) (hx : p x = 0)
    (v : P → ℝ) (hv : ∀ y, 0 ≤ v y) (hvp : ∀ y, v y ≤ p y) (h H T lam : ℝ)
    (hH : 0 ≤ H) (hlam : 0 ≤ lam) (hlam2 : lam ≤ 1/2) :
    (∫ r, active d p v x T lam r) ≤
      2*lam*(∑ y, p y * ∫ r, d'.pairOverlap r x y) + 2*lam*H +
      (∑ y, p y * max (|d.value x y+d'.value x y-h|-H) 0) +
      ∑ y, v y * d'.potential y := by
  classical
  have hshift₁ (r : ℝ) : h-r-H = (h-H)-r := by ring
  have hshift₂ (r : ℝ) : h-r+H = (h+H)-r := by ring
  have hi₁ : Integrable (fun r => 2*lam*nongiantMass d' p x (h-r-H)) := by
    simp_rw [hshift₁]
    exact ((integrable_comp_sub_left _ (h-H)).mpr (nongiantMass_integrable d' hn p hp h1 x hx)).const_mul _
  have hi₂ : Integrable (fun r => lam*straddle d' x h H r) :=
    (straddle_integrable d' hn x h H).const_mul _
  have hi₃ := (minusError_integrable d d' p x hx h H).add (plusError_integrable d d' p x hx h H)
  have hi₄ : Integrable (fun r => out d' v (h-r+H)) := by
    simp_rw [hshift₂]
    exact (integrable_comp_sub_left _ (h+H)).mpr (out_integrable d' hn v)
  have hb := integral_mono (active_integrable d hn p hp h1 x hx v hv hvp T lam)
    (((hi₁.add hi₂).add hi₃).add hi₄) (fun r => by
      have hh := active_level d d' p hp h1 x v hv hvp h H T lam r hlam hlam2
      dsimp only [Pi.add_apply]
      linarith)
  simp only [Pi.add_apply] at hb
  have he₁ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  have he₂ := integral_add (hi₁.add hi₂) hi₃
  have he₃ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at he₁ he₂ he₃
  rw [he₁,he₂,he₃] at hb
  rw [integral_const_mul,integral_const_mul] at hb
  simp_rw [hshift₁,hshift₂] at hb
  rw [integral_sub_left_eq_self,integral_sub_left_eq_self,
    out_integral d' hn v,errors_integral d d' p x hx h H hH] at hb
  have hs : (∫ r, straddle d' x h H r) = 2*H := d'.straddle_integral hn x h H hH
  rw [hs] at hb
  have hng := mul_le_mul_of_nonneg_left (integral_nongiantMass_bound d' hn p hp h1 x hx)
    (show 0 ≤ 2*lam by positivity)
  linarith
end
end Erdos1087.Marked
end

-- Erdos1087.ShellLaw
noncomputable section
open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
structure ShellLaw (V J : Type*) [Fintype V] [Fintype J] where
  w : J → ℝ
  p : J → V → ℝ
  x : J → V
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  pos : ∀ j y, 0 ≤ p j y
  unit : ∀ j, ∑ y, p j y = 1
  off : ∀ j, p j (x j) = 0
namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)
abbrev joint := edgeLaw S.w S.p S.x
abbrev square := edgeCell S.w S.p S.x
lemma joint_nn (x y : V) : 0 ≤ S.joint x y := by
  refine sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (S.nn j) (S.pos j y)
  · exact le_rfl
lemma diag (x : V) : S.joint x x = 0 := edgeLaw_diag S.w S.p S.x S.off x
lemma edge_expectation (w : J → ℝ) (p : J → V → ℝ) (x : J → V) (f : V → V → ℝ) :
    ∑ a, ∑ b, edgeLaw w p x a b * f a b =
      ∑ j, w j * ∑ y, p j y * f (x j) y := by
  have hb (a : V) :
      (∑ b, edgeLaw w p x a b * f a b) =
        ∑ j, if x j = a then w j * ∑ b, p j b * f a b else 0 := by
    simp only [edgeLaw,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : x j = a <;> simp [h,mul_sum,mul_assoc]
  simp_rw [hb]
  rw [sum_comm]
  simp
lemma joint_total : ∑ a, ∑ b, S.joint a b = 1 := by
  simpa only [mul_one,S.unit,S.total] using edge_expectation S.w S.p S.x (fun _ _ => 1)
lemma square_nn (C : Finset V) : 0 ≤ S.square C :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => S.joint_nn a b
def moment (C : Finset V) : ℝ :=
  ∑ j, S.w j * (if S.x j ∈ C then (mass (S.p j) C)^2 else 0)
structure Control (d M : ℝ) : Prop where
  size : 2 ≤ Fintype.card V
  bound : 1 ≤ M
  pos : 0 < d
  marg : ∀ x, (∑ y, S.joint x y) + (∑ y, S.joint y x) ≤ M * prob univ x
  moment : ∀ C, 2 ≤ #C → S.moment C ≤
    M * (dens C ^ d + decay (Fintype.card V) d) * pairCell univ C
structure Test (F : Finset V → ℝ) : Prop where
  nn : ∀ C, 0 ≤ F C
  zero : ∀ C, #C ≤ 1 → F C = 0
structure Cover (F g g' : Finset V → ℝ) (τ c c' : ℝ) : Prop where
  test : Test F
  old : Test g
  new : Test g'
  comp : ∀ C, F C ≤ c * dens C
  parts : ∀ D D' : Depth V, ∃ R : V → V → ℝ,
    (∀ x y, 0 ≤ R x y) ∧ (∀ x y, R x y ≤ 18 * S.joint x y) ∧
    (∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0)) ∧
    (∀ r G, G ∈ D'.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ)
lemma disintegrate {R : V → V → ℝ} (hr : ∀ x y, 0 ≤ R x y)
    (hb : ∀ x y, R x y ≤ 18 * S.joint x y) :
    ∃ v : J → V → ℝ, (∀ j y, 0 ≤ v j y) ∧ (∀ j y, v j y ≤ S.p j y) ∧
      (∀ x y, R x y = 18 * edgeLaw S.w v S.x x y) := by
  let θ (x y : V) := R x y / (18 * S.joint x y)
  have hlo (x y : V) : 0 ≤ θ x y :=
    div_nonneg (hr x y) (mul_nonneg (by norm_num) (S.joint_nn x y))
  have hhi (x y : V) : θ x y ≤ 1 := by
    by_cases h : S.joint x y = 0
    · simp [θ,h]
    · exact (div_le_one (mul_pos (by norm_num) (lt_of_le_of_ne (S.joint_nn x y) (Ne.symm h)))).mpr
        (hb x y)
  refine ⟨fun j y => S.p j y * θ (S.x j) y,fun j y => mul_nonneg (S.pos j y) (hlo _ _),
    fun j y => mul_le_of_le_one_right (S.pos j y) (hhi _ _),?_⟩
  intro x y
  have hprod : R x y = 18 * (S.joint x y * θ x y) := by
    rw [← mul_assoc]
    by_cases h : S.joint x y = 0
    · have hz := hb x y
      rw [h,mul_zero] at hz
      rw [h,mul_zero,zero_mul]
      exact le_antisymm hz (hr x y)
    · exact (mul_div_cancel₀ (R x y) (mul_ne_zero (by norm_num) h)).symm
  refine hprod.trans (congrArg ((18:ℝ) * ·) ?_)
  rw [joint,edgeLaw,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : S.x j = x <;> simp [h,mul_assoc]
end ShellLaw
end
end Erdos1087
end

-- Erdos1087.ShellSplit
noncomputable section
open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)
variable {d M τ lam c c' : ℝ} {v : J → V → ℝ} {R : V → V → ℝ}
variable {F g g' : Finset V → ℝ}
def fee (n : ℕ) (d M τ lam : ℝ) : ℝ := M * (τ^d + decay n d) / lam
lemma fee_nn (hM : 1 ≤ M) (ht : 0 < τ) (hl : 0 < lam) (n : ℕ) (d : ℝ) :
    0 ≤ fee n d M τ lam := by
  have : 0 < M := by linarith
  unfold fee decay
  positivity
def part (v : J → V → ℝ) (lam : ℝ) (C : Finset V) : ℝ :=
  ∑ j, S.w j * (if S.x j ∈ C ∧ mass (S.p j) C < lam then mass (v j) C else 0)
lemma charge (h : S.Control d M) (hl : 0 < lam)
    (C : Finset V) (hc : dens C ≤ τ) :
    S.moment C / lam ≤ fee (Fintype.card V) d M τ lam * pairCell univ C := by
  have hM : 0 ≤ M := by linarith [h.bound]
  rw [fee,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  by_cases hC : 2 ≤ #C
  · refine (h.moment C hC).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (dens_nonneg C) hc h.pos.le)
        le_rfl) hM) (pairCell_nonneg _ _)
  · have hc' : #C ≤ 1 := by omega
    rw [singleton_pairCell _ C hc',mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : S.x i ∈ C
    · have he : C = {S.x i} := eq_singleton_iff_unique_mem.mpr
        ⟨hi,fun y hy => card_le_one.mp hc' y hy (S.x i) hi⟩
      simp [he,mass,S.off]
    · simp [hi]
lemma box_charge (h : S.Control d M) (hl : 0 < lam)
    (hvp : ∀ j y, v j y ≤ S.p j y) (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (C : Finset V) (hc : dens C ≤ τ) :
    box R C C ≤ 18 * (fee (Fintype.card V) d M τ lam * pairCell univ C + S.part v lam C) := by
  have he : box R C C = 18 * edgeCell S.w v S.x C := by
    simp only [box,hr,edgeCell,mul_sum]
  rw [he,edgeCell_formula]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (add_le_add (S.charge h hl C hc) (le_refl _))
  rw [moment,part,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_div_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (S.nn i)
  by_cases hi : S.x i ∈ C
  · simp only [hi,ite_true,true_and]
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i hh
      rw [add_zero]
      refine (Marked.mass_dom (hvp i) C).trans ?_
      rw [le_div_iff₀ hl,sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hh) (mass_nonneg (S.pos i) C)
  · simp [hi]
lemma active_sum (D : Depth V) (v : J → V → ℝ) (τ lam r : ℝ) :
    (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ then S.part v lam C else 0) =
      ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r := by
  classical
  have he (C : Finset V) :
      (if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ then S.part v lam C else 0) =
      ∑ i, S.w i * (if S.x i ∈ C then
        (if ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ ∧ mass (S.p i) C < lam then mass (v i) C else 0) else 0) := by
    by_cases h : ¬Fintype.card V < 2*C.card ∧ dens C ≤ τ
    · simp only [h,part]
      apply sum_congr rfl
      intro i _
      by_cases hx : S.x i ∈ C <;> simp [hx]
    · simp only [h,ite_false]
      symm
      apply sum_eq_zero
      intro i _
      split_ifs with hx hh
      · exact False.elim (h ⟨hh.1,hh.2.1⟩)
      · exact mul_zero _
      · exact mul_zero _
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,D.sum_source_cell]
  congr 1
  unfold Marked.active Depth.sourceGiant
  split_ifs <;> rfl
lemma dens_comp (D : Depth V) (r : ℝ) :
    (∑ C ∈ D.giants r, dens Cᶜ) = (∑ y, D.outsideIndicator r y)/(Fintype.card V:ℝ) := by
  simpa only [dens,cellProb,univ_inter,card_univ] using D.sum_complement_prob r
lemma split_level (D : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam)
    (hvp : ∀ j y, v j y ≤ S.p j y) (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0))
    (r : ℝ) :
    D.sumCells F r ≤ D.sumCells g r +
      18 * (fee (Fintype.card V) d M τ lam * D.sumCells (pairCell univ) r +
      ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r) +
      c/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
  let k := fee (Fintype.card V) d M τ lam
  have hk : 0 ≤ k := fee_nn h.bound ht hl _ _
  have hactual :
      (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then F C else 0) ≤
      (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then g C else 0) +
      18 * (k * (∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then pairCell univ C else 0) +
        ∑ i, S.w i * Marked.active D (S.p i) (v i) (S.x i) τ lam r) := by
    rw [← S.active_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun C hC => ?_
    by_cases hg : ¬Fintype.card V < 2*C.card
    · simp only [hg,not_false_eq_true,ite_true,true_and]
      have hb := hc r C hC
      by_cases ht' : dens C ≤ τ
      · rw [ite_eq_left ht'] at hb ⊢
        exact hb.trans (add_le_add le_rfl (S.box_charge h hl hvp hr C ht'))
      · simp only [ht',ite_false,add_zero] at hb ⊢
        exact le_add_of_le_of_nonneg hb (mul_nonneg (by norm_num) (mul_nonneg hk (pairCell_nonneg _ _)))
    · simp [hg]
  have hgiant : (∑ C ∈ D.giants r, F Cᶜ) ≤
      c/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
    rw [div_mul_eq_mul_div,mul_div_assoc,← dens_comp,mul_sum]
    exact sum_le_sum fun C _ => a.comp _
  have h₁ := sum_nonneg (s:=D.giants r) (fun C _ => a.old.nn Cᶜ)
  have h₂ := mul_nonneg hk (sum_nonneg (s:=D.giants r) (fun C _ => pairCell_nonneg univ Cᶜ))
  rw [D.sumCells_split,D.sumCells_split,D.sumCells_split]
  dsimp only [k] at hactual h₂
  linarith
lemma integrated_split (D : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam)
    (hv : ∀ j y, 0 ≤ v j y) (hvp : ∀ j y, v j y ≤ S.p j y)
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r C, C ∈ D.cells r → F C ≤ g C + (if dens C ≤ τ then box R C C else 0)) :
    weightedIntegral D.mass F ≤ weightedIntegral D.mass g +
      18 * (fee (Fintype.card V) d M τ lam * weightedIntegral D.mass (pairCell univ) +
      ∑ i, S.w i * ∫ r, Marked.active D (S.p i) (v i) (S.x i) τ lam r) +
      c/(Fintype.card V:ℝ) * (∑ y, D.potential y) := by
  have hn := h.size
  let k := fee (Fintype.card V) d M τ lam
  have h₀ := D.integrable_sumCells hn g a.old.zero
  have h₁ := (D.integrable_sumCells hn (pairCell univ) (singleton_pairCell _)).const_mul k
  have h₂ := integrable_finsetSum (s:=univ) fun i _ =>
    (Marked.active_integrable D hn (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
      (v i) (hv i) (hvp i) τ lam).const_mul (S.w i)
  have h₃ := (h₁.add h₂).const_mul (18:ℝ)
  have h₄ := (integrable_finsetSum (s:=univ) (fun y _ =>
    D.integrable_outsideIndicator hn y)).const_mul (c/Fintype.card V)
  have hb := integral_mono (D.integrable_sumCells hn F a.test.zero) ((h₀.add h₃).add h₄)
    (fun r => S.split_level D h a ht hl hvp hr hc r)
  have ha := integral_add (h₀.add h₃) h₄
  have hb' := integral_add h₀ h₃
  have hz := integral_add h₁ h₂
  simp only [Pi.add_apply] at ha hb' hb
  rw [ha,hb',integral_const_mul,hz] at hb
  rw [integral_const_mul,integral_const_mul,D.integral_sumCells hn F a.test.zero,
    D.integral_sumCells hn g a.old.zero,D.integral_sumCells hn _ (singleton_pairCell _),
    integral_finsetSum _ (fun y _ => D.integrable_outsideIndicator hn y),
    integral_finsetSum _ (fun i _ =>
      (Marked.active_integrable D hn (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
        (v i) (hv i) (hvp i) τ lam).const_mul (S.w i))] at hb
  simp only [integral_const_mul] at hb
  exact hb
lemma out_level (D : Depth V) (hg : Test g')
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r G, G ∈ D.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ)
    (r : ℝ) :
    18 * (∑ i, S.w i * Marked.out D (v i) r) ≤
      D.sumCells g' r + c'/(Fintype.card V:ℝ) * (∑ y, D.outsideIndicator r y) := by
  have he : 18 * (∑ i, S.w i * Marked.out D (v i) r) =
      ∑ y, (∑ x, R x y) * D.outsideIndicator r y := by
    rw [show (∑ i, S.w i * Marked.out D (v i) r) =
        ∑ x, ∑ y, edgeLaw S.w v S.x x y * D.outsideIndicator r y from
        (edge_expectation S.w v S.x (fun _ y => D.outsideIndicator r y)).symm]
    rw [sum_comm]
    simp only [hr,← mul_sum,← sum_mul,mul_assoc]
  rw [he,D.sumCells_split,div_mul_eq_mul_div,mul_div_assoc,← dens_comp]
  have h0 : 0 ≤ ∑ C ∈ D.cells r, if ¬Fintype.card V < 2*C.card then g' C else 0 :=
    sum_nonneg fun C _ => by split <;> first | exact hg.nn C | exact le_rfl
  by_cases hh : (D.giants r).Nonempty
  · obtain ⟨G,hG⟩ := hh
    have hs : D.giants r = {G} := Finset.ext fun C => by
      rw [mem_singleton]
      exact ⟨fun hC => D.giants_unique hC hG,fun h => h ▸ hG⟩
    have ho (y : V) : D.outsideIndicator r y = if y ∈ Gᶜ then 1 else 0 := by
      simp [Depth.outsideIndicator,D.giant_eq hG,hs]
    simp only [ho,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,hs,sum_singleton]
    linarith [hc r G hG]
  · have hs := not_nonempty_iff_eq_empty.mp hh
    simpa [Depth.outsideIndicator,hs] using h0
lemma out_int (D : Depth V) (hn : 2 ≤ Fintype.card V) (hg : Test g')
    (hr : ∀ x y, R x y = 18 * edgeLaw S.w v S.x x y)
    (hc : ∀ r G, G ∈ D.giants r → (∑ y ∈ Gᶜ, ∑ x, R x y) ≤ g' Gᶜ + c' * dens Gᶜ) :
    18 * (∑ i, S.w i * ∑ y, v i y * D.potential y) ≤
      weightedIntegral D.mass g' + c'/(Fintype.card V:ℝ) * (∑ y, D.potential y) := by
  have h₀ := (integrable_finsetSum (s:=univ) fun i _ =>
    (Marked.out_integrable D hn (v i)).const_mul (S.w i)).const_mul (18:ℝ)
  have h₁ := D.integrable_sumCells hn g' hg.zero
  have h₂ := (integrable_finsetSum (s:=univ) (fun y _ =>
    D.integrable_outsideIndicator hn y)).const_mul (c'/Fintype.card V)
  have hb := integral_mono h₀ (h₁.add h₂) (fun r => S.out_level D hg hr hc r)
  simp only [Pi.add_apply] at hb
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    D.integral_sumCells hn g' hg.zero,
    integral_finsetSum _ (fun y _ => D.integrable_outsideIndicator hn y),
    integral_finsetSum _ (fun i _ => (Marked.out_integrable D hn (v i)).const_mul (S.w i))] at hb
  simp only [integral_const_mul,Marked.out_integral D hn] at hb
  exact hb
def defect (D D' : Depth V) (u : J → ℝ) (H : ℝ) : ℝ :=
  ∑ i, S.w i * ∑ y, S.p i y * max (|D.value (S.x i) y + D'.value (S.x i) y - u i| - H) 0
lemma local_bound (D D' : Depth V) (h : S.Control d M) (a : S.Cover F g g' τ c c')
    (ht : 0 < τ) (hl : 0 < lam) (hl' : lam ≤ 1/2) (u : J → ℝ) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral D.mass
      (fun C => F C - g C - (18*fee (Fintype.card V) d M τ lam) * pairCell univ C) ≤
      weightedIntegral D'.mass (fun C => g' C + 36*lam * S.square C) +
        c/(Fintype.card V:ℝ) * (∑ y, D.potential y) +
        c'/(Fintype.card V:ℝ) * (∑ y, D'.potential y) +
        36*lam*H + 18*S.defect D D' u H := by
  obtain ⟨R,h0,hb,hc,hc'⟩ := a.parts D D'
  obtain ⟨v,hv,hvp,hr⟩ := S.disintegrate h0 hb
  have hi := S.integrated_split D h a ht hl hv hvp hr hc
  have ho := S.out_int D' h.size a.new hr hc'
  have hs := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left
    (Marked.active_bound D D' h.size (S.p i) (S.pos i) (S.unit i) (S.x i) (S.off i)
      (v i) (hv i) (hvp i) (u i) H τ lam hH hl.le hl') (S.nn i)
  simp only [mul_add,sum_add_distrib,mul_left_comm (S.w _) (2*lam),← mul_sum,← sum_mul,
    S.total,one_mul] at hs
  have he := pair_integral_edgeCell D' h.size S.w S.p S.x S.off
  have hw : ∀ (w f : Finset V → ℝ) (k : ℝ),
      weightedIntegral w (fun C => k*f C) = k * weightedIntegral w f := by
    intro w f k
    simp only [weightedIntegral,mul_sum,mul_left_comm _ k]
  have hlhs : weightedIntegral D.mass
      (fun C => F C - g C - (18*fee (Fintype.card V) d M τ lam) * pairCell univ C) =
      weightedIntegral D.mass F - weightedIntegral D.mass g -
        (18*fee (Fintype.card V) d M τ lam) * weightedIntegral D.mass (pairCell univ) := by
    rw [← hw]
    simp only [weightedIntegral,mul_sub,sum_sub_distrib]
  have hrhs : weightedIntegral D'.mass (fun C => g' C + 36*lam * S.square C) =
      weightedIntegral D'.mass g' + 36*lam * weightedIntegral D'.mass S.square := by
    rw [← hw]
    simp only [weightedIntegral,mul_add,sum_add_distrib]
  rw [hlhs,hrhs]
  rw [he] at hs
  unfold defect weightedIntegral square at *
  linarith
end ShellLaw
end
end Erdos1087
end

-- Erdos1087.GlobalComparison
noncomputable section
open Finset MeasureTheory OAI.WeakPinned OAI.WeakPinned.Hierarchy
open OAI.WeakPinned.SmallFiber OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
namespace ShellLaw
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] (S : ShellLaw V J)
open NumberField OAI.WeakPinned.Global
variable {K : Type*} [Field K] [NumberField K]
def Radial (Z₁ Z₂ : V → K) (t : J → K) : Prop :=
  ∀ i y, S.p i y ≠ 0 → (Z₁ (S.x i)-Z₁ y)*(Z₂ (S.x i)-Z₂ y) = t i
variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
variable {t : J → K} {F G : Finset V → ℝ} {a b lam : ℝ}
def Inequality (F G : Finset V → ℝ) (a b lam : ℝ) : Prop :=
  ∀ (D D' : Depth V) (u : J → ℝ) (H : ℝ), 0 ≤ H →
    weightedIntegral D.mass F ≤ weightedIntegral D'.mass G +
      a * (∑ y, D.potential y) + b * (∑ y, D'.potential y) +
      36*lam*H + 18*S.defect D D' u H
include h₁ h₂
lemma real_bound (hn : 2 ≤ Fintype.card V) (v : InfinitePlace K)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    (∑ C, (∫ ω, (arch Z₁ v ω).mass C ∂Grid.fullLaw)*F C) ≤
      (∑ C, (∫ ω, (arch Z₂ v ω).mass C ∂Grid.fullLaw)*G C) +
      a * (∑ y, ∫ ω, (arch Z₁ v ω).potential y ∂Grid.fullLaw) +
      b * (∑ y, ∫ ω, (arch Z₂ v ω).potential y ∂Grid.fullLaw) +
      36*lam*H + 288*Real.exp (-H/2) := by
  have hiM₁ (C : Finset V) := Depth.integrable_mass_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn C
  have hiM₂ (C : Finset V) := Depth.integrable_mass_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn C
  have hiS₁ (y : V) := Depth.integrable_potential_param (arch Z₁ v) (arch_measurable Z₁ h₁ v)
    (arch_integrable Z₁ h₁ v) hn y
  have hiS₂ (y : V) := Depth.integrable_potential_param (arch Z₂ v) (arch_measurable Z₂ h₂ v)
    (arch_integrable Z₂ h₂ v) hn y
  have hiE (i : J) (y : V) : Integrable (fun ω => max (|(arch Z₁ v ω).value (S.x i) y+
      (arch Z₂ v ω).value (S.x i) y+Real.log (v (t i))|-H) 0) Grid.fullLaw := by
    have hd := ((arch_integrable Z₁ h₁ v (S.x i) y).add (arch_integrable Z₂ h₂ v (S.x i) y)).add
      (integrable_const (Real.log (v (t i))))
    exact (hd.abs.sub (integrable_const H)).sup (integrable_zero _ _ _)
  have hA := integrable_finsetSum (s:=univ) (fun C _ => (hiM₂ C).mul_const (G C))
  have hS := (integrable_finsetSum (s:=univ) (fun y _ => hiS₁ y)).const_mul a
  have hT := (integrable_finsetSum (s:=univ) (fun y _ => hiS₂ y)).const_mul b
  have hE := (integrable_finsetSum (s:=univ) (fun i _ =>
    (integrable_finsetSum (s:=univ) (fun y _ => (hiE i y).const_mul (S.p i y))).const_mul
      (S.w i))).const_mul (18:ℝ)
  have hb := integral_mono (integrable_finsetSum (s:=univ) (fun C _ => (hiM₁ C).mul_const (F C)))
    ((((hA.add hS).add hT).add (integrable_const (36*lam*H))).add hE)
    (fun ω => by
      simpa only [Pi.add_apply,defect,weightedIntegral,sub_neg_eq_add] using
        h (arch Z₁ v ω) (arch Z₂ v ω) (fun i => -Real.log (v (t i))) H hH)
  have hI₁ := integral_add (((hA.add hS).add hT).add (integrable_const (36*lam*H))) hE
  have hI₂ := integral_add ((hA.add hS).add hT) (integrable_const (36*lam*H))
  have hI₃ := integral_add (hA.add hS) hT
  have hI₄ := integral_add hA hS
  simp only [Pi.add_apply] at hb hI₁ hI₂ hI₃ hI₄
  rw [hI₁,hI₂,hI₃,hI₄] at hb
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at hb
  rw [integral_finsetSum _ (fun C _ => (hiM₁ C).mul_const (F C)),
    integral_finsetSum _ (fun C _ => (hiM₂ C).mul_const (G C)),
    integral_finsetSum _ (fun y _ => hiS₁ y),integral_finsetSum _ (fun y _ => hiS₂ y)] at hb
  simp only [integral_mul_const] at hb
  have he := arch_weighted_defect Z₁ Z₂ h₁ h₂ v S.w S.p S.x t S.nn S.total S.pos
    S.unit S.off ht H hH
  linarith
lemma finite_bound (v : FinitePlace K)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) :
    (∑ C, (finite Z₁ h₁ v).mass C*F C) ≤
      (∑ C, (finite Z₂ h₂ v).mass C*G C) +
      a * (∑ y, (finite Z₁ h₁ v).potential y) +
      b * (∑ y, (finite Z₂ h₂ v).potential y) + 0 + 0 := by
  have hb := h (finite Z₁ h₁ v) (finite Z₂ h₂ v) (fun i => -Real.log (v (t i))) 0 le_rfl
  have he (i : J) (y : V) : S.p i y * max (|(finite Z₁ h₁ v).value (S.x i) y+
      (finite Z₂ h₂ v).value (S.x i) y- -Real.log (v (t i))|-0) 0=0 := by
    by_cases hy : S.p i y=0
    · simp [hy]
    · have hxy : S.x i ≠ y := by intro he; rw [← he,S.off i] at hy; exact hy rfl
      have hh := Arithmetic.raw_fiber_identity v.val (Z₁ (S.x i)-Z₁ y) (Z₂ (S.x i)-Z₂ y)
        (sub_ne_zero.mpr (h₁.ne hxy)) (sub_ne_zero.mpr (h₂.ne hxy))
      change -Real.log (v (Z₁ (S.x i)-Z₁ y)) + -Real.log (v (Z₂ (S.x i)-Z₂ y)) =
        -Real.log (v ((Z₁ (S.x i)-Z₁ y)*(Z₂ (S.x i)-Z₂ y))) at hh
      rw [ht i y hy] at hh
      simp only [finite,hxy,reduceIte,hh,sub_self,abs_zero,max_self,mul_zero]
  simpa only [defect,weightedIntegral,he,sum_const_zero,mul_zero,add_zero] using hb
lemma single_bound (hn : 2 ≤ Fintype.card V)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral (cellMass Z₁ h₁) F ≤ weightedIntegral (cellMass Z₂ h₂) G +
      a * (∑ y, Global.S Z₁ h₁ y) + b * (∑ y, Global.S Z₂ h₂ y) +
      36*lam*H + 288*Real.exp (-H/2) := by
  classical
  let W := badPlaces Z₁ h₁ ∪ badPlaces Z₂ h₂
  have hW₁ : badPlaces Z₁ h₁ ⊆ W := subset_union_left
  have hW₂ : badPlaces Z₂ h₂ ⊆ W := subset_union_right
  have hb := placeAverage_mono W
    (fun v => S.real_bound Z₁ Z₂ h₁ h₂ hn v ht h H hH)
    (fun v _ => S.finite_bound Z₁ Z₂ h₁ h₂ v ht h)
  simp only [placeAverage_add,placeAverage_mul,placeAverage_arch_const] at hb
  rw [← cellIntegral_placeAverage h₁ hn W hW₁,← cellIntegral_placeAverage h₂ hn W hW₂,
    ← potentialIntegral_placeAverage h₁ hn W hW₁,
    ← potentialIntegral_placeAverage h₂ hn W hW₂] at hb
  exact hb
lemma global_bound (hn : 2 ≤ Fintype.card V)
    (ht : S.Radial Z₁ Z₂ t) (h : S.Inequality F G a b lam) (H : ℝ) (hH : 0 ≤ H) :
    weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) F ≤
      weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) G +
      (a+b) * (∑ y, totalPotential Z₁ Z₂ h₁ h₂ y) +
      72*lam*H + 576*Real.exp (-H/2) := by
  have hA := S.single_bound Z₁ Z₂ h₁ h₂ hn ht h H hH
  have ht' : S.Radial Z₂ Z₁ t := by intro i y hy; rw [mul_comm]; exact ht i y hy
  have hB := S.single_bound Z₂ Z₁ h₂ h₁ hn ht' h H hH
  simp only [weightedIntegral,totalMass,totalPotential,add_mul,sum_add_distrib] at hA hB ⊢
  linear_combination hA+hB
end ShellLaw
def cellCost (n : ℕ) (d M τ lam H : ℝ) :=
  18 * ShellLaw.fee n d M τ lam + 36*lam*M + 72*lam*H + 576*Real.exp (-H/2)
namespace Model
variable {δ b : ℝ} (m : Model δ b) {J : Type*} [Fintype J] {S : ShellLaw m.Q J}
variable {d M τ lam H c c' : ℝ} {F g g' : Finset m.Q → ℝ}
lemma scale_one : 1 ≤ m.scale := by
  unfold scale
  linarith [m.w_nonneg,m.mean_nonneg]
lemma release (S : ShellLaw m.Q J) {t : J → m.K}
    (hr : S.Radial m.Z₁ m.Z₂ t) (h : S.Control d M)
    (a : S.Cover F g g' τ c c') (ht : 0 < τ) (hl : 0 < lam) (hl' : lam ≤ 1/2)
    (hH : 0 ≤ H) (hc : 0 ≤ c+c') :
    m.avg F ≤ m.avg g + m.avg g' + (c+c') + cellCost (Fintype.card m.Q) d M τ lam H := by
  let n := Fintype.card m.Q
  let k := ShellLaw.fee n d M τ lam
  let _ := m.field
  have hh : S.Inequality (fun C => F C - g C - 18*k*pairCell univ C)
      (fun C => g' C + 36*lam*S.square C) (c/(n:ℝ)) (c'/(n:ℝ)) lam :=
    fun D D' u r hr => S.local_bound D D' h a ht hl hl' u r hr
  have hb := S.global_bound m.Z₁ m.Z₂ m.inj₁ m.inj₂ h.size hr hh H hH
  have hs : (c/(n:ℝ) + c'/(n:ℝ)) * (∑ y, m.potential y) = (c+c')*m.meanPotential := by
    simp only [meanPotential,prob,mem_univ,ite_true,card_univ,← mul_sum,n]
    ring
  change weightedIntegral m.weight _ ≤ weightedIntegral m.weight _ +
    (c/(n:ℝ) + c'/(n:ℝ)) * (∑ y, m.potential y) + _ + _ at hb
  rw [hs,add_assoc _ (72*lam*H)] at hb
  have hdiv := div_le_div_of_nonneg_right hb m.scale_pos.le
  rw [add_div,add_div] at hdiv
  change m.avg (fun C => F C - g C - 18*k*pairCell univ C) ≤
    m.avg (fun C => g' C + 36*lam*S.square C) + _ + _ at hdiv
  rw [m.avg_sub,m.avg_sub,m.avg_mul,m.avg_add,m.avg_mul] at hdiv
  have hi : m.avg S.square ≤ M :=
    m.avg_joint S.joint M h.bound S.diag S.joint_total h.marg
  have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 36*lam)
  have hk : 0 ≤ k := ShellLaw.fee_nn h.bound ht hl _ _
  have h2 := mul_le_mul_of_nonneg_left m.avg_pair (by positivity : 0 ≤ 18*k)
  have h3 : (c+c')*m.meanPotential / m.scale ≤ c+c' :=
    (div_le_iff₀ m.scale_pos).mpr (mul_le_mul_of_nonneg_left m.mean_le_scale hc)
  have h4 : (72*lam*H + 576*Real.exp (-H/2))/m.scale ≤ 72*lam*H + 576*Real.exp (-H/2) :=
    div_le_self (by positivity) m.scale_one
  unfold cellCost
  unfold k n at h2 hdiv
  linarith
end Model
end
end Erdos1087
end

-- Erdos1087.Light
noncomputable section
open Finset
open OAI.WeakPinned.Hierarchy
namespace Erdos1087.AxisComparison
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V]
def light (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) : Finset (Finset V) :=
  (d.smallCells y T).filter fun C => (∑ x ∈ C, α x) ≤ ε
def neighborhood (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) : Finset V :=
  (light d α y T ε).biUnion id
lemma light_mass (d : Depth V) (α : V → ℝ) (y : V) (T ε : ℝ) (hε : 0 ≤ ε) :
    ∑ x ∈ neighborhood d α y T ε, α x ≤ ε := by
  classical
  by_cases h : (light d α y T ε).Nonempty
  · obtain ⟨C,hc,hm⟩ := exists_max_image _ card h
    have he : neighborhood d α y T ε = C := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨E,he,hx⟩ := mem_biUnion.mp hx
        change x ∈ E at hx
        rcases d.smallCells_chain y T (mem_filter.mp he).1 (mem_filter.mp hc).1 with hle | hle
        · exact hle hx
        rw [eq_of_subset_of_card_le hle (hm E he)]
        exact hx
      · exact fun x hx => mem_biUnion.mpr ⟨C,hc,hx⟩
    rw [he]
    exact (mem_filter.mp hc).2
  · rw [neighborhood,not_nonempty_iff_eq_empty.mp h]
    simpa using hε
lemma cover_light {d : Depth V} {α : V → ℝ} {x y : V} {T ε : ℝ}
    (h : ∃ r : ℝ, x ∈ d.cell r y ∧ (#(d.cell r y):ℝ) < T ∧
      ∑ z ∈ d.cell r y, α z ≤ ε) :
    x ∈ neighborhood d α y T ε := by
  classical
  obtain ⟨r,hx,ht,he⟩ := h
  exact mem_biUnion.mpr ⟨d.cell r y,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,r,rfl,ht⟩,he⟩,hx⟩
theorem tilted_neighbor_bound (d : Depth V) (A : Finset I)
    (w : I → ℝ) (α β : I → V → ℝ) (S : V → ℝ)
    (F : I → V → Finset V) (T ε B : ℝ)
    (hε : 0 ≤ ε) (hw : ∀ i ∈ A, 0 ≤ w i)
    (ha : ∀ i ∈ A, ∀ x, 0 ≤ α i x) (hb : ∀ i ∈ A, ∀ y, 0 ≤ β i y)
    (hs : ∀ y, 0 ≤ S y)
    (hdom : ∀ y, ∑ i ∈ A, w i * β i y ≤ B)
    (hmark : ∀ i ∈ A, ∀ y, ∀ x ∈ F i y, ∃ r : ℝ,
      x ∈ d.cell r y ∧ (#(d.cell r y):ℝ) < T ∧ ∑ z ∈ d.cell r y, α i z ≤ ε) :
    (∑ i ∈ A, ∑ y, (w i * β i y) * (∑ x ∈ F i y, α i x) * S y) ≤
      ε * B * ∑ y, S y := by
  have hlocal (i : I) (hi : i ∈ A) (y : V) : ∑ x ∈ F i y, α i x ≤ ε := by
    have hsub : F i y ⊆ neighborhood d (α i) y T ε :=
      fun x hx => cover_light (hmark i hi y x hx)
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => ha i hi x)).trans (light_mass d (α i) y T ε hε)
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hs y)
  refine le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hlocal i hi y) (mul_nonneg (hw i hi) (hb i hi y))) ?_
  rw [← sum_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hdom y) hε
end
end Erdos1087.AxisComparison
end

-- Erdos1087.Restriction
noncomputable section
open OAI.WeakPinned.Hierarchy
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)
lemma tiny_product (i : I) (C : Finset V) (hc : #C ≤ 1) : T.u i C * T.v i C = 0 := by
  by_cases h : C.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : C = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => card_le_one.mp hc y hy x hx⟩
    simp [u,v,Law.full_mass,he,T.sep]
  · simp [u,v,Law.full_mass,not_nonempty_iff_eq_empty.mp h]
lemma tiny_distinct {s : ℝ} (p : Law (univ : Finset V) s) (C : Finset V) (hc : #C ≤ 1) :
    p.distinctMass C = 0 := by
  rw [Law.distinctMass,univ_inter,pairsWeight_eq]
  by_cases h : C.Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : C = {x} := eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => card_le_one.mp hc y hy x hx⟩
    simp [he]
  · simp [not_nonempty_iff_eq_empty.mp h]
lemma same_test (hs : cap (Fintype.card V) d ≤ 1/2) : ShellLaw.Test T.same := by
  refine ⟨T.same_nn hs,fun C hc => ?_⟩
  simp only [same,D,E,tiny_distinct _ C hc,add_zero,mul_zero,sum_const_zero]
lemma abs_test : ShellLaw.Test T.absR := by
  refine ⟨T.abs_nn,fun C hc => ?_⟩
  refine sum_eq_zero fun i _ => ?_
  change A.w i * |T.D i C + T.E i C - 2*T.u i C*T.v i C| = _
  rw [mul_assoc,T.tiny_product i C hc,D,E,tiny_distinct _ C hc,tiny_distinct _ C hc]
  simp
def restrict (W : I → V → Finset V) (x y : V) : ℝ :=
  ∑ i, A.w i * (if x ∈ W i y then (T.p i).w x * (T.q i).w y else 0)
lemma restrict_nn (W : I → V → Finset V) (x y : V) : 0 ≤ T.restrict W x y := by
  refine sum_nonneg fun i _ => mul_nonneg (A.nn i) ?_
  split
  · exact mul_nonneg (T.p0 i x) (T.q0 i y)
  · exact le_rfl
lemma restrict_le (W : I → V → Finset V) (x y : V) : T.restrict W x y ≤ T.joint x y := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
  split
  · exact le_rfl
  · exact mul_nonneg (T.p0 i x) (T.q0 i y)
lemma restrict_formula (W : I → V → Finset V) (X Y : Finset V) :
    box (T.restrict W) X Y =
      ∑ i, A.w i * ∑ y ∈ Y, (T.q i).w y * ∑ x ∈ X ∩ W i y, (T.p i).w x := by
  rw [box,sum_comm]
  have he (y : V) : (∑ x ∈ X, T.restrict W x y) =
      ∑ i, A.w i * ((T.q i).w y * ∑ x ∈ X ∩ W i y, (T.p i).w x) := by
    unfold restrict
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sum_ite_mem,← sum_mul,mul_comm _ ((T.q i).w y)]
  simp_rw [he]
  rw [sum_comm]
  simp only [← mul_sum]
lemma restrict_target (W : I → V → Finset V) (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict W x y) =
      ∑ i, A.w i * ∑ y ∈ Y, (T.q i).w y * ∑ x ∈ W i y, (T.p i).w x := by
  rw [sum_comm]
  simpa only [univ_inter,box] using T.restrict_formula W univ Y
lemma target_cell (h : A.Regular d M) (Y : Finset V) :
    (∑ i, A.w i * T.v i Y) ≤ 3*M*dens Y := by
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (T.u0 i Y)) (A.nn i)) (T.cell_marginal h Y)
def low (D : Depth V) (τ ε : ℝ) (i : I) (y : V) :=
  AxisComparison.neighborhood D (T.p i).w y (2*τ*Fintype.card V) ε
lemma low_mass (D : Depth V) (τ : ℝ) {ε : ℝ} (he : 0 ≤ ε) (i : I) (y : V) :
    ∑ x ∈ T.low D τ ε i y, (T.p i).w x ≤ ε :=
  AxisComparison.light_mass _ _ _ _ _ he
lemma low_target (h : A.Regular d M) (D : Depth V) (τ : ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict (T.low D τ ε) x y) ≤ 3*M*ε * dens Y := by
  rw [T.restrict_target]
  have heq : 3*M*ε * dens Y = ε * (3*M*dens Y) := by ring
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.target_cell h Y) he)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm ε,v,Law.full_mass]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left (T.low_mass D τ he i y) (T.q0 i y)
lemma box_le (h : A.Regular d M) {τ : ℝ} {C : Finset V} (hc : dens C ≤ τ) :
    box T.joint C C ≤ (9*M*τ^d) * dens C := by
  have hm : 0 ≤ M := by linarith [h.bound]
  refine (T.square_bound h C).trans ?_
  rw [add_comm 1, Real.rpow_add_of_nonneg (dens_nonneg _) h.pos.le zero_le_one,Real.rpow_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (dens_nonneg C) hc h.pos.le) (by positivity)) (dens_nonneg C)
lemma cell_lt (h : A.Regular d M) {τ : ℝ} (ht : 0 < τ) {C : Finset V} (hc : dens C ≤ τ) :
    (#C : ℝ) < 2*τ*Fintype.card V := by
  have hn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast (by have := h.size; omega : 0 < Fintype.card V)
  rw [← div_lt_iff₀ hn]
  exact hc.trans_lt (by linarith)
lemma low_subset (h : A.Regular d M) (D : Depth V) {τ ε : ℝ} (ht : 0 < τ)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ)
    (i : I) (he : T.u i C ≤ ε) (y : V) (hy : y ∈ C) :
    C ⊆ T.low D τ ε i y := by
  intro x hx
  apply AxisComparison.cover_light
  refine ⟨r,?_⟩
  rw [← D.cell_of_mem hC hy]
  rw [u,Law.full_mass] at he
  exact ⟨hx,cell_lt h ht hc,he⟩
lemma sum_contribution (W : I → V → Finset V) (i : I) (C : Finset V) :
    0 ≤ ∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ W i y, (T.p i).w x :=
  sum_nonneg fun y _ => mul_nonneg (T.q0 i y) (sum_nonneg fun x _ => T.p0 i x)
lemma sum_full (W : I → V → Finset V) (i : I) (C : Finset V)
    (hW : ∀ y ∈ C, C ⊆ W i y) :
    (∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ W i y, (T.p i).w x) = T.u i C * T.v i C := by
  rw [u,v,Law.full_mass,Law.full_mass,mul_comm, sum_mul]
  exact sum_congr rfl fun y hy => by rw [inter_eq_left.mpr (hW y hy)]
lemma low_old (h : A.Regular d M) (D : Depth V) {τ ε : ℝ} (ht : 0 < τ)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    (∑ i, A.w i * (if T.u i C ≤ ε then T.u i C * T.v i C else 0)) ≤
      box (T.restrict (T.low D τ ε)) C C := by
  rw [T.restrict_formula]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
  split
  · rename_i hu
    exact (T.sum_full _ i C (T.low_subset h D ht hC hc i hu)).symm.le
  · exact T.sum_contribution _ _ _
lemma dominated_full {J : Type*} [Fintype J] (S : ShellLaw V J)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y) (W : I → V → Finset V) (x y : V) :
    T.restrict W x y ≤ 18*S.joint x y :=
  (T.restrict_le W x y).trans ((T.dominated x y).trans (by linarith [ha x y]))
end
end Erdos1087.AxisFamily.Tilt
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)
variable {J : Type*} [Fintype J] (S : ShellLaw m.Q J) {τ ε ρ η lam H : ℝ}
lemma light_cover (h : A.Regular d M) (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 ≤ ε) :
    S.Cover (m.lightPart T τ ε) (fun _ => 0) (fun _ => 0) τ (9*M*τ^d) (3*M*ε) := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hz : ShellLaw.Test (fun _ : Finset m.Q => (0:ℝ)) := ⟨fun _ => le_rfl,fun _ _ => rfl⟩
  refine ⟨⟨m.light_nn T τ ε,?_⟩,hz,hz,?_,?_⟩
  · intro C hc
    simp only [lightPart,T.tiny_product _ C hc,ite_self,mul_zero,sum_const_zero]
  · intro C
    rw [lightPart]
    split
    · rename_i hc
      refine le_trans ?_ (T.box_le h hc)
      rw [T.box_eq]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (A.nn i)
      split
      · exact le_rfl
      · exact mul_nonneg (T.u0 i C) (T.v0 i C)
    · exact mul_nonneg (by positivity) (dens_nonneg _)
  · intro D D'
    refine ⟨T.restrict (T.low D τ ε),T.restrict_nn _,T.dominated_full S ha _,?_,?_⟩
    · intro r C hC
      rw [zero_add,lightPart]
      split
      · rename_i hc
        exact T.low_old h D ht hC hc
      · exact le_rfl
    · intro r G _
      rw [zero_add]
      exact T.low_target h D τ he Gᶜ
lemma avg_empty : m.avg (fun _ => 0) = 0 := by simp [avg,weightedIntegral]
theorem light_estimate {t : J → m.K}
    (h : A.Regular d M) (hr : S.Radial m.Z₁ m.Z₂ t) (hs : S.Control d M)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 ≤ ε) (hl : 0 < lam) (hl' : lam ≤ 1/2) (hH : 0 ≤ H) :
    m.avg (m.lightPart T τ ε) ≤ 9*M*τ^d + 3*M*ε +
      cellCost (Fintype.card m.Q) d M τ lam H := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hb := m.release S hr hs (m.light_cover T S h ha ht he) ht hl hl' hH (by positivity)
  simpa only [m.avg_empty,zero_add] using hb
end
end Erdos1087.Model
end

-- Erdos1087.Neighborhood
noncomputable section
open Finset OAI.WeakPinned.Hierarchy OAI.WeakPinned.Variance
namespace Erdos1087.AxisComparison
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (D : Depth V)
lemma db_subset {x y : V} {z : ℝ} (hx : x ∈ D.smallNeighbors y z) :
    D.smallNeighbors x z ⊆ D.smallNeighbors y z := by
  classical
  obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
  change x ∈ C at hx
  obtain ⟨r,rfl,hr⟩ := (mem_filter.mp hC).2
  have he := D.cell_eq_of_share ((D.mem_cell r y x).mp hx)
  intro a ha
  obtain ⟨E,hE,ha⟩ := mem_biUnion.mp ha
  change a ∈ E at ha
  obtain ⟨t,rfl,ht⟩ := (mem_filter.mp hE).2
  rcases le_total r t with h | h
  · refine mem_biUnion.mpr ⟨D.cell r y,hC,?_⟩
    rw [he]
    exact D.cell_mono h x ha
  · have hh := D.cell_eq_of_share (D.share_mono h ((D.mem_cell r y x).mp hx))
    exact mem_biUnion.mpr ⟨D.cell t x,mem_filter.mpr ⟨mem_univ _,t,hh.symm,ht⟩,ha⟩
lemma db_eq {x y : V} {z : ℝ} (hx : x ∈ D.smallNeighbors y z) :
    D.smallNeighbors x z = D.smallNeighbors y z := by
  classical
  refine Subset.antisymm (db_subset D hx) (db_subset D ?_)
  obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
  obtain ⟨r,rfl,hr⟩ := (mem_filter.mp hC).2
  exact D.source_mem_smallNeighbors x y r z hx hr
lemma db_fiber {C : Finset V} (hC : C.Nonempty) (z : ℝ)
    (h : (univ.filter fun y => D.smallNeighbors y z = C).Nonempty) :
    (univ.filter fun y => D.smallNeighbors y z = C) = C := by
  obtain ⟨y,hy⟩ := h
  have he := (mem_filter.mp hy).2
  ext x
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro hx
    rw [← hx]
    exact D.smallNeighbors_self x z (hx.symm ▸ hC)
  · intro hx
    rw [← he] at hx
    exact (db_eq D hx).trans he
lemma dens_sum (f : V → Finset V) (hn : 0 < Fintype.card V) :
    ∑ C, dens (univ.filter fun y => f y = C) = 1 := by
  have hh := sum_fiberwise univ f (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hh
  rw [show (∑ C, dens (univ.filter fun y => f y = C)) =
      (∑ C, (#(univ.filter fun y => f y = C):ℝ)) / Fintype.card V by rw [sum_div]; rfl]
  rw [hh,div_self (by exact_mod_cast hn.ne')]
lemma sparse (p : V → V → ℝ)
    (hn : 0 < Fintype.card V) {B τ : ℝ} (hb : 0 ≤ B) (ht : 0 < τ)
    (hs : ∀ C : Finset V, dens C ≤ 2*τ → box p C C ≤ B*dens C) :
    ∑ y, ∑ x ∈ D.smallNeighbors y (2*τ*Fintype.card V), p x y ≤ B := by
  let z := 2*τ*Fintype.card V
  let N := fun y => D.smallNeighbors y z
  let Y (C : Finset V) := univ.filter fun y => N y = C
  have hn' : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have hh : ∑ C, dens (Y C) = 1 := dens_sum N hn
  rw [← sum_fiberwise univ N]
  refine le_trans (b := ∑ C, B*dens (Y C)) ?_ (by rw [← mul_sum,hh,mul_one])
  refine sum_le_sum fun C _ => ?_
  change ∑ y ∈ Y C, ∑ x ∈ N y, p x y ≤ _
  have he : ∀ y ∈ Y C, N y = C := fun _ hy => (mem_filter.mp hy).2
  rw [sum_congr rfl (g := fun y => ∑ x ∈ C, p x y) (fun y hy => by rw [he y hy])]
  by_cases hy : (Y C).Nonempty
  · by_cases hc : C.Nonempty
    · obtain ⟨y,hY⟩ := hy
      have hz : dens C ≤ 2*τ := by
        rw [← he y hY,dens,div_le_iff₀ hn']
        exact (D.smallNeighbors_card y z (by unfold z; positivity)).le
      rw [show Y C = C from db_fiber D hc z ⟨y,hY⟩,sum_comm]
      exact hs C hz
    · rw [not_nonempty_iff_eq_empty.mp hc]
      simp only [sum_empty,sum_const_zero]
      exact mul_nonneg hb (dens_nonneg _)
  · rw [not_nonempty_iff_eq_empty.mp hy,sum_empty]
    exact mul_nonneg hb (dens_nonneg _)
lemma giant_mono {r t : ℝ} {G L : Finset V} (hr : G ∈ D.giants r)
    (ht : L ∈ D.giants t) (h : t ≤ r) : G ⊆ L := by
  intro x hx
  have hs : D.sourceGiant x r := (D.sourceGiant_mem_giant _ _).mpr
    ⟨⟨_,hr⟩,by rw [D.giant_eq hr]; exact hx⟩
  have hg := ((D.sourceGiant_mem_giant _ _).mp (D.sourceGiant_mono x h hs)).2
  rwa [D.giant_eq ht] at hg
def tails (q : V → ℝ) (ρ : ℝ) : Finset (Finset V) := by
  classical
  exact univ.filter fun C => ∃ r G, G ∈ D.giants r ∧ C = Gᶜ ∧ (∑ y ∈ C, q y) ≤ ρ
def early (q : V → ℝ) (ρ : ℝ) := (tails D q ρ).biUnion id
lemma early_cover (q : V → ℝ) {ρ r : ℝ} {G : Finset V} (hg : G ∈ D.giants r)
    (hv : (∑ y ∈ Gᶜ, q y) ≤ ρ) : Gᶜ ⊆ early D q ρ := by
  classical
  intro y hy
  exact mem_biUnion.mpr ⟨Gᶜ,mem_filter.mpr ⟨mem_univ _,r,G,hg,rfl,hv⟩,hy⟩
lemma early_bound (q : V → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ y ∈ early D q ρ, q y ≤ ρ := by
  classical
  by_cases h : (tails D q ρ).Nonempty
  · obtain ⟨C,hC,hm⟩ := exists_max_image _ card h
    obtain ⟨r,G,hG,hce,hv⟩ := (mem_filter.mp hC).2
    have he : early D q ρ = C := by
      apply Subset.antisymm
      · intro y hy
        obtain ⟨E,hE,hy⟩ := mem_biUnion.mp hy
        change y ∈ E at hy
        obtain ⟨t,L,hL,he,_⟩ := (mem_filter.mp hE).2
        rcases le_total t r with htr | hrt
        · rw [hce]
          rw [he] at hy
          exact compl_le_compl (giant_mono D hG hL htr) hy
        · have hsub : C ⊆ E := by
            rw [hce,he]
            exact compl_le_compl (giant_mono D hL hG hrt)
          rwa [eq_of_subset_of_card_le hsub (hm E hE)]
      · exact fun _ hy => mem_biUnion.mpr ⟨C,hC,hy⟩
    rw [he]
    exact hv
  · rw [early,not_nonempty_iff_eq_empty.mp h]
    simpa using hρ
end
end Erdos1087.AxisComparison
end

-- Erdos1087.FullMarks
noncomputable section
open OAI.WeakPinned.Hierarchy
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.AxisFamily.Tilt
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {A : AxisFamily V I} {d M : ℝ} (T : A.Tilt d)
open AxisComparison
variable {τ ε ρ η : ℝ}
def marks (D D' : Depth V) (τ ε ρ : ℝ) (i : I) (y : V) : Finset V :=
  T.low D τ ε i y ∪ if y ∈ early D' (T.q i).w ρ then ∅
    else D.smallNeighbors y (2*τ*Fintype.card V)
lemma marks_subset (D D' : Depth V) (τ ε ρ : ℝ) (i : I) (y : V) :
    T.marks D D' τ ε ρ i y ⊆ D.smallNeighbors y (2*τ*Fintype.card V) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨C,(mem_filter.mp hC).1,hx⟩
  · split at hx
    · exact (notMem_empty _ hx).elim
    · exact hx
lemma marks_late (h : A.Regular d M) (D D' : Depth V) (ε ρ : ℝ) (ht : 0 < τ)
    (i : I) {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ)
    (y : V) (hy : y ∈ C) (he : y ∉ early D' (T.q i).w ρ) :
    C ⊆ T.marks D D' τ ε ρ i y := by
  classical
  rw [marks,ite_eq_right he]
  refine Subset.trans ?_ subset_union_right
  intro x hx
  have hh := cell_lt h ht hc
  rw [D.cell_of_mem hC hy] at hx hh
  exact mem_biUnion.mpr ⟨D.cell r y,mem_filter.mpr ⟨mem_univ _,r,rfl,hh⟩,hx⟩
lemma late_product (h : A.Regular d M) (D D' : Depth V) (ε : ℝ) (ht : 0 < τ)
    (hρ : 0 ≤ ρ) (i : I) {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    T.u i C * T.v i C ≤ ρ*T.u i C +
      ∑ y ∈ C, (T.q i).w y * ∑ x ∈ C ∩ T.marks D D' τ ε ρ i y, (T.p i).w x := by
  let E := early D' (T.q i).w ρ
  have hu := T.u0 i C
  have he : ∑ y ∈ C, (if y ∈ E then (T.q i).w y else 0) ≤ ρ := by
    rw [sum_ite_mem]
    exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun y _ _ => T.q0 i y)).trans (early_bound _ _ hρ)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right he hu) (le_refl _))
  rw [v,Law.full_mass,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  split
  · rw [mul_comm (T.u i C)]
    exact le_add_of_nonneg_right
      (mul_nonneg (T.q0 i y) (sum_nonneg fun x _ => T.p0 i x))
  · rename_i he'
    rw [zero_mul,zero_add,inter_eq_left.mpr (T.marks_late h D D' ε ρ ht i hC hc y hy he'),
      u,Law.full_mass,mul_comm]
lemma old_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ)
    (hρ : 0 ≤ ρ) (he : 0 < ε) (hs : cap (Fintype.card V) d ≤ 1/2)
    (he' : 2 * cap (Fintype.card V) d ≤ ε)
    {r : ℝ} {C : Finset V} (hC : C ∈ D.cells r) (hc : dens C ≤ τ) :
    box T.joint C C ≤ 2*ρ/ε*T.same C + box (T.restrict (T.marks D D' τ ε ρ)) C C := by
  rw [T.box_eq,T.restrict_formula,same,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (2*ρ/ε),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (A.nn i)
  have hp := (T.p i).distinct_bounds hs C
  have hq := (T.q i).distinct_bounds hs C
  by_cases hu : T.u i C ≤ ε
  · have hh (y : V) (hy : y ∈ C) : C ⊆ T.marks D D' τ ε ρ i y :=
      (T.low_subset h D ht hC hc i hu y hy).trans subset_union_left
    rw [T.sum_full _ _ _ hh]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (add_nonneg hp.1 hq.1))
  refine (T.late_product h D D' ε ht hρ i hC hc).trans (add_le_add ?_ le_rfl)
  have hu' := T.u0 i C
  have hs' : ε * T.u i C ≤ 2 * (T.D i C + T.E i C) := by
    have h1 : T.u i C^2 - cap (Fintype.card V) d * T.u i C ≤ T.D i C := hp.2.1
    have h2 : 0 ≤ T.E i C := hq.1
    linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hu) hu',
      mul_le_mul_of_nonneg_right he' hu']
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  linarith [mul_le_mul_of_nonneg_left hs' hρ]
lemma second_moment (h : A.Regular d M) (hs : cap (Fintype.card V) d ≤ 1/2)
    {C : Finset V} (hc : dens C ≤ η) :
    (∑ i, A.w i * (T.v i C)^2) ≤ T.absR C +
      (18*M*η^d + 3*M*cap (Fintype.card V) d) * dens C := by
  let s := cap (Fintype.card V) d
  have hs0 : 0 ≤ s := cap_nn _ _
  have hp : (∑ i, A.w i * (T.v i C)^2) ≤
      T.absR C + 2*box T.joint C C + s*∑ i, A.w i * T.v i C := by
    rw [absR,T.box_eq,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (2:ℝ),mul_left_comm s,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.nn i)
    have h1 : 0 ≤ T.D i C := ((T.p i).distinct_bounds hs C).1
    have h2 : (T.v i C)^2 - s*T.v i C ≤ T.E i C := ((T.q i).distinct_bounds hs C).2.1
    change _ ≤ |T.D i C + T.E i C - 2*T.u i C*T.v i C| + _ + _
    linarith [le_abs_self (T.D i C + T.E i C - 2*T.u i C*T.v i C)]
  refine hp.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (T.target_cell h C) hs0
  unfold s at h3 ⊢
  linarith [T.box_le h hc]
lemma small_marks (h : A.Regular d M) (D D' : Depth V) (τ : ℝ) (hρ : 0 < ρ)
    (he : 0 ≤ ε) (hs : cap (Fintype.card V) d ≤ 1/2)
    {r : ℝ} {G : Finset V} (hG : G ∈ D'.giants r) (hc : dens Gᶜ ≤ η) :
    (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (1/ρ)*T.absR Gᶜ + (3*M*ε + (18*M*η^d + 3*M*cap (Fintype.card V) d)/ρ) * dens Gᶜ := by
  have hh : (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.low D τ ε) x y) +
        (1/ρ) * (∑ i, A.w i * (T.v i Gᶜ)^2) := by
    rw [T.restrict_target,T.restrict_target,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (1/ρ),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A.nn i)
    by_cases ht : T.v i Gᶜ ≤ ρ
    · rw [v,Law.full_mass] at ht
      refine le_add_of_le_of_nonneg (sum_le_sum fun y hy => ?_) (by positivity)
      rw [marks,ite_eq_left (early_cover D' _ hG ht hy),union_empty]
    have hu : (∑ y ∈ Gᶜ, (T.q i).w y * ∑ x ∈ T.marks D D' τ ε ρ i y, (T.p i).w x) ≤
        T.v i Gᶜ := by
      rw [v,Law.full_mass]
      refine sum_le_sum fun y _ => mul_le_of_le_one_right (T.q0 i y) ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => T.p0 i x)).trans
        (T.p i).total.le
    refine le_add_of_nonneg_of_le (sum_nonneg fun y _ => mul_nonneg (T.q0 i y)
      (sum_nonneg fun x _ => T.p0 i x)) (hu.trans ?_)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hρ,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (T.v0 i _)
  refine hh.trans ((add_le_add (T.low_target h D τ he Gᶜ)
    (mul_le_mul_of_nonneg_left (T.second_moment h hs hc) (by positivity : 0 ≤ 1/ρ))).trans ?_)
  exact le_of_eq (by ring)
lemma all_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ) (ε ρ : ℝ)
    (Y : Finset V) :
    (∑ y ∈ Y, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤ 9*M*(2*τ)^d := by
  let z := 2*τ*Fintype.card V
  have hm : 0 ≤ M := by linarith [h.bound]
  have hn : 0 < Fintype.card V := by have := h.size; omega
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun y _ _ => sum_nonneg fun x _ => T.restrict_nn _ x y)) ?_
  refine le_trans (sum_le_sum fun y _ => ?_)
    (sparse D T.joint hn (by positivity) ht (fun _ hc => T.box_le h hc))
  let N := D.smallNeighbors y z
  have htr : ∑ x, T.restrict (T.marks D D' τ ε ρ) x y =
      ∑ x ∈ N, T.restrict (T.marks D D' τ ε ρ) x y := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    refine sum_eq_zero fun i _ => ?_
    have hn' : x ∉ T.marks D D' τ ε ρ i y :=
      fun hh => hx (T.marks_subset D D' τ ε ρ i y hh)
    rw [ite_eq_right hn',mul_zero]
  rw [htr]
  exact sum_le_sum fun x _ => T.restrict_le _ x y
def compCost (n : ℕ) (d M τ ε ρ η : ℝ) :=
  (3*M*ε + (18*M*η^d + 3*M*cap n d)/ρ) + 9*M*(2*τ)^d/η
lemma new_marks (h : A.Regular d M) (D D' : Depth V) (ht : 0 < τ) (hρ : 0 < ρ)
    (he : 0 ≤ ε) (hη : 0 < η) (hs : cap (Fintype.card V) d ≤ 1/2)
    {r : ℝ} {G : Finset V} (hG : G ∈ D'.giants r) :
    (∑ y ∈ Gᶜ, ∑ x, T.restrict (T.marks D D' τ ε ρ) x y) ≤
      (1/ρ)*T.absR Gᶜ + compCost (Fintype.card V) d M τ ε ρ η * dens Gᶜ := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hs0 := cap_nn (Fintype.card V) d
  have hd := dens_nonneg Gᶜ
  rw [compCost,add_mul,← add_assoc]
  rcases le_total (dens Gᶜ) η with hc|hc
  · exact le_add_of_le_of_nonneg (T.small_marks h D D' τ hρ he hs hG hc) (by positivity)
  · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity) (T.abs_nn _))
      (by positivity)) ((T.all_marks h D D' ht ε ρ Gᶜ).trans ?_)
    exact (div_mul_cancel₀ _ hη.ne').ge.trans (mul_le_mul_of_nonneg_left hc (by positivity))
end
end Erdos1087.AxisFamily.Tilt
open Finset OAI.WeakPinned.Variance
namespace Erdos1087
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def truncCell (τ : ℝ) (f : Finset V → ℝ) (C : Finset V) := if dens C ≤ τ then f C else 0
def squares (p : V → V → ℝ) (C : Finset V) := box p C C
omit [Fintype V] [DecidableEq V] in
lemma test_mul {f : Finset V → ℝ} (hf : ShellLaw.Test f) {a : ℝ} (ha : 0 ≤ a) :
    ShellLaw.Test (fun C => a * f C) :=
  ⟨fun C => mul_nonneg ha (hf.nn C),fun C hc => by rw [hf.zero C hc,mul_zero]⟩
omit [DecidableEq V] in
lemma test_trunc {f : Finset V → ℝ} (hf : ShellLaw.Test f) (τ : ℝ) :
    ShellLaw.Test (truncCell τ f) := by
  constructor
  · intro C
    rw [truncCell]
    split <;> first | exact hf.nn C | exact le_rfl
  · intro C hc
    simp [truncCell,hf.zero C hc]
omit [Fintype V] [DecidableEq V] in
lemma test_squares {p : V → V → ℝ} (hp : ∀ x y, 0 ≤ p x y) (hd : ∀ x, p x x = 0) :
    ShellLaw.Test (squares p) := by
  refine ⟨fun C => sum_nonneg fun x _ => sum_nonneg fun y _ => hp x y,?_⟩
  intro C hc
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  rw [card_le_one.mp hc y hy x hx,hd]
end
end Erdos1087
open Finset OAI.WeakPinned.Variance
namespace Erdos1087.Model
noncomputable section
variable {δ b : ℝ} (m : Model δ b)
variable {I : Type*} [Fintype I] {A : AxisFamily m.Q I} {d M : ℝ} (T : A.Tilt d)
variable {J : Type*} [Fintype J] (S : ShellLaw m.Q J) {τ ε ρ η lam H : ℝ}
open AxisFamily.Tilt
lemma full_cover (h : A.Regular d M) (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hs : cap (Fintype.card m.Q) d ≤ 1/2) (he' : 2*cap (Fintype.card m.Q) d ≤ ε) :
    S.Cover (truncCell τ (squares T.joint)) (fun C => 2*ρ/ε * T.same C)
      (fun C => 1/ρ*T.absR C) τ (9*M*τ^d) (compCost (Fintype.card m.Q) d M τ ε ρ η) := by
  have hm : 0 ≤ M := by linarith [h.bound]
  refine ⟨test_trunc (test_squares T.joint_nn T.diag) τ,
    test_mul (T.same_test hs) (by positivity),test_mul T.abs_test (by positivity),?_,?_⟩
  · intro C
    rw [truncCell]
    split
    · exact T.box_le h ‹dens C ≤ τ›
    · exact mul_nonneg (by positivity) (dens_nonneg C)
  · intro D D'
    refine ⟨T.restrict (T.marks D D' τ ε ρ),T.restrict_nn _,T.dominated_full S ha _,?_,?_⟩
    · intro r C hC
      rw [truncCell]
      split
      · exact T.old_marks h D D' ht hρ.le he hs he' hC ‹dens C ≤ τ›
      · rw [add_zero]
        exact mul_nonneg (by positivity) (T.same_nn hs C)
    · intro r G hG
      exact T.new_marks h D D' ht hρ he.le hη hs hG
theorem full_estimate {t : J → m.K}
    (h : A.Regular d M) (hr : S.Radial m.Z₁ m.Z₂ t) (hs : S.Control d M)
    (ha : ∀ x y, A.joint x y ≤ 2*S.joint x y)
    (ht : 0 < τ) (he : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η)
    (hb : cap (Fintype.card m.Q) d ≤ 1/2) (he' : 2*cap (Fintype.card m.Q) d ≤ ε)
    (hl : 0 < lam) (hl' : lam ≤ 1/2) (hH : 0 ≤ H) :
    m.avg (truncCell τ (squares T.joint)) ≤ 2*ρ/ε * (12*M) + 1/ρ * m.avg T.absR +
      (9*M*τ^d + compCost (Fintype.card m.Q) d M τ ε ρ η) +
      cellCost (Fintype.card m.Q) d M τ lam H := by
  have hm : 0 ≤ M := by linarith [h.bound]
  have hs0 := cap_nn (Fintype.card m.Q) d
  have hh := m.release S hr hs (m.full_cover T S h ha ht he hρ hη hb he') ht hl hl' hH
    (by unfold compCost; positivity)
  rw [m.avg_mul,m.avg_mul] at hh
  exact hh.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (m.avg_same_le T h hb) (by positivity)) le_rfl) le_rfl) le_rfl)
end
end Erdos1087.Model
end

-- Erdos1087.CellCost
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
structure Model.Admissible {δ b : ℝ} (m : Model δ b) {I J : Type*} [Fintype I] [Fintype J]
    (A : AxisFamily m.Q I) (S : ShellLaw m.Q J) (d M : ℝ) : Prop where
  reg : A.Regular d M
  ctl : S.Control d M
  ha : ∀ x y, A.joint x y ≤ 2*S.joint x y
  radii : ∃ t : J → m.K, S.Radial m.Z₁ m.Z₂ t
lemma exp_charge {z : ℝ} (hz : 0 < z) : Real.exp (-(1/z)/2) ≤ 2*z := by
  rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (1/z/2)
  have he : (1/z/2)*(2*z) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hz.le]
lemma cost_bound {n : ℕ} {d M τ z : ℝ} (hM : 1 ≤ M) (hz : 0 < z)
    (hz1 : z ≤ 1) (hτ : τ ^ d ≤ z^4) (hs : decay n d ≤ z^4) :
    cellCost n d M τ (z^2) (1/z) ≤ 1400 * M * z := by
  have hm : 0 < M := by linarith
  have hk : ShellLaw.fee n d M τ (z^2) ≤ 2*M*z^2 := by
    rw [ShellLaw.fee,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hτ hs) hm.le]
  have he : z^2*(1/z) = z := by field_simp
  have h1 := mul_le_mul_of_nonneg_left (show z^2 ≤ z by nlinarith) hm.le
  have h2 := mul_le_mul_of_nonneg_right hM hz.le
  unfold cellCost
  rw [mul_assoc (72:ℝ),he]
  linarith [exp_charge hz]
def rate (d : ℝ) := d^2/16
lemma rate_pos {d : ℝ} (hd : 0 < d) : 0 < rate d := by unfold rate; positivity
lemma decay_mono {n : ℕ} (hn : 0 < n) {a b : ℝ} (hab : a ≤ b) :
    decay n b ≤ decay n a :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg hab)
lemma decay_one {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) : decay n d ≤ 1 := by
  simpa only [decay,neg_zero,Real.rpow_zero] using decay_mono hn hd
lemma decay_mul {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    decay n (a+b) = decay n a * decay n b := by
  unfold decay
  rw [neg_add,Real.rpow_add (by positivity)]
lemma decay_pow (n : ℕ) (a b : ℝ) : (decay n a)^b = decay n (a*b) := by
  unfold decay
  rw [← Real.rpow_mul (Nat.cast_nonneg _),neg_mul]
lemma decay_pow_nat (n : ℕ) (a : ℝ) (k : ℕ) : decay n a ^ k = decay n (a*k) := by
  rw [← Real.rpow_natCast,decay_pow]
lemma decay_lim {d : ℝ} (hd : 0 < d) : Tendsto (fun n => decay n d) atTop (𝓝 0) :=
  tendsto_power_decay hd
lemma cap_lim {d : ℝ} (hd : 0 < d) : Tendsto (fun n => cap n d) atTop (𝓝 0) := by
  simpa only [cap,mul_zero] using (decay_lim hd).const_mul 3
lemma tilt_scales {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let τ := decay n (d/4)
                      let z := decay n (rate d)
                      0 < τ ∧ τ ≤ z ∧ z ≤ 1/2 ∧ τ^d ≤ z^4 ∧ decay n d ≤ z^4 ∧
                        cap n d ≤ τ*z := by
  have he := (decay_lim (show 0 < d/4 by positivity)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  have hz := (decay_lim (rate_pos hd)).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [he,hz,eventually_gt_atTop 0] with n he' hz' hn
  have hle : rate d ≤ d/4 := by unfold rate; nlinarith
  refine ⟨decay_pos hn _,decay_mono hn hle,hz'.le,?_,?_,?_⟩
  · rw [decay_pow,decay_pow_nat]
    apply decay_mono hn
    unfold rate
    push_cast
    exact le_of_eq (by ring)
  · rw [decay_pow_nat]
    apply decay_mono hn
    push_cast
    linarith
  · rw [cap,← decay_mul hn]
    have hc := decay_mono hn (show d/4 + (d/4 + rate d) ≤ d by linarith)
    rw [decay_mul hn] at hc
    linarith [mul_le_mul_of_nonneg_right he'.le (decay_pos hn (d/4 + rate d)).le]
lemma abs_rate_math {τ z s M u r : ℝ} (hM : 1 ≤ M) (ht : 0 < τ) (htz : τ ≤ z)
    (hz : z ≤ 1/2) (hs : s ≤ τ*z) (hu : u ≤ 9*M*z^4 + 3*M*τ + 1400*M*z)
    (hr : r ≤ 12*M*s + 2*((4*s/τ)*(12*M)+2*u + s*(3*M)*(2/τ))) :
    r ≤ 6000 * M * z := by
  have hm : 0 < M := by linarith
  have hz0 := ht.trans_le htz
  have hs1 : s ≤ z := hs.trans (mul_le_of_le_one_left hz0.le (by linarith))
  have hs2 : s/τ ≤ z := (div_le_iff₀ ht).mpr (by rwa [mul_comm])
  have h1 : z^4 ≤ z := pow_le_of_le_one hz0.le (by linarith) (by decide)
  have h2 : s*(3*M)*(2/τ) = 6*M*(s/τ) := by ring
  rw [h2,mul_div_assoc] at hr
  linarith [mul_le_mul_of_nonneg_left hs1 hm.le,mul_le_mul_of_nonneg_left hs2 hm.le,
    mul_le_mul_of_nonneg_left h1 hm.le,mul_le_mul_of_nonneg_left htz hm.le,
    mul_nonneg hm.le hz0.le]
namespace Model.Admissible
variable {δ b d M : ℝ} {m : Model δ b} {I J : Type*} [Fintype I] [Fintype J]
  {A : AxisFamily m.Q I} {S : ShellLaw m.Q J} (h : m.Admissible A S d M)
include h
lemma abs_rate (T : A.Tilt d) {τ z : ℝ} (ht : 0 < τ) (htz : τ ≤ z) (hz : z ≤ 1/2)
    (htd : τ^d ≤ z^4) (hdec : decay (Fintype.card m.Q) d ≤ z^4)
    (hc : cap (Fintype.card m.Q) d ≤ τ*z) :
    m.avg T.absR ≤ 6000 * M * z := by
  have hm := h.reg.bound
  have hM : 0 < M := by linarith
  have hzp := ht.trans_le htz
  obtain ⟨t,hR⟩ := h.radii
  have hs : cap (Fintype.card m.Q) d ≤ 1/2 := by nlinarith
  have he : 2*cap (Fintype.card m.Q) d ≤ τ := by nlinarith
  have hh := m.light_estimate T S h.reg hR h.ctl h.ha ht ht.le
    (show 0 < z^2 by positivity) (by nlinarith) (show 0 ≤ 1/z by positivity)
  have hl := cost_bound hm hzp (show z ≤ 1 by linarith) htd hdec
  exact abs_rate_math hm ht htz hz hc (hh.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left htd (by positivity)) le_rfl) hl))
    (m.tilt_bound T h.reg hs ht ht he)
lemma variance_rate (T : A.Tilt d) {τ z η : ℝ} (he : 0 < η) (ht : 0 < τ)
    (htz : τ ≤ z) (hz : z ≤ 1/2) (htd : τ^d ≤ z^4)
    (hdec : decay (Fintype.card m.Q) d ≤ z^4) (hc : cap (Fintype.card m.Q) d ≤ τ*z) :
    (∑ C, m.largeWeight η C * T.variance C) ≤ (6000*M + 6*M/η)*z := by
  have hm : 0 < M := by linarith [h.reg.bound]
  have hz' := ht.trans_le htz
  have hs : cap (Fintype.card m.Q) d ≤ z := hc.trans (mul_le_of_le_one_left hz'.le (by linarith))
  refine (m.variance_bound T h.reg (by linarith) he).trans ?_
  refine (add_le_add (h.abs_rate T ht htz hz htd hdec hc)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 3*M))
      (by positivity : 0 ≤ 2/η))).trans ?_
  exact le_of_eq (by ring)
end Model.Admissible
end
end Erdos1087
end

-- Erdos1087.SmallAxis
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
open AxisFamily.Tilt
lemma fourth {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ z : ℝ, 0 < z ∧ z ≤ a ∧ z^d = a^4 := by
  refine ⟨a^(4/d),by positivity,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha'
      (show (1:ℝ) ≤ 4/d by rw [le_div_iff₀ hd]; linarith)).trans_eq (Real.rpow_one _)
  · rw [← Real.rpow_mul ha.le,div_mul_cancel₀ _ hd.ne']
    norm_cast
lemma full_cost_math {n : ℕ} {d M τ z a u r : ℝ} (hd' : d ≤ 1)
    (hm : 1 ≤ M) (ha : 0 < a) (ha' : a ≤ 1/2) (hz : 0 < z) (hza : z ≤ a)
    (hzd : z^d = a^4) (ht : 0 < τ) (htd : τ^d = z^4)
    (hc : cap n d ≤ a^3) (hs : decay n d ≤ z^4) (hu : u ≤ a^3)
    (hr : r ≤ 2*a^2/a * (12*M) + 1/a^2 * u +
      (9*M*τ^d + compCost n d M τ a (a^2) z) + cellCost n d M τ (z^2) (1/z)) :
    r ≤ 1600 * M * a := by
  have hM : 0 < M := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hz1 : z ≤ 1 := hza.trans ha1
  have h1 : 2*a^2/a * (12*M) = 24*M*a := by field_simp; ring
  have h2 : 1/a^2 * u ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h3 : (18*M*z^d + 3*M*cap n d) / a^2 ≤ 21*M*a := by
    rw [div_le_iff₀ (by positivity),hzd]
    have hs1 : a^4 ≤ a^3 := pow_le_pow_of_le_one ha.le ha1 (by decide)
    linarith [mul_le_mul_of_nonneg_left hs1 hM.le,mul_le_mul_of_nonneg_left hc hM.le]
  have h4 : 9*M*(2*τ)^d/z ≤ 18*M*a := by
    have hpow : (2:ℝ)^d ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd').trans_eq (Real.rpow_one _)
    rw [div_le_iff₀ hz,Real.mul_rpow (by norm_num) ht.le,htd]
    have hl : z^4 ≤ a*z := (pow_le_pow_of_le_one hz.le hz1 (show 2 ≤ 4 by decide)).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hza hz.le)
    linarith [mul_le_mul_of_nonneg_left hl hM.le,
      mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ M*z^4)]
  have h5 := cost_bound hm hz hz1 htd.le hs
  have h6 : τ^d ≤ a := htd.trans_le ((pow_le_of_le_one hz.le hz1 (by decide)).trans hza)
  rw [compCost] at hr
  linarith [mul_le_mul_of_nonneg_left h6 hM.le, mul_le_mul_of_nonneg_left hza hM.le,
    mul_le_mul_of_nonneg_right hm ha.le]
namespace Model.Admissible
variable {δ b d M : ℝ} {m : Model δ b} {I J : Type*} [Fintype I] [Fintype J]
  {A : AxisFamily m.Q I} {S : ShellLaw m.Q J} (h : m.Admissible A S d M)
include h
theorem small_axis {a z τ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1/2) (hz : 0 < z) (hza : z ≤ a) (hzd : z^d = a^4)
    (ht : 0 < τ) (htd : τ^d = z^4)
    (hc : cap (Fintype.card m.Q) d ≤ a^3) (hs : decay (Fintype.card m.Q) d ≤ z^4)
    (hu : m.avg (A.neutral h.reg).absR ≤ a^3) :
    m.avg (truncCell τ (squares A.joint)) ≤ 1600 * M * a := by
  obtain ⟨t,hr⟩ := h.radii
  have hc1 : a^3 ≤ a/2 := by
    have hh := pow_le_pow_of_le_one ha.le (by linarith : a ≤ 1) (show 2 ≤ 3 by decide)
    nlinarith
  have hh := m.full_estimate (A.neutral h.reg) S h.reg hr h.ctl h.ha ht ha
    (show 0 < a^2 by positivity) hz (by linarith) (by linarith)
    (show 0 < z^2 by positivity) (by nlinarith) (show 0 ≤ 1/z by positivity)
  rw [A.neutral_joint] at hh
  exact full_cost_math h.reg.small h.reg.bound ha ha' hz hza hzd ht htd hc hs hu hh
end Model.Admissible
theorem eventual_small_axis {d M ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ τ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.avg (truncCell τ (squares A.joint)) < ε := by
  have hM : 0 < M := by linarith
  let a := min (1/2) (ε / (3200*M))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have hl : 1600*M*a < ε := by
    have hs := (le_div_iff₀ (by positivity : 0 < 3200*M)).mp
      (min_le_right (1/2) (ε / (3200*M)))
    change a * (3200*M) ≤ ε at hs
    linarith
  obtain ⟨z,hz,hza,hzd⟩ := fourth hd hd' ha (by linarith)
  obtain ⟨τ,ht,_,htd⟩ := fourth hd hd' hz (by linarith)
  have hr := (decay_lim (rate_pos hd)).const_mul (6000*M)
  rw [mul_zero] at hr
  refine ⟨τ,ht,?_⟩
  filter_upwards [tilt_scales hd hd',
    (cap_lim hd).eventually (gt_mem_nhds (by positivity : 0 < a^3)),
    (decay_lim hd).eventually (gt_mem_nhds (by positivity : 0 < z^4)),
    hr.eventually (gt_mem_nhds (by positivity : 0 < a^3))] with n hn hc hs hu
  intro m I J iI iJ A S h hcard
  subst n
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hn
  have hu' := h.abs_rate (A.neutral h.reg) h1 h2 h3 h4 h5 h6
  exact (h.small_axis ha ha' hz hza hzd ht htd hc.le hs.le (hu'.trans hu.le)).trans_lt hl
theorem eventual_large_test {d M η ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      |m.avg (fun C => if η ≤ dens C then squares A.joint C -
        (∑ x ∈ C, row A.sym x)^2 else 0)| < ε := by
  have hM : 0 < M := by linarith
  filter_upwards [tilt_scales hd hd',
    eventual_axis_transfer M hd (by positivity : 0 < 2/η^2)
      (by positivity : 0 ≤ 6000*M + 6*M/η) (rate_pos hd) he] with n hn hw
  intro m I J iI iJ A S h hcard
  subst n
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hn
  have hh := hw m.Q I A h.reg (m.largeWeight η) rfl (m.largeWeight_nn η)
    (m.largeWeight_total hη) (fun T => h.variance_rate T hη h1 h2 h3 h4 h5 h6)
  rw [m.largeWeight_eval] at hh
  exact hh
end
end Erdos1087
end

-- Erdos1087.Stationary
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
def atomCost (n : ℕ) (M : ℝ) := 2*M / n
lemma atom_lim (M : ℝ) : Tendsto (fun n => atomCost n M) atTop (𝓝 0) := by
  unfold atomCost
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
namespace AxisFamily
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {d M : ℝ} (A : AxisFamily V I)
def stationary (h : A.Regular d M) :
    Law (univ : Finset V) (atomCost (Fintype.card V) M) where
  w := row A.sym
  low x _ := sum_nonneg fun y _ =>
    div_nonneg (add_nonneg (A.joint_nn x y) (A.joint_nn y x)) (by norm_num)
  high x _ := A.sym_upper h x
  total := A.sym_total
lemma stationary_dom (h : A.Regular d M) (x : V) :
    (A.stationary h).w x ≤ 2*M * prob univ x := by
  simpa only [prob,mem_univ,ite_true,card_univ,mul_one_div,stationary] using A.sym_upper h x
lemma stationary_mass (h : A.Regular d M) (C : Finset V) :
    (A.stationary h).mass C ≤ 2*M*dens C := by
  rw [Law.full_mass]
  have h1 := sum_le_sum (s:=C) fun x _ => A.stationary_dom h x
  rw [← mul_sum,sum_prob_cell,cellProb,univ_inter,card_univ] at h1
  exact h1
lemma stationary_pair (h : A.Regular d M) (hs : atomCost (Fintype.card V) M ≤ 1/2)
    (x y : V) : pairProb univ x y ≤ 8*M^2 * (A.stationary h).coupled x y := by
  let n := (Fintype.card V : ℝ)
  have hn : 2 ≤ n := by unfold n; exact_mod_cast h.size
  have hn0 : 0 < n := by linarith
  have hm : 0 < M := by linarith [h.bound]
  let p := A.stationary h
  by_cases hxy : x = y
  · simp [pairProb,hxy,Law.coupled]
  have ht : pairProb univ x y ≤ 2 * (1/n * (1/n)) := by
    simp only [pairProb,mem_univ,hxy,ne_eq,not_false_eq_true,true_and,ite_true,card_univ]
    change 1 / (n*(n-1)) ≤ _
    rw [div_mul_div_comm,← mul_div_assoc,div_le_div_iff₀
      (mul_pos hn0 (by linarith)) (by positivity)]
    nlinarith
  have hx : 1/n ≤ 2*M * p.w x := A.sym_lower h x
  have hy : 1/n ≤ 2*M * p.w y := A.sym_lower h y
  have hz := mul_le_mul hx hy (by positivity) (by linarith [show 0 < 1/n by positivity])
  have hpr : p.w x * p.w y ≤ p.coupled x y := by
    rw [Law.coupled,ite_eq_right hxy]
    exact le_div_self (mul_nonneg (p.low x (mem_univ _)) (p.low y (mem_univ _)))
      (by linarith [p.denom.1]) p.denom.2
  change _ ≤ 8*M^2*p.coupled x y
  linarith [mul_le_mul_of_nonneg_left hpr (sq_nonneg M)]
lemma stationary_comp (h : A.Regular d M) (hs : atomCost (Fintype.card V) M ≤ 1/2)
    (C : Finset V) : pairCell univ C ≤ 8*M^2 * (A.stationary h).distinctMass C := by
  rw [← Law.coupled_square,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => A.stationary_pair h hs x y
end AxisFamily
namespace Model
variable {δ b : ℝ} (m : Model δ b) {I : Type*} [Fintype I]
variable {d M : ℝ} (A : AxisFamily m.Q I)
lemma stationary_bound (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2) :
    m.avg (A.stationary h).distinctMass ≤
      m.avg (squares A.joint) + 8*M*atomCost (Fintype.card m.Q) M := by
  let p := A.stationary h
  let s := atomCost (Fintype.card m.Q) M
  have hm : 0 < M := by linarith [h.bound]
  have hs0 : 0 ≤ s := by unfold s atomCost; positivity
  have hh := m.weighted_identity
  have hi : weightedIntegral m.weight (squares A.joint) =
      m.offset + 2 * ∑ x, p.w x * m.potential x := by
    rw [show squares A.joint = fun C => ∑ x ∈ C, ∑ y ∈ C, A.joint x y from rfl,
      weighted_additive _ _ _ hh _ A.joint_diag A.joint_total,mul_sum]
    refine congrArg (m.offset + ·) (sum_congr rfl fun x _ => ?_)
    change _ = 2*(row A.sym x * m.potential x)
    rw [A.sym_row]
    ring
  have hv := (abs_le.mp (p.conditioning_error hs m.weight m.offset
    m.potential m.potential_nonneg hh)).2
  have hu : ∑ x, p.w x * m.potential x ≤ 2*M*m.scale := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left m.mean_le_scale (by positivity : 0 ≤ 2*M))
    rw [meanPotential,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A.stationary_dom h x) (m.potential_nonneg x)
  rw [avg,avg,hi,div_le_iff₀ m.scale_pos,add_mul,div_mul_cancel₀ _ m.scale_pos.ne']
  change weightedIntegral m.weight p.distinctMass ≤ _ + 8*M*s*m.scale
  change _ ≤ 4*s*_ at hv
  linarith [mul_le_mul_of_nonneg_left hu hs0]
lemma split_point (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2)
    {T η : ℝ} (ht : T < η*Fintype.card m.Q) (C : Finset m.Q) :
    (if (#C:ℝ) ≤ T then pairCell univ C else 0) ≤
      8*M^2 * ((A.stationary h).distinctMass C -
        (if η ≤ dens C then (∑ x ∈ C, row A.sym x)^2 else 0) +
        (atomCost (Fintype.card m.Q) M * (2*M)) * (if η ≤ dens C then dens C else 0)) := by
  by_cases hc : η ≤ dens C
  · have hnc : 0 < (Fintype.card m.Q:ℝ) := by
      exact_mod_cast (by have := h.size; omega : 0 < Fintype.card m.Q)
    have hh := ht.trans_le ((le_div_iff₀ hnc).mp hc)
    simp only [hc,ite_true,not_le.mpr hh,ite_false]
    apply mul_nonneg (by positivity : 0 ≤ 8*M^2)
    have lo := ((A.stationary h).distinct_bounds hs C).2.1
    have hm : 0 < M := by linarith [h.bound]
    have hi := mul_le_mul_of_nonneg_left (A.stationary_mass h C)
      (by unfold atomCost; positivity : 0 ≤ atomCost (Fintype.card m.Q) M)
    have he : ∑ x ∈ C, row A.sym x = (A.stationary h).mass C := (Law.full_mass (A.stationary h) C).symm
    rw [he]
    linarith
  · simp only [hc,ite_false,mul_zero,sub_zero,add_zero]
    split
    · exact A.stationary_comp h hs C
    · exact mul_nonneg (by positivity) (((A.stationary h).distinct_bounds hs C).1)
theorem split_small (h : A.Regular d M) (hs : atomCost (Fintype.card m.Q) M ≤ 1/2)
    {T η : ℝ} (he : 0 < η) (ht : T < η*Fintype.card m.Q) :
    m.small T / m.scale ≤ 8*M^2 * (m.avg (truncCell η (squares A.joint)) +
      |m.avg (fun C => if η ≤ dens C then squares A.joint C -
        (∑ x ∈ C, row A.sym x)^2 else 0)| +
      (8*M + 4*M/η)*atomCost (Fintype.card m.Q) M) := by
  have hm : 0 < M := by linarith [h.bound]
  have hp := m.avg_mono (fun C _ => m.split_point A h hs ht C)
  rw [m.avg_mul,m.avg_add,m.avg_sub,m.avg_mul] at hp
  refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let r (C : Finset m.Q) := if η ≤ dens C then (∑ x ∈ C, row A.sym x)^2 else 0
  let e (C : Finset m.Q) := if η ≤ dens C then squares A.joint C -
      (∑ x ∈ C, row A.sym x)^2 else 0
  have hi : m.avg (squares A.joint) ≤ m.avg (truncCell η (squares A.joint)) + m.avg e +
      m.avg r := by
    rw [← m.avg_add,← m.avg_add]
    refine m.avg_mono fun C _ => ?_
    have h0 : 0 ≤ squares A.joint C :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => A.joint_nn x y
    unfold truncCell e r
    split_ifs <;> linarith
  have ht' := mul_le_mul_of_nonneg_left (m.avg_large he)
    (by unfold atomCost; positivity : 0 ≤ atomCost (Fintype.card m.Q) M * (2*M))
  have hv := le_abs_self (m.avg e)
  dsimp only [r,e] at hi hv
  rw [show atomCost (Fintype.card m.Q) M * (2*M) * (2/η) =
    4*M/η*atomCost (Fintype.card m.Q) M by ring] at ht'
  linarith [m.stationary_bound A h hs]
end Model
def cutoff (n : ℕ) (c : ℝ) := decay n c * n
theorem eventual_small_pair {d M ε c : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      m.small (cutoff n c) / m.scale < ε := by
  have hM : 0 < M := by linarith
  let z := ε / (32*M^2)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨η,hη,hq⟩ := eventual_small_axis δ b hd hd' hm hz
  have hh := (atom_lim M).const_mul (8*M+4*M/η)
  rw [mul_zero] at hh
  filter_upwards [hq,eventual_large_test δ b hd hd' hm hη hz,
    hh.eventually (gt_mem_nhds hz), (decay_lim hc).eventually (gt_mem_nhds hη),
    (atom_lim M).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h1 h2 h3 h4 h5
  intro m I J iI iJ A S h hcard
  subst n
  have hn : 0 < (Fintype.card m.Q:ℝ) := by
    exact_mod_cast (by have := m.population; omega : 0 < Fintype.card m.Q)
  refine (m.split_small A h.reg h5.le hη
    (show cutoff (Fintype.card m.Q) c < η * Fintype.card m.Q by
      exact mul_lt_mul_of_pos_right h4 hn)).trans_lt ?_
  have hb : 8*M^2*(z+z+z) < ε := by
    have heq : z*(32*M^2) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  exact lt_trans (mul_lt_mul_of_pos_left (add_lt_add
    (add_lt_add (h1 m I J A S h rfl) (h2 m I J A S h rfl)) h3) (by positivity)) hb
lemma cutoff_pow {n : ℕ} (hn : 0 < n) (c : ℝ) : cutoff n c = (n:ℝ)^(1-c) := by
  rw [cutoff,decay,sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one,mul_comm]
lemma cutoff_lim {c : ℝ} (hc : c < 1) : Tendsto (fun n => cutoff n c) atTop atTop := by
  refine Tendsto.congr' ?_ ((tendsto_rpow_atTop (by linarith : 0 < 1-c)).comp
    tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn using (cutoff_pow hn c).symm
end
end Erdos1087
end

-- Erdos1087.Family
noncomputable section
open Finset Filter OAI.WeakPinned.Variance
open scoped Topology
namespace Erdos1087
noncomputable section
structure Family {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    (w : U → ℝ) (B : U → Finset V) (d L : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : (∑ i, w i) = 1
  size : ∀ i, 2 ≤ #(B i)
  large : ∀ i, (Fintype.card V : ℝ)^d ≤ #(B i)
  dom : ∀ x, (∑ i, w i * prob (B i) x) ≤ L * prob univ x
namespace Family
variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
variable {w : U → ℝ} {B : U → Finset V} {d L : ℝ} (f : Family w B d L)
include f
lemma ne (i : U) : (B i).Nonempty := card_pos.mp (by have := f.size i; omega)
lemma population : 2 ≤ Fintype.card V := by
  by_cases he : Nonempty U
  · obtain ⟨i⟩ := he
    exact (f.size i).trans (card_le_univ _)
  · have hz : (univ : Finset U) = ∅ := by ext i; exact (he ⟨i⟩).elim
    have hh := f.total
    rw [hz,sum_empty] at hh
    norm_num at hh
lemma atoms (i : U) : 2/(#(B i):ℝ) ≤ 2*decay (Fintype.card V) d := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (reciprocal_card (by have := f.population; omega)
    (f.large i)) (by norm_num)
lemma atom_prob (i : U) (x : V) : prob (B i) x ≤ decay (Fintype.card V) d := by
  have hn : 0 < Fintype.card V := by have := f.population; omega
  unfold prob
  split
  · exact reciprocal_card hn (f.large i)
  · exact (decay_pos hn d).le
lemma correction (i : U) : 1 / ((#(B i):ℝ)-1) ≤ 2*decay (Fintype.card V) d := by
  have hn : (2:ℝ) ≤ #(B i) := by exact_mod_cast f.size i
  exact le_trans ((div_le_div_iff₀ (by linarith : 0 < (#(B i) : ℝ)-1)
    (by linarith : 0 < (#(B i):ℝ))).mpr (by linarith)) (f.atoms i)
lemma correction_univ : 1 / ((Fintype.card V:ℝ)-1) ≤ 2*decay (Fintype.card V) d := by
  have he : Nonempty U := by
    by_contra h
    have hz : (univ : Finset U) = ∅ := by ext i; exact (h ⟨i⟩).elim
    have hh := f.total
    rw [hz,sum_empty] at hh
    norm_num at hh
  obtain ⟨i⟩ := he
  have h2 : (2:ℝ) ≤ #(B i) := by exact_mod_cast f.size i
  refine le_trans (one_div_le_one_div_of_le (by linarith : 0 < (#(B i):ℝ)-1) ?_) (f.correction i)
  gcongr
  exact card_le_univ _
end Family
namespace Model
variable {δ b : ℝ} (m : Model δ b)
variable {U : Type*} [Fintype U] {w : U → ℝ} {B : U → Finset m.Q} {d L : ℝ}
lemma family_bound (f : Family w B d L) (hl : 0 ≤ L)
    (ht : 1 ≤ cutoff (Fintype.card m.Q) (d/2)) :
    m.avg (varianceCell w B (cutoff (Fintype.card m.Q) (d/2))) ≤
      4*(L+1)*decay (Fintype.card m.Q) (d/2) +
      4*L*(m.small (cutoff (Fintype.card m.Q) (d/2))/m.scale) := by
  let n := Fintype.card m.Q
  have hn : 0 < n := by unfold n; have := m.population; omega
  have h0 := decay_pos hn (d/2)
  have h1 := decay_pos hn d
  have he := m.family_variance w B _ L (2*decay n d) (decay n (d/2)) f.nn f.total.le ht
    hl (by positivity) h0 le_rfl f.size f.correction f.correction_univ f.dom
  have hx : 2*(2*decay n d)*(L+1)/decay n (d/2) = 4*(L+1)*decay n (d/2) := by
    rw [div_eq_iff h0.ne']
    have hd : decay n d = decay n (d/2)*decay n (d/2) := by rw [← decay_mul hn,add_halves]
    rw [hd]
    ring
  rw [hx] at he
  refine (div_le_div_of_nonneg_right he m.scale_pos.le).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc (4*L)]
  exact add_le_add (mul_le_of_le_one_right (by positivity) m.avg_pair) le_rfl
end Model
theorem eventual_family {d M L ε : ℝ} (δ b : ℝ)
    (hd : 0 < d) (hd' : d ≤ 1) (hm : 1 ≤ M) (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Model δ b) (I J : Type*) [Fintype I] [Fintype J]
      (A : AxisFamily m.Q I) (S : ShellLaw m.Q J), m.Admissible A S d M →
      Fintype.card m.Q = n →
      ∀ (U : Type*) [Fintype U] (w : U → ℝ) (B : U → Finset m.Q), Family w B d L →
        m.avg (varianceCell w B (cutoff n (d/2))) < ε := by
  have hp : 0 < d/2 := by positivity
  have h1 := (decay_lim hp).const_mul (4*(L+1))
  rw [mul_zero] at h1
  filter_upwards [(cutoff_lim (show d/2 < 1 by linarith)).eventually (eventually_ge_atTop 1),
    eventual_small_pair δ b hd hd' hm hp (by positivity : 0 < ε/(8*L)),
    h1.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with n hn hs h2
  intro m I J iI iJ A S h hcard U iU w B f
  subst n
  refine (m.family_bound f hl.le hn).trans_lt ?_
  have h3 := (lt_div_iff₀ (by positivity : 0 < 8*L)).mp (hs m I J A S h rfl)
  linarith
namespace Model
variable {δ b : ℝ} (m : Model δ b)
theorem uniform_control (p : m.Q → m.Q → ℝ) (M : ℝ)
    (hd : ∀ x, p x x = 0) (h1 : (∑ x, ∑ y, p x y) = 1)
    (hm : ∀ x, (∑ y, p x y) + (∑ y, p y x) ≤ M * prob univ x) :
    weightedIntegral m.weight (squares p) ≤ (1 + 2*M)*m.W₂ := by
  let c := m.meanPotential - 2*m.W₂
  let r := fun x => ((∑ y, p x y) + (∑ y, p y x))
  have hr : ∑ x, r x = 2 := by
    unfold r
    rw [sum_add_distrib,h1,sum_comm,h1]
    norm_num
  have hp : ∑ x, prob (univ : Finset m.Q) x = 1 := by
    have : Nonempty m.Q := Fintype.card_pos_iff.mp (by have := m.population; omega)
    exact sum_prob _ univ_nonempty
  have hu : ∑ x, r x * (m.potential x-c) ≤ M * ∑ x, prob univ x * (m.potential x-c) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm x) (sub_nonneg.mpr (m.point_lower x))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hr,hp,one_mul] at hu
  have hb := weighted_additive _ _ _ m.weighted_identity p hd h1
  change weightedIntegral m.weight (squares p) = m.offset + ∑ x, r x * m.potential x at hb
  change _ ≤ M*m.meanPotential - M*c at hu
  unfold c at hu
  linarith [m.normalization,m.w_nonneg]
end Model
end
end Erdos1087
end

-- Erdos1087.ScaleLemmas
noncomputable section
namespace OAI
noncomputable section
namespace WeakPinned
open NumberField Variance Global
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {K : Type*} [Field K] [NumberField K]
variable (Z₁ Z₂ : V → K) (h₁ : Function.Injective Z₁) (h₂ : Function.Injective Z₂)
def overlapScale : ℝ := weightedIntegral (totalMass Z₁ Z₂ h₁ h₂) (pairCell Finset.univ)
def potentialScale : ℝ := ∑ x, prob Finset.univ x * totalPotential Z₁ Z₂ h₁ h₂ x
lemma overlapScale_nonneg : 0 ≤ overlapScale Z₁ Z₂ h₁ h₂ := by
  exact Finset.sum_nonneg (fun C _ => mul_nonneg (totalMass_nonneg Z₁ Z₂ h₁ h₂ C) (pairCell_nonneg _ _))
lemma potentialScale_nonneg : 0 ≤ potentialScale Z₁ Z₂ h₁ h₂ := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (totalPotential_nonneg Z₁ Z₂ h₁ h₂ x)
  simp only [prob,Finset.mem_univ,ite_true]
  positivity
namespace Variance
variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I]
lemma varianceCell_nonneg (w : I → ℝ) (B : I → Finset P) (T : ℝ)
    (hw : ∀ i, 0≤w i) (C : Finset P) : 0≤varianceCell w B T C := by
  unfold varianceCell
  split_ifs
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  · apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    split_ifs <;> positivity
end Variance
end WeakPinned
end
end OAI
end

