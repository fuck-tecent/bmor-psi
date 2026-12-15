import Conjectures.Erdos.Oai14Beal.ConePart01
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Bose/Cost.lean -/
section
section

namespace OAI.NumberTheory.Beal
noncomputable section

open Real Filter Topology

def boseCost (d s : ℝ) : ℝ :=
  -(max d 0) * log (1 - exp (-s / max d 0))

variable {d d' s s' t : ℝ}

theorem boseCost_of_nonneg (hd : 0 ≤ d) (s : ℝ) :
    boseCost d s = -d * log (1 - exp (-s / d)) := by
  simp [boseCost, hd]

theorem boseCost_of_nonpos (hd : d ≤ 0) (s : ℝ) :
    boseCost d s = 0 := by
  simp [boseCost, hd]

@[simp] theorem boseCost_zero_left (s : ℝ) : boseCost 0 s = 0 :=
  boseCost_of_nonpos le_rfl _

private theorem aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)

private theorem charge_nonneg (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))

theorem boseCost_nonneg (d : ℝ) (hs : 0 < s) :
    0 ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, neg_mul, ← mul_neg]
  exact mul_nonneg hd.le (charge_nonneg hd hs)

theorem boseCost_mono_left (hd : d ≤ d') (hs : 0 < s) :
    boseCost d s ≤ boseCost d' s := by
  rcases le_or_gt d 0 with hd0 | hd0
  · rw [boseCost_of_nonpos hd0]
    exact boseCost_nonneg _ hs
  have hd' : 0 < d' := hd0.trans_le hd
  rw [boseCost_of_nonneg hd0.le, boseCost_of_nonneg hd'.le]
  simp only [neg_mul, ← mul_neg]
  refine mul_le_mul hd (neg_le_neg (log_le_log (sub_pos.mpr (aux hd' hs)) ?_))
    (charge_nonneg hd0 hs) hd'.le
  have h := div_le_div_of_nonneg_left hs.le hd0 hd
  exact sub_le_sub_left (exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg h)) _

theorem boseCost_anti_right (d : ℝ) (hs : 0 < s) (h : s ≤ s') :
    boseCost d s' ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, boseCost_of_nonneg hd.le]
  have hexp := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hd.le)
  exact mul_le_mul_of_nonpos_left
    (log_le_log (sub_pos.mpr (aux hd hs)) (sub_le_sub_left hexp _)) (neg_nonpos.mpr hd.le)

theorem boseCost_scale (ht : 0 ≤ t) (d s : ℝ) :
    boseCost (t * d) (t * s) = t * boseCost d s := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  rcases le_total d 0 with hd | hd
  · simp [boseCost_of_nonpos hd, boseCost_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hd)]
  rw [boseCost_of_nonneg (mul_nonneg ht hd), boseCost_of_nonneg hd,
      ← mul_neg t d, ← mul_neg t s, mul_div_mul_left _ _ h.ne', mul_assoc]

theorem boseCost_tendsto_atTop (d : ℝ) : Tendsto (boseCost d) atTop (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  · exact tendsto_const_nhds.congr (fun s => (boseCost_of_nonpos hd s).symm)
  have h : Tendsto (fun s => exp (-s / d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).log (by simp)
  unfold boseCost
  simpa [hd.le] using h'.const_mul (-d)

theorem tendsto_boseCost {X : Type*} {l : Filter X} {f g : X → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 s)) (hd : 0 < d) (hs : 0 < s) :
    Tendsto (fun x => boseCost (f x) (g x)) l (𝓝 (boseCost d s)) := by
  have hf' : Tendsto (fun x => max (f x) 0) l (𝓝 d) := by
    simpa [hd.le] using hf.max (tendsto_const_nhds (x := 0))
  rw [boseCost_of_nonneg hd.le]
  exact hf'.neg.mul ((tendsto_const_nhds.sub (hg.neg.div hf' hd.ne').rexp).log
    (sub_pos.mpr (aux hd hs)).ne')

open Finset

theorem boseCost_sub_nat (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) = d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow (i : ℕ) : exp (-((i : ℝ) * s) / d) = exp (-s / d) ^ i := by
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (aux h hs).ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      boseCost_of_nonneg hd, boseCost_of_nonneg hd]
  rw [log_div (sub_pos.mpr (aux h (mul_pos hn' hs))).ne' (sub_pos.mpr (aux h hs)).ne']
  ring

theorem geom_le_boseCost (hd : 0 ≤ d) (hs : 0 < s) (n : ℕ) :
    d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) ≤ boseCost d s := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using boseCost_nonneg d hs
  rw [← boseCost_sub_nat hd hs hn]
  exact sub_le_self _ (boseCost_nonneg d (by positivity))

theorem boseCost_sub_nat_le (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) ≤ d * log n := by
  rw [boseCost_sub_nat hd hs hn]
  apply mul_le_mul_of_nonneg_left _ hd
  apply log_le_log
  · exact sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.mpr hn⟩
  · calc
      _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
        exact sum_le_sum fun i _ => exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd)
      _ = n := by simp

end
end OAI.NumberTheory.Beal

end
end

/- OAI/NumberTheory/Beal/Bose/Weak.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} {l : Filter Z} {ν : Z → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}

private theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have hvol : volume (Ioc a b) < ∞ := by simp
  have hfin := lt_of_le_of_lt (hρ _) hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn (integrableOn_const hfin.ne)]
  simp only [dist_eq_norm] at hm
  refine (norm_setIntegral_le_of_norm_le_const hfin hm).trans
    (mul_le_mul_of_nonneg_left ?_ he)
  calc
    _ ≤ volume.real (Ioc a b) := ENNReal.toReal_mono hvol.ne (hρ _)
    _ = b - a := volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hab))

variable (hν : ∀ᶠ i in l, ν i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))

include hν hρ h

private theorem interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂(ν i)) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hm (x : ℝ) (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 := by
      apply le_of_lt; apply hcont
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    filter_upwards [hν, (Metric.tendsto_nhds.mp ((h a b hab).mul_const (f a))) _
      (mul_pos he3 (sub_pos.mpr hab))] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real (Ioc a b) * f a) (ρ.real (Ioc a b) * f a) _).trans_lt
    rw [dist_comm _ (∫ x in a..b, f x ∂ρ)]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := (a+b)/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) (by dsimp [m]; linarith),
      ih (show m < b by dsimp [m]; linarith) (by dsimp [m]; linarith)]
      with i hi hi₁ hi₂
    have add {μ : Measure ℝ} (hμ : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure hμ).intervalIntegrable (hf.mono_measure hμ).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    calc
      _ < _ := add_lt_add hi₁ hi₂
      _ = _ := by ring

private theorem compact (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x, f x ∂(ν i)) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt : -r < r := by linarith
  have e (μ : Measure ℝ) : (∫ x in (-r)..r, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [intervalIntegral.integral_of_le lt.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hfx
    have := hs (subset_tsupport _ hfx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    exact hx ⟨this.1, this.2.le⟩
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      (div_pos he (sub_pos.mpr lt))

theorem weak_of_Ioc (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂(ν i)) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {μ : Measure ℝ} (hμ : μ ≤ volume) :
      dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure hμ) (hg.mono_measure hμ)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans herr)
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂(ν i)) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ (∫ x, f x ∂ρ)]
  linarith [err hi, err hρ]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Sector.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Sector

def Apart (I J : Sector) : Prop :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo

def Split (I J K : Sector) : Prop :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi

structure Partition (I : Sector) (p : Finset Sector) : Prop where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J

variable {I J K : Sector}

theorem Apart.symm (h : I.Apart J) : J.Apart I := or_comm.mp h

theorem Split.left_le (h : I.Split J K) : J ≤ I :=
  le_iff.mpr ⟨h.1.le, h.2.1.le.trans (K.lt.le.trans h.2.2.le)⟩

theorem Split.right_le (h : I.Split J K) : K ≤ I :=
  le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩

theorem Split.apart (h : I.Split J K) : J.Apart K := .inl h.2.1.le

end OAI.NumberTheory.Beal.Cone.Sector

end
end
end

/- OAI/NumberTheory/Beal/Bose/Regular.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

variable {F G : ℝ → ℝ} {x : ℝ}

private theorem diff_of_sum (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G)
    (h : Differentiable ℝ (F + G)) : Differentiable ℝ F := by
  intro x
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have dl := (uniqueDiffWithinAt_Iio x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (l.add (hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx))
  have dr := (uniqueDiffWithinAt_Ioi x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (r.add (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx))
  have e : derivWithin F (Iio x) x = derivWithin F (Ioi x) x := by
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
      hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp l, ?_⟩)
  rw [e]
  exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp r

theorem deriv_limit {Z : Type*} {l : Filter Z} {f : Z → ℝ → ℝ} {d y : Z → ℝ} {a : ℝ}
    (hf : ∀ᶠ i in l, ConvexOn ℝ univ (f i) ∧ HasDerivAt (f i) (d i) (y i))
    (hF : HasDerivAt F a x)
    (h : ∀ᶠ t in 𝓝 x, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hy : Tendsto y l (𝓝 x))
    (hv : Tendsto (fun i => f i (y i)) l (𝓝 (F x))) :
    Tendsto d l (𝓝 a) := by
  obtain ⟨L,R⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have slopes : ∀ᶠ t in 𝓝 x, t ≠ x →
      Tendsto (fun i => slope (f i) (y i) t) l (𝓝 (slope F x t)) := by
    filter_upwards [h] with t ht ne
    simp_rw [slope_def_field]
    exact (ht.sub hv).div (tendsto_const_nhds.sub hy) (sub_ne_zero.mpr ne)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t,st,bt,tx⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((L.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (lt_mem_nhds tx), (st tx.ne).eventually (lt_mem_nhds bt)]
      with i hi yi si
    apply si.trans_le
    rw [slope_comm]
    exact hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  · intro b hb
    obtain ⟨t,st,tb,xt⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((R.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (gt_mem_nhds xt), (st xt.ne').eventually (gt_mem_nhds tb)]
      with i hi yi si
    exact (hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2).trans_lt si

structure Radial (F : ℝ → ℝ) : Prop where
  nonpos {x : ℝ} : x ≤ 0 → F x = 0
  convex : ConvexOn ℝ univ F
  diff : Differentiable ℝ F
  bound {x y : ℝ} : x ≤ y → deriv F (exp y) - deriv F (exp x) ≤ y - x

theorem Radial.mono_deriv (h : Radial F) : Monotone (deriv F) :=
  fun _ _ => h.convex.monotoneOn_deriv (fun x _ => h.diff x) trivial trivial

theorem Radial.cont_deriv (h : Radial F) : Continuous (deriv F) :=
  continuous_iff_continuousAt.mpr fun x =>
    deriv_limit (f := fun _ => F)
      (Eventually.of_forall fun y => ⟨h.convex, (h.diff y).hasDerivAt⟩)
      (h.diff x).hasDerivAt
      (Eventually.of_forall fun _ => tendsto_const_nhds) tendsto_id
      (h.diff x).continuousAt

theorem Radial.deriv_zero (h : Radial F) (hx : x ≤ 0) : deriv F x = 0 :=
  (uniqueDiffWithinAt_Iio x).eq_deriv _ (h.diff x).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr
      (fun _ hy => h.nonpos (le_trans hy.le hx)) (h.nonpos hx))

private def cost (x : ℝ) := boseCost x 1
private def q (x : ℝ) := exp (-x⁻¹)
private def d (x : ℝ) := - log (1 - q x) + q x / (x * (1 - q x))

private theorem gap (hx : 0 < x) : 0 < 1 - q x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx)))

private theorem dq (hx : 0 < x) : HasDerivAt q (q x * x⁻¹ ^ 2) x := by
  unfold q
  simpa using (hasDerivAt_inv hx.ne').neg.exp

private theorem dc (hx : 0 < x) : HasDerivAt cost (d x) x := by
  have l := ((dq hx).const_sub 1).log (gap hx).ne'
  refine (((hasDerivAt_id' x).neg.mul l).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have := gap hx
    dsimp [d]
    field_simp
  · filter_upwards [lt_mem_nhds hx] with t ht
    rw [cost, boseCost_of_nonneg ht.le]
    simp [q, neg_div]

private theorem dd (hx : 0 < x) : HasDerivAt d (q x / (x ^ 3 * (1 - q x)^2)) x := by
  have q' := (dq hx).const_sub 1
  have := gap hx
  refine ((q'.log this.ne').neg.add
    ((dq hx).div ((hasDerivAt_id' x).mul q') (mul_pos hx this).ne')).congr_deriv ?_
  dsimp
  field_simp
  ring

private theorem bound_dd (hx : 0 < x) : q x / (x ^ 3 * (1 - q x)^2) * x ≤ 1 := by
  let t := x⁻¹ / 2
  have h := self_le_sinh_iff.mpr (show 0 ≤ t by unfold t; positivity)
  have id : exp (-t) ^ 2 = q x := by
    rw [sq, ← exp_add, q]; congr 1; unfold t; ring
  have h' : exp (-t) ≤ x * (1 - q x) := by
    rw [sinh_eq] at h
    rw [← id]
    calc
      exp (-t) = x * exp (-t) * (2*t) := by unfold t; field_simp
      _ ≤ x * exp (-t) * (exp t - exp (-t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [mul_assoc, mul_sub (exp (-t)), ← exp_add, neg_add_cancel, exp_zero, sq]
  have h2 := pow_le_pow_left₀ (exp_pos _).le h' 2
  rw [id, mul_pow] at h2
  have := gap hx
  field_simp
  exact h2

private theorem mono_d : Monotone (fun x => x - d (exp x)) :=
  monotone_of_hasDerivAt_nonneg
    (fun x => (hasDerivAt_id' x).sub ((dd (exp_pos x)).comp x (hasDerivAt_exp x)))
    (fun x => sub_nonneg.mpr (bound_dd (exp_pos x)))

private theorem cost_diff : Differentiable ℝ cost := by
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · refine DifferentiableAt.congr_of_eventuallyEq
      (differentiableAt_const (0 : ℝ)) ?_
    filter_upwards [gt_mem_nhds hn] with t ht
    exact boseCost_of_nonpos ht.le _
  · apply HasDerivAt.differentiableAt (f' := (0:ℝ))
    rw [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field]
    simp only [cost, boseCost_zero_left, sub_zero]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [boseCost_of_nonpos hx.le]
    · have h : Tendsto q (𝓝[>] 0) (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
      have h2 := (((tendsto_const_nhds (x := (1:ℝ))).sub h).log (by simp)).neg
      simp only [sub_zero, log_one, neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [boseCost_of_nonneg hx.le, neg_div, one_div, q]
      have : 0 < x := hx
      field_simp
  · exact (dc hp).differentiableAt

theorem radial_of_convex (hz : ∀ x ≤ 0, F x = 0) (hF : ConvexOn ℝ univ F)
    (hG : ConvexOn ℝ univ (fun x => boseCost x 1 - F x)) : Radial F := by
  change ConvexOn ℝ univ (cost - F) at hG
  have df := diff_of_sum hF hG (by simpa using cost_diff)
  refine ⟨fun {x} => hz x, hF, df, ?_⟩
  intro a b hab
  have r (x : ℝ) := ((dc (exp_pos x)).sub (df _).hasDerivAt).deriv
  have k := hG.monotoneOn_deriv (fun x _ => (cost_diff x).sub (df x)) trivial trivial
    (exp_le_exp.mpr hab)
  rw [r, r] at k
  linarith [mono_d hab]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Slice.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology

variable {m n : ℕ}

def degree (w : Fin n → Fin m) : Fin (n*m+1) :=
  ⟨∑ i, (w i).val, Nat.lt_add_one_of_le (by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (w i).isLt.le))⟩

abbrev Slice (m n : ℕ) (D : Fin (n*m+1)) :=
  {w : Fin n → Fin m // degree w = D}

theorem sum_val {D} (w : Slice m n D) :
    ∑ i, (w.val i).val = D.val :=
  congrArg Fin.val w.property

theorem descent {D} {v w : Slice m n D} (h : v ≠ w) :
    ∃ i, v.val i < w.val i := by
  by_contra! hn
  have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ =>
    (Fin.le_def.mp (hn i))).mp ((sum_val w).trans (sum_val v).symm)
  exact h.symm (Subtype.ext (funext fun i => Fin.ext (e i (Finset.mem_univ _))))

private theorem slow (a : ℝ) (h : ∀ n : ℕ, a^n ≤ n*m + (1 : ℝ)) : a ≤ 1 := by
  by_contra! ha
  have h0 : Tendsto (fun n : ℕ => (n*m+1) / a^n) atTop (𝓝 0) := by
    have c := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (m : ℝ)
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using c.add (tendsto_pow_const_div_const_pow_of_one_lt 0 ha)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' h0 fun n =>
    (one_le_div (pow_pos (zero_lt_one.trans ha) n)).mpr (h n))

private theorem expansion (n : ℕ) (s d : ℝ) :
    (∑ j : Fin m, exp (-((j.val : ℝ) * s) / d)) ^ n =
      ∑ D, Nat.card (Slice m n D) * exp (-((D.val : ℝ) * s) / d) := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (j : Fin m) =>
    exp (-((j.val : ℝ) * s) / d))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [e, ← Fintype.sum_fiberwise degree]
  refine Finset.sum_congr rfl fun D _ => ?_
  let p := exp (-((D.val : ℝ) * s) / d)
  calc
    _ = ∑ _ : Slice m n D, p := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← exp_sum]
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Nat.cast_sum, sum_val]
    _ = Nat.card (Slice m n D) * p := by simp [Nat.card_eq_fintype_card]

theorem lower {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (hm : 0 < m)
    (h : ∀ (n : ℕ) (D) [Nonempty (Slice m n D)],
      d * log (Nat.card (Slice m n D)) ≤ n*t + D.val*s) :
    boseCost d s - boseCost d (m*s) ≤ t := by
  have := NeZero.mk hm.ne'
  rw [boseCost_sub_nat hd.le hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← le_div_iff₀ hd, log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),
    ← div_le_one (exp_pos _)]
  apply slow (m := m)
  intro n
  rw [div_pow, expansion, div_le_iff₀ (pow_pos (exp_pos _) _), ← exp_nat_mul]
  calc
    _ ≤ ∑ _ : Fin (n*m+1), exp (n * (t / d)) := by
      refine Finset.sum_le_sum fun D _ => ?_
      rcases isEmpty_or_nonempty (Slice m n D) with hempty | hne
      · rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        exact (exp_pos _).le
      · have hc : (0 : ℝ) < Nat.card (Slice m n D) := by exact_mod_cast Nat.card_pos
        rw [← log_le_iff_le_exp (mul_pos hc (exp_pos _)),
          log_mul hc.ne' (exp_pos _).ne', log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
          ← sub_div, le_div_iff₀ hd, sub_neg_eq_add, mul_comm _ d]
        exact h n D
    _ = _ := by simp

end OAI.NumberTheory.Beal.BoseSlice

end
end
end

/- OAI/NumberTheory/Beal/Bose/Angular.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone Filter MeasureTheory Topology

def Angular (f : Sector → ℝ) : Prop :=
  ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K

theorem Angular.sub {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I - g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.add {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I + g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.mul {f : Sector → ℝ} (hf : Angular f) (c : ℝ) :
    Angular (fun I => c * f I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, mul_add]

theorem angular_mass : Angular Sector.mass := by
  intro I J K h
  have e : J ⊔ K = I :=
    le_antisymm (sup_le h.left_le h.right_le)
      (Sector.le_iff.mpr (by simp; exact ⟨.inl h.1.ge, .inr h.2.2.ge⟩))
  rw [← e]
  exact Sector.mass_add h.2.1

theorem eventually_split (I : Sector) :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  let D₀ : Sector := ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩
  filter_upwards [eventually_ge_atTop D₀] with D h
  have h₁ : D.lo < I.lo := lt_of_le_of_lt (Sector.le_iff.mp h).1 (sub_lt_self _ one_pos)
  have h₂ : I.hi < D.hi := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨⟨_,_,h₁⟩, ⟨_,_,h₂⟩, ⟨_,_,I.lt.trans h₂⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto {f g : Sector → ℝ} (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b : ℝ}
    (h : Tendsto g atTop (𝓝 b)) (I : Sector) : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  calc
    f I ≤ f J + (f I + f K) := by linarith [hf0 J, hf0 K]
    _ = f D := by rw [hf h₁, hf h₂]
    _ ≤ g D := hg D

theorem tends_mass : Tendsto Sector.mass atTop (𝓝 1) := by
  let J (n : ℕ) : Sector := ⟨-(n+1), n+1, by linarith⟩
  have hm : Monotone (fun n => (J n : Set ℝ)) := by
    intro n m h
    change J n ≤ J m
    rw [Sector.le_iff]
    dsimp only [J]
    constructor <;> gcongr
  have hu : ⋃ n, (J n : Set ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    simp only [J]
    constructor <;> linarith [(abs_lt.mp hn).1, (abs_lt.mp hn).2]
  have h := tendsto_measure_iUnion_atTop (μ := slopeVol) hm
  rw [hu, measure_univ] at h
  have h' : Tendsto (fun n => (J n).mass) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (h'.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (J n)] with I hI using
      lt_of_lt_of_le hn (Sector.mass_mono hI)
  · intro a ha
    exact .of_forall fun I => lt_of_le_of_lt I.mass_le_one ha

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/ProbeCalculus/Partition.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Sector

variable {I J K I' J' : Sector} {p q : Finset Sector}

theorem Apart.mono (h : I.Apart J) (hi : I' ≤ I) (hj : J' ≤ J) :
    I'.Apart J' := by
  rw [le_iff] at hi hj
  exact h.imp (fun l => hi.2.trans (l.trans hj.1)) (fun l => hj.2.trans (l.trans hi.1))

theorem not_apart_self (I : Sector) : ¬I.Apart I := by
  simp [Apart, I.lt]

theorem Apart.not_le (h : I.Apart J) : ¬ I ≤ J :=
  fun hij => not_apart_self I (h.mono le_rfl hij)

theorem Apart.ne (h : I.Apart J) : I ≠ J :=
  fun e => h.not_le e.le

theorem Split.left_ne (h : I.Split J K) : J ≠ I :=
  fun e => h.apart.symm.not_le (h.right_le.trans e.ge)

theorem Split.right_ne (h : I.Split J K) : K ≠ I :=
  fun e => h.apart.not_le (h.left_le.trans e.ge)

theorem Split.mem (h : I.Split J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K := by
  refine ⟨fun hr => ?_, fun e => e.elim (fun a => h.left_le a) (fun a => h.right_le a)⟩
  rcases le_total r J.hi with h' | h'
  · exact .inl ⟨h.1.ge.trans hr.1, h'⟩
  · exact .inr ⟨h.2.1.ge.trans h', hr.2.trans h.2.2.ge⟩

theorem Split.eq_sup (h : I.Split J K) : I = J ⊔ K := by
  refine le_antisymm ?_ (sup_le h.left_le h.right_le)
  intro r hr
  exact ((h.mem r).mp hr).elim (fun a => (le_sup_left (a := J) (b := K)) a)
    (fun a => (le_sup_right (a := J) (b := K)) a)

theorem split_sup (h : J.hi = K.lo) : (J ⊔ K).Split J K :=
  ⟨min_eq_left (J.lt.le.trans h.le), h, (max_eq_right (h.le.trans K.lt.le)).symm⟩

theorem split_of_left (hl : I.lo = J.lo) (hh : J.hi < I.hi) :
    ∃ K, I.Split J K :=
  ⟨⟨_,_,hh⟩, hl, rfl, rfl⟩

theorem split_of_right (hl : I.lo < K.lo) (hh : K.hi = I.hi) :
    ∃ J, I.Split J K :=
  ⟨⟨_,_,hl⟩, rfl, rfl, hh⟩

def Bisect (I J K : Sector) : Prop :=
  I.Split J K ∨ I.Split K J

theorem Split.bisect (h : I.Split J K) : I.Bisect J K := .inl h

theorem Bisect.symm (h : I.Bisect J K) : I.Bisect K J := or_comm.mp h

theorem Bisect.left_le (h : I.Bisect J K) : J ≤ I :=
  h.elim Split.left_le Split.right_le

theorem Bisect.right_le (h : I.Bisect J K) : K ≤ I :=
  h.symm.left_le

theorem Bisect.apart (h : I.Bisect J K) : J.Apart K :=
  h.elim Split.apart fun e => e.apart.symm

theorem Bisect.mem (h : I.Bisect J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K :=
  h.elim (fun e => e.mem r) fun e => (e.mem r).trans or_comm

theorem subsector_induction {motive : ∀ I : Sector, J ≤ I → Prop} (h : J ≤ I)
    (self : motive J le_rfl)
    (split : ∀ {I I' K : Sector} (s : I.Bisect I' K) (h : J ≤ I'),
      (∀ U ≤ I, J.Apart U → U ≤ I' ∨ U ≤ K) →
      motive I' h → motive I (h.trans s.left_le)) :
    motive I h := by
  have left : ∀ {I : Sector} (h : J ≤ I), J.hi = I.hi → motive I h := by
    intro I h hh
    rcases (le_iff.mp h).1.eq_or_lt with hl | hl
    · obtain rfl : I = J := Sector.ext hl hh.symm
      exact self
    obtain ⟨K,s⟩ := split_of_right hl hh
    refine split (.inr s) le_rfl ?_ self
    intro U hu ha
    right
    refine le_iff.mpr ⟨s.1.ge.trans (le_iff.mp hu).1, ?_⟩
    rw [s.2.1]
    exact ha.resolve_left (not_le.mpr
      (U.lt.trans_le ((le_iff.mp hu).2.trans hh.ge)))
  rcases (le_iff.mp h).2.eq_or_lt with hh | hh
  · exact left h hh
  let I' : Sector := ⟨I.lo, J.hi, lt_of_le_of_lt (le_iff.mp h).1 J.lt⟩
  have h' : J ≤ I' := le_iff.mpr ⟨(le_iff.mp h).1,le_rfl⟩
  obtain ⟨K,s⟩ := split_of_left (I := I) (J := I') rfl hh
  refine split (.inl s) h' ?_ (left h' rfl)
  intro U hu ha
  rcases ha with a | a
  · exact .inr <| le_iff.mpr ⟨s.2.1.ge.trans a, (le_iff.mp hu).2.trans s.2.2.ge⟩
  · exact .inl <| le_iff.mpr ⟨(le_iff.mp hu).1, a.trans J.lt.le⟩

theorem partition_singleton (I : Sector) : I.Partition {I} where
  le := by simp
  apart := by simp
  cover := by simp

theorem Partition.nonempty (h : I.Partition p) : p.Nonempty := by
  obtain ⟨_,hj,_⟩ := h.cover _ I.lo_mem
  exact ⟨_,hj⟩

theorem Partition.disjoint (hp : I.Partition p) (hq : J.Partition q)
    (h : I.Apart J) : Disjoint p q :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    not_apart_self _ (h.mono (hp.le hi) (hq.le hj))

theorem Partition.eq_singleton (hp : I.Partition p) (hi : I ∈ p) :
    p = {I} := by
  ext J
  rw [Finset.mem_singleton]
  refine ⟨fun hj => ?_, fun e => e.symm ▸ hi⟩
  by_contra ne
  exact (hp.apart hj hi ne).not_le (hp.le hj)

section
variable [DecidableEq Sector]

theorem Bisect.union (h : I.Bisect J K) (hp : J.Partition p) (hq : K.Partition q) :
    I.Partition (p ∪ q) where
  le _ hm :=
    (Finset.mem_union.mp hm).elim
      (fun a => (hp.le a).trans h.left_le)
      (fun a => (hq.le a).trans h.right_le)
  apart := by
    intro _ hm _ hn ne
    rcases Finset.mem_union.mp hm with a | a <;>
      rcases Finset.mem_union.mp hn with b | b
    · exact hp.apart a b ne
    · exact h.apart.mono (hp.le a) (hq.le b)
    · exact h.apart.symm.mono (hq.le a) (hp.le b)
    · exact hq.apart a b ne
  cover := by
    intro r hr
    rcases (h.mem r).mp hr with a | a
    · obtain ⟨_,hJ,e⟩ := hp.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inl hJ), e⟩
    · obtain ⟨_,hK,e⟩ := hq.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inr hK), e⟩

theorem Bisect.insert (h : I.Bisect J K) (hp : K.Partition p) :
    I.Partition (insert J p) := by
  simpa using h.union (partition_singleton J) hp

theorem Bisect.pair (h : I.Bisect J K) : I.Partition {J,K} :=
  h.insert (partition_singleton K)

theorem Split.pair (h : I.Split J K) : I.Partition {J,K} :=
  h.bisect.pair

theorem Partition.split_off (hp : I.Partition p) (s : I.Split J K)
    (hj : J ∈ p) : K.Partition (p.erase J) := by
  constructor
  · intro U hU
    obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hU
    obtain ⟨h₁,h₂⟩ := le_iff.mp (hp.le hu)
    have lo := (hp.apart hu hj ne).resolve_left
      (not_le.mpr (lt_of_le_of_lt (s.1.ge.trans h₁) U.lt))
    exact le_iff.mpr ⟨s.2.1.ge.trans lo, h₂.trans s.2.2.ge⟩
  · exact fun _ hu _ hv => hp.apart (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
  · have hcl : IsClosed (⋃ U ∈ p.erase J, (U : Set ℝ)) :=
      (p.erase J).finite_toSet.isClosed_biUnion fun U _ => U.isClosed
    have hin : Set.Ioc K.lo K.hi ⊆ ⋃ U ∈ p.erase J, (U : Set ℝ) := by
      intro r hr
      have hrk : r ∈ K := ⟨hr.1.le, hr.2⟩
      obtain ⟨U,hu,hru⟩ := hp.cover r (s.right_le hrk)
      have ne : U ≠ J := by
        rintro rfl
        exact hr.1.not_ge (hru.2.trans s.2.1.le)
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_erase.mpr ⟨ne,hu⟩, hru⟩
    have hcov := closure_minimal hin hcl
    rw [closure_Ioc K.lt.ne] at hcov
    intro r hr
    obtain ⟨U,hU,e⟩ := Set.mem_iUnion₂.mp (hcov hr)
    exact ⟨U,hU,e⟩

theorem Partition.induction
    {motive : ∀ I p, Partition I p → Prop} (h : I.Partition p)
    (singleton : ∀ I, motive I {I} (partition_singleton I))
    (split : ∀ {I J K p} (s : Split I J K) (hp : Partition K p),
      J ∉ p → motive K p hp →
      motive I (insert J p) (s.bisect.insert hp)) :
    motive I p h := by
  induction p using Finset.strongInductionOn generalizing I with
  | _ p ih =>
    obtain ⟨J,hj,e⟩ := h.cover _ I.lo_mem
    obtain ⟨hl,hh⟩ := le_iff.mp (h.le hj)
    have lo := hl.antisymm e.1
    rcases hh.eq_or_lt with eq | lt
    · obtain rfl := Sector.ext lo eq.symm
      obtain rfl := h.eq_singleton hj
      exact singleton _
    obtain ⟨K,s⟩ := split_of_left lo lt
    have hc := split s (h.split_off s hj) (Finset.notMem_erase _ _)
      (ih _ (Finset.erase_ssubset hj) _)
    simpa only [Finset.insert_erase hj] using hc

end

theorem Partition.sum {α : Type*} [AddCommMonoid α] (hp : I.Partition p)
    (f : Sector → α)
    (hf : ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K) :
    f I = ∑ J ∈ p, f J := by
  classical
  induction hp using Partition.induction with
  | singleton => simp
  | split s _ hn ih => rw [hf s, ih, Finset.sum_insert hn]

theorem Split.mass (h : I.Split J K) : I.mass = J.mass + K.mass := by
  rw [h.eq_sup]
  exact mass_add h.2.1

theorem Split.width (h : I.Split J K) (f : ℝ → ℝ)
    (hf : Continuous f := by fun_prop) :
    I.width f = J.width f + K.width f := by
  rw [h.eq_sup]
  exact width_split J h.2.1 hf

theorem Split.dot (h : I.Split J K) (a : Plane) :
    I.dot a = J.dot a + K.dot a :=
  h.width _ (continuous_temp a)

theorem Split.w (h : I.Split J K) (S : Finset Plane) :
    I.w S = J.w S + K.w S :=
  h.width _ (continuous_topTemp S)

theorem Partition.mass (h : I.Partition p) :
    I.mass = ∑ J ∈ p, J.mass :=
  h.sum _ fun _ _ _ s => s.mass

theorem Partition.width (h : I.Partition p) (f : ℝ → ℝ)
    (hf : Continuous f := by fun_prop) :
    I.width f = ∑ J ∈ p, J.width f :=
  h.sum (·.width f) fun _ _ _ s => s.width f hf

theorem Partition.dot (h : I.Partition p) (a : Plane) :
    I.dot a = ∑ J ∈ p, J.dot a :=
  h.width _ (continuous_temp a)

theorem Partition.w (h : I.Partition p) (S : Finset Plane) :
    I.w S = ∑ J ∈ p, J.w S :=
  h.width _ (continuous_topTemp S)

end OAI.NumberTheory.Beal.Cone.Sector

end
end
end
