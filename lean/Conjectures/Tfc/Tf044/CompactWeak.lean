import Mathlib

-- Real-line version of the weak extraction in Tf042.Obstruction.
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
namespace TF44.Rellich
def WeakTo (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ w : ℝ → ℝ, MemLp w 2 volume →
    Tendsto (fun n => ∫ x, w x * F n x) atTop (𝓝 (∫ x, w x * f x))

theorem l2pair {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem l2sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, l2pair]
  simp only [sq]

theorem weak_extract {b : ℝ} (hb : 0 < b) {H : ℕ → ℝ → ℝ} (hH : ∀ n, MemLp (H n) 2 volume)
    (hB : ∀ n, (∫ x, H n x ^ 2) ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ℝ, MemLp h 2 volume ∧ WeakTo (H ∘ φ) h := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let Y := Lp ℝ 2 (volume : Measure (ℝ))
  let F := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y ((hH n).toLp _))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹'
      closedBall (0 : StrongDual ℝ Y) (b+1) := by
    change (InnerProductSpace.toDual ℝ Y ((hH n).toLp _)) ∈ closedBall _ _
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    have h : ‖(hH n).toLp _‖^2 ≤ b := by
      rw [l2sq]
      exact hB n
    nlinarith
  obtain ⟨L, _, φ, hφ, ht⟩ := WeakDual.isSeqCompact_closedBall ℝ Y 0 (b+1) hF
  let v : Y := (InnerProductSpace.toDual ℝ Y).symm (WeakDual.toStrongDual L)
  have hv : MemLp v 2 volume := Lp.memLp v
  refine ⟨φ,hφ,v,hv,?_⟩
  intro w hw
  have he : L (hw.toLp w) = ∫ x, w x * v x := by
    have heq : InnerProductSpace.toDual ℝ Y v = WeakDual.toStrongDual L :=
      LinearIsometryEquiv.apply_symm_apply _ _
    change WeakDual.toStrongDual L (hw.toLp w) = _
    rw [← heq]
    change inner ℝ v (hw.toLp w) = _
    rw [real_inner_comm,←l2pair hw hv,show hv.toLp v = v from Lp.ext hv.coeFn_toLp]
  rw [←he]
  refine (((WeakDual.eval_continuous (hw.toLp w)).tendsto L).comp ht).congr'
    (.of_forall fun n => ?_)
  change inner ℝ ((hH (φ n)).toLp _) (hw.toLp w) = _
  rw [real_inner_comm, l2pair]
  rfl

def avg (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ z in ball (0:ℝ) δ, f (x-z)

theorem avg_eq (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    avg δ f x = ∫ y, (ball (0:ℝ) δ).indicator (fun _ => (1:ℝ)) (x-y)*f y := by
  rw [avg,← integral_indicator measurableSet_ball,← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : x-y ∈ ball (0:ℝ) δ <;> simp [h]

theorem avg_meas (δ : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    AEStronglyMeasurable (avg δ f) volume := by
  let K := (ball (0:ℝ) δ).indicator (fun _ => (1:ℝ))
  have hk : Measurable K := measurable_const.indicator measurableSet_ball
  have h : AEMeasurable (fun z : ℝ × ℝ => K (z.1-z.2) * f z.2) (volume.prod volume) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).aemeasurable).mul
      (hf.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  simp_rw [show avg δ f = _ from funext (avg_eq δ f)]
  exact h.aestronglyMeasurable.integral_prod_right'

theorem avg_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b : ℝ} (_hb : 0 < b)
    (hf : ∀ n, MemLp (F n) 2 volume) (hm : ∀ n, (∫ x,F n x^2) ≤ b)
    (hw : WeakTo F f) (R δ : ℝ) :
    Tendsto (fun n : ℕ × ℕ => ∫ x in ball (0:ℝ) R,
      (avg δ (F n.1) x - avg δ (F n.2) x)^2) atTop (𝓝 0) := by
  let K := (ball (0:ℝ) δ).indicator (fun _ => (1:ℝ))
  have hk : MemLp K 2 volume :=
    memLp_indicator_const _ measurableSet_ball.nullMeasurableSet 1 (.inr (measure_ball_lt_top ..).ne)
  have ht (x : ℝ) := hk.comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)
  have hpt (x : ℝ) : Tendsto (fun i => avg δ (F i) x) atTop (𝓝 (avg δ f x)) := by
    simp_rw [avg_eq]
    exact hw _ (ht x)
  have hbound (i : ℕ) (x : ℝ) : (avg δ (F i) x)^2 ≤ (∫ z,K z^2)*b := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
      ((ht x).toLp _) ((hf i).toLp _)) 2
    rw [sq_abs,mul_pow,l2sq,l2sq,l2pair] at h
    have eq : (∫ y,(K ∘ fun z => x-z) y ^ 2) = ∫ z,K z^2 :=
      integral_sub_left_eq_self (fun z => K z^2) volume x
    rw [eq] at h
    rw [avg_eq]
    exact h.trans (mul_le_mul_of_nonneg_left (hm i) (integral_nonneg fun _ => sq_nonneg _))
  let : IsFiniteMeasure (volume.restrict (ball (0:ℝ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top ..⟩
  have hh : (∫ x in ball (0:ℝ) R, (0:ℝ)) = 0 := by simp
  rw [← prod_atTop_atTop_eq]
  conv_rhs => rw [←hh]
  refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (F := fun n : ℕ × ℕ => fun x => (avg δ (F n.1) x - avg δ (F n.2) x)^2) (f := fun _ => (0:ℝ)) (μ := volume.restrict (ball (0:ℝ) R)) (fun _ => 4*(∫ z,K z^2)*b)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards with n
    exact (((avg_meas δ (hf n.1)).sub (avg_meas δ (hf n.2))).aemeasurable.pow_const
      (2:ℕ)).aestronglyMeasurable.restrict
  · filter_upwards with n
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [hbound n.1 x,hbound n.2 x,sq_nonneg (avg δ (F n.1) x+avg δ (F n.2) x)]
  filter_upwards with x
  have tf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
  have ts : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
  simpa only [Function.comp_def,sub_self,zero_pow (by decide : (2:ℕ)≠0)] using
    (((hpt x).comp tf).sub ((hpt x).comp ts)).pow 2
end TF44.Rellich
