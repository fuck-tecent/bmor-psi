import Conjectures.Tfc.Tf045.Prior041Heights

namespace Tf45Prior041

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


def rad (N : ℕ) (u : ℝ) := volumeRadius N (ENNReal.ofReal u⁻¹)
def disk (N : ℕ) (u : ℝ) := Metric.ball (0 : Space N) (rad N u)

lemma rad_pos (N : ℕ) (hu : 0 < u) : 0 < rad N u :=
  volumeRadius_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne' ENNReal.ofReal_ne_top

lemma rad_pow (hN : 1 ≤ N) (hu : 0 < u) : rad N u ^ N = u⁻¹ / unitVolume N := by
  rw [rad, volumeRadius_pow hN (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]

lemma rad_anti (N : ℕ) (hu : 0 < u) (huv : u ≤ v) : rad N v ≤ rad N u := by
  have hv := hu.trans_le huv
  unfold rad volumeRadius
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hv.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]
  have hC := unitVolume_pos N
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (by simpa only [one_div] using one_div_le_one_div_of_le hu huv)
    hC.le) (by positivity)

lemma disk_vol (hN : 1 ≤ N) (hu : 0 < u) : volume.real (disk N u) = u⁻¹ := by
  change (lebesgue N (Metric.ball 0 (volumeRadius N (ENNReal.ofReal u⁻¹)))).toReal = _
  rw [volumeRadius_ball_measure hN ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]

lemma ub_even (x : Space N) : unitBall N u (-x) = unitBall N u x := by
  simp [unitBall, Set.indicator, Metric.mem_ball]

lemma ub_meas (N : ℕ) (u : ℝ) : Measurable (unitBall N u) :=
  measurable_const.indicator measurableSet_ball

lemma ub_eq (x : Space N) : unitBall N u x = u * ballIndicator N (rad N u) x := by
  by_cases hx : x ∈ disk N u
  · change (disk N u).indicator (fun _ => u) x = u * (disk N u).indicator (fun _ => (1:ℝ)) x
    simp [hx]
  · change (disk N u).indicator (fun _ => u) x = u * (disk N u).indicator (fun _ => (1:ℝ)) x
    simp [hx]

lemma cross_meas (N : ℕ) (u v : ℝ) : Measurable (cross N u v) := by
  have h : Measurable (uncurry (fun z x : Space N =>
      unitBall N u x * unitBall N v (x-z))) :=
    ((ub_meas N u).comp measurable_snd).mul ((ub_meas N v).comp
      (measurable_snd.sub measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right.measurable

lemma cross_comm (z : Space N) : cross N u v z = cross N v u z := by
  unfold cross
  rw [← integral_sub_left_eq_self (fun x => unitBall N u x * unitBall N v (x-z)) volume z]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [show z - x - z = -x by abel, ← neg_sub x z, ub_even, ub_even, mul_comm]

lemma cross_row (z : Space N) :
    cross N u v z = u * v * ∫ y in disk N v, ballIndicator N (rad N u) (y-z) := by
  rw [cross_comm]
  unfold cross
  rw [← integral_indicator (show MeasurableSet (disk N v) from measurableSet_ball),
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [ub_eq (u:=u)]
  change (disk N v).indicator (fun _ => v) y * _ = _
  by_cases hy : y ∈ disk N v
  · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy]; ring

lemma pin_bounds (R : ℝ) (x : Space N) :
    0 ≤ ballIndicator N R x ∧ ballIndicator N R x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (0 : Space N) R <;> simp [ballIndicator, hx]

lemma pin_int (R : ℝ) (z : Space N) :
    IntegrableOn (fun y => ballIndicator N R (y-z)) (disk N v) volume := by
  apply (integrableOn_const (C := (1 : ℝ)) (μ := (volume : Measure (Space N)))
    (s := disk N v) measure_ball_lt_top.ne).mono'
  · exact ((measurable_const.indicator measurableSet_ball).comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pin_bounds R (y-z)).1]
    exact (pin_bounds R (y-z)).2

lemma cross_bounds (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) (z : Space N) :
    0 ≤ cross N u v z ∧ cross N u v z ≤ u := by
  rw [cross_row]
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun y => (pin_bounds _ _).1), ?_⟩
  calc
    _ ≤ u * v * ∫ _y in disk N v, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono (pin_int _ _) (integrableOn_const measure_ball_lt_top.ne)
        (fun y => (pin_bounds _ _).2)
    _ = u := by rw [setIntegral_const, smul_eq_mul, disk_vol hN hv]; field_simp

end Height033.Pair
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


lemma cross_lower (hu : 0 < u) (huv : u ≤ v) (z : Space N) (hz : ‖z‖ < rad N v) :
    u * v * ((rad N v - ‖z‖)^N * unitVolume N) ≤ cross N u v z := by
  rw [cross_row]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hu (hu.trans_le huv)).le
  let S := Metric.ball (0 : Space N) (rad N v - ‖z‖)
  have hS : MeasurableSet S := measurableSet_ball
  have hsub : S ⊆ disk N v := Metric.ball_subset_ball (sub_le_self _ (norm_nonneg _))
  have hval : (∫ y in disk N v, S.indicator (fun _ => (1:ℝ)) y) =
      (rad N v - ‖z‖)^N * unitVolume N := by
    rw [setIntegral_indicator hS, inter_eq_right.mpr hsub, setIntegral_const,
      smul_eq_mul, mul_one]
    exact ball_real_eq (sub_pos.mpr hz)
  rw [← hval]
  apply integral_mono _ (pin_int _ _)
  · intro y
    by_cases hy : y ∈ S
    · have hy' : ‖y‖ < rad N v - ‖z‖ := by simpa only [S, Metric.mem_ball, dist_zero_right] using hy
      have hp : y - z ∈ Metric.ball (0 : Space N) (rad N u) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (norm_sub_le y z).trans_lt ((lt_sub_iff_add_lt.mp hy').trans_le (rad_anti N hu huv))
      simp only [indicator_of_mem hy, ballIndicator, indicator_of_mem hp, le_refl]
    · rw [indicator_of_notMem hy]
      exact (pin_bounds _ _).1
  · exact ((integrableOn_const (μ := (volume : Measure (Space N))) (C := (1:ℝ))
      (s := S) measure_ball_lt_top.ne).integrable_indicator hS).integrableOn

lemma cross_gap (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space N, u - cross N u v z ≤ C * ‖z‖ := by
  have hv := hu.trans_le huv
  have hS := rad_pos N hv
  let A := u * v * ((N:ℝ) * (rad N v)^(N - 1) * unitVolume N)
  have hC := unitVolume_pos N
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨max A (u / rad N v), hA.trans (le_max_left _ _), fun z => ?_⟩
  by_cases hz : ‖z‖ < rad N v
  · have hmax : max |rad N v| |rad N v - ‖z‖| = rad N v := by
      rw [abs_of_pos hS, abs_of_pos (sub_pos.mpr hz), max_eq_left (sub_le_self _ (norm_nonneg _))]
    have hp := abs_pow_sub_pow_le (rad N v) (rad N v - ‖z‖) N
    rw [sub_sub_cancel, abs_of_nonneg (norm_nonneg _), hmax] at hp
    have heq : u = u*v*((rad N v)^N * unitVolume N) := by
      rw [rad_pow hN hv]; field_simp
    calc
      _ ≤ u - u*v*((rad N v - ‖z‖)^N * unitVolume N) :=
        sub_le_sub_left (cross_lower hu huv z hz) _
      _ = u*v*((rad N v^N - (rad N v - ‖z‖)^N)*unitVolume N) := by
        conv_lhs => lhs; rw [heq]
        ring
      _ ≤ u*v*((‖z‖ * (N:ℝ) * (rad N v)^(N-1))*unitVolume N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans hp) hC.le) (mul_pos hu hv).le
      _ = A * ‖z‖ := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc
      _ ≤ u := sub_le_self _ (cross_bounds hN hu hv z).1
      _ = u / rad N v * rad N v := (div_mul_cancel₀ _ hS.ne').symm
      _ ≤ u / rad N v * ‖z‖ := mul_le_mul_of_nonneg_left (le_of_not_gt hz) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

lemma near_int_ordered (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    Integrable (nearPair N u v) volume := by
  obtain ⟨C, hC₀, hC⟩ := cross_gap hN hu huv
  have hm : Measurable (nearPair N u v) :=
    ((measurable_norm.pow_const _).indicator measurableSet_ball).mul
      (measurable_const.sub (cross_meas N u v))
  have hdecay : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Space N) 1),
      ‖nearPair N u v z‖ ≤ C * ‖z‖ ^ (-((N : ℝ) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [nearPair, min_eq_left huv, criticalNearKernel, indicator_of_mem hz,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
        (sub_nonneg.mpr (cross_bounds hN hu (hu.trans_le huv) z).2))]
    calc
      _ ≤ ‖z‖ ^ (0 - (N:ℝ)) * (C * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hC z) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C * (‖z‖ ^ (0 - (N:ℝ)) * ‖z‖) := by ring
      _ ≤ _ := by
        by_cases hz0 : z = 0
        · subst z
          rw [norm_zero, mul_zero, mul_zero]
          exact mul_nonneg hC₀ (Real.rpow_nonneg le_rfl _)
        · have hn := norm_pos_iff.mpr hz0
          rw [← Real.rpow_add_one hn.ne', show 0 - (N:ℝ) + 1 = -((N:ℝ)-1) by ring]
  have hi := integrableOn_ball_of_norm_le_rpow
    (by simpa only [finrank_euclideanSpace_fin] using hN)
    (by simp only [finrank_euclideanSpace_fin]; linarith) hdecay hm.aestronglyMeasurable
  have hf := hi.integrable_indicator measurableSet_ball
  convert hf using 1
  ext z
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1 <;> simp [nearPair, criticalNearKernel, hz]

lemma far_int_ordered (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) :
    Integrable (farPair N u v) volume := by
  let S := Metric.ball (0 : Space N) (rad N u + rad N v)
  have hm : Measurable (farPair N u v) :=
    (criticalFarKernel_measurable N 0).mul (cross_meas N u v)
  have hS : Integrable (S.indicator (fun _ => u)) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply hS.mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S
  · have h := cross_bounds hN hu hv z
    rw [indicator_of_mem hz, farPair, Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
    exact (mul_le_mul_of_nonneg_right (criticalFarKernel_zero_abs_le_one N z)
      h.1).trans (by simpa using h.2)
  · have heq : cross N u v z = 0 := by
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ disk N u
      · have hyn : ‖y‖ < rad N u := by simpa only [disk, Metric.mem_ball, dist_zero_right] using hy
        have hn : y - z ∉ disk N v := by
          intro h
          have hnz : ‖y-z‖ < rad N v := by simpa only [disk, Metric.mem_ball, dist_zero_right] using h
          apply hz
          unfold S
          rw [Metric.mem_ball, dist_zero_right]
          exact (show ‖z‖ ≤ ‖y‖ + ‖y-z‖ by simpa using norm_sub_le y (y-z)).trans_lt
            (add_lt_add hyn hnz)
        change _ * (disk N v).indicator (fun _ => v) (y-z) = 0
        rw [indicator_of_notMem hn, mul_zero]
      · change (disk N u).indicator (fun _ => u) y * _ = 0
        rw [indicator_of_notMem hy, zero_mul]
    rw [indicator_of_notMem hz, farPair, heq, mul_zero, norm_zero]

end Height033.Pair

namespace Height033

open Pair
variable {N : ℕ} {u v : ℝ}

theorem nearPair_int (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) :
    Integrable (nearPair N u v) volume := by
  rcases le_total u v with h | h
  · exact near_int_ordered hN hu h
  · rw [show nearPair N u v = nearPair N v u from by
      funext z; rw [nearPair, nearPair, min_comm, cross_comm]]
    exact near_int_ordered hN hv h

theorem farPair_int (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) :
    Integrable (farPair N u v) volume :=
  far_int_ordered hN hu hv

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


def dev (u v : ℝ) (z y : Space N) : ℝ :=
  u*v * (‖z‖ ^ (-(N:ℝ)) * (ballIndicator N (rad N u) (y-z) - ballIndicator N 1 z))

lemma dev_meas (N : ℕ) (u v : ℝ) :
    Measurable (uncurry (dev (N:=N) u v)) := by
  have hm (R : ℝ) : Measurable (ballIndicator N R) :=
    measurable_const.indicator measurableSet_ball
  have hK : Measurable (fun p : Space N × Space N => ‖p.1‖ ^ (-(N:ℝ))) :=
    measurable_fst.norm.pow_const _
  have hD : Measurable (fun p : Space N × Space N =>
      ballIndicator N (rad N u) (p.2-p.1) - ballIndicator N 1 p.1) :=
    ((hm _).comp (measurable_snd.sub measurable_fst)).sub ((hm _).comp measurable_fst)
  exact (measurable_const (a := u*v)).mul (hK.mul hD)

lemma dev_int (u v : ℝ) (z : Space N) :
    IntegrableOn (dev u v z) (disk N v) volume := by
  have hc : IntegrableOn (fun _ => ballIndicator N 1 z) (disk N v) volume :=
    integrableOn_const measure_ball_lt_top.ne
  exact (((pin_int _ z).sub hc).const_mul _).const_mul _

lemma dev_row (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) (z : Space N) :
    (∫ y in disk N v, dev u v z y) = farPair N u v z - nearPair N u v z := by
  have hv := hu.trans_le huv
  have hc : IntegrableOn (fun _ => ballIndicator N 1 z) (disk N v) volume :=
    integrableOn_const measure_ball_lt_top.ne
  unfold dev
  rw [integral_const_mul, integral_const_mul,
    integral_sub (pin_int _ z) hc, setIntegral_const, smul_eq_mul, disk_vol hN hv,
    farPair, nearPair, min_eq_left huv, cross_row]
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · simp only [criticalNearKernel, criticalFarKernel, indicator_of_mem hz,
      indicator_of_notMem (notMem_compl_iff.mpr hz),
      show ballIndicator N 1 z = 1 from indicator_of_mem hz _, zero_sub]
    field_simp
    ring
  · simp only [criticalNearKernel, criticalFarKernel, indicator_of_notMem hz,
      indicator_of_mem (show z ∈ (Metric.ball (0 : Space N) 1)ᶜ from hz),
      show ballIndicator N 1 z = 0 from indicator_of_notMem hz _, zero_sub]
    ring

lemma dev_row_norm (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) (z : Space N) :
    (∫ y in disk N v, ‖dev u v z y‖) = farPair N u v z + nearPair N u v z := by
  have hv := hu.trans_le huv
  have hk := Real.rpow_nonneg (norm_nonneg z) (-(N:ℝ))
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · have heq : (fun y => ‖dev u v z y‖) = fun y => -(dev u v z y) := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonpos]
      unfold dev
      rw [show ballIndicator N 1 z = 1 from indicator_of_mem hz _]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hu hv).le
        (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (pin_bounds _ _).2))
    rw [heq, integral_neg, dev_row hN hu huv,
      show farPair N u v z = 0 by
        rw [farPair, criticalFarKernel, indicator_of_notMem (notMem_compl_iff.mpr hz), zero_mul]]
    ring
  · have heq : (fun y => ‖dev u v z y‖) = fun y => dev u v z y := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg]
      unfold dev
      rw [show ballIndicator N 1 z = 0 from indicator_of_notMem hz _, sub_zero]
      exact mul_nonneg (mul_pos hu hv).le (mul_nonneg hk (pin_bounds _ _).1)
    rw [heq, dev_row hN hu huv, show nearPair N u v z = 0 by
      rw [nearPair, criticalNearKernel, indicator_of_notMem hz, zero_mul]]
    ring

lemma dev_joint (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    Integrable (uncurry (dev u v)) (volume.prod (volume.restrict (disk N v))) := by
  have hv := hu.trans_le huv
  refine (integrable_prod_iff (dev_meas N u v).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (dev_int u v), ?_⟩
  exact ((farPair_int hN hu hv).add (nearPair_int hN hu hv)).congr
    (Eventually.of_forall fun z => (dev_row_norm hN hu huv z).symm)

lemma dev_cut (u v : ℝ) {y : Space N} {δ : ℝ} (hδ : δ < 1) (hy : δ < rad N u - ‖y‖) :
    (fun z => dev (N:=N) u v z y) = fun z => u*v * (cutoffBallIntegrand N (rad N u) δ y z -
      cutoffBallIntegrand N 1 δ 0 z) := by
  funext z
  by_cases hz : δ < ‖z‖
  · by_cases hr : ‖y - z‖ < rad N u <;> by_cases ht : ‖z‖ < 1 <;>
      simp [dev, cutoffBallIntegrand, ballIndicator, Metric.mem_ball, hz, hr, ht]
  · have ht := (le_of_not_gt hz).trans_lt hδ
    have hr : ‖y-z‖ < rad N u := (norm_sub_le y z).trans_lt
      (by linarith [le_of_not_gt hz])
    simp [dev, cutoffBallIntegrand, ballIndicator, Metric.mem_ball, hz, hr, ht]

lemma dev_eval (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) {y : Space N} (hy : y ∈ disk N v) :
    (∫ z, dev u v z y) = u*v * (sphereCoefficient N / 2 * Real.log (rad N u ^ 2 - ‖y‖ ^ 2)) := by
  have hr := rad_pos N hu
  have hyr : ‖y‖ < rad N u :=
    (show ‖y‖ < rad N v from by simpa only [disk, Metric.mem_ball, dist_zero_right] using hy).trans_le
      (rad_anti N hu huv)
  obtain ⟨δ,hδ,hlo⟩ := exists_between (lt_min (zero_lt_one' ℝ) (sub_pos.mpr hyr))
  obtain ⟨hδ1,hδr⟩ := lt_min_iff.mp hlo
  rw [dev_cut u v hδ1 hδr, integral_const_mul,
    integral_sub (μ := volume) (cutoffBallIntegrand_integrable (R:=rad N u) hδ y)
      (cutoffBallIntegrand_integrable (R:=1) hδ 0)]
  change u*v * (cutoffBallIntegral N (rad N u) δ y - cutoffBallIntegral N 1 δ 0) = _
  rw [cutoffBallIntegral_exact hN hr hδ hyr hδr,
    cutoffBallIntegral_exact hN zero_lt_one hδ (by simp) (by simpa using hδ1)]
  simp only [norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, Real.log_one]
  ring

def logRow (u v : ℝ) (y : Space N) :=
  u*v * (sphereCoefficient N / 2 * Real.log (rad N u ^ 2 - ‖y‖ ^ 2))

lemma logRow_spec (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    IntegrableOn (logRow u v) (disk N v) volume ∧
      bal N u v = ∫ y in disk N v, logRow u v y := by
  have hj := dev_joint hN hu huv
  have hrow : (fun y => ∫ z, dev u v z y) =ᵐ[volume.restrict (disk N v)] logRow u v := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (disk N v) from measurableSet_ball)] with y hy
    exact dev_eval hN hu huv hy
  refine ⟨hj.integral_prod_right.congr hrow, ?_⟩
  have hv := hu.trans_le huv
  rw [bal, ← integral_sub (farPair_int hN hu hv) (nearPair_int hN hu hv),
    ← integral_congr_ae hrow, ← integral_integral_swap hj]
  exact integral_congr_ae (Eventually.of_forall fun z => (dev_row hN hu huv z).symm)

end Height033.Pair
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


/-- The high-ball radius enters only through the height ratio. -/
def deg (N : ℕ) : ℝ := 2 * (N:ℝ)⁻¹

def shape (p t x : ℝ) : ℝ := log (1 - t * x ^ (-p))

def value (N : ℕ) (t u v : ℝ) : ℝ := u * log (rad N u ^ 2 - rad N v ^ 2 * t)

lemma deg_nonneg (N : ℕ) : 0 ≤ deg N := by unfold deg; positivity

lemma negative_power {p x y a b : ℝ} (hp : 0 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    (a*x + b*y)^(-p) ≤ a * x^(-p) + b * y^(-p) := by
  have hpos : 0 < a*x + b*y := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) hy
    · positivity
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hl
  rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  calc
    _ ≤ exp (a * (log x * -p) + b * (log y * -p)) := by
      apply Real.exp_monotone
      linarith only [mul_le_mul_of_nonneg_right hl hp]
    _ ≤ _ := convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab

lemma shape_pos {p t x : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t < 1) (hx : 1 ≤ x) :
    0 < 1 - t * x ^ (-p) := by
  have hk : x ^ (-p) ≤ 1 := by
    simpa only [Real.one_rpow] using (Real.rpow_le_rpow_of_nonpos zero_lt_one hx (neg_nonpos.mpr hp))
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hk ht).trans_lt (by simpa using ht'))

lemma shape_concave {p t x y a b : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t < 1)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a * shape p t x + b * shape p t y ≤ shape p t (a*x + b*y) := by
  have ha' := shape_pos hp ht ht' hx
  have hb' := shape_pos hp ht ht' hy
  have hpos : 0 < a*(1-t*x^(-p)) + b*(1-t*y^(-p)) := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact mul_pos (by linarith) hb'
    · positivity
  refine (strictConcaveOn_log_Ioi.concaveOn.2 ha' hb' ha hb hab).trans ?_
  apply Real.log_le_log hpos
  linarith only [hab, mul_le_mul_of_nonneg_left (negative_power hp (zero_lt_one.trans_le hx)
    (zero_lt_one.trans_le hy) ha hb hab) ht]

lemma rad_log (N : ℕ) (hu : 0 < u) :
    log (rad N u ^ 2) = deg N * (-log u - log (unitVolume N)) := by
  have hC := unitVolume_pos N
  unfold rad volumeRadius deg
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le), Real.log_pow,
    Real.log_rpow (by positivity), Real.log_div (by positivity) hC.ne', Real.log_inv]
  push_cast
  ring

lemma rad_ratio (N : ℕ) (hu : 0 < u) (hv : 0 < v) :
    rad N v ^ 2 / rad N u ^ 2 = (v/u)^(-deg N) := by
  have hu' := rad_pos N hu
  have hv' := rad_pos N hv
  have hlog : log (rad N v ^ 2 / rad N u ^ 2) = log ((v/u)^(-deg N)) := by
    rw [Real.log_div (by positivity) (by positivity), rad_log N hv, rad_log N hu,
      Real.log_rpow (by positivity), Real.log_div hv.ne' hu.ne']
    ring
  simpa only [Real.exp_log (show 0 < rad N v ^ 2 / rad N u ^ 2 by positivity),
    Real.exp_log (Real.rpow_pos_of_pos (div_pos hv hu) (-deg N))] using congrArg Real.exp hlog

lemma value_eq (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hu : 0 < u) (huv : u ≤ v) :
    value N t u v = -deg N * (u * log u) - deg N * log (unitVolume N) * u +
      u * shape (deg N) t (v/u) := by
  have hv := hu.trans_le huv
  have hu' := rad_pos N hu
  have hp := shape_pos (deg_nonneg N) ht ht' ((one_le_div hu).mpr huv)
  have heq : rad N u ^ 2 - rad N v ^ 2 * t = rad N u ^ 2 * (1 - t * (v/u)^(-deg N)) := by
    rw [← rad_ratio N hu hv]
    field_simp
  unfold value shape
  rw [heq, Real.log_mul (by positivity) hp.ne', rad_log N hu]
  ring

lemma perspective {a b c d t p : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : t < 1)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (a * shape p t (b/a) + c * shape p t (d/c))/2 ≤
      ((a+c)/2) * shape p t (((b+d)/2)/((a+c)/2)) := by
  have hac := add_pos ha hc
  have hw : a/(a+c) + c/(a+c) = 1 := by field_simp
  have h := shape_concave hp ht ht' ((one_le_div ha).mpr hb) ((one_le_div hc).mpr hd)
    (div_pos ha hac).le (div_pos hc hac).le hw
  rw [show a/(a+c)*(b/a)+c/(a+c)*(d/c) = ((b+d)/2)/((a+c)/2) by field_simp] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (a+c)/2 by positivity)
  convert h' using 1
  field_simp

lemma value_mid (N : ℕ) {a b c d t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (value N t a b + value N t c d)/2 ≤ value N t ((a+c)/2) ((b+d)/2) := by
  have ha' : 0 < (a+c)/2 := by positivity
  have hb' : (a+c)/2 ≤ (b+d)/2 := by linarith
  rw [value_eq N ht ht' ha hb, value_eq N ht ht' hc hd, value_eq N ht ht' ha' hb']
  have h := Real.convexOn_mul_log.2 ha.le hc.le (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*a + 1/2*c = (a+c)/2 by ring] at h
  linarith only [mul_le_mul_of_nonneg_left h (deg_nonneg N),
    perspective (deg_nonneg N) ht ht' ha hc hb hd]

end Height033.Pair
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Pair

variable {N : ℕ} {u v : ℝ}


def scaled (u v : ℝ) (x : Space N) :=
  rad N v ^ N * logRow u v (rad N v • x)

lemma scaled_spec (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    IntegrableOn (scaled u v) (Metric.ball (0:Space N) 1) volume ∧
      bal N u v = ∫ x in Metric.ball (0:Space N) 1, scaled u v x := by
  obtain ⟨hi, he⟩ := logRow_spec hN hu huv
  have hv := hu.trans_le huv
  have hS := rad_pos N hv
  let D := (disk N v).indicator (logRow u v)
  have hm : MeasurableSet (disk N v) := measurableSet_ball
  have hD : Integrable D volume := hi.integrable_indicator hm
  have heq : (Metric.ball (0:Space N) 1).indicator (scaled u v) =
      fun x => rad N v ^ N * D (rad N v • x) := by
    funext x
    have hmem : rad N v • x ∈ disk N v ↔ x ∈ Metric.ball (0:Space N) 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hS]
      exact (mul_lt_iff_lt_one_right hS)
    by_cases hx : x ∈ Metric.ball (0:Space N) 1
    · simp only [D, indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), scaled]
    · simp only [D, indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx), mul_zero]
  constructor
  · rw [← integrable_indicator_iff measurableSet_ball, heq]
    exact (hD.comp_smul hS.ne').const_mul _
  · rw [he, ← integral_indicator hm, ← integral_indicator measurableSet_ball, heq,
      integral_const_mul, Measure.integral_comp_smul volume D, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hS _)), smul_eq_mul]
    change (∫ x, D x) = _
    field_simp

lemma scaled_eq (hN : 1 ≤ N) (hv : 0 < v) (x : Space N) :
    scaled u v x = sphereCoefficient N / (2 * unitVolume N) * value N (‖x‖^2) u v := by
  have hC := unitVolume_pos N
  rw [scaled, logRow, value, rad_pow hN hv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (rad_pos N hv), mul_pow]
  field_simp

lemma scaled_mid (hN : 1 ≤ N) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d)
    {x : Space N} (hx : x ∈ Metric.ball (0:Space N) 1) :
    (scaled a b x + scaled c d x)/2 ≤ scaled ((a+c)/2) ((b+d)/2) x := by
  have hp := ha.trans_le hb
  have hq := hc.trans_le hd
  have ht : ‖x‖^2 < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  rw [scaled_eq hN hp, scaled_eq hN hq, scaled_eq hN (show 0 < (b+d)/2 by positivity),
    ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (value_mid N (sq_nonneg _) ht ha hc hb hd)
    (div_nonneg (sphereCoefficient_pos hN).le (mul_pos (by norm_num) (unitVolume_pos N)).le)

end Height033.Pair

namespace Height033
open Pair
variable {N : ℕ}

theorem bal_concave (hN : 1 ≤ N) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (bal N a b + bal N c d)/2 ≤ bal N ((a+c)/2) ((b+d)/2) := by
  obtain ⟨hi, he⟩ := scaled_spec hN ha hb
  obtain ⟨hj, hf⟩ := scaled_spec hN hc hd
  obtain ⟨hk, hg⟩ := scaled_spec hN (show 0 < (a+c)/2 by positivity)
    (show (a+c)/2 ≤ (b+d)/2 by linarith)
  rw [he, hf, hg, ← integral_add hi hj, ← integral_div]
  apply integral_mono_ae ((hi.add hj).div_const _) hk
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact scaled_mid hN ha hc hb hd hx

end Height033
end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Energy
open Height033.Pair

variable {N : ℕ} {u v : ℝ} {A B : ℝ → ℝ}


abbrev sqSeg : Measure (ℝ × ℝ) := (seg 1).prod (seg 1)

lemma on_sq : ∀ᵐ p ∂sqSeg, p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 := by
  unfold sqSeg seg
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

lemma cross_zero_aux (hN : 1 ≤ N) (hu : 0 < u) (huv : u ≤ v) :
    cross N u v 0 = u := by
  have hv := hu.trans_le huv
  calc
    _ = ∫ x, u * unitBall N v x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [sub_zero]
      by_cases hx : x ∈ disk N v
      · have hx' : x ∈ disk N u := ball_subset_ball (rad_anti N hu huv) hx
        rw [show unitBall N u x = u from indicator_of_mem hx' _]
      · rw [show unitBall N v x = 0 from indicator_of_notMem hx _, mul_zero, mul_zero]
    _ = u := by rw [integral_const_mul, atom_mass hN hv, mul_one]

lemma cross_zero (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) :
    cross N u v 0 = min u v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, cross_zero_aux hN hu h]
  · rw [min_eq_right h, cross_comm, cross_zero_aux hN hv h]

lemma cross_x_int (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) (z : Space N) :
    Integrable (fun x => unitBall N u x * unitBall N v (x-z)) volume := by
  apply ((atom_int hN hu).mul_const v).mono'
  · exact ((ub_meas N u).mul ((ub_meas N v).comp
      (measurable_id.sub measurable_const))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (atom_bounds N hu x).1 (atom_bounds N hv (x-z)).1)]
    exact mul_le_mul_of_nonneg_left (atom_bounds _ hv _).2 (atom_bounds _ hu _).1

lemma cross_meas_all {X : Type*} [MeasurableSpace X] {f g : X → ℝ} {z : X → Space N}
    (hf : Measurable f) (hg : Measurable g) (hz : Measurable z) :
    Measurable (fun t => cross N (f t) (g t) (z t)) := by
  have hm : Measurable (uncurry (fun t (x : Space N) =>
      unitBall N (f t) x * unitBall N (g t) (x - z t))) :=
    (atom_meas (hf.comp measurable_fst) measurable_snd).mul
      (atom_meas (hg.comp measurable_fst) (measurable_snd.sub (hz.comp measurable_fst)))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma cross_layer (h : Ladder A) (hN : 1 ≤ N) (z : Space N) :
    Integrable (fun p => cross N (A p.1) (A p.2) z) sqSeg ∧
      (∫ p, cross N (A p.1) (A p.2) z ∂sqSeg) = correlation (layer N A) z := by
  let F := fun (p : ℝ × ℝ) (x : Space N) =>
    unitBall N (A p.1) x * unitBall N (A p.2) (x-z)
  have hm : Measurable (uncurry F) :=
    (atom_meas (h.meas.comp (measurable_fst.comp measurable_fst)) measurable_snd).mul
      (atom_meas (h.meas.comp (measurable_snd.comp measurable_fst))
        (measurable_snd.sub measurable_const))
  have hn (p : ℝ × ℝ) (hp : p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1) (x : Space N) : 0 ≤ F p x :=
    mul_nonneg (atom_bounds _ (h.pos _ hp.1) _).1 (atom_bounds _ (h.pos _ hp.2) _).1
  have hp : ∀ᵐ p ∂sqSeg, Integrable (F p) volume ∧ (∀ᵐ x ∂volume, 0 ≤ F p x) ∧
      (∫ x, F p x) = cross N (A p.1) (A p.2) z := by
    filter_upwards [on_sq] with p hp
    exact ⟨cross_x_int hN (h.pos _ hp.1) (h.pos _ hp.2) z, .of_forall (hn p hp), rfl⟩
  have hx : ∀ᵐ x ∂volume, Integrable (fun p => F p x) sqSeg ∧
      (∀ᵐ p ∂sqSeg, 0 ≤ F p x) ∧ (∫ p, F p x ∂sqSeg) = layer N A x * layer N A (x-z) := by
    refine Eventually.of_forall fun x => ?_
    exact ⟨(h.point_int x).mul_prod (h.point_int (x-z)), on_sq.mono fun p hp => hn p hp x,
      integral_prod_mul (fun s => unitBall N (A s) x) (fun s => unitBall N (A s) (x-z))⟩
  obtain ⟨hi, he⟩ := nn_fubini hm hp hx
  have hj := hi.mpr (correlation_integrable (h.l2 hN) z)
  exact ⟨hj, he hj⟩

lemma min_layer (h : Ladder A) (hN : 1 ≤ N) :
    Integrable (fun p => min (A p.1) (A p.2)) sqSeg ∧
      (∫ p, min (A p.1) (A p.2) ∂sqSeg) = massL2 (layer N A) := by
  obtain ⟨hi,he⟩ := cross_layer h hN 0
  have eq : (fun p => cross N (A p.1) (A p.2) 0) =ᵐ[sqSeg]
      fun p => min (A p.1) (A p.2) :=
    on_sq.mono fun _ hp => cross_zero hN (h.pos _ hp.1) (h.pos _ hp.2)
  exact ⟨hi.congr eq, (integral_congr_ae eq).symm.trans (he.trans (correlation_zero _))⟩

end Height033.Energy

end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Energy
open Height033.Pair

variable {N : ℕ} {u v : ℝ} {A B : ℝ → ℝ}


def small (N : ℕ) (A : ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫ z, nearPair N (A p.1) (A p.2) z

def large (N : ℕ) (A : ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫ z, farPair N (A p.1) (A p.2) z

def net (N : ℕ) (A : ℝ → ℝ) (p : ℝ × ℝ) := bal N (A p.1) (A p.2)

lemma small_meas (h : Ladder A) (N : ℕ) :
    Measurable (uncurry (fun (p : ℝ × ℝ) => nearPair N (A p.1) (A p.2))) := by
  have hf : Measurable (fun w : (ℝ × ℝ) × Space N => A w.1.1) :=
    h.meas.comp (measurable_fst.comp measurable_fst)
  have hg : Measurable (fun w : (ℝ × ℝ) × Space N => A w.1.2) :=
    h.meas.comp (measurable_snd.comp measurable_fst)
  have hk : Measurable (criticalNearKernel N 0) :=
    (measurable_norm.pow_const _).indicator measurableSet_ball
  exact (hk.comp measurable_snd).mul ((hf.min hg).sub (cross_meas_all hf hg measurable_snd))

lemma near_nonneg (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) (z : Space N) :
    0 ≤ nearPair N u v z := by
  have hle : cross N u v z ≤ min u v := by
    refine le_min (cross_bounds hN hu hv z).2 ?_
    rw [cross_comm]
    exact (cross_bounds hN hv hu z).2
  exact mul_nonneg (indicator_nonneg (fun x _ => Real.rpow_nonneg (norm_nonneg x) _) z)
    (sub_nonneg.mpr hle)

lemma far_nonneg (hN : 1 ≤ N) (hu : 0 < u) (hv : 0 < v) (z : Space N) :
    0 ≤ farPair N u v z :=
  mul_nonneg (criticalFarKernel_nonneg N 0 z) (cross_bounds hN hu hv z).1

lemma small_spec (h : Ladder A) (hN : 1 ≤ N) :
    (Integrable (small N A) sqSeg ↔ FiniteNearForm (layer N A)) ∧
    (Integrable (small N A) sqSeg →
      (∫ p, small N A p ∂sqSeg) = nearTranslationIntegral 0 (layer N A) / 2) := by
  let F := fun (p : ℝ × ℝ) => nearPair N (A p.1) (A p.2)
  have hp : ∀ᵐ p ∂sqSeg, Integrable (F p) volume ∧ (∀ᵐ z ∂volume, 0 ≤ F p z) ∧
      (∫ z, F p z) = small N A p := by
    filter_upwards [on_sq] with p hp
    exact ⟨nearPair_int hN (h.pos _ hp.1) (h.pos _ hp.2),
      .of_forall (near_nonneg hN (h.pos _ hp.1) (h.pos _ hp.2)), rfl⟩
  have hz : ∀ᵐ z ∂volume, Integrable (fun p => F p z) sqSeg ∧
      (∀ᵐ p ∂sqSeg, 0 ≤ F p z) ∧
      (∫ p, F p z ∂sqSeg) = nearIntegrand (layer N A) z / 2 := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨hi,he⟩ := cross_layer h hN z
    obtain ⟨hj,hf⟩ := min_layer h hN
    refine ⟨(hj.sub hi).const_mul _, on_sq.mono fun _ hp =>
      near_nonneg hN (h.pos _ hp.1) (h.pos _ hp.2) z, ?_⟩
    unfold F nearPair nearIntegrand
    rw [integral_const_mul, integral_sub hj hi, he, hf, translationError_eq (h.l2 hN)]
    ring
  obtain ⟨hi,he⟩ := nn_fubini (small_meas h N) hp hz
  refine ⟨⟨fun h' => ?_,fun h' => hi.mpr (h'.div_const _)⟩,fun h' => ?_⟩
  · have hw := (hi.mp h').mul_const 2
    simp only [div_mul_cancel₀ _ (two_ne_zero' ℝ)] at hw
    exact hw
  · rw [he h', integral_div]
    rfl

lemma large_spec (h : Ladder A) (hN : 1 ≤ N) :
    Integrable (large N A) sqSeg ∧
      (∫ p, large N A p ∂sqSeg) = farCorrelationIntegral 0 (layer N A) := by
  let F := fun (p : ℝ × ℝ) => farPair N (A p.1) (A p.2)
  have hm : Measurable (uncurry F) :=
    ((criticalFarKernel_measurable N 0).comp measurable_snd).mul
      (cross_meas_all (h.meas.comp (measurable_fst.comp measurable_fst))
        (h.meas.comp (measurable_snd.comp measurable_fst)) measurable_snd)
  have hp : ∀ᵐ p ∂sqSeg, Integrable (F p) volume ∧ (∀ᵐ z ∂volume, 0 ≤ F p z) ∧
      (∫ z, F p z) = large N A p := by
    filter_upwards [on_sq] with p hp
    exact ⟨farPair_int hN (h.pos _ hp.1) (h.pos _ hp.2),
      .of_forall (far_nonneg hN (h.pos _ hp.1) (h.pos _ hp.2)), rfl⟩
  have hz : ∀ᵐ z ∂volume, Integrable (fun p => F p z) sqSeg ∧
      (∀ᵐ p ∂sqSeg, 0 ≤ F p z) ∧
      (∫ p, F p z ∂sqSeg) = criticalFarKernel N 0 z * correlation (layer N A) z := by
    refine Eventually.of_forall fun z => ?_
    obtain ⟨hi,he⟩ := cross_layer h hN z
    refine ⟨hi.const_mul _, on_sq.mono fun _ hp =>
      far_nonneg hN (h.pos _ hp.1) (h.pos _ hp.2) z, ?_⟩
    unfold F farPair
    rw [integral_const_mul, he]
  obtain ⟨hi, he⟩ := nn_fubini hm hp hz
  have hj := hi.mpr (weighted_correlation_integrable (pairIntegrable_L1_bounded
    (h.mass hN).1 (criticalFarKernel_measurable N 0) zero_le_one
    (criticalFarKernel_zero_abs_le_one N)))
  exact ⟨hj, he hj⟩

lemma net_spec (h : Ladder A) (hN : 1 ≤ N) (ha : FiniteNearForm (layer N A)) :
    Integrable (net N A) sqSeg ∧
      criticalForm (layer N A) = firstCoefficient N * massL2 (layer N A) +
        (∫ p, net N A p ∂sqSeg) / sphereCoefficient N := by
  obtain ⟨hi,he⟩ := large_spec h hN
  obtain ⟨hj,hf⟩ := small_spec h hN
  have hk := hj.mpr ha
  refine ⟨hi.sub hk, ?_⟩
  rw [show net N A = fun p => large N A p - small N A p from rfl, integral_sub hi hk,
    he, hf hk, criticalForm]
  ring

end Height033.Energy

end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal
namespace Height033.Energy
open Height033.Pair

variable {N : ℕ} {u v : ℝ} {A B : ℝ → ℝ}


lemma bal_comm (N : ℕ) (u v : ℝ) : bal N u v = bal N v u := by
  have h₁ : farPair N u v = farPair N v u := by
    funext z
    rw [farPair, farPair, cross_comm]
  have h₂ : nearPair N u v = nearPair N v u := by
    funext z
    rw [nearPair, nearPair, min_comm, cross_comm]
  rw [bal, bal, h₁, h₂]

lemma net_mid (h : Ladder A) (g : Ladder B) (hN : 1 ≤ N) :
    ∀ᵐ p ∂sqSeg, (net N A p + net N B p)/2 ≤ net N (blend A B) p := by
  filter_upwards [on_sq] with p hp
  unfold net blend
  rcases le_total p.1 p.2 with hst | hts
  · exact bal_concave hN (h.pos _ hp.1) (g.pos _ hp.1) (h.mono hp.1 hp.2 hst)
      (g.mono hp.1 hp.2 hst)
  · rw [bal_comm N (A p.1), bal_comm N (B p.1), bal_comm N ((A p.1+B p.1)/2)]
    exact bal_concave hN (h.pos _ hp.2) (g.pos _ hp.2) (h.mono hp.2 hp.1 hts)
      (g.mono hp.2 hp.1 hts)

lemma finite_mid (h : Ladder A) (g : Ladder B) (hN : 1 ≤ N)
    (ha : FiniteNearForm (layer N A)) (hb : FiniteNearForm (layer N B)) :
    FiniteNearForm (layer N (blend A B)) := by
  have hm := h.mid g
  have hi := (net_spec h hN ha).1
  have hj := (net_spec g hN hb).1
  have hk := (large_spec hm hN).1
  apply (small_spec hm hN).1.mp
  refine (hk.sub ((hi.add hj).div_const 2)).mono'
    (small_meas hm N).stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [on_sq,net_mid h g hN] with p hp hle
  have hn : 0 ≤ small N (blend A B) p :=
    integral_nonneg (near_nonneg hN (hm.pos _ hp.1) (hm.pos _ hp.2))
  rw [Real.norm_of_nonneg hn]
  change _ ≤ large N (blend A B) p - (net N A p + net N B p)/2
  exact le_sub_comm.mpr hle

end Height033.Energy

namespace Height033

open Energy

theorem Ladder.energy_mid {A B : ℝ → ℝ} {N : ℕ}
    (h : Ladder A) (g : Ladder B) (hN : 1 ≤ N)
    (ha : FiniteNearForm (layer N A)) (hb : FiniteNearForm (layer N B)) :
    FiniteNearForm (layer N (blend A B)) ∧
      (criticalForm (layer N A) + criticalForm (layer N B))/2 ≤
        criticalForm (layer N (blend A B)) := by
  have hm := finite_mid h g hN ha hb
  refine ⟨hm,?_⟩
  obtain ⟨hi,he⟩ := net_spec h hN ha
  obtain ⟨hj,hf⟩ := net_spec g hN hb
  obtain ⟨hk,hk'⟩ := net_spec (h.mid g) hN hm
  have hle := integral_mono_ae ((hi.add hj).div_const 2) hk (net_mid h g hN)
  simp only [integral_div, Pi.add_apply, integral_add hi hj] at hle
  rw [he, hf, hk', h.quadratic_mid g hN]
  have hs := div_le_div_of_nonneg_right hle (sphereCoefficient_pos hN).le
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

end Height033

end
end

section
noncomputable section
open MeasureTheory Metric Set Function Filter Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open scoped ENNReal

namespace Height041

theorem entropy_mid_gap {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ((a-c)^2)/(8*(a+c)) ≤
      (a*log a + c*log c)/2 - ((a+c)/2)*log ((a+c)/2) := by
  let s := a+c
  have hs : 0 < s := add_pos ha hc
  let D := Ioo (0:ℝ) s
  let F := fun x : ℝ => x*log x - x^2/(2*s)
  let G := fun x : ℝ => log x + 1 - x/s
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    have ha' : HasDerivAt (fun y : ℝ => y*log y) (log x + 1) x := by
      convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne') using 1
      all_goals first | rfl | simp [id, hx.ne']
    have hb' : HasDerivAt (fun y : ℝ => y^2/(2*s)) (x/s) x := by
      convert ((hasDerivAt_id x).pow 2).div_const (2*s) using 1
      all_goals first | rfl | (change x/s = (2:ℝ)*x^1*1/(2*s); rw [pow_one]; field_simp)
    exact ha'.sub hb'
  have hG (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv F) (x⁻¹ - s⁻¹) x := by
    have hh := ((Real.hasDerivAt_log hx.ne').add_const 1).sub ((hasDerivAt_id x).div_const s)
    have hbase : HasDerivAt G (x⁻¹ - s⁻¹) x := by
      change HasDerivAt ((fun y : ℝ => log y + 1) - (fun y : ℝ => y/s)) (x⁻¹ - s⁻¹) x
      simpa only [one_div, id_eq] using hh
    apply hbase.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0:ℝ) from hx)] with y hy
    exact (hF y (mem_Ioi.mp hy)).deriv
  have hconv : ConvexOn ℝ D F := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
      (fun x hx => (hF x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => (hG x hx.1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change 0 ≤ deriv (deriv F) x
    rw [(hG x hx.1).deriv]
    exact sub_nonneg.mpr (inv_anti₀ hx.1 hx.2.le)
  have h₁ : a ∈ D := ⟨ha,by dsimp [s]; linarith⟩
  have h₂ : c ∈ D := ⟨hc,by dsimp [s]; linarith⟩
  have hbound := hconv.2 h₁ h₂
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*a+1/2*c=(a+c)/2 by ring, F] at hbound
  have hquad : (a^2/(2*s)+c^2/(2*s))/2 - ((a+c)/2)^2/(2*s) = (a-c)^2/(8*(a+c)) := by
    dsimp [s]
    field_simp [hs.ne']
    ring
  rw [← hquad]
  linarith only [hbound]

open Height033.Pair

theorem value_mid_gap (N : ℕ) {a b c d t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (value N t a b + value N t c d)/2 + deg N * ((a-c)^2/(8*(a+c))) ≤
      value N t ((a+c)/2) ((b+d)/2) := by
  have ha' : 0 < (a+c)/2 := by positivity
  have hb' : (a+c)/2 ≤ (b+d)/2 := by linarith
  rw [value_eq N ht ht' ha hb, value_eq N ht ht' hc hd, value_eq N ht ht' ha' hb']
  have h := mul_le_mul_of_nonneg_left (entropy_mid_gap ha hc) (deg_nonneg N)
  linarith only [h, perspective (deg_nonneg N) ht ht' ha hc hb hd]

theorem bal_mid_gap (N : ℕ) (hN : 1 ≤ N) {a b c d : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : a ≤ b) (hd : c ≤ d) :
    (Height033.bal N a b + Height033.bal N c d)/2 +
      (sphereCoefficient N / 2) * deg N * ((a-c)^2/(8*(a+c))) ≤
      Height033.bal N ((a+c)/2) ((b+d)/2) := by
  let S := Metric.ball (0:Space N) 1
  let C := sphereCoefficient N / (2 * unitVolume N)
  let L := deg N * ((a-c)^2/(8*(a+c)))
  have ha' : 0 < (a+c)/2 := by positivity
  have hb' : (a+c)/2 ≤ (b+d)/2 := by linarith
  obtain ⟨hi, he⟩ := scaled_spec (N := N) hN ha hb
  obtain ⟨hj, hf⟩ := scaled_spec (N := N) hN hc hd
  obtain ⟨hk, hg⟩ := scaled_spec (N := N) hN ha' hb'
  have hcc : 0 ≤ C := div_nonneg (sphereCoefficient_pos hN).le (by positivity [unitVolume_pos N])
  have hconst : IntegrableOn (fun _ : Space N => C*L) S volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hp (x : Space N) (hx : x ∈ S) :
      (scaled a b x + scaled c d x)/2 + C*L ≤
        scaled ((a+c)/2) ((b+d)/2) x := by
    have ht : ‖x‖^2 < 1 := by
      have hx' : ‖x‖ < 1 := by simpa [S,mem_ball,dist_zero_right] using hx
      exact pow_lt_one₀ (norm_nonneg _) hx' (by decide)
    have hbd : 0 < (b+d)/2 := by linarith
    rw [scaled_eq hN (ha.trans_le hb), scaled_eq hN (hc.trans_le hd), scaled_eq hN hbd]
    have hh := mul_le_mul_of_nonneg_left (value_mid_gap N (sq_nonneg _) ht ha hc hb hd) hcc
    change C*((value N (‖x‖^2) a b + value N (‖x‖^2) c d)/2 + L) ≤ _ at hh
    dsimp only [C] at hh ⊢
    nlinarith only [hh]
  have hI := integral_mono_ae (((hi.add hj).div_const (2:ℝ)).add hconst) hk
    ((ae_restrict_mem measurableSet_ball).mono hp)
  have hsplit : (∫ x in S, (scaled a b x + scaled c d x) / 2 + C*L) =
      (∫ x in S, (scaled a b x + scaled c d x) / 2) + (∫ _ : Space N in S, C*L) :=
    integral_add ((hi.add hj).div_const (2:ℝ)) hconst
  have hsplit' : (∫ x in S, scaled a b x + scaled c d x) =
      (∫ x in S, scaled a b x) + (∫ x in S, scaled c d x) :=
    integral_add hi hj
  simp only [Pi.add_apply] at hI
  rw [hsplit, integral_div, hsplit'] at hI
  have hconstEq : (∫ _ : Space N in S, C*L) = sphereCoefficient N / 2 * L := by
    rw [setIntegral_const, smul_eq_mul]
    change unitVolume N * (C*L) = _
    dsimp [C]
    field_simp [(unitVolume_pos N).ne']
  rw [hconstEq, ← he, ← hf, ← hg] at hI
  simpa [L, mul_assoc] using hI

end Height041
end
end

end Tf45Prior041

-- Adapted from lean/Conjectures/Tfc/Tf041/Interaction.lean by @kamyururi (bc30d7a98, Apache-2.0).
-- Relocated the module and namespace to keep the proof package self-contained.
