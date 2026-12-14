import Conjectures.Tfc.Tf128.VelocitySource
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace TfcTf128Aux

def cK3 : ℝ :=
  Real.Gamma ((((3 : ℕ) : ℝ) - (1 : ℝ)) / 2) /
    (Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (1 : ℝ) * Real.Gamma ((1 : ℝ) / 2))

lemma cK3_pos : 0 < cK3 := by
  unfold cK3
  have h1 : 0 < Real.Gamma ((((3 : ℕ) : ℝ) - (1 : ℝ)) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma ((1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < Real.pi ^ (((3 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : 0 < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

def K3 (z : X3) : ℝ :=
  if z = 0 then 0 else cK3 * ‖z‖ ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))

def pot3 (p : ℝ) (u : X3 → ℝ) (x : X3) : ℝ :=
  ∫ y : X3, K3 (x - y) * |u y| ^ p

lemma K3_nonneg (z : X3) : 0 ≤ K3 z := by
  unfold K3
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg cK3_pos.le (Real.rpow_nonneg (norm_nonneg z) _)

lemma K3_eq_inv_sq {z : X3} (hz : z ≠ 0) : K3 z = cK3 * (‖z‖ ^ (2 : ℕ))⁻¹ := by
  unfold K3
  simp only [hz, ↓reduceIte]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [show (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_natCast]

lemma memLp2_integrable_sq {v : X3 → ℝ} (hv2 : MemLp v 2 volume) :
    Integrable (fun x : X3 => (v x) ^ (2 : ℕ)) volume := by
  simpa [Real.norm_eq_abs, sq_abs] using hv2.integrable_sq

lemma measurable_K3 : Measurable K3 := by
  have h1 : Measurable (fun z : X3 => cK3 * ‖z‖ ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))) :=
    (continuous_norm.measurable.pow_const _).const_mul cK3
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const h1

lemma young_four_three_halves {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * y ^ ((3 : ℝ) / 2) ≤ a ^ (4 : ℕ) / 4 + (3 / 4 : ℝ) * y ^ (2 : ℕ) := by
  let t : ℝ := Real.sqrt y
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg y
  have ht2 : t ^ (2 : ℕ) = y := Real.sq_sqrt hy
  have ht4 : t ^ (4 : ℕ) = y ^ (2 : ℕ) := by
    calc t ^ (4 : ℕ) = (t ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = y ^ (2 : ℕ) := by rw [ht2]
  have ht3 : y ^ ((3 : ℝ) / 2) = t ^ (3 : ℕ) := by
    rw [show t = y ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow y, ← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  rw [ht3, ← ht4]
  have hpoly : (a - t) ^ (2 : ℕ) * (a ^ (2 : ℕ) + 2 * a * t + 3 * t ^ (2 : ℕ)) ≥ 0 :=
    mul_nonneg (sq_nonneg (a - t)) (by nlinarith [sq_nonneg a, sq_nonneg t, mul_nonneg ha ht_nn])
  linarith

lemma integrableOn_K3_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn K3 (Metric.ball (0 : X3) R) volume ∧
    ∫ z in Metric.ball (0 : X3) R, K3 z = cK3 * c3Const * R := by
  let fR : ℝ → ℝ := fun r => if r = 0 then 0 else cK3 * r ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))
  have hK3_eq : (fun z : X3 => K3 z) = fun z => fR ‖z‖ := by
    ext z; simp only [K3, fR, norm_eq_zero]
  have hdim : Module.finrank ℝ X3 = 3 := finrank_euclideanSpace_fin
  have hrad_eq : Set.EqOn (fun r : ℝ => r ^ (2 : ℕ) • fR r) (fun _ => cK3) (Set.Ioo (0 : ℝ) R) := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    simp only [fR, hr0, ↓reduceIte, smul_eq_mul]
    rw [show (1 : ℝ) - ((3 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.1.le,
      Real.rpow_natCast]
    have hsq : r ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hr0
    field_simp [hsq]
  have hint_rad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ X3 - 1) • fR r) (Set.Ioo (0 : ℝ) R) volume := by
    rw [hdim]
    exact (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)).congr_fun
      hrad_eq.symm measurableSet_Ioo
  have hint_ball : IntegrableOn K3 (Metric.ball (0 : X3) R) volume := by
    change IntegrableOn (fun z : X3 => K3 z) (Metric.ball (0 : X3) R) volume
    rw [hK3_eq]
    exact (integrableOn_fun_norm_addHaar (μ := (volume : Measure X3)) (f := fR) (r := R)).mpr hint_rad
  refine ⟨hint_ball, ?_⟩
  let gR : ℝ → ℝ := (Set.Iio R).indicator fR
  have hcut : ∫ z in Metric.ball (0 : X3) R, K3 z = ∫ z : X3, gR ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; ext z
    by_cases hz : z ∈ Metric.ball (0 : X3) R
    · have hz' : ‖z‖ ∈ Set.Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_mem hz]
      dsimp only [gR]
      rw [Set.indicator_of_mem hz']
      exact congr_fun hK3_eq z
    · have hz' : ‖z‖ ∉ Set.Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hz]
      dsimp only [gR]
      rw [Set.indicator_of_notMem hz']
  rw [hcut]
  have hpolar := integral_fun_norm_addHaar (μ := (volume : Measure X3)) gR
  rw [hdim] at hpolar
  rw [hpolar]
  have hIoi : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) • gR r = cK3 * R := by
    have hcut1 : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) • gR r =
        ∫ r in Set.Ioo (0 : ℝ) R, cK3 := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr0 : 0 < r
      · by_cases hr1 : r < R
        · have hmem : r ∈ Set.Ioo (0 : ℝ) R := ⟨hr0, hr1⟩
          rw [Set.indicator_of_mem hr0, Set.indicator_of_mem hmem]
          dsimp only [gR]
          rw [Set.indicator_of_mem hr1]
          exact hrad_eq hmem
        · have hnmem : r ∉ Set.Ioo (0 : ℝ) R := fun h => hr1 h.2
          rw [Set.indicator_of_mem hr0, Set.indicator_of_notMem hnmem]
          dsimp only [gR]
          rw [Set.indicator_of_notMem hr1, smul_zero]
      · have hnmem : r ∉ Set.Ioo (0 : ℝ) R := fun h => hr0 h.1
        rw [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hnmem]
    rw [hcut1, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  simp only [show (3 : ℕ) - 1 = 2 by rfl]
  rw [hIoi]
  dsimp only [c3Const]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

lemma integrable_inv_one_add_norm_pow8 :
    Integrable (fun y : X3 => ((1 + ‖y‖) ^ (8 : ℕ))⁻¹) volume := by
  let f : ℝ → ℝ := fun r => ((1 + r) ^ (8 : ℕ))⁻¹
  change Integrable (fun y : X3 => f ‖y‖) volume
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure X3))]
  have hdim : Module.finrank ℝ X3 = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  have hint6 : IntegrableOn (fun u : ℝ => u ^ (-(6 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hint_shift : IntegrableOn (fun r : ℝ => (1 + r) ^ (-(6 : ℝ))) (Set.Ioi (0 : ℝ)) volume := by
    have h1 := (hint6.integrable_indicator measurableSet_Ioi).comp_add_left (1 : ℝ)
    have hpre : (fun r : ℝ => (Set.Ioi (1 : ℝ)).indicator (fun u => u ^ (-(6 : ℝ))) (1 + r)) =
        (Set.Ioi (0 : ℝ)).indicator (fun r => (1 + r) ^ (-(6 : ℝ))) := by
      ext r
      by_cases hr : 0 < r
      · have hr' : (1 : ℝ) < 1 + r := by linarith
        rw [Set.indicator_of_mem hr', Set.indicator_of_mem hr]
      · have hr' : ¬ (1 : ℝ) < 1 + r := by linarith
        rw [Set.indicator_of_notMem hr', Set.indicator_of_notMem hr]
    rw [hpre, integrable_indicator_iff measurableSet_Ioi] at h1
    exact h1
  refine hint_shift.mono' ?_ ?_
  · have hm : Measurable (fun r : ℝ => r ^ (2 : ℕ) * ((1 + r) ^ (8 : ℕ))⁻¹) :=
      (measurable_id.pow_const 2).mul (((measurable_const.add measurable_id).pow_const 8).inv)
    simpa [f, smul_eq_mul] using hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hpos : 0 < 1 + r := by linarith
    dsimp only [f]
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    rw [show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
    have hle : r ^ (2 : ℕ) ≤ (1 + r) ^ (2 : ℕ) := by nlinarith
    have hpow : (1 + r) ^ (8 : ℕ) = (1 + r) ^ (2 : ℕ) * (1 + r) ^ (6 : ℕ) := by ring
    rw [hpow, mul_inv]
    have hinv_nn : 0 ≤ ((1 + r) ^ (6 : ℕ))⁻¹ := by positivity
    have h1 : r ^ (2 : ℕ) * ((1 + r) ^ (2 : ℕ))⁻¹ ≤ 1 := by
      have hne : (1 + r) ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 hpos.ne'
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact hle
    calc r ^ (2 : ℕ) * (((1 + r) ^ (2 : ℕ))⁻¹ * ((1 + r) ^ (6 : ℕ))⁻¹)
        = (r ^ (2 : ℕ) * ((1 + r) ^ (2 : ℕ))⁻¹) * ((1 + r) ^ (6 : ℕ))⁻¹ := by ring
      _ ≤ 1 * ((1 + r) ^ (6 : ℕ))⁻¹ := mul_le_mul_of_nonneg_right h1 hinv_nn
      _ = ((1 + r) ^ (6 : ℕ))⁻¹ := one_mul _

lemma integrableOn_K3_pow4_compl_ball {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : X3 => K3 z ^ (4 : ℕ)) (Metric.ball (0 : X3) R)ᶜ volume ∧
    ∫ z in (Metric.ball (0 : X3) R)ᶜ, K3 z ^ (4 : ℕ) =
      cK3 ^ (4 : ℕ) * c3Const * (R ^ (-(5 : ℝ)) / 5) := by
  let f : ℝ → ℝ := (Set.Ici R).indicator (fun r => (cK3 * r ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))) ^ (4 : ℕ))
  have hind_eq : (Metric.ball (0 : X3) R)ᶜ.indicator (fun z : X3 => K3 z ^ (4 : ℕ)) =
      fun z => f ‖z‖ := by
    ext z
    by_cases hz : z ∈ (Metric.ball (0 : X3) R)ᶜ
    · have hzR : R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzR; linarith
      rw [Set.indicator_of_mem hz]
      dsimp only [f]
      rw [Set.indicator_of_mem (show ‖z‖ ∈ Set.Ici R from hzR), K3]
      simp only [hz0, ↓reduceIte]
    · have hzR : ¬ R ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hz]
      dsimp only [f]
      rw [Set.indicator_of_notMem (show ‖z‖ ∉ Set.Ici R from hzR)]
  have hdim : Module.finrank ℝ X3 = 3 := finrank_euclideanSpace_fin
  have hrad_eq : Set.EqOn (fun r : ℝ => r ^ (2 : ℕ) • f r)
      ((Set.Ici R).indicator (fun r => cK3 ^ (4 : ℕ) * r ^ (-(6 : ℝ)))) (Set.Ioi (0 : ℝ)) := by
    intro r hr
    by_cases hRle : R ≤ r
    · have hmem : r ∈ Set.Ici R := hRle
      dsimp only [f]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, smul_eq_mul, mul_pow]
      have hpos : 0 < r := hr
      have hp : (r ^ ((1 : ℝ) - ((3 : ℕ) : ℝ))) ^ (4 : ℕ) = r ^ (-(8 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        norm_num
      rw [hp]
      calc r ^ (2 : ℕ) * (cK3 ^ (4 : ℕ) * r ^ (-(8 : ℝ)))
          = cK3 ^ (4 : ℕ) * (r ^ ((2 : ℕ) : ℝ) * r ^ (-(8 : ℝ))) := by rw [Real.rpow_natCast]; ring
        _ = cK3 ^ (4 : ℕ) * r ^ (-(6 : ℝ)) := by rw [← Real.rpow_add hpos]; norm_num
    · have hnmem : r ∉ Set.Ici R := hRle
      dsimp only [f]
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem, smul_zero]
  have hint_Ioi6 : IntegrableOn (fun r : ℝ => cK3 ^ (4 : ℕ) * r ^ (-(6 : ℝ))) (Set.Ioi R) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hR).const_mul (cK3 ^ (4 : ℕ))
  have hint_Ici6 : IntegrableOn (fun r : ℝ => cK3 ^ (4 : ℕ) * r ^ (-(6 : ℝ))) (Set.Ici R) volume :=
    hint_Ioi6.congr_set_ae Ioi_ae_eq_Ici.symm
  have hsub : Set.Ici R ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hR hr
  have hint_ind : IntegrableOn
      ((Set.Ici R).indicator (fun r => cK3 ^ (4 : ℕ) * r ^ (-(6 : ℝ)))) (Set.Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_left.mpr hsub]
    exact hint_Ici6
  have hint_rad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ X3 - 1) • f r) (Set.Ioi (0 : ℝ)) volume := by
    rw [hdim]
    exact hint_ind.congr_fun hrad_eq.symm measurableSet_Ioi
  have hint_compl : IntegrableOn (fun z : X3 => K3 z ^ (4 : ℕ)) (Metric.ball (0 : X3) R)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl, hind_eq]
    exact (integrable_fun_norm_addHaar (μ := (volume : Measure X3)) (f := f)).mpr hint_rad
  refine ⟨hint_compl, ?_⟩
  rw [← integral_indicator measurableSet_ball.compl, hind_eq]
  have hpolar := integral_fun_norm_addHaar (μ := (volume : Measure X3)) f
  rw [hdim] at hpolar
  rw [hpolar]
  have hval : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) • f r = cK3 ^ (4 : ℕ) * (R ^ (-(5 : ℝ)) / 5) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrad_eq, setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_self_of_subset_right hsub, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
    congr 1
    have : -(6 : ℝ) + 1 = -(5 : ℝ) := by norm_num
    rw [this]
    ring
  simp only [show (3 : ℕ) - 1 = 2 by rfl]
  rw [hval]
  dsimp only [c3Const]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

lemma radial_antitone_bound {v : X3 → ℝ} {g : ℝ → ℝ}
    (hv2 : MemLp v 2 volume) (hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)))
    (hg_nn : ∀ r > 0, 0 ≤ g r) (hvg : ∀ x : X3, x ≠ 0 → v x = g ‖x‖) :
    ∃ C_rad : ℝ, 0 < C_rad ∧ ∀ r > 0, g r ≤ C_rad * r ^ (-(3 / 2 : ℝ)) := by
  have hint2 : Integrable (fun x : X3 => (v x) ^ (2 : ℕ)) volume := memLp2_integrable_sq hv2
  have hvol1_pos : 0 < volume.real (Metric.ball (0 : X3) 1) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let A : ℝ := ∫ x : X3, (v x) ^ (2 : ℕ)
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg (v x)
  let C_rad : ℝ := Real.sqrt (A / volume.real (Metric.ball (0 : X3) 1)) + 1
  refine ⟨C_rad, by positivity, fun r hr => ?_⟩
  have hvolr : volume.real (Metric.ball (0 : X3) r) = r ^ (3 : ℕ) * volume.real (Metric.ball (0 : X3) 1) := by
    have h := Measure.addHaar_ball (μ := (volume : Measure X3)) (x := (0 : X3)) hr.le
    have hdim : Module.finrank ℝ X3 = 3 := finrank_euclideanSpace_fin
    rw [hdim] at h
    rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 3), Measure.real]
  have hle_int : g r ^ (2 : ℕ) * volume.real (Metric.ball (0 : X3) r) ≤ A := by
    have hconst : g r ^ (2 : ℕ) * volume.real (Metric.ball (0 : X3) r) =
        ∫ _x in Metric.ball (0 : X3) r, g r ^ (2 : ℕ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    have hle1 : ∫ _x in Metric.ball (0 : X3) r, g r ^ (2 : ℕ) ≤
        ∫ x in Metric.ball (0 : X3) r, (v x) ^ (2 : ℕ) := by
      refine setIntegral_mono_ae_restrict
        (integrableOn_const (hs := measure_ball_lt_top.ne)) hint2.integrableOn ?_
      have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simp only [not_not]
        exact measure_singleton (0 : X3)
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne0] with x hx hx0
      have hxnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxnorm_lt : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      rw [hvg x hx0]
      have hgle : g r ≤ g ‖x‖ := hg_anti hxnorm_pos hr hxnorm_lt.le
      nlinarith [hg_nn r hr]
    exact le_trans hle1 (setIntegral_le_integral hint2 (ae_of_all _ fun x => sq_nonneg (v x)))
  rw [hvolr] at hle_int
  have hr3_pos : 0 < r ^ (3 : ℕ) := pow_pos hr 3
  have hsq_le : g r ^ (2 : ℕ) ≤ (A / volume.real (Metric.ball (0 : X3) 1)) * (r ^ (3 : ℕ))⁻¹ := by
    have hprod_pos : 0 < r ^ (3 : ℕ) * volume.real (Metric.ball (0 : X3) 1) := mul_pos hr3_pos hvol1_pos
    have heq : (A / volume.real (Metric.ball (0 : X3) 1)) * (r ^ (3 : ℕ))⁻¹ =
        A / (r ^ (3 : ℕ) * volume.real (Metric.ball (0 : X3) 1)) := by
      field_simp [hvol1_pos.ne', hr3_pos.ne']
    rw [heq]
    exact (le_div_iff₀ hprod_pos).mpr hle_int
  have hgr_le : g r ≤ Real.sqrt (A / volume.real (Metric.ball (0 : X3) 1)) * r ^ (-(3 / 2 : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (hg_nn r hr), Real.sqrt_mul (div_nonneg hA_nn hvol1_pos.le)] at h1
    have h2 : Real.sqrt (r ^ (3 : ℕ))⁻¹ = r ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
      norm_num
    rwa [h2] at h1
  have hrpow_nn : 0 ≤ r ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hr.le _
  calc g r ≤ Real.sqrt (A / volume.real (Metric.ball (0 : X3) 1)) * r ^ (-(3 / 2 : ℝ)) := hgr_le
    _ ≤ C_rad * r ^ (-(3 / 2 : ℝ)) := by
        dsimp only [C_rad]
        nlinarith

lemma pot3_integrable_of_radial {v : X3 → ℝ} {g : ℝ → ℝ}
    (hv2 : MemLp v 2 volume) (hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)))
    (hg_nn : ∀ r > 0, 0 ≤ g r) (hvg : ∀ x : X3, x ≠ 0 → v x = g ‖x‖)
    {x : X3} (hx : x ≠ 0) :
    Integrable (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) volume := by
  have hint2 : Integrable (fun y : X3 => (v y) ^ (2 : ℕ)) volume := memLp2_integrable_sq hv2
  have hmeas : AEStronglyMeasurable (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) volume := by
    have hm1 : Measurable (fun y : X3 => K3 (x - y)) :=
      measurable_K3.comp (measurable_const.sub measurable_id)
    have hm2 : AEStronglyMeasurable (fun y : X3 => |v y| ^ ((3 : ℝ) / 2)) volume :=
      (hv2.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
    exact hm1.aestronglyMeasurable.mul hm2
  let r : ℝ := ‖x‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hx)
  -- Near x: y ∈ ball x r ⇒ ‖y‖ ≥ r > 0 ⇒ |v y| ≤ g r
  have hint_near : IntegrableOn (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2))
      (Metric.ball x r) volume := by
    have hK_near : IntegrableOn (fun y : X3 => K3 (x - y)) (Metric.ball x r) volume := by
      have h0 := (integrableOn_K3_ball hr).1.integrable_indicator measurableSet_ball
      have h1 := h0.comp_sub_left x
      have hpre : (fun y : X3 => (Metric.ball (0 : X3) r).indicator K3 (x - y)) =
          (Metric.ball x r).indicator (fun y => K3 (x - y)) := by
        ext y
        have hiff : x - y ∈ Metric.ball (0 : X3) r ↔ y ∈ Metric.ball x r := by
          simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        by_cases hy : y ∈ Metric.ball x r
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
      rw [hpre, integrable_indicator_iff measurableSet_ball] at h1
      exact h1
    refine (hK_near.mul_const (g r ^ ((3 : ℝ) / 2))).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hdist : ‖x - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have hynorm : r < ‖y‖ := by
      have htri := norm_sub_le ‖x‖ ‖y‖
      have hrev : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      dsimp only [r] at *; linarith
    have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hynorm; linarith
    have hvy : |v y| ≤ g r := by
      rw [hvg y hy0, abs_of_nonneg (hg_nn ‖y‖ (lt_trans hr hynorm))]
      exact hg_anti hr (lt_trans hr hynorm) hynorm.le
    rw [Real.norm_of_nonneg (mul_nonneg (K3_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hvy (by norm_num)) (K3_nonneg _)
  -- Far from x: y ∈ (ball x r)ᶜ ⇒ Young gives K3(x - y)^4 / 4 + (3/4) * (v y)^2
  have hint_far : IntegrableOn (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2))
      (Metric.ball x r)ᶜ volume := by
    have hK4_far : IntegrableOn (fun y : X3 => K3 (x - y) ^ (4 : ℕ)) (Metric.ball x r)ᶜ volume := by
      have h0 := (integrableOn_K3_pow4_compl_ball hr).1.integrable_indicator measurableSet_ball.compl
      have h1 := h0.comp_sub_left x
      have hpre : (fun y : X3 => (Metric.ball (0 : X3) r)ᶜ.indicator (fun z => K3 z ^ (4 : ℕ)) (x - y)) =
          (Metric.ball x r)ᶜ.indicator (fun y => K3 (x - y) ^ (4 : ℕ)) := by
        ext y
        have hiff : x - y ∈ (Metric.ball (0 : X3) r)ᶜ ↔ y ∈ (Metric.ball x r)ᶜ := by
          simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        by_cases hy : y ∈ (Metric.ball x r)ᶜ
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
      rw [hpre, integrable_indicator_iff measurableSet_ball.compl] at h1
      exact h1
    have hdom : IntegrableOn (fun y : X3 => K3 (x - y) ^ (4 : ℕ) / 4 + (3 / 4 : ℝ) * (v y) ^ (2 : ℕ))
        (Metric.ball x r)ᶜ volume :=
      (hK4_far.div_const 4).add (hint2.integrableOn.const_mul (3 / 4 : ℝ))
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (K3_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
    have hy := young_four_three_halves (K3_nonneg (x - y)) (abs_nonneg (v y))
    rwa [sq_abs] at hy
  have huniv : IntegrableOn (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2))
      (Metric.ball x r ∪ (Metric.ball x r)ᶜ) volume := hint_near.union hint_far
  rwa [Set.union_compl_self, integrableOn_univ] at huniv

lemma continuousOn_pot3_compl_zero {v : X3 → ℝ} {g : ℝ → ℝ}
    (hv2 : MemLp v 2 volume) (hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)))
    (hg_nn : ∀ r > 0, 0 ≤ g r) (hvg : ∀ x : X3, x ≠ 0 → v x = g ‖x‖) :
    ContinuousOn (pot3 ((3 : ℝ) / 2) v) ({(0 : X3)}ᶜ) := by
  have hint2 : Integrable (fun y : X3 => (v y) ^ (2 : ℕ)) volume := memLp2_integrable_sq hv2
  have hmeas_v32 : AEStronglyMeasurable (fun y : X3 => |v y| ^ ((3 : ℝ) / 2)) volume :=
    (hv2.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
  -- Show ContinuousAt at every x₀ ≠ 0
  have hcontAt : ∀ x₀ : X3, x₀ ≠ 0 → ContinuousAt (pot3 ((3 : ℝ) / 2) v) x₀ := by
    intro x₀ hx₀
    let r₀ : ℝ := ‖x₀‖ / 4
    have hr₀ : 0 < r₀ := by positivity [norm_pos_iff.mpr hx₀]
    -- Define clipped kernel Kδ and clipped potential Vδ
    let Kδ : ℝ → X3 → ℝ := fun δ z => cK3 * ((max δ ‖z‖) ^ (2 : ℕ))⁻¹
    let Vδ : ℝ → X3 → ℝ := fun δ x => ∫ y : X3, Kδ δ (x - y) * |v y| ^ ((3 : ℝ) / 2)
    have hKδ_cont : ∀ δ > 0, Continuous (Kδ δ) := by
      intro δ hδ
      refine continuous_const.mul (Continuous.inv₀ ((continuous_const.max continuous_norm).pow 2) ?_)
      intro z
      exact pow_ne_zero 2 (lt_of_lt_of_le hδ (le_max_left δ ‖z‖)).ne'
    have hKδ_nn : ∀ δ > 0, ∀ z : X3, 0 ≤ Kδ δ z := fun δ hδ z => by
      dsimp only [Kδ]
      have hpos : 0 < max δ ‖z‖ := lt_of_lt_of_le hδ (le_max_left _ _)
      exact mul_nonneg cK3_pos.le (by positivity)
    -- Vδ is continuous at x₀ for every δ > 0
    have hVδ_cont : ∀ δ > 0, ContinuousAt (Vδ δ) x₀ := by
      intro δ hδ
      let M : ℝ := max (2 + ‖x₀‖ + r₀) ((2 + ‖x₀‖ + r₀) / δ)
      have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      let C₁ : ℝ := cK3 * M ^ (2 : ℕ)
      have hC₁_nn : 0 ≤ C₁ := mul_nonneg cK3_pos.le (sq_nonneg M)
      let bound : X3 → ℝ := fun y =>
        (C₁ ^ (4 : ℕ) / 4) * ((1 + ‖y‖) ^ (8 : ℕ))⁻¹ + (3 / 4 : ℝ) * (v y) ^ (2 : ℕ)
      have hbound_int : Integrable bound volume :=
        (integrable_inv_one_add_norm_pow8.const_mul (C₁ ^ (4 : ℕ) / 4)).add
          (hint2.const_mul (3 / 4 : ℝ))
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · refine Filter.Eventually.of_forall fun x => ?_
        exact ((hKδ_cont δ hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hmeas_v32
      · filter_upwards [Metric.ball_mem_nhds x₀ hr₀] with x hx
        filter_upwards with y
        rw [Real.norm_of_nonneg (mul_nonneg (hKδ_nn δ hδ (x - y)) (Real.rpow_nonneg (abs_nonneg _) _))]
        have hx_norm : ‖x‖ ≤ ‖x₀‖ + r₀ := by
          have hdist : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have h1 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
            have := norm_add_le x₀ (x - x₀)
            rwa [add_sub_cancel] at this
          linarith
        have hK_le : Kδ δ (x - y) ≤ C₁ * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹ := by
          have h1y : 1 + ‖y‖ ≤ M * max δ ‖x - y‖ := by
            have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
              have := norm_add_le x (y - x)
              rw [add_sub_cancel, norm_sub_rev] at this
              exact this
            by_cases hge1 : (1 : ℝ) ≤ ‖x - y‖
            · have hM1 : 2 + ‖x₀‖ + r₀ ≤ M := le_max_left _ _
              have hle_max : ‖x - y‖ ≤ max δ ‖x - y‖ := le_max_right _ _
              calc 1 + ‖y‖ ≤ 1 + ‖x‖ + ‖x - y‖ := by linarith
                _ ≤ (2 + ‖x₀‖ + r₀) * ‖x - y‖ := by nlinarith [norm_nonneg x₀]
                _ ≤ M * max δ ‖x - y‖ := mul_le_mul hM1 hle_max (by linarith) hM_pos.le
            · have hlt1 : ‖x - y‖ < 1 := not_le.mp hge1
              have hM2 : (2 + ‖x₀‖ + r₀) / δ ≤ M := le_max_right _ _
              have hle_max : δ ≤ max δ ‖x - y‖ := le_max_left _ _
              calc 1 + ‖y‖ ≤ 2 + ‖x₀‖ + r₀ := by linarith
                _ = ((2 + ‖x₀‖ + r₀) / δ) * δ := by field_simp [hδ.ne']
                _ ≤ M * max δ ‖x - y‖ := mul_le_mul hM2 hle_max hδ.le hM_pos.le
          have hmax_pos : 0 < max δ ‖x - y‖ := lt_of_lt_of_le hδ (le_max_left _ _)
          have h1y_pos : 0 < 1 + ‖y‖ := by positivity
          have hsq : (1 + ‖y‖) ^ (2 : ℕ) ≤ M ^ (2 : ℕ) * (max δ ‖x - y‖) ^ (2 : ℕ) := by
            calc (1 + ‖y‖) ^ (2 : ℕ) ≤ (M * max δ ‖x - y‖) ^ (2 : ℕ) := by nlinarith
              _ = M ^ (2 : ℕ) * (max δ ‖x - y‖) ^ (2 : ℕ) := by ring
          have hinv : ((max δ ‖x - y‖) ^ (2 : ℕ))⁻¹ ≤ M ^ (2 : ℕ) * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹ := by
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          dsimp only [Kδ, C₁]
          calc cK3 * ((max δ ‖x - y‖) ^ (2 : ℕ))⁻¹
              ≤ cK3 * (M ^ (2 : ℕ) * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹) :=
                mul_le_mul_of_nonneg_left hinv cK3_pos.le
            _ = cK3 * M ^ (2 : ℕ) * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹ := by ring
        have hstep1 : Kδ δ (x - y) * |v y| ^ ((3 : ℝ) / 2) ≤
            (C₁ * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹) * |v y| ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (abs_nonneg _) _)
        have hstep2 := young_four_three_halves
          (mul_nonneg hC₁_nn (by positivity : 0 ≤ ((1 + ‖y‖) ^ (2 : ℕ))⁻¹)) (abs_nonneg (v y))
        rw [sq_abs] at hstep2
        have hpow8 : (C₁ * ((1 + ‖y‖) ^ (2 : ℕ))⁻¹) ^ (4 : ℕ) / 4 =
            (C₁ ^ (4 : ℕ) / 4) * ((1 + ‖y‖) ^ (8 : ℕ))⁻¹ := by
          rw [mul_pow, inv_pow, ← pow_mul]
          ring
        rw [hpow8] at hstep2
        exact le_trans hstep1 hstep2
      · filter_upwards with y
        exact (((hKδ_cont δ hδ).comp (continuous_id.sub continuous_const)).mul continuous_const).continuousAt
    -- Uniform approximation: for 0 < δ < r₀ and x ∈ ball x₀ r₀, |pot3 x - Vδ δ x| ≤ g(2 r₀)^(3/2) * cK3 * c3Const * δ
    have hunif : ∀ δ : ℝ, 0 < δ → δ < r₀ → ∀ x ∈ Metric.ball x₀ r₀,
        |pot3 ((3 : ℝ) / 2) v x - Vδ δ x| ≤ g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * δ) := by
      intro δ hδ hδ_lt x hx
      have hx_norm : 3 * r₀ < ‖x‖ := by
        have hdist : ‖x₀ - x‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
        have hrev : ‖x₀‖ - ‖x‖ ≤ ‖x₀ - x‖ := norm_sub_norm_le x₀ x
        dsimp only [r₀] at *; linarith
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx_norm; linarith
      have hint_pot : Integrable (fun y : X3 => K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) volume :=
        pot3_integrable_of_radial hv2 hg_anti hg_nn hvg hx0
      have hint_Vδ : Integrable (fun y : X3 => Kδ δ (x - y) * |v y| ^ ((3 : ℝ) / 2)) volume := by
        refine hint_pot.mono' ?_ ?_
        · exact ((hKδ_cont δ hδ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hmeas_v32
        · have hne : ∀ᵐ y : X3 ∂volume, x - y ≠ 0 := by
            have : {y : X3 | x - y = 0} = {x} := by ext y; simp [sub_eq_zero, eq_comm]
            rw [ae_iff]
            simp only [not_not, this]
            exact measure_singleton x
          filter_upwards [hne] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (hKδ_nn δ hδ _) (Real.rpow_nonneg (abs_nonneg _) _))]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
          rw [K3_eq_inv_sq hy]
          dsimp only [Kδ]
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hy
          have hle : ‖x - y‖ ^ (2 : ℕ) ≤ (max δ ‖x - y‖) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hpos.le (le_max_right δ ‖x - y‖) 2
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) cK3_pos.le
      have hdiff_eq : pot3 ((3 : ℝ) / 2) v x - Vδ δ x =
          ∫ y : X3, (K3 (x - y) - Kδ δ (x - y)) * |v y| ^ ((3 : ℝ) / 2) := by
        dsimp only [pot3, Vδ]
        rw [← integral_sub hint_pot hint_Vδ]
        congr 1; ext y; ring
      have hdiff_nn : ∀ᵐ y : X3 ∂volume, 0 ≤ (K3 (x - y) - Kδ δ (x - y)) * |v y| ^ ((3 : ℝ) / 2) := by
        have hne : ∀ᵐ y : X3 ∂volume, x - y ≠ 0 := by
          have : {y : X3 | x - y = 0} = {x} := by ext y; simp [sub_eq_zero, eq_comm]
          rw [ae_iff]
          simp only [not_not, this]
          exact measure_singleton x
        filter_upwards [hne] with y hy
        refine mul_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [K3_eq_inv_sq hy]
        dsimp only [Kδ]
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hy
        have hle : ‖x - y‖ ^ (2 : ℕ) ≤ (max δ ‖x - y‖) ^ (2 : ℕ) :=
          pow_le_pow_left₀ hpos.le (le_max_right δ ‖x - y‖) 2
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hle) cK3_pos.le
      have hdiff_le : ∀ᵐ y : X3 ∂volume,
          (K3 (x - y) - Kδ δ (x - y)) * |v y| ^ ((3 : ℝ) / 2) ≤
          (Metric.ball x δ).indicator (fun y => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 (x - y)) y := by
        filter_upwards with y
        by_cases hy : y ∈ Metric.ball x δ
        · rw [Set.indicator_of_mem hy]
          have hdist : ‖x - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
          have hynorm : 2 * r₀ < ‖y‖ := by
            have hrev : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
            linarith
          have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hynorm; linarith
          have hvy : |v y| ≤ g (2 * r₀) := by
            rw [hvg y hy0, abs_of_nonneg (hg_nn ‖y‖ (by linarith [hr₀, hynorm]))]
            exact hg_anti (show (0 : ℝ) < 2 * r₀ by linarith [hr₀])
              (show (0 : ℝ) < ‖y‖ by linarith [hr₀, hynorm]) hynorm.le
          have hKdiff : K3 (x - y) - Kδ δ (x - y) ≤ K3 (x - y) := by linarith [hKδ_nn δ hδ (x - y)]
          have hpow : |v y| ^ ((3 : ℝ) / 2) ≤ g (2 * r₀) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (abs_nonneg _) hvy (by norm_num)
          calc (K3 (x - y) - Kδ δ (x - y)) * |v y| ^ ((3 : ℝ) / 2)
              ≤ K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hKdiff (Real.rpow_nonneg (abs_nonneg _) _)
            _ ≤ K3 (x - y) * g (2 * r₀) ^ ((3 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hpow (K3_nonneg _)
            _ = g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 (x - y) := mul_comm _ _
        · rw [Set.indicator_of_notMem hy]
          have hge : δ ≤ ‖x - y‖ := by
            have : ¬ ‖x - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
            exact not_lt.mp this
          have hne : x - y ≠ 0 := by intro h; rw [h, norm_zero] at hge; linarith
          have heq : K3 (x - y) = Kδ δ (x - y) := by
            rw [K3_eq_inv_sq hne]
            dsimp only [Kδ]
            rw [max_eq_right hge]
          rw [heq, sub_self, zero_mul]
      have hK_ball_x : Integrable ((Metric.ball x δ).indicator (fun y => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 (x - y))) volume ∧
          ∫ y : X3, (Metric.ball x δ).indicator (fun y => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 (x - y)) y =
            g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * δ) := by
        have ⟨hint_b, hval_b⟩ := integrableOn_K3_ball hδ
        have h0 := IntegrableOn.integrable_indicator (hint_b.const_mul (g (2 * r₀) ^ ((3 : ℝ) / 2))) measurableSet_ball
        have h1 := h0.comp_sub_left x
        have hpre : (fun y : X3 => (Metric.ball (0 : X3) δ).indicator
              (fun z => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 z) (x - y)) =
            (Metric.ball x δ).indicator (fun y => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 (x - y)) := by
          ext y
          have hiff : x - y ∈ Metric.ball (0 : X3) δ ↔ y ∈ Metric.ball x δ := by
            simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
          by_cases hy : y ∈ Metric.ball x δ
          · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
        rw [hpre] at h1
        refine ⟨h1, ?_⟩
        have hcomp := integral_sub_left_eq_self
          (fun z : X3 => (Metric.ball (0 : X3) δ).indicator (fun w => g (2 * r₀) ^ ((3 : ℝ) / 2) * K3 w) z)
          volume x
        rw [hpre] at hcomp
        rw [hcomp, integral_indicator measurableSet_ball, integral_const_mul, hval_b]
      rw [hdiff_eq, abs_of_nonneg (integral_nonneg_of_ae hdiff_nn), ← hK_ball_x.2]
      have hdiff_int : Integrable (fun y : X3 => (K3 (x - y) - Kδ δ (x - y)) * |v y| ^ ((3 : ℝ) / 2)) volume := by
        have := hint_pot.sub hint_Vδ
        exact this.congr (ae_of_all _ fun y => (sub_mul _ _ _).symm)
      exact integral_mono_ae hdiff_int hK_ball_x.1 hdiff_le
    -- Combine via ε/3 argument!
    rw [Metric.continuousAt_iff]
    intro ε hε
    let M₀ : ℝ := g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const) + 1
    have hM₀_pos : 0 < M₀ := by
      have : 0 ≤ g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const) :=
        mul_nonneg (Real.rpow_nonneg (hg_nn (2 * r₀) (by linarith)) _) (mul_nonneg cK3_pos.le c3Const_pos.le)
      linarith
    let δ : ℝ := min (r₀ / 2) (ε / (3 * M₀))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_lt : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_bound : g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * δ) < ε / 3 := by
      have h1 : δ ≤ ε / (3 * M₀) := min_le_right _ _
      have h2 : g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const) < M₀ := by dsimp only [M₀]; linarith
      calc g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * δ)
          = (g (2 * r₀) ^ ((3 : ℝ) / 2) * (cK3 * c3Const)) * δ := by ring
        _ < M₀ * δ := mul_lt_mul_of_pos_right h2 hδ_pos
        _ ≤ M₀ * (ε / (3 * M₀)) := mul_le_mul_of_nonneg_left h1 hM₀_pos.le
        _ = ε / 3 := by field_simp [hM₀_pos.ne']
    rcases (Metric.continuousAt_iff.mp (hVδ_cont δ hδ_pos)) (ε / 3) (by linarith) with ⟨η, hη, hη_close⟩
    refine ⟨min η r₀, lt_min hη hr₀, fun x hx => ?_⟩
    have hx_ball : x ∈ Metric.ball x₀ r₀ := lt_of_lt_of_le hx (min_le_right _ _)
    have hx₀_ball : x₀ ∈ Metric.ball x₀ r₀ := Metric.mem_ball_self hr₀
    have h1 := hunif δ hδ_pos hδ_lt x hx_ball
    have h2 := hunif δ hδ_pos hδ_lt x₀ hx₀_ball
    have h3 : |Vδ δ x - Vδ δ x₀| < ε / 3 := by
      simpa [Real.dist_eq] using hη_close (lt_of_lt_of_le hx (min_le_left _ _))
    rw [Real.dist_eq]
    have htri : |pot3 ((3 : ℝ) / 2) v x - pot3 ((3 : ℝ) / 2) v x₀| ≤
        |pot3 ((3 : ℝ) / 2) v x - Vδ δ x| + |Vδ δ x - Vδ δ x₀| + |pot3 ((3 : ℝ) / 2) v x₀ - Vδ δ x₀| := by
      calc |pot3 ((3 : ℝ) / 2) v x - pot3 ((3 : ℝ) / 2) v x₀|
          = |(pot3 ((3 : ℝ) / 2) v x - Vδ δ x) + (Vδ δ x - Vδ δ x₀) - (pot3 ((3 : ℝ) / 2) v x₀ - Vδ δ x₀)| := by
            congr 1; ring
        _ ≤ |(pot3 ((3 : ℝ) / 2) v x - Vδ δ x) + (Vδ δ x - Vδ δ x₀)| + |pot3 ((3 : ℝ) / 2) v x₀ - Vδ δ x₀| :=
            abs_sub _ _
        _ ≤ |pot3 ((3 : ℝ) / 2) v x - Vδ δ x| + |Vδ δ x - Vδ δ x₀| + |pot3 ((3 : ℝ) / 2) v x₀ - Vδ δ x₀| := by
            linarith [abs_add_le (pot3 ((3 : ℝ) / 2) v x - Vδ δ x) (Vδ δ x - Vδ δ x₀)]
    linarith
  intro x₀ hx₀
  exact (hcontAt x₀ hx₀).continuousWithinAt

lemma pot3_decay_at_infinity {v : X3 → ℝ} {g : ℝ → ℝ}
    (hv2 : MemLp v 2 volume) (hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)))
    (hg_nn : ∀ r > 0, 0 ≤ g r) (hvg : ∀ x : X3, x ≠ 0 → v x = g ‖x‖) :
    ∀ ε > 0, ∃ R > 0, ∀ x : X3, R ≤ ‖x‖ → pot3 ((3 : ℝ) / 2) v x < ε := by
  have hint2 : Integrable (fun y : X3 => (v y) ^ (2 : ℕ)) volume := memLp2_integrable_sq hv2
  rcases radial_antitone_bound hv2 hg_anti hg_nn hvg with ⟨C_rad, hC_rad, hrad_le⟩
  let A : ℝ := ∫ y : X3, (v y) ^ (2 : ℕ)
  have hA_nn : 0 ≤ A := integral_nonneg fun y => sq_nonneg (v y)
  let C_tot : ℝ := C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) +
    (1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) + (3 / 4 : ℝ) * A
  have hC_tot_nn : 0 ≤ C_tot := by
    have hc1 := cK3_pos
    have hc2 := c3Const_pos
    positivity
  intro ε hε
  let R₀ : ℝ := max 1 (C_tot / ε + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  refine ⟨2 * R₀, by linarith, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hint_pot := pot3_integrable_of_radial hv2 hg_anti hg_nn hvg hx0
  have hsplit : pot3 ((3 : ℝ) / 2) v x =
      (∫ y in Metric.ball x R₀, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) +
      (∫ y in (Metric.ball x R₀)ᶜ, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) := by
    dsimp only [pot3]
    rw [integral_add_compl measurableSet_ball hint_pot]
  -- Bound near part: on ball x R₀, ‖y‖ > R₀ so |v y|^(3/2) ≤ C_rad^(3/2) * R₀^(-9/4)
  have hnear_le : ∫ y in Metric.ball x R₀, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) ≤
      C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) / R₀ := by
    have hK_ball_x : IntegrableOn (fun y : X3 => (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 (x - y))
        (Metric.ball x R₀) volume ∧
        ∫ y in Metric.ball x R₀, (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 (x - y) =
          (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * R₀) := by
      have ⟨hint_b, hval_b⟩ := integrableOn_K3_ball hR₀_pos
      have h0 := IntegrableOn.integrable_indicator
        (hint_b.const_mul ((C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2))) measurableSet_ball
      have h1 := h0.comp_sub_left x
      have hpre : (fun y : X3 => (Metric.ball (0 : X3) R₀).indicator
            (fun z => (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 z) (x - y)) =
          (Metric.ball x R₀).indicator
            (fun y => (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 (x - y)) := by
        ext y
        have hiff : x - y ∈ Metric.ball (0 : X3) R₀ ↔ y ∈ Metric.ball x R₀ := by
          simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        by_cases hy : y ∈ Metric.ball x R₀
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
      rw [hpre, integrable_indicator_iff measurableSet_ball] at h1
      refine ⟨h1, ?_⟩
      have hcomp := integral_sub_left_eq_self
        (fun z : X3 => (Metric.ball (0 : X3) R₀).indicator
          (fun w => (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 w) z)
        volume x
      rw [hpre, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at hcomp
      rw [hcomp, integral_const_mul, hval_b]
    have hle1 : ∫ y in Metric.ball x R₀, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) ≤
        ∫ y in Metric.ball x R₀, (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 (x - y) := by
      refine setIntegral_mono_ae_restrict hint_pot.integrableOn hK_ball_x.1 ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hdist : ‖x - y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have hynorm : R₀ < ‖y‖ := by
        have hrev : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith
      have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hynorm; linarith
      have hvy : |v y| ≤ C_rad * R₀ ^ (-(3 / 2 : ℝ)) := by
        rw [hvg y hy0, abs_of_nonneg (hg_nn ‖y‖ (lt_trans hR₀_pos hynorm))]
        exact le_trans (hg_anti hR₀_pos (lt_trans hR₀_pos hynorm) hynorm.le) (hrad_le R₀ hR₀_pos)
      calc K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)
          ≤ K3 (x - y) * (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hvy (by norm_num)) (K3_nonneg _)
        _ = (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * K3 (x - y) := mul_comm _ _
    rw [hK_ball_x.2] at hle1
    have hrpow_eq : (C_rad * R₀ ^ (-(3 / 2 : ℝ))) ^ ((3 : ℝ) / 2) * (cK3 * c3Const * R₀) =
        C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) * R₀ ^ (-(5 / 4 : ℝ)) := by
      rw [Real.mul_rpow hC_rad.le (Real.rpow_nonneg hR₀_pos.le _), ← Real.rpow_mul hR₀_pos.le]
      calc C_rad ^ ((3 : ℝ) / 2) * R₀ ^ (-(3 / 2 : ℝ) * ((3 : ℝ) / 2)) * (cK3 * c3Const * R₀)
          = C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) * (R₀ ^ (-(9 / 4 : ℝ)) * R₀ ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; norm_num; ring
        _ = C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) * R₀ ^ (-(5 / 4 : ℝ)) := by
            rw [← Real.rpow_add hR₀_pos]; norm_num
    have hr_le : R₀ ^ (-(5 / 4 : ℝ)) ≤ R₀⁻¹ := by
      rw [← Real.rpow_neg_one R₀]
      exact Real.rpow_le_rpow_of_exponent_le hR₀_ge1 (by norm_num)
    have hcoeff_nn : 0 ≤ C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) :=
      mul_nonneg (Real.rpow_nonneg hC_rad.le _) (mul_nonneg cK3_pos.le c3Const_pos.le)
    calc ∫ y in Metric.ball x R₀, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)
        ≤ C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) * R₀ ^ (-(5 / 4 : ℝ)) := by rwa [← hrpow_eq]
      _ ≤ C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) * R₀⁻¹ := mul_le_mul_of_nonneg_left hr_le hcoeff_nn
      _ = C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) / R₀ := by rw [← div_eq_mul_inv]
  -- Bound far part via scaled Young: a = R₀^(3/4) * K3(x - y), y_val = R₀^(-1/2) * |v y|
  have hfar_le : ∫ y in (Metric.ball x R₀)ᶜ, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) ≤
      ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) + (3 / 4 : ℝ) * A) / R₀ := by
    have hK4_x : IntegrableOn (fun y : X3 => K3 (x - y) ^ (4 : ℕ)) (Metric.ball x R₀)ᶜ volume ∧
        ∫ y in (Metric.ball x R₀)ᶜ, K3 (x - y) ^ (4 : ℕ) =
          cK3 ^ (4 : ℕ) * c3Const * (R₀ ^ (-(5 : ℝ)) / 5) := by
      have ⟨hint_c, hval_c⟩ := integrableOn_K3_pow4_compl_ball hR₀_pos
      have h0 := hint_c.integrable_indicator measurableSet_ball.compl
      have h1 := h0.comp_sub_left x
      have hpre : (fun y : X3 => (Metric.ball (0 : X3) R₀)ᶜ.indicator (fun z => K3 z ^ (4 : ℕ)) (x - y)) =
          (Metric.ball x R₀)ᶜ.indicator (fun y => K3 (x - y) ^ (4 : ℕ)) := by
        ext y
        have hiff : x - y ∈ (Metric.ball (0 : X3) R₀)ᶜ ↔ y ∈ (Metric.ball x R₀)ᶜ := by
          simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        by_cases hy : y ∈ (Metric.ball x R₀)ᶜ
        · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
      rw [hpre, integrable_indicator_iff measurableSet_ball.compl] at h1
      refine ⟨h1, ?_⟩
      have hcomp := integral_sub_left_eq_self
        (fun z : X3 => (Metric.ball (0 : X3) R₀)ᶜ.indicator (fun w => K3 w ^ (4 : ℕ)) z)
        volume x
      rw [hpre, integral_indicator measurableSet_ball.compl, integral_indicator measurableSet_ball.compl] at hcomp
      rw [hcomp, hval_c]
    have hdom_int : IntegrableOn (fun y : X3 =>
        (R₀ ^ (3 : ℕ) / 4) * K3 (x - y) ^ (4 : ℕ) + (3 / 4 : ℝ) * R₀⁻¹ * (v y) ^ (2 : ℕ))
        (Metric.ball x R₀)ᶜ volume :=
      (hK4_x.1.const_mul _).add (hint2.integrableOn.const_mul _)
    have hle_pt : ∀ y : X3, K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) ≤
        (R₀ ^ (3 : ℕ) / 4) * K3 (x - y) ^ (4 : ℕ) + (3 / 4 : ℝ) * R₀⁻¹ * (v y) ^ (2 : ℕ) := by
      intro y
      have h1 := young_four_three_halves
        (mul_nonneg (Real.rpow_nonneg hR₀_pos.le ((3 : ℝ) / 4)) (K3_nonneg (x - y)))
        (mul_nonneg (Real.rpow_nonneg hR₀_pos.le (-(1 / 2 : ℝ))) (abs_nonneg (v y)))
      have hlhs : (R₀ ^ ((3 : ℝ) / 4) * K3 (x - y)) * (R₀ ^ (-(1 / 2 : ℝ)) * |v y|) ^ ((3 : ℝ) / 2) =
          K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hR₀_pos.le _) (abs_nonneg _), ← Real.rpow_mul hR₀_pos.le]
        calc (R₀ ^ ((3 : ℝ) / 4) * K3 (x - y)) * (R₀ ^ (-(1 / 2 : ℝ) * ((3 : ℝ) / 2)) * |v y| ^ ((3 : ℝ) / 2))
            = (R₀ ^ ((3 : ℝ) / 4) * R₀ ^ (-(3 / 4 : ℝ))) * (K3 (x - y) * |v y| ^ ((3 : ℝ) / 2)) := by
              norm_num; ring
          _ = K3 (x - y) * |v y| ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_add hR₀_pos]; norm_num
      have hrhs1 : (R₀ ^ ((3 : ℝ) / 4) * K3 (x - y)) ^ (4 : ℕ) / 4 =
          (R₀ ^ (3 : ℕ) / 4) * K3 (x - y) ^ (4 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast (R₀ ^ ((3 : ℝ) / 4)), ← Real.rpow_mul hR₀_pos.le]
        have : (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]; ring
      have hrhs2 : (3 / 4 : ℝ) * (R₀ ^ (-(1 / 2 : ℝ)) * |v y|) ^ (2 : ℕ) =
          (3 / 4 : ℝ) * R₀⁻¹ * (v y) ^ (2 : ℕ) := by
        rw [mul_pow, sq_abs, ← Real.rpow_natCast (R₀ ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hR₀_pos.le]
        have : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -(1 : ℝ) := by norm_num
        rw [this, Real.rpow_neg_one]; ring
      rw [hlhs, hrhs1, hrhs2] at h1
      exact h1
    have hle_int := setIntegral_mono_ae_restrict hint_pot.integrableOn hdom_int (ae_of_all _ hle_pt)
    rw [integral_add (hK4_x.1.const_mul _) (hint2.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul, hK4_x.2] at hle_int
    have hterm1 : (R₀ ^ (3 : ℕ) / 4) * (cK3 ^ (4 : ℕ) * c3Const * (R₀ ^ (-(5 : ℝ)) / 5)) ≤
        (1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) / R₀ := by
      have hpow : R₀ ^ (3 : ℕ) * R₀ ^ (-(5 : ℝ)) = R₀ ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hR₀_pos]; norm_num
      have hle2 : R₀ ^ (-(2 : ℝ)) ≤ R₀⁻¹ := by
        rw [← Real.rpow_neg_one R₀]
        exact Real.rpow_le_rpow_of_exponent_le hR₀_ge1 (by norm_num)
      have hc_nn : 0 ≤ (1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) := by
        have := cK3_pos; have := c3Const_pos; positivity
      calc (R₀ ^ (3 : ℕ) / 4) * (cK3 ^ (4 : ℕ) * c3Const * (R₀ ^ (-(5 : ℝ)) / 5))
          = ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5)) * (R₀ ^ (3 : ℕ) * R₀ ^ (-(5 : ℝ))) := by ring
        _ = ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5)) * R₀ ^ (-(2 : ℝ)) := by rw [hpow]
        _ ≤ ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5)) * R₀⁻¹ := mul_le_mul_of_nonneg_left hle2 hc_nn
        _ = (1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) / R₀ := by rw [← div_eq_mul_inv]
    have hterm2 : (3 / 4 : ℝ) * R₀⁻¹ * ∫ y in (Metric.ball x R₀)ᶜ, (v y) ^ (2 : ℕ) ≤
        (3 / 4 : ℝ) * A / R₀ := by
      have hsub := setIntegral_le_integral hint2 (s := (Metric.ball x R₀)ᶜ) (ae_of_all _ fun y => sq_nonneg (v y))
      have hc_nn : 0 ≤ (3 / 4 : ℝ) * R₀⁻¹ := by positivity
      calc (3 / 4 : ℝ) * R₀⁻¹ * ∫ y in (Metric.ball x R₀)ᶜ, (v y) ^ (2 : ℕ)
          ≤ (3 / 4 : ℝ) * R₀⁻¹ * A := mul_le_mul_of_nonneg_left hsub hc_nn
        _ = (3 / 4 : ℝ) * A / R₀ := by rw [div_eq_mul_inv]; ring
    have hadd_div : (1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) / R₀ + (3 / 4 : ℝ) * A / R₀ =
        ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) + (3 / 4 : ℝ) * A) / R₀ := by ring
    linarith
  have hcomb : pot3 ((3 : ℝ) / 2) v x ≤ C_tot / R₀ := by
    rw [hsplit]
    have hsum_div : C_rad ^ ((3 : ℝ) / 2) * (cK3 * c3Const) / R₀ +
        ((1 / 4 : ℝ) * (cK3 ^ (4 : ℕ) * c3Const / 5) + (3 / 4 : ℝ) * A) / R₀ = C_tot / R₀ := by
      dsimp only [C_tot]; ring
    linarith
  have hlt : C_tot / R₀ < ε := by
    rw [div_lt_iff₀ hR₀_pos]
    have hR₀_gt : C_tot / ε < R₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have := (div_lt_iff₀ hε).mp hR₀_gt
    linarith
  exact lt_of_le_of_lt hcomb hlt

-- Part 2: φ(s) = s + s^5, its inverse sInv, hFun(V) = sInv(V)^3, and midpoint strict concavity

def phiFun (s : ℝ) : ℝ := s + s ^ (5 : ℕ)

lemma continuous_phiFun : Continuous phiFun :=
  continuous_id.add (continuous_id.pow 5)

lemma strictMonoOn_phiFun : StrictMonoOn phiFun (Set.Ici (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hs1 : 0 ≤ s₁ := hs₁
  dsimp only [phiFun]
  have h5 : s₁ ^ (5 : ℕ) < s₂ ^ (5 : ℕ) := pow_lt_pow_left₀ hlt hs1 (by norm_num)
  linarith

lemma exists_unique_sInv {V : ℝ} (hV : 0 ≤ V) : ∃! s : ℝ, 0 ≤ s ∧ phiFun s = V := by
  have h0 : phiFun 0 = 0 := by simp [phiFun]
  have hle : V ≤ phiFun V := by
    dsimp only [phiFun]
    have : 0 ≤ V ^ (5 : ℕ) := pow_nonneg hV 5
    linarith
  have hmem : V ∈ Set.Icc (phiFun 0) (phiFun V) := ⟨by linarith, hle⟩
  rcases intermediate_value_Icc hV continuous_phiFun.continuousOn hmem with ⟨s, hs, hEq⟩
  refine ⟨s, ⟨hs.1, hEq⟩, fun s' ⟨hs', hEq'⟩ => ?_⟩
  exact strictMonoOn_phiFun.injOn hs' hs.1 (hEq'.trans hEq.symm)

def sInv (V : ℝ) : ℝ :=
  if h : 0 ≤ V then Classical.choose (exists_unique_sInv h) else 0

lemma sInv_nonneg {V : ℝ} (hV : 0 ≤ V) : 0 ≤ sInv V := by
  unfold sInv
  simp only [hV, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_sInv hV)).1.1

lemma phiFun_sInv {V : ℝ} (hV : 0 ≤ V) : phiFun (sInv V) = V := by
  unfold sInv
  simp only [hV, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unique_sInv hV)).1.2

lemma sInv_phiFun {s : ℝ} (hs : 0 ≤ s) : sInv (phiFun s) = s := by
  have hV : 0 ≤ phiFun s := by dsimp only [phiFun]; exact add_nonneg hs (pow_nonneg hs 5)
  exact strictMonoOn_phiFun.injOn (sInv_nonneg hV) hs (phiFun_sInv hV)

lemma strictMonoOn_sInv : StrictMonoOn sInv (Set.Ici (0 : ℝ)) := by
  intro V₁ hV₁ V₂ hV₂ hlt
  by_contra hnot
  have hge : sInv V₂ ≤ sInv V₁ := not_lt.mp hnot
  have hphi : phiFun (sInv V₂) ≤ phiFun (sInv V₁) :=
    strictMonoOn_phiFun.monotoneOn (sInv_nonneg hV₂) (sInv_nonneg hV₁) hge
  rw [phiFun_sInv hV₂, phiFun_sInv hV₁] at hphi
  linarith

lemma continuousOn_sInv : ContinuousOn sInv (Set.Ici (0 : ℝ)) := by
  intro V₀ hV₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let s₀ : ℝ := sInv V₀
  have hs₀ : 0 ≤ s₀ := sInv_nonneg hV₀
  let hi : ℝ := phiFun (s₀ + ε)
  have hs0_eps_nn : 0 ≤ s₀ + ε := by linarith
  have hhi : V₀ < hi := by
    rw [← phiFun_sInv hV₀]
    exact strictMonoOn_phiFun hs₀ hs0_eps_nn (by linarith)
  by_cases hs0_eq : s₀ = 0
  · refine ⟨hi - V₀, by linarith, fun V hV hdist => ?_⟩
    have hV_lt : V < hi := by
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2]
    have hhi_nn : 0 ≤ hi := by
      dsimp only [hi, phiFun]
      exact add_nonneg hs0_eps_nn (pow_nonneg hs0_eps_nn 5)
    have hs_lt : sInv V < s₀ + ε := by
      have := strictMonoOn_sInv hV hhi_nn hV_lt
      rwa [sInv_phiFun hs0_eps_nn] at this
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [sInv_nonneg hV]
    · exact sub_lt_iff_lt_add'.mpr hs_lt
  · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀ (Ne.symm hs0_eq)
    let ε' : ℝ := min ε (s₀ / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by linarith)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hs_lo_nn : 0 ≤ s₀ - ε' := by have : ε' ≤ s₀ / 2 := min_le_right _ _; linarith
    have hs_hi_nn : 0 ≤ s₀ + ε' := by linarith
    let lo : ℝ := phiFun (s₀ - ε')
    have hlo : lo < V₀ := by
      rw [← phiFun_sInv hV₀]
      exact strictMonoOn_phiFun hs_lo_nn hs₀ (by linarith)
    let hi' : ℝ := phiFun (s₀ + ε')
    have hhi' : V₀ < hi' := by
      rw [← phiFun_sInv hV₀]
      exact strictMonoOn_phiFun hs₀ hs_hi_nn (by linarith)
    refine ⟨min (V₀ - lo) (hi' - V₀), lt_min (by linarith) (by linarith), fun V hV hdist => ?_⟩
    rw [Real.dist_eq] at hdist
    have hlo_lt : lo < V := by linarith [(abs_lt.mp hdist).1, min_le_left (V₀ - lo) (hi' - V₀)]
    have hhi_lt : V < hi' := by linarith [(abs_lt.mp hdist).2, min_le_right (V₀ - lo) (hi' - V₀)]
    have hlo_nn : 0 ≤ lo := by dsimp only [lo, phiFun]; exact add_nonneg hs_lo_nn (pow_nonneg hs_lo_nn 5)
    have hhi'_nn : 0 ≤ hi' := by dsimp only [hi', phiFun]; positivity
    have h1 : s₀ - ε' < sInv V := by
      have := strictMonoOn_sInv hlo_nn hV hlo_lt
      rwa [sInv_phiFun hs_lo_nn] at this
    have h2 : sInv V < s₀ + ε' := by
      have := strictMonoOn_sInv hV hhi'_nn hhi_lt
      rwa [sInv_phiFun (by linarith)] at this
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

def hFun (V : ℝ) : ℝ := (sInv V) ^ (3 : ℕ)

lemma continuousOn_hFun : ContinuousOn hFun (Set.Ici (0 : ℝ)) :=
  continuousOn_sInv.pow 3

lemma hFun_phiFun {s : ℝ} (hs : 0 ≤ s) : hFun (phiFun s) = s ^ (3 : ℕ) := by
  dsimp only [hFun]
  rw [sInv_phiFun hs]

lemma hFun_midpoint_strictConcave {V₁ V₃ : ℝ}
    (hV₁ : phiFun ((1 / 5 : ℝ) ^ ((1 : ℝ) / 4)) < V₁) (hV : V₁ < V₃) :
    (hFun V₁ + hFun V₃) / 2 < hFun ((V₁ + V₃) / 2) := by
  let sStar : ℝ := (1 / 5 : ℝ) ^ ((1 : ℝ) / 4)
  have hsStar_pos : 0 < sStar := Real.rpow_pos_of_pos (by norm_num) _
  have hsStar4 : sStar ^ (4 : ℕ) = 1 / 5 := by
    dsimp only [sStar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hphiStar_nn : 0 ≤ phiFun sStar := by dsimp only [phiFun]; positivity
  let V₂ : ℝ := (V₁ + V₃) / 2
  have hV₁_nn : 0 ≤ V₁ := le_trans hphiStar_nn hV₁.le
  have hV₂_nn : 0 ≤ V₂ := by dsimp only [V₂]; linarith
  have hV₃_nn : 0 ≤ V₃ := by linarith
  let s₁ : ℝ := sInv V₁
  let s₂ : ℝ := sInv V₂
  let s₃ : ℝ := sInv V₃
  have hsStar_lt : sStar < s₁ := by
    have := strictMonoOn_sInv hphiStar_nn hV₁_nn hV₁
    rwa [sInv_phiFun hsStar_pos.le] at this
  have hs₁₂ : s₁ < s₂ := strictMonoOn_sInv hV₁_nn hV₂_nn (by dsimp only [V₂]; linarith)
  have hs₂₃ : s₂ < s₃ := strictMonoOn_sInv hV₂_nn hV₃_nn (by dsimp only [V₂]; linarith)
  -- ψ(s) = 3 * s^2 / (1 + 5 * s^4) is strictly decreasing on (sStar, ∞)
  let ψ : ℝ → ℝ := fun s => 3 * s ^ (2 : ℕ) / (1 + 5 * s ^ (4 : ℕ))
  have hψ_anti : StrictAntiOn ψ (Set.Ioi sStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi sStar) ?_ ?_
    · refine ContinuousOn.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
        (continuous_const.add (continuous_const.mul (continuous_id.pow 4))).continuousOn ?_
      intro s _
      exact ne_of_gt (by positivity : (0 : ℝ) < 1 + 5 * s ^ (4 : ℕ))
    · intro s hs
      rw [interior_Ioi] at hs
      have hs_pos : 0 < s := lt_trans hsStar_pos hs
      have hden_pos : 0 < 1 + 5 * s ^ (4 : ℕ) := by positivity
      have hnum : HasDerivAt (fun t : ℝ => 3 * t ^ (2 : ℕ)) (6 * s) s := by
        have := (hasDerivAt_pow 2 s).const_mul (3 : ℝ)
        refine this.congr_deriv ?_; ring
      have hden : HasDerivAt (fun t : ℝ => 1 + 5 * t ^ (4 : ℕ)) (20 * s ^ (3 : ℕ)) s := by
        have := (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_pow 4 s).const_mul (5 : ℝ))
        refine this.congr_deriv ?_; ring
      have hq : HasDerivAt ψ
          ((6 * s * (1 + 5 * s ^ (4 : ℕ)) - 3 * s ^ (2 : ℕ) * (20 * s ^ (3 : ℕ))) /
            (1 + 5 * s ^ (4 : ℕ)) ^ (2 : ℕ)) s := hnum.div hden hden_pos.ne'
      rw [hq.deriv]
      have hnum_eq : 6 * s * (1 + 5 * s ^ (4 : ℕ)) - 3 * s ^ (2 : ℕ) * (20 * s ^ (3 : ℕ)) =
          6 * s * (1 - 5 * s ^ (4 : ℕ)) := by ring
      rw [hnum_eq]
      have hs4 : 1 / 5 < s ^ (4 : ℕ) := by
        rw [← hsStar4]
        exact pow_lt_pow_left₀ hs hsStar_pos.le (by norm_num)
      exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos hden_pos 2)
  -- FTC identities: s_b^3 - s_a^3 = ∫ s in s_a..s_b, ψ s * (1 + 5 s^4)
  -- and phiFun s_b - phiFun s_a = ∫ s in s_a..s_b, (1 + 5 s^4)
  have hftc_cube : ∀ a b : ℝ, b ^ (3 : ℕ) - a ^ (3 : ℕ) =
      ∫ s in a..b, ψ s * (1 + 5 * s ^ (4 : ℕ)) := by
    intro a b
    have hcont : Continuous (fun s : ℝ => 3 * s ^ (2 : ℕ)) :=
      continuous_const.mul (continuous_id.pow 2)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := fun s : ℝ => s ^ (3 : ℕ)) (f' := fun s : ℝ => 3 * s ^ (2 : ℕ))
      (fun s _ => by simpa using hasDerivAt_pow 3 s) (hcont.intervalIntegrable a b)
    rw [← h1]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [ψ]
    have hden : 1 + 5 * s ^ (4 : ℕ) ≠ 0 := by
      have : 0 ≤ s ^ (4 : ℕ) := by positivity
      linarith
    field_simp [hden]
  have hftc_phi : ∀ a b : ℝ, phiFun b - phiFun a = ∫ s in a..b, (1 + 5 * s ^ (4 : ℕ)) := by
    intro a b
    have hcont : Continuous (fun s : ℝ => 1 + 5 * s ^ (4 : ℕ)) :=
      continuous_const.add (continuous_const.mul (continuous_id.pow 4))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (f := phiFun) (f' := fun s : ℝ => 1 + 5 * s ^ (4 : ℕ))
      (fun s _ => by
        have := (hasDerivAt_id s).add (hasDerivAt_pow 5 s)
        refine this.congr_deriv ?_; ring)
      (hcont.intervalIntegrable a b)
    exact h1.symm
  -- Strict integral comparisons on (s₁, s₂) and (s₂, s₃)
  have hψ_cont : Continuous ψ := by
    refine Continuous.div (continuous_const.mul (continuous_id.pow 2))
      (continuous_const.add (continuous_const.mul (continuous_id.pow 4))) ?_
    intro s
    exact ne_of_gt (by positivity : (0 : ℝ) < 1 + 5 * s ^ (4 : ℕ))
  have hleft : ψ s₂ * (phiFun s₂ - phiFun s₁) < s₂ ^ (3 : ℕ) - s₁ ^ (3 : ℕ) := by
    rw [hftc_cube s₁ s₂, hftc_phi s₁ s₂, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hs₁₂.le, intervalIntegral.integral_of_le hs₁₂.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hintL : IntegrableOn (fun s : ℝ => ψ s₂ * (1 + 5 * s ^ (4 : ℕ))) (Set.Ioo s₁ s₂) volume :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 4)))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hintR : IntegrableOn (fun s : ℝ => ψ s * (1 + 5 * s ^ (4 : ℕ))) (Set.Ioo s₁ s₂) volume :=
      (hψ_cont.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 4)))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hdiff_int : IntegrableOn (fun s : ℝ => ψ s * (1 + 5 * s ^ (4 : ℕ)) - ψ s₂ * (1 + 5 * s ^ (4 : ℕ)))
        (Set.Ioo s₁ s₂) volume := hintR.sub hintL
    have hpos : 0 < ∫ s in Set.Ioo s₁ s₂, (ψ s * (1 + 5 * s ^ (4 : ℕ)) - ψ s₂ * (1 + 5 * s ^ (4 : ℕ))) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int]
      · have hsupp : Set.Ioo s₁ s₂ ⊆ Function.support
            (fun s : ℝ => ψ s * (1 + 5 * s ^ (4 : ℕ)) - ψ s₂ * (1 + 5 * s ^ (4 : ℕ))) := by
          intro s hs
          have hlt : ψ s₂ < ψ s := hψ_anti (lt_trans hsStar_lt hs.1) (lt_trans hsStar_lt hs₁₂) hs.2
          have hfac : 0 < 1 + 5 * s ^ (4 : ℕ) := by positivity
          exact (sub_pos.mpr (mul_lt_mul_of_pos_right hlt hfac)).ne'
        rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hlt : ψ s₂ < ψ s := hψ_anti (lt_trans hsStar_lt hs.1) (lt_trans hsStar_lt hs₁₂) hs.2
        have hfac : 0 ≤ 1 + 5 * s ^ (4 : ℕ) := by positivity
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hlt.le hfac)
    rw [integral_sub hintR hintL] at hpos
    linarith
  have hright : s₃ ^ (3 : ℕ) - s₂ ^ (3 : ℕ) < ψ s₂ * (phiFun s₃ - phiFun s₂) := by
    rw [hftc_cube s₂ s₃, hftc_phi s₂ s₃, ← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hs₂₃.le, intervalIntegral.integral_of_le hs₂₃.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hintL : IntegrableOn (fun s : ℝ => ψ s * (1 + 5 * s ^ (4 : ℕ))) (Set.Ioo s₂ s₃) volume :=
      (hψ_cont.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 4)))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hintR : IntegrableOn (fun s : ℝ => ψ s₂ * (1 + 5 * s ^ (4 : ℕ))) (Set.Ioo s₂ s₃) volume :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 4)))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hdiff_int : IntegrableOn (fun s : ℝ => ψ s₂ * (1 + 5 * s ^ (4 : ℕ)) - ψ s * (1 + 5 * s ^ (4 : ℕ)))
        (Set.Ioo s₂ s₃) volume := hintR.sub hintL
    have hpos : 0 < ∫ s in Set.Ioo s₂ s₃, (ψ s₂ * (1 + 5 * s ^ (4 : ℕ)) - ψ s * (1 + 5 * s ^ (4 : ℕ))) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ hdiff_int]
      · have hsupp : Set.Ioo s₂ s₃ ⊆ Function.support
            (fun s : ℝ => ψ s₂ * (1 + 5 * s ^ (4 : ℕ)) - ψ s * (1 + 5 * s ^ (4 : ℕ))) := by
          intro s hs
          have hlt : ψ s < ψ s₂ :=
            hψ_anti (lt_trans hsStar_lt hs₁₂) (lt_trans (lt_trans hsStar_lt hs₁₂) hs.1) hs.1
          have hfac : 0 < 1 + 5 * s ^ (4 : ℕ) := by positivity
          exact (sub_pos.mpr (mul_lt_mul_of_pos_right hlt hfac)).ne'
        rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hlt : ψ s < ψ s₂ :=
          hψ_anti (lt_trans hsStar_lt hs₁₂) (lt_trans (lt_trans hsStar_lt hs₁₂) hs.1) hs.1
        have hfac : 0 ≤ 1 + 5 * s ^ (4 : ℕ) := by positivity
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hlt.le hfac)
    rw [integral_sub hintR hintL] at hpos
    linarith
  have hmid_phi : phiFun s₂ - phiFun s₁ = phiFun s₃ - phiFun s₂ := by
    dsimp only [s₁, s₂, s₃]
    rw [phiFun_sInv hV₁_nn, phiFun_sInv hV₂_nn, phiFun_sInv hV₃_nn]
    dsimp only [V₂]
    ring
  dsimp only [hFun]
  change (s₁ ^ (3 : ℕ) + s₃ ^ (3 : ℕ)) / 2 < s₂ ^ (3 : ℕ)
  rw [hmid_phi] at hleft
  linarith

end TfcTf128Aux
end
