import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TfcRemark11Aux

open MeasureTheory Set

private lemma lintegral_gamma_scaled {u γ : ℝ} (hu : 0 < u) (hγ : 0 < γ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * u) * t ^ (γ - 1)) =
      ENNReal.ofReal (Real.Gamma γ * u ^ (-γ)) := by
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hγ
  have hgam : Real.Gamma γ = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (γ - 1) :=
    Real.Gamma_eq_integral hγ
  have hcomp : ∫ t in Ioi (0 : ℝ), Real.exp (-(u * t)) * (u * t) ^ (γ - 1) =
      u⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (γ - 1) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (0 : ℝ) hu
    simpa [mul_zero] using h1
  have hfun : EqOn (fun t : ℝ => Real.exp (-t * u) * t ^ (γ - 1))
      (fun t : ℝ => u ^ (1 - γ) * (Real.exp (-(u * t)) * (u * t) ^ (γ - 1))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only
    rw [Real.mul_rpow hu.le ht0.le]
    have hmul : -t * u = -(u * t) := by ring
    rw [hmul]
    have hpow : u ^ (1 - γ) * u ^ (γ - 1) = 1 := by
      rw [← Real.rpow_add hu]
      simp
    calc
      Real.exp (-(u * t)) * t ^ (γ - 1)
          = (u ^ (1 - γ) * u ^ (γ - 1)) * (Real.exp (-(u * t)) * t ^ (γ - 1)) := by
            rw [hpow, one_mul]
      _ = u ^ (1 - γ) * (Real.exp (-(u * t)) * (u ^ (γ - 1) * t ^ (γ - 1))) := by ring
  have hscale : ∫ t in Ioi (0 : ℝ), Real.exp (-t * u) * t ^ (γ - 1) =
      Real.Gamma γ * u ^ (-γ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hcomp, ← hgam]
    have hu1 : u ^ (1 - γ) * u⁻¹ = u ^ (-γ) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu]
      congr 1
      ring
    calc
      u ^ (1 - γ) * (u⁻¹ * Real.Gamma γ) = (u ^ (1 - γ) * u⁻¹) * Real.Gamma γ := by ring
      _ = Real.Gamma γ * u ^ (-γ) := by rw [hu1, mul_comm]
  have hint_t : IntegrableOn (fun t : ℝ => Real.exp (-t * u) * t ^ (γ - 1)) (Ioi 0) volume := by
    have hind : Integrable (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (u * t)) volume :=
      (hint_g.integrable_indicator measurableSet_Ioi).comp_mul_left' hu.ne'
    have hind_eq : (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s : ℝ => Real.exp (-s) * s ^ (γ - 1)) (u * t)) =
        (Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-(u * t)) * (u * t) ^ (γ - 1)) := by
      funext t
      by_cases ht : 0 < t
      · have hut : 0 < u * t := mul_pos hu ht
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hut), Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · have hut : ¬ (0 < u * t) := fun h => ht ((mul_pos_iff_of_pos_left hu).mp h)
        rw [Set.indicator_of_notMem (show u * t ∉ Ioi (0 : ℝ) from hut),
            Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    rw [hind_eq, integrable_indicator_iff measurableSet_Ioi] at hind
    have hind_mul : IntegrableOn (fun t : ℝ => u ^ (1 - γ) * (Real.exp (-(u * t)) * (u * t) ^ (γ - 1)))
        (Ioi 0) volume := hind.const_mul (u ^ (1 - γ))
    exact hind_mul.congr_fun hfun.symm measurableSet_Ioi
  rw [← hscale, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  positivity

private lemma lintegral_gaussian_euclidean {N : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.sqrt (Real.pi / b)) ^ N) := by
  have hvp : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) volume volume :=
    PiLp.volume_preserving_toLp (Fin N)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_norm.measurable.pow_const 2)))
  have htrans : ∫⁻ x : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) ∂volume =
      ∫⁻ y : Fin N → ℝ, ENNReal.ofReal (Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) ∂volume := by
    rw [← hvp.lintegral_comp hmeas]
    congr 1
    funext y
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [htrans]
  have hprod_eq : (fun y : Fin N → ℝ => Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) =
      (fun y : Fin N → ℝ => ∏ i : Fin N, Real.exp (-b * (y i) ^ 2)) := by
    funext y
    rw [Finset.mul_sum, Real.exp_sum]
  have hint_pi : Integrable (fun y : Fin N → ℝ => Real.exp (-b * ∑ i : Fin N, (y i) ^ 2)) volume := by
    rw [hprod_eq]
    exact Integrable.fintype_prod (E := ℝ) (ι := Fin N)
      (μ := fun _ : Fin N => (volume : Measure ℝ))
      (f := fun _ r => Real.exp (-b * r ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hb)
  have hint_val : ∫ y : Fin N → ℝ, Real.exp (-b * ∑ i : Fin N, (y i) ^ 2) ∂volume =
      (Real.sqrt (Real.pi / b)) ^ N := by
    rw [hprod_eq,
        MeasureTheory.integral_fintype_prod_volume_eq_pow (f := fun r : ℝ => Real.exp (-b * r ^ 2)),
        Fintype.card_fin, integral_gaussian b]
  rw [← hint_val, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pi]
  exact Filter.Eventually.of_forall fun y => (Real.exp_pos _).le

private lemma lintegral_gaussian_shifted {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) {b : ℝ} (hb : 0 < b) :
    ∫⁻ y : EuclideanSpace ℝ (Fin N), ENNReal.ofReal (Real.exp (-b * ‖y - x₀‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.sqrt (Real.pi / b)) ^ N) := by
  rw [MeasureTheory.lintegral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin N) =>
      ENNReal.ofReal (Real.exp (-b * ‖y‖ ^ 2))) x₀]
  exact lintegral_gaussian_euclidean hb

private lemma volume_singleton_euclidean {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) {x} = 0 := by
  have hvp : MeasurePreserving (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) volume volume :=
    PiLp.volume_preserving_toLp (Fin N)
  let y : Fin N → ℝ := WithLp.ofLp x
  have hpre : (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ⁻¹' {x} = {y} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, y]
    exact ⟨fun h => by rw [← h], fun h => by rw [h]⟩
  rw [← hvp.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet, hpre]
  have hpi : ({y} : Set (Fin N → ℝ)) = Set.univ.pi (fun i : Fin N => ({y i} : Set ℝ)) := by
    ext z
    simp [funext_iff]
  rw [hpi]
  change MeasureTheory.Measure.pi (fun _ : Fin N => (volume : Measure ℝ))
    (Set.univ.pi (fun i : Fin N => ({y i} : Set ℝ))) = 0
  rw [MeasureTheory.Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hN⟩ : Fin N)) ?_
  exact measure_singleton (y ⟨0, hN⟩)

private lemma lintegral_comp_mul_left_Ioi {u : ℝ} (hu : 0 < u) (f : ℝ → ENNReal)
    (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), f t = ENNReal.ofReal u * ∫⁻ w in Ioi (0 : ℝ), f (u * w) := by
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
  have hg_meas : Measurable ((Ioi (0 : ℝ)).indicator f) := hf.indicator measurableSet_Ioi
  have hmap : Measure.map (fun w : ℝ => u * w) (volume : Measure ℝ) =
      ENNReal.ofReal |u⁻¹| • (volume : Measure ℝ) :=
    Real.map_volume_mul_left hu.ne'
  have hmul_meas : Measurable (fun w : ℝ => u * w) := measurable_const.mul measurable_id
  have hcomp : ∫⁻ w : ℝ, (Ioi (0 : ℝ)).indicator f (u * w) ∂volume =
      ENNReal.ofReal |u⁻¹| * ∫⁻ t : ℝ, (Ioi (0 : ℝ)).indicator f t ∂volume := by
    have h1 := MeasureTheory.lintegral_map (μ := (volume : Measure ℝ)) hg_meas hmul_meas
    rw [hmap, MeasureTheory.lintegral_smul_measure] at h1
    simpa [smul_eq_mul] using h1.symm
  have hind : (fun w : ℝ => (Ioi (0 : ℝ)).indicator f (u * w)) =
      (Ioi (0 : ℝ)).indicator (fun w => f (u * w)) := by
    funext w
    by_cases hw : 0 < w
    · have huw : 0 < u * w := mul_pos hu hw
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr huw), Set.indicator_of_mem (Set.mem_Ioi.mpr hw)]
    · have huw : ¬ (0 < u * w) := fun h => hw ((mul_pos_iff_of_pos_left hu).mp h)
      rw [Set.indicator_of_notMem (show u * w ∉ Ioi (0 : ℝ) from huw),
          Set.indicator_of_notMem (show w ∉ Ioi (0 : ℝ) from hw)]
  rw [hind] at hcomp
  rw [hcomp, abs_of_pos (inv_pos.mpr hu), ← mul_assoc, ← ENNReal.ofReal_mul hu.le,
      mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]

private lemma lintegral_beta_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b))) =
      ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hab : 0 < a + b := by linarith
  have hGam_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGam_b : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hGam_ab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos hab
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ENNReal := fun s r =>
    ENNReal.ofReal (Real.exp (-r * (1 + s)) *
      (if 0 < r then Real.exp (Real.log r * (a + b - 1)) else 0) *
      (if 0 < s then Real.exp (Real.log s * (a - 1)) else 0))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun z : ℝ × ℝ => Real.exp (-z.2 * (1 + z.1))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_snd.neg).mul (measurable_const.add measurable_fst))
    have h2 : Measurable (fun z : ℝ × ℝ =>
        if 0 < z.2 then Real.exp (Real.log z.2 * (a + b - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_snd
    have h3 : Measurable (fun z : ℝ × ℝ =>
        if 0 < z.1 then Real.exp (Real.log z.1 * (a - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_fst
    exact (h1.mul h2).mul h3
  have hswap : ∫⁻ s : ℝ, ∫⁻ r : ℝ, F s r ∂ν ∂ν = ∫⁻ r : ℝ, ∫⁻ s : ℝ, F s r ∂ν ∂ν :=
    MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable
  have hlhs : ∫⁻ s : ℝ, ∫⁻ r : ℝ, F s r ∂ν ∂ν =
      ENNReal.ofReal (Real.Gamma (a + b)) *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b))) := by
    have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ r : ℝ, F s r ∂ν =
        ENNReal.ofReal (Real.Gamma (a + b)) *
          ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b))) := by
      intro s hs
      have hs0 : 0 < s := hs
      have h1s : 0 < 1 + s := by linarith
      have hsplit : ∀ r ∈ Ioi (0 : ℝ), F s r =
          ENNReal.ofReal (s ^ (a - 1)) *
            ENNReal.ofReal (Real.exp (-r * (1 + s)) * r ^ (a + b - 1)) := by
        intro r hr
        have hr0 : 0 < r := hr
        dsimp only [F]
        simp only [hr0, hs0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos hr0, ← Real.rpow_def_of_pos hs0,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      change ∫⁻ r in Ioi (0 : ℝ), F s r = _
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hsplit,
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gamma_scaled h1s hab, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hGam_ab.le]
      congr 1
      ring
    change ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r : ℝ, F s r ∂ν = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner]
    exact MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hrhs : ∫⁻ r : ℝ, ∫⁻ s : ℝ, F s r ∂ν ∂ν = ENNReal.ofReal (Real.Gamma a * Real.Gamma b) := by
    have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ s : ℝ, F s r ∂ν =
        ENNReal.ofReal (Real.Gamma a) *
          ENNReal.ofReal (Real.exp (-r * 1) * r ^ (b - 1)) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hsplit : ∀ s ∈ Ioi (0 : ℝ), F s r =
          ENNReal.ofReal (Real.exp (-r) * r ^ (a + b - 1)) *
            ENNReal.ofReal (Real.exp (-s * r) * s ^ (a - 1)) := by
        intro s hs
        have hs0 : 0 < s := hs
        dsimp only [F]
        simp only [hr0, hs0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos hr0, ← Real.rpow_def_of_pos hs0,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-r * (1 + s)) = Real.exp (-r) * Real.exp (-s * r) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      change ∫⁻ s in Ioi (0 : ℝ), F s r = _
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hsplit,
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gamma_scaled hr0 ha, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hGam_a.le]
      congr 1
      have hr_pow : r ^ (a + b - 1) * r ^ (-a) = r ^ (b - 1) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring
      calc
        Real.exp (-r) * r ^ (a + b - 1) * (Real.Gamma a * r ^ (-a))
            = Real.Gamma a * (Real.exp (-r) * (r ^ (a + b - 1) * r ^ (-a))) := by ring
        _ = Real.Gamma a * (Real.exp (-r * 1) * r ^ (b - 1)) := by rw [hr_pow, mul_one]
    change ∫⁻ r in Ioi (0 : ℝ), ∫⁻ s : ℝ, F s r ∂ν = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gamma_scaled one_pos hb, Real.one_rpow, mul_one,
        ← ENNReal.ofReal_mul hGam_a.le]
  have heq : ENNReal.ofReal (Real.Gamma (a + b)) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b))) =
      ENNReal.ofReal (Real.Gamma (a + b)) *
        ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
    rw [← hlhs, hswap, hrhs, ← ENNReal.ofReal_mul hGam_ab.le, mul_div_cancel₀ _ hGam_ab.ne']
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hGam_ab).ne' ENNReal.ofReal_ne_top).mp heq

private lemma lintegral_beta_scaled {a b A : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a - 1) * (1 + A * w) ^ (-(a + b))) =
      ENNReal.ofReal (A ^ (-a) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
  have hmeas_s : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b)))) := by
    have h1 : Measurable (fun s : ℝ => s ^ (a - 1)) := measurable_id.pow_const (a - 1)
    have h2 : Measurable (fun s : ℝ => (1 + s) ^ (-(a + b))) :=
      (measurable_const.add measurable_id).pow_const (-(a + b))
    exact ENNReal.measurable_ofReal.comp (h1.mul h2)
  have hcomp := lintegral_comp_mul_left_Ioi hA
    (fun s : ℝ => ENNReal.ofReal (s ^ (a - 1) * (1 + s) ^ (-(a + b)))) hmeas_s
  rw [lintegral_beta_Ioi ha hb] at hcomp
  have hrew : ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal ((A * w) ^ (a - 1) * (1 + A * w) ^ (-(a + b))) =
      ENNReal.ofReal (A ^ (a - 1)) *
        ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a - 1) * (1 + A * w) ^ (-(a + b))) := by
    have hfun : ∀ w ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((A * w) ^ (a - 1) * (1 + A * w) ^ (-(a + b))) =
          ENNReal.ofReal (A ^ (a - 1)) *
            ENNReal.ofReal (w ^ (a - 1) * (1 + A * w) ^ (-(a + b))) := by
      intro w hw
      have hw0 : 0 < w := hw
      rw [Real.mul_rpow hA.le hw0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hfun,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hrew, ← mul_assoc, ← ENNReal.ofReal_mul hA.le] at hcomp
  have hApow : A * A ^ (a - 1) = A ^ a := by
    rw [show A * A ^ (a - 1) = A ^ (1 : ℝ) * A ^ (a - 1) by simp, ← Real.rpow_add hA]
    congr 1
    ring
  rw [hApow] at hcomp
  have hAa_pos : 0 < A ^ a := Real.rpow_pos_of_pos hA a
  have hmul : ENNReal.ofReal (A ^ a) *
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (a - 1) * (1 + A * w) ^ (-(a + b))) =
      ENNReal.ofReal (A ^ a) *
        ENNReal.ofReal (A ^ (-a) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by
    rw [← hcomp, ← ENNReal.ofReal_mul hAa_pos.le]
    congr 1
    have hinv : A ^ a * A ^ (-a) = 1 := by
      rw [← Real.rpow_add hA]
      simp
    calc
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)
          = (A ^ a * A ^ (-a)) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
            rw [hinv, one_mul]
      _ = A ^ a * (A ^ (-a) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b))) := by ring
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hAa_pos).ne' ENNReal.ofReal_ne_top).mp hmul

private lemma norm_sq_complete_square {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) :
    t * ‖x - y‖ ^ 2 + u * ‖y‖ ^ 2 =
      (t + u) * ‖y - (t / (t + u)) • x‖ ^ 2 + (t * u / (t + u)) * ‖x‖ ^ 2 := by
  have htu : t + u ≠ 0 := by linarith
  simp_rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  field_simp [htu]
  ring

private lemma lintegral_riesz_inner_uw {n α r2 : ℝ} (hn_pos : 0 < n) (hα0 : 0 < α)
    (hαn : α < n) (hr2 : 0 ≤ r2) :
    let m := n - α
    let γ₁ := m / 2
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-u * (1 + w / (w + 1) * r2)) *
        u ^ (n / 2) * w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2)) =
      ENNReal.ofReal (Real.Gamma γ₁ * Real.Gamma (α / 2) / 2 *
        (1 + r2) ^ (-(m + 2) / 2) * (n + α * r2)) := by
  intro m γ₁
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; linarith
  have hGam₁ : 0 < Real.Gamma γ₁ := Real.Gamma_pos_of_pos hγ₁_pos
  have hGam_α : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGam_n : 0 < Real.Gamma (n / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let H : ℝ → ℝ → ENNReal := fun u w =>
    ENNReal.ofReal (Real.exp (-u * (1 + w / (w + 1) * r2)) *
      (if 0 < u then Real.exp (Real.log u * (n / 2)) else 0) *
      (if 0 < w then Real.exp (Real.log w * (γ₁ - 1)) else 0) *
      (if 0 < w + 1 then Real.exp (Real.log (w + 1) * (-n / 2)) else 0))
  have hH_meas : Measurable (Function.uncurry H) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun z : ℝ × ℝ => Real.exp (-z.1 * (1 + z.2 / (z.2 + 1) * r2))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_fst.neg).mul (measurable_const.add
          ((measurable_snd.div (measurable_snd.add measurable_const)).mul measurable_const)))
    have h2 : Measurable (fun z : ℝ × ℝ =>
        if 0 < z.1 then Real.exp (Real.log z.1 * (n / 2)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_fst
    have h3 : Measurable (fun z : ℝ × ℝ =>
        if 0 < z.2 then Real.exp (Real.log z.2 * (γ₁ - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_snd
    have h4 : Measurable (fun z : ℝ × ℝ =>
        if 0 < z.2 + 1 then Real.exp (Real.log (z.2 + 1) * (-n / 2)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp (measurable_snd.add measurable_const)
    exact ((h1.mul h2).mul h3).mul h4
  have hH_eq : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-u * (1 + w / (w + 1) * r2)) *
          u ^ (n / 2) * w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2)) =
      ∫⁻ u : ℝ, ∫⁻ w : ℝ, H u w ∂ν ∂ν := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hw1 : 0 < w + 1 := by linarith
    dsimp only [H]
    simp only [hu0, hw0, hw1, ↓reduceIte]
    rw [← Real.rpow_def_of_pos hu0, ← Real.rpow_def_of_pos hw0, ← Real.rpow_def_of_pos hw1]
  rw [hH_eq, MeasureTheory.lintegral_lintegral_swap hH_meas.aemeasurable]
  let A : ℝ := 1 + r2
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hstep_u : ∀ w ∈ Ioi (0 : ℝ), ∫⁻ u : ℝ, H u w ∂ν =
      ENNReal.ofReal (Real.Gamma (n / 2 + 1)) *
        (ENNReal.ofReal (w ^ (γ₁ - 1) * (1 + A * w) ^ (-(n / 2 + 1))) +
         ENNReal.ofReal (w ^ ((γ₁ + 1) - 1) * (1 + A * w) ^ (-(n / 2 + 1)))) := by
    intro w hw
    have hw0 : 0 < w := hw
    have hw1 : 0 < w + 1 := by linarith
    have hB : 0 < 1 + w / (w + 1) * r2 := by positivity
    have hsplit : ∀ u ∈ Ioi (0 : ℝ), H u w =
        ENNReal.ofReal (w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2)) *
          ENNReal.ofReal (Real.exp (-u * (1 + w / (w + 1) * r2)) *
            u ^ ((n / 2 + 1) - 1)) := by
      intro u hu
      have hu0 : 0 < u := hu
      dsimp only [H]
      simp only [hu0, hw0, hw1, ↓reduceIte]
      rw [← Real.rpow_def_of_pos hu0, ← Real.rpow_def_of_pos hw0, ← Real.rpow_def_of_pos hw1,
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp_n : (n / 2 + 1) - 1 = n / 2 := by ring
      rw [hexp_n]
      ring
    change ∫⁻ u in Ioi (0 : ℝ), H u w = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hsplit,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gamma_scaled hB (by linarith : 0 < n / 2 + 1),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hGam_n.le]
    congr 1
    have hB_eq : 1 + w / (w + 1) * r2 = (1 + A * w) / (w + 1) := by
      dsimp [A]
      field_simp [hw1.ne']
      ring
    have h1Aw : 0 < 1 + A * w := by positivity
    have hB_pow : (1 + w / (w + 1) * r2) ^ (-(n / 2 + 1)) =
        (1 + A * w) ^ (-(n / 2 + 1)) * (w + 1) ^ (n / 2 + 1) := by
      rw [hB_eq, Real.div_rpow h1Aw.le hw1.le, div_eq_mul_inv, ← Real.rpow_neg hw1.le]
      congr 2
      ring
    have hw1_comb : (w + 1) ^ (-n / 2) * (w + 1) ^ (n / 2 + 1) = w + 1 := by
      rw [← Real.rpow_add hw1]
      have h1 : -n / 2 + (n / 2 + 1) = 1 := by ring
      rw [h1, Real.rpow_one]
    have hw_comb : w ^ (γ₁ - 1) * w = w ^ ((γ₁ + 1) - 1) := by
      rw [show w ^ (γ₁ - 1) * w = w ^ (γ₁ - 1) * w ^ (1 : ℝ) by simp, ← Real.rpow_add hw0]
      congr 1
      ring
    rw [hB_pow]
    calc
      w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2) *
          (Real.Gamma (n / 2 + 1) * ((1 + A * w) ^ (-(n / 2 + 1)) * (w + 1) ^ (n / 2 + 1)))
          = Real.Gamma (n / 2 + 1) * (w ^ (γ₁ - 1) * ((w + 1) ^ (-n / 2) * (w + 1) ^ (n / 2 + 1)) *
            (1 + A * w) ^ (-(n / 2 + 1))) := by ring
      _ = Real.Gamma (n / 2 + 1) * (w ^ (γ₁ - 1) * (w + 1) * (1 + A * w) ^ (-(n / 2 + 1))) := by
          rw [hw1_comb]
      _ = Real.Gamma (n / 2 + 1) * (w ^ (γ₁ - 1) * (1 + A * w) ^ (-(n / 2 + 1)) +
            (w ^ (γ₁ - 1) * w) * (1 + A * w) ^ (-(n / 2 + 1))) := by ring
      _ = Real.Gamma (n / 2 + 1) * (w ^ (γ₁ - 1) * (1 + A * w) ^ (-(n / 2 + 1)) +
            w ^ ((γ₁ + 1) - 1) * (1 + A * w) ^ (-(n / 2 + 1))) := by rw [hw_comb]
  change ∫⁻ w in Ioi (0 : ℝ), ∫⁻ u : ℝ, H u w ∂ν = _
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hstep_u,
      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm1 : Measurable (fun w : ℝ =>
      ENNReal.ofReal (w ^ (γ₁ - 1) * (1 + A * w) ^ (-(n / 2 + 1)))) := by
    have h1 : Measurable (fun w : ℝ => w ^ (γ₁ - 1)) := measurable_id.pow_const (γ₁ - 1)
    have h2 : Measurable (fun w : ℝ => (1 + A * w) ^ (-(n / 2 + 1))) :=
      (measurable_const.add (measurable_const.mul measurable_id)).pow_const (-(n / 2 + 1))
    exact ENNReal.measurable_ofReal.comp (h1.mul h2)
  rw [MeasureTheory.lintegral_add_left hm1]
  have hsum1 : γ₁ + (α / 2 + 1) = n / 2 + 1 := by dsimp [γ₁, m]; ring
  have hsum2 : (γ₁ + 1) + α / 2 = n / 2 + 1 := by dsimp [γ₁, m]; ring
  have hb1 := lintegral_beta_scaled hγ₁_pos (by linarith : 0 < α / 2 + 1) hA_pos
  rw [hsum1] at hb1
  have hb2 := lintegral_beta_scaled (by linarith : 0 < γ₁ + 1) (by linarith : 0 < α / 2) hA_pos
  rw [hsum2] at hb2
  rw [hb1, hb2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hGam_n.le]
  congr 1
  have hGα1 : Real.Gamma (α / 2 + 1) = (α / 2) * Real.Gamma (α / 2) :=
    Real.Gamma_add_one (by linarith)
  have hGγ1 : Real.Gamma (γ₁ + 1) = γ₁ * Real.Gamma γ₁ :=
    Real.Gamma_add_one hγ₁_pos.ne'
  have hA_split : A ^ (-γ₁) = A ^ (-(m + 2) / 2) * A := by
    rw [show A ^ (-(m + 2) / 2) * A = A ^ (-(m + 2) / 2) * A ^ (1 : ℝ) by simp,
        ← Real.rpow_add hA_pos]
    congr 1
    dsimp [γ₁]
    ring
  have hA_split2 : A ^ (-(γ₁ + 1)) = A ^ (-(m + 2) / 2) := by
    congr 1
    dsimp [γ₁]
    ring
  rw [hGα1, hGγ1, hA_split, hA_split2]
  have hGn_ne : Real.Gamma (n / 2 + 1) ≠ 0 := hGam_n.ne'
  field_simp [hGn_ne]
  dsimp [A, γ₁, m]
  ring

set_option maxHeartbeats 800000 in
private lemma lintegral_riesz_bubble {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α)
    (hαN : α < (N : ℝ)) (x : EuclideanSpace ℝ (Fin N)) :
    let n : ℝ := N
    let m := n - α
    let γ₂ := (n + α + 2) / 2
    ∫⁻ y : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
        (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₂)) ∂volume =
      ENNReal.ofReal (Real.pi ^ (n / 2) * Real.Gamma (α / 2) / (2 * Real.Gamma γ₂) *
        (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m + 2) / 2) * (n + α * ‖x‖ ^ (2 : ℕ))) := by
  intro n m γ₂
  let γ₁ : ℝ := m / 2
  have hn_pos : (0 : ℝ) < n := by dsimp [n]; exact_mod_cast hN
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hγ₁_pos : 0 < γ₁ := by dsimp [γ₁]; linarith
  have hγ₂_pos : 0 < γ₂ := by dsimp [γ₂]; linarith
  have hGam₁ : 0 < Real.Gamma γ₁ := Real.Gamma_pos_of_pos hγ₁_pos
  have hGam₂ : 0 < Real.Gamma γ₂ := Real.Gamma_pos_of_pos hγ₂_pos
  have hGam_α : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
  let X := EuclideanSpace ℝ (Fin N)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let G : X → ℝ × ℝ → ENNReal := fun y p =>
    ENNReal.ofReal (Real.exp (-p.1 * ‖x - y‖ ^ 2 - p.2 * (1 + ‖y‖ ^ 2)) *
      (if 0 < p.1 then Real.exp (Real.log p.1 * (γ₁ - 1)) else 0) *
      (if 0 < p.2 then Real.exp (Real.log p.2 * (γ₂ - 1)) else 0))
  have hG_meas : Measurable (Function.uncurry G) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun z : X × (ℝ × ℝ) =>
        Real.exp (-z.2.1 * ‖x - z.1‖ ^ 2 - z.2.2 * (1 + ‖z.1‖ ^ 2))) := by
      refine Real.continuous_exp.measurable.comp ?_
      have hxsub : Measurable (fun z : X × (ℝ × ℝ) => ‖x - z.1‖ ^ 2) :=
        ((continuous_const.sub continuous_fst).norm.pow 2).measurable
      have hy : Measurable (fun z : X × (ℝ × ℝ) => 1 + ‖z.1‖ ^ 2) :=
        (continuous_const.add (continuous_fst.norm.pow 2)).measurable
      have ht : Measurable (fun z : X × (ℝ × ℝ) => -z.2.1) :=
        (measurable_fst.comp measurable_snd).neg
      have hu : Measurable (fun z : X × (ℝ × ℝ) => z.2.2) :=
        measurable_snd.comp measurable_snd
      exact (ht.mul hxsub).sub (hu.mul hy)
    have h2 : Measurable (fun z : X × (ℝ × ℝ) =>
        if 0 < z.2.1 then Real.exp (Real.log z.2.1 * (γ₁ - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp (measurable_fst.comp measurable_snd)
    have h3 : Measurable (fun z : X × (ℝ × ℝ) =>
        if 0 < z.2.2 then Real.exp (Real.log z.2.2 * (γ₂ - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp (measurable_snd.comp measurable_snd)
    exact (h1.mul h2).mul h3
  have hswap1 : ∫⁻ y : X, ∫⁻ p : ℝ × ℝ, G y p ∂(ν.prod ν) ∂volume =
      ∫⁻ p : ℝ × ℝ, ∫⁻ y : X, G y p ∂volume ∂(ν.prod ν) :=
    MeasureTheory.lintegral_lintegral_swap hG_meas.aemeasurable
  have hlhs : ∫⁻ y : X, ∫⁻ p : ℝ × ℝ, G y p ∂(ν.prod ν) ∂volume =
      ENNReal.ofReal (Real.Gamma γ₁ * Real.Gamma γ₂) *
        ∫⁻ y : X, ENNReal.ofReal ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
          (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₂)) ∂volume := by
    have hae_ne : ∀ᵐ y : X ∂volume, y ≠ x := by
      rw [ae_iff]
      have hset : {y : X | ¬ y ≠ x} = {x} := by ext y; simp
      rw [hset]
      exact volume_singleton_euclidean hN x
    have hae_eq : (fun y : X => ∫⁻ p : ℝ × ℝ, G y p ∂(ν.prod ν)) =ᵐ[volume]
        (fun y : X => ENNReal.ofReal (Real.Gamma γ₁ * Real.Gamma γ₂) *
          ENNReal.ofReal ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
            (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₂))) := by
      filter_upwards [hae_ne] with y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
      have hxy_norm : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
      have hxy_sq : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos hxy_norm
      have hy_sq : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hG_y_meas : Measurable (fun p : ℝ × ℝ => G y p) :=
        hG_meas.of_uncurry_left
      rw [MeasureTheory.lintegral_prod _ hG_y_meas.aemeasurable]
      have hinner_u : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ u : ℝ, G y (t, u) ∂ν =
          ENNReal.ofReal (Real.Gamma γ₂ * (1 + ‖y‖ ^ 2) ^ (-γ₂)) *
            ENNReal.ofReal (Real.exp (-t * ‖x - y‖ ^ 2) * t ^ (γ₁ - 1)) := by
        intro t ht
        have ht0 : 0 < t := ht
        have hsplit : ∀ u ∈ Ioi (0 : ℝ), G y (t, u) =
            ENNReal.ofReal (Real.exp (-t * ‖x - y‖ ^ 2) * t ^ (γ₁ - 1)) *
              ENNReal.ofReal (Real.exp (-u * (1 + ‖y‖ ^ 2)) * u ^ (γ₂ - 1)) := by
          intro u hu
          have hu0 : 0 < u := hu
          dsimp only [G]
          simp only [ht0, hu0, ↓reduceIte]
          rw [← Real.rpow_def_of_pos ht0, ← Real.rpow_def_of_pos hu0,
              ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp : Real.exp (-t * ‖x - y‖ ^ 2 - u * (1 + ‖y‖ ^ 2)) =
              Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-u * (1 + ‖y‖ ^ 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
        change ∫⁻ u in Ioi (0 : ℝ), G y (t, u) = _
        rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hsplit,
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_gamma_scaled hy_sq hγ₂_pos, mul_comm]
      change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u : ℝ, G y (t, u) ∂ν = _
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner_u,
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gamma_scaled hxy_sq hγ₁_pos,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      simp only [hxy, ↓reduceIte]
      congr 1
      have hpow : (‖x - y‖ ^ 2) ^ (-γ₁) = ‖x - y‖ ^ (α - n) := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_norm.le]
        congr 1
        dsimp [γ₁, m]
        ring
      rw [hpow]
      ring
    rw [MeasureTheory.lintegral_congr_ae hae_eq,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hrhs : ∫⁻ p : ℝ × ℝ, ∫⁻ y : X, G y p ∂volume ∂(ν.prod ν) =
      ENNReal.ofReal (Real.pi ^ (n / 2) * Real.Gamma γ₁ * Real.Gamma (α / 2) / 2 *
        (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m + 2) / 2) * (n + α * ‖x‖ ^ (2 : ℕ))) := by
    have hprod_meas : Measurable (fun p : ℝ × ℝ => ∫⁻ y : X, G y p ∂volume) :=
      hG_meas.lintegral_prod_left'
    rw [MeasureTheory.lintegral_prod_symm _ hprod_meas.aemeasurable]
    have hstep_y : ∀ u ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ y : X, G y (t, u) ∂volume =
          ENNReal.ofReal (Real.pi ^ (n / 2)) *
            ENNReal.ofReal (Real.exp (-u - t * u / (t + u) * ‖x‖ ^ 2) *
              t ^ (γ₁ - 1) * u ^ (γ₂ - 1) * (t + u) ^ (-n / 2)) := by
      intro u hu t ht
      have hu0 : 0 < u := hu
      have ht0 : 0 < t := ht
      have htu0 : 0 < t + u := by linarith
      have hsplit : ∀ y : X, G y (t, u) =
          ENNReal.ofReal (Real.exp (-u - t * u / (t + u) * ‖x‖ ^ 2) *
            t ^ (γ₁ - 1) * u ^ (γ₂ - 1)) *
          ENNReal.ofReal (Real.exp (-(t + u) * ‖y - (t / (t + u)) • x‖ ^ 2)) := by
        intro y
        dsimp only [G]
        simp only [ht0, hu0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos ht0, ← Real.rpow_def_of_pos hu0,
            ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hsq := norm_sq_complete_square x y ht0 hu0
        have hexp : Real.exp (-t * ‖x - y‖ ^ 2 - u * (1 + ‖y‖ ^ 2)) =
            Real.exp (-u - t * u / (t + u) * ‖x‖ ^ 2) *
              Real.exp (-(t + u) * ‖y - (t / (t + u)) • x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          linarith
        rw [hexp]
        ring
      simp_rw [hsplit]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gaussian_shifted ((t / (t + u)) • x) htu0,
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsqrt : (Real.sqrt (Real.pi / (t + u))) ^ N =
          Real.pi ^ (n / 2) * (t + u) ^ (-n / 2) := by
        rw [Real.sqrt_div Real.pi_pos.le, div_pow, div_eq_mul_inv]
        have hpi_pow : (Real.sqrt Real.pi) ^ N = Real.pi ^ (n / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          congr 1
          dsimp [n]
          ring
        have htu_pow : ((Real.sqrt (t + u)) ^ N)⁻¹ = (t + u) ^ (-n / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul htu0.le,
              ← Real.rpow_neg htu0.le]
          congr 1
          dsimp [n]
          ring
        rw [hpi_pow, htu_pow]
      rw [hsqrt]
      ring
    have hstep_t : ∀ u ∈ Ioi (0 : ℝ),
        ∫⁻ t : ℝ, ∫⁻ y : X, G y (t, u) ∂volume ∂ν =
          ENNReal.ofReal (Real.pi ^ (n / 2)) *
            ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u * (1 + w / (w + 1) * ‖x‖ ^ 2)) *
              u ^ (n / 2) * w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2)) := by
      intro u hu
      have hu0 : 0 < u := hu
      change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : X, G y (t, u) ∂volume = _
      rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (hstep_y u hu),
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have hmeas_t : Measurable (fun t : ℝ =>
          ENNReal.ofReal (Real.exp (-u - t * u / (t + u) * ‖x‖ ^ 2) *
            t ^ (γ₁ - 1) * u ^ (γ₂ - 1) * (t + u) ^ (-n / 2))) := by
        have hm1 : Measurable (fun t : ℝ => Real.exp (-u - t * u / (t + u) * ‖x‖ ^ 2)) :=
          Real.continuous_exp.measurable.comp
            (measurable_const.sub (((measurable_id.mul measurable_const).div
              (measurable_id.add measurable_const)).mul measurable_const))
        have hm2 : Measurable (fun t : ℝ => t ^ (γ₁ - 1)) := measurable_id.pow_const (γ₁ - 1)
        have hm3 : Measurable (fun t : ℝ => (t + u) ^ (-n / 2)) :=
          (measurable_id.add measurable_const).pow_const (-n / 2)
        exact ENNReal.measurable_ofReal.comp (((hm1.mul hm2).mul measurable_const).mul hm3)
      rw [lintegral_comp_mul_left_Ioi hu0 _ hmeas_t,
          ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw0 : 0 < w := hw
      have hw1 : 0 < w + 1 := by linarith
      rw [← ENNReal.ofReal_mul hu0.le]
      congr 1
      have hfrac : -u - u * w * u / (u * w + u) * ‖x‖ ^ 2 =
          -u * (1 + w / (w + 1) * ‖x‖ ^ 2) := by
        have h1 : u * w + u = u * (w + 1) := by ring
        rw [h1]
        field_simp [hu0.ne', hw1.ne']
        ring
      have hpow1 : (u * w) ^ (γ₁ - 1) = u ^ (γ₁ - 1) * w ^ (γ₁ - 1) :=
        Real.mul_rpow hu0.le hw0.le
      have hpow2 : (u * w + u) ^ (-n / 2) = u ^ (-n / 2) * (w + 1) ^ (-n / 2) := by
        have h1 : u * w + u = u * (w + 1) := by ring
        rw [h1, Real.mul_rpow hu0.le hw1.le]
      have hupow : u * u ^ (γ₁ - 1) * u ^ (γ₂ - 1) * u ^ (-n / 2) = u ^ (n / 2) := by
        rw [show u * u ^ (γ₁ - 1) = u ^ (1 : ℝ) * u ^ (γ₁ - 1) by simp,
            ← Real.rpow_add hu0, ← Real.rpow_add hu0, ← Real.rpow_add hu0]
        congr 1
        dsimp [γ₁, γ₂, m]
        ring
      rw [hfrac, hpow1, hpow2]
      calc
        u * (Real.exp (-u * (1 + w / (w + 1) * ‖x‖ ^ 2)) *
            (u ^ (γ₁ - 1) * w ^ (γ₁ - 1)) * u ^ (γ₂ - 1) *
            (u ^ (-n / 2) * (w + 1) ^ (-n / 2)))
            = Real.exp (-u * (1 + w / (w + 1) * ‖x‖ ^ 2)) *
              (u * u ^ (γ₁ - 1) * u ^ (γ₂ - 1) * u ^ (-n / 2)) *
              w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2) := by ring
        _ = Real.exp (-u * (1 + w / (w + 1) * ‖x‖ ^ 2)) *
            u ^ (n / 2) * w ^ (γ₁ - 1) * (w + 1) ^ (-n / 2) := by rw [hupow]
    change ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t : ℝ, ∫⁻ y : X, G y (t, u) ∂volume ∂ν = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hstep_t,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_riesz_inner_uw hn_pos hα0 hαN (sq_nonneg ‖x‖),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [γ₁, m]
    ring
  have hmain : ENNReal.ofReal (Real.Gamma γ₁ * Real.Gamma γ₂) *
      ∫⁻ y : X, ENNReal.ofReal ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
        (1 + ‖y‖ ^ (2 : ℕ)) ^ (-γ₂)) ∂volume =
      ENNReal.ofReal (Real.Gamma γ₁ * Real.Gamma γ₂) *
        ENNReal.ofReal (Real.pi ^ (n / 2) * Real.Gamma (α / 2) / (2 * Real.Gamma γ₂) *
          (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m + 2) / 2) * (n + α * ‖x‖ ^ (2 : ℕ))) := by
    rw [← hlhs, hswap1, hrhs, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hGam₁.ne', hGam₂.ne']
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (mul_pos hGam₁ hGam₂)).ne'
    ENNReal.ofReal_ne_top).mp hmain

private lemma integrable_bubble_power {N : ℕ} {a γ : ℝ} (ha : 0 < a) (hγ : (N : ℝ) / 2 < γ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) => (1 + ‖x‖ ^ 2 / a ^ 2) ^ (-γ)) volume := by
  let X := EuclideanSpace ℝ (Fin N)
  let f : X → ℝ := fun x => (1 + ‖x‖ ^ 2 / a ^ 2) ^ (-γ)
  have hγ_pos : 0 < γ := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hγN_pos : 0 < γ - (N : ℝ) / 2 := by linarith
  have hGam_pos : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ_pos
  have hf_nonneg : ∀ x : X, 0 ≤ f x := fun x => by dsimp only [f]; positivity
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine Continuous.rpow_const ?_ (fun x => Or.inl (by positivity : 1 + ‖x‖ ^ 2 / a ^ 2 ≠ 0))
    exact continuous_const.add ((continuous_norm.pow 2).div_const _)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : X → ℝ → ENNReal := fun x t =>
    ENNReal.ofReal (Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) *
      (if 0 < t then Real.exp (Real.log t * (γ - 1)) else 0))
  have hK_meas : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun z : X × ℝ => Real.exp (-z.2 * (1 + ‖z.1‖ ^ 2 / a ^ 2))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_snd.neg).mul (measurable_const.add
          (((continuous_norm.measurable.comp measurable_fst).pow_const 2).div_const _)))
    have h2 : Measurable (fun z : X × ℝ =>
        if 0 < z.2 then Real.exp (Real.log z.2 * (γ - 1)) else 0) :=
      (Measurable.ite measurableSet_Ioi
        (Real.continuous_exp.measurable.comp (Real.measurable_log.mul measurable_const))
        measurable_const).comp measurable_snd
    exact h1.mul h2
  have hswap : ∫⁻ x : X, ∫⁻ t : ℝ, K x t ∂ν ∂volume = ∫⁻ t : ℝ, ∫⁻ x : X, K x t ∂volume ∂ν :=
    MeasureTheory.lintegral_lintegral_swap hK_meas.aemeasurable
  have hlhs : ∫⁻ x : X, ∫⁻ t : ℝ, K x t ∂ν ∂volume =
      ENNReal.ofReal (Real.Gamma γ) * ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume := by
    have hinner : ∀ x : X, ∫⁻ t : ℝ, K x t ∂ν =
        ENNReal.ofReal (Real.Gamma γ) * ENNReal.ofReal (f x) := by
      intro x
      have hu : 0 < 1 + ‖x‖ ^ 2 / a ^ 2 := by positivity
      have hcongr : ∫⁻ t : ℝ, K x t ∂ν =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) * t ^ (γ - 1)) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        dsimp only [K]
        simp only [ht0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos ht0]
      rw [hcongr, lintegral_gamma_scaled hu hγ_pos, ENNReal.ofReal_mul hGam_pos.le]
    simp_rw [hinner]
    exact MeasureTheory.lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hf_cont.measurable)
  have hrhs : ∫⁻ t : ℝ, ∫⁻ x : X, K x t ∂volume ∂ν =
      ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x : X, K x t ∂volume =
        ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-t * 1) * t ^ ((γ - (N : ℝ) / 2) - 1)) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hb : 0 < t / a ^ 2 := by positivity
      have hsplit : ∀ x : X, K x t =
          ENNReal.ofReal (Real.exp (-t) * t ^ (γ - 1)) *
            ENNReal.ofReal (Real.exp (-(t / a ^ 2) * ‖x‖ ^ 2)) := by
        intro x
        dsimp only [K]
        simp only [ht0, ↓reduceIte]
        rw [← Real.rpow_def_of_pos ht0, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : Real.exp (-t * (1 + ‖x‖ ^ 2 / a ^ 2)) =
            Real.exp (-t) * Real.exp (-(t / a ^ 2) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      simp_rw [hsplit]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_gaussian_euclidean hb, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsqrt : (Real.sqrt (Real.pi / (t / a ^ 2))) ^ N =
          a ^ N * Real.pi ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2) := by
        have hsq : Real.sqrt (Real.pi / (t / a ^ 2)) = a * Real.sqrt Real.pi * (Real.sqrt t)⁻¹ := by
          have hrew : Real.pi / (t / a ^ 2) = a ^ 2 * Real.pi / t := by field_simp [ha.ne', ht0.ne']
          rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, div_eq_mul_inv]
        rw [hsq, mul_pow, mul_pow, inv_pow]
        have hpi_pow : (Real.sqrt Real.pi) ^ N = Real.pi ^ ((N : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
          congr 1
          ring
        have ht_pow : ((Real.sqrt t) ^ N)⁻¹ = t ^ (-(N : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
          congr 1
          ring
        rw [hpi_pow, ht_pow]
      rw [hsqrt]
      have ht_comb : t ^ (γ - 1) * t ^ (-(N : ℝ) / 2) = t ^ ((γ - (N : ℝ) / 2) - 1) := by
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      calc
        Real.exp (-t) * t ^ (γ - 1) * (a ^ N * Real.pi ^ ((N : ℝ) / 2) * t ^ (-(N : ℝ) / 2))
            = a ^ N * Real.pi ^ ((N : ℝ) / 2) * (Real.exp (-t) * (t ^ (γ - 1) * t ^ (-(N : ℝ) / 2))) := by ring
        _ = a ^ N * Real.pi ^ ((N : ℝ) / 2) * (Real.exp (-t * 1) * t ^ ((γ - (N : ℝ) / 2) - 1)) := by
            rw [ht_comb, mul_one]
    change ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : X, K x t ∂volume = _
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
        MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_gamma_scaled one_pos hγN_pos, Real.one_rpow, mul_one,
        ← ENNReal.ofReal_mul (by positivity)]
  have hmain_lin : ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume =
      ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2) / Real.Gamma γ) := by
    have heq : ENNReal.ofReal (Real.Gamma γ) * ∫⁻ x : X, ENNReal.ofReal (f x) ∂volume =
        ENNReal.ofReal (Real.Gamma γ) *
          ENNReal.ofReal (a ^ N * Real.pi ^ ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2) / Real.Gamma γ) := by
      rw [← hlhs, hswap, hrhs, ← ENNReal.ofReal_mul hGam_pos.le, mul_div_cancel₀ _ hGam_pos.ne']
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hGam_pos).ne' ENNReal.ofReal_ne_top).mp heq
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg), hmain_lin]
  exact ENNReal.ofReal_lt_top

end TfcRemark11Aux

open MeasureTheory Set TfcRemark11Aux

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.Remark11ExplicitStationary : (by
    classical
    exact
    ∀ (N : ℕ) (α : ℝ), 0 < N → 0 < α → α < (N : ℝ) →
    let n : ℝ := N;
    let X := EuclideanSpace ℝ (Fin N);
    let p := (n + α + 2) / (n + 1);
    let q := 2 * (n + 2) / (n + 1);
    let θ := ((n + α)*q - 2*n*p) / (n*p*(q-2));
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma ((n-α)/2) / (Real.pi^(n/2) * (2:ℝ)^α * Real.Gamma (α/2))
        * ‖z‖^(α-n);
    let m := n-α
    let c₀ := (2 : ℝ)^(-α) * Real.Gamma (m/2) / Real.Gamma ((n+α)/2)
    let v : X → ℝ := fun x => (1+‖x‖^(2:ℕ))^(-(n+1)/2)
    let I : (X → ℝ) → X → ℝ := fun u x => ∫ y : X, K (x-y)*|u y|^p
    (∀ x : X, I v x = c₀/(n+α) * (1+‖x‖^(2:ℕ))^(-(m+2)/2) * (n+α*‖x‖^(2:ℕ))) ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a^(q-2) = m/α ∧
      a^(2*p-2)*b^(-α) = (n+α)/(c₀*α) ∧
      let u : X → ℝ := fun x => a*v (b • x)
      let V := I u
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧ (∀ x, 0 < u x) ∧
      Continuous V ∧ (∀ x, V x = u x^(2-p) + u x^(q-p)) ∧
      (∀ x, u x + u x^(q-1) = V x * u x^(p-1)) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x,
        c₁*(1+‖x‖^(2:ℕ))^(-m/2) ≤ V x ∧
        V x ≤ c₂*(1+‖x‖^(2:ℕ))^(-m/2))) := by
  intro N α hN hα0 hαN
  intro n X p q θ K m c₀ v I
  have hn_pos : (0 : ℝ) < n := by dsimp [n]; exact_mod_cast hN
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hGam_m : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGam_α : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGam_nα : 0 < Real.Gamma ((n + α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGam_nα2 : 0 < Real.Gamma ((n + α + 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hv_pos : ∀ y : X, 0 < v y := fun y => by dsimp [v]; positivity
  have hv_pow_p : ∀ y : X, |v y| ^ p = (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((n + α + 2) / 2)) := by
    intro y
    rw [abs_of_pos (hv_pos y)]
    dsimp [v]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ (2 : ℕ))]
    congr 1
    dsimp [p]
    have hn1 : n + 1 ≠ 0 := by linarith
    field_simp [hn1]
  have hIv : ∀ x : X, I v x = c₀ / (n + α) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m + 2) / 2) * (n + α * ‖x‖ ^ (2 : ℕ)) := by
    intro x
    let C_K : ℝ := Real.Gamma ((n - α) / 2) / (Real.pi ^ (n / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2))
    have hCK_pos : 0 < C_K := by
      dsimp [C_K]
      have h1 : 0 < Real.Gamma ((n - α) / 2) := hGam_m
      positivity
    have hfun_eq : ∀ y : X, K (x - y) * |v y| ^ p =
        C_K * ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
          (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((n + α + 2) / 2))) := by
      intro y
      rw [hv_pow_p y]
      dsimp only [K, C_K]
      split_ifs <;> ring
    have hnonneg : ∀ y : X, 0 ≤ K (x - y) * |v y| ^ p := by
      intro y
      rw [hfun_eq y]
      split_ifs <;> positivity
    have hmeas : Measurable (fun y : X => K (x - y) * |v y| ^ p) := by
      have hfun : (fun y : X => K (x - y) * |v y| ^ p) =
          (fun y : X => C_K * ((if x - y = 0 then 0 else ‖x - y‖ ^ (α - n)) *
            (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((n + α + 2) / 2)))) := funext hfun_eq
      rw [hfun]
      have hset : MeasurableSet {y : X | x - y = 0} :=
        isClosed_eq (continuous_const.sub continuous_id) continuous_const |>.measurableSet
      have hm1 : Measurable (fun y : X => if x - y = 0 then (0 : ℝ) else ‖x - y‖ ^ (α - n)) :=
        Measurable.ite hset measurable_const
          (((continuous_const.sub continuous_id).norm.measurable).pow_const _)
      have hm2 : Measurable (fun y : X => (1 + ‖y‖ ^ (2 : ℕ)) ^ (-((n + α + 2) / 2))) :=
        ((continuous_const.add (continuous_norm.pow 2)).measurable).pow_const _
      exact measurable_const.mul (hm1.mul hm2)
    have hlin : ∫⁻ y : X, ENNReal.ofReal (K (x - y) * |v y| ^ p) ∂volume =
        ENNReal.ofReal (c₀ / (n + α) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m + 2) / 2) * (n + α * ‖x‖ ^ (2 : ℕ))) := by
      simp_rw [hfun_eq, ENNReal.ofReal_mul hCK_pos.le]
      rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_riesz_bubble hN hα0 hαN x, ← ENNReal.ofReal_mul hCK_pos.le]
      congr 1
      have hG_step : Real.Gamma ((n + α + 2) / 2) = ((n + α) / 2) * Real.Gamma ((n + α) / 2) := by
        have h1 : (n + α + 2) / 2 = (n + α) / 2 + 1 := by ring
        rw [h1]
        exact Real.Gamma_add_one (by linarith)
      have h2pow : (2 : ℝ) ^ (-α) = ((2 : ℝ) ^ α)⁻¹ := Real.rpow_neg (by norm_num) α
      dsimp only [C_K, c₀, m]
      rw [hG_step, h2pow]
      have hpi_ne : Real.pi ^ (n / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      have h2α_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hnα_ne : n + α ≠ 0 := by linarith
      field_simp [hpi_ne, h2α_ne, hGam_α.ne', hGam_nα.ne', hnα_ne]
      dsimp only [n]
    have hint : Integrable (fun y : X => K (x - y) * |v y| ^ p) volume := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg), hlin]
      exact ENNReal.ofReal_lt_top
    have hval := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)
    rw [hlin] at hval
    have hval' := congrArg ENNReal.toReal hval
    rw [ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg hnonneg),
        ENNReal.toReal_ofReal (by positivity)] at hval'
    exact hval'
  refine ⟨hIv, ?_⟩
  have hq_sub_2 : q - 2 = 2 / (n + 1) := by
    dsimp [q]
    have hn1 : n + 1 ≠ 0 := by linarith
    field_simp [hn1]
    ring
  have hq_sub_2_pos : 0 < q - 2 := by rw [hq_sub_2]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  let a : ℝ := (m / α) ^ (q - 2)⁻¹
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hm_pos hα0) _
  have ha_eq : a ^ (q - 2) = m / α := by
    dsimp [a]
    rw [← Real.rpow_mul (div_pos hm_pos hα0).le, inv_mul_cancel₀ hq_sub_2_pos.ne', Real.rpow_one]
  let b : ℝ := (a ^ (2 * p - 2) * (c₀ * α) / (n + α)) ^ α⁻¹
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hb_pow : b ^ (-α) = (n + α) / (a ^ (2 * p - 2) * (c₀ * α)) := by
    dsimp [b]
    rw [← Real.rpow_mul (by positivity : 0 ≤ a ^ (2 * p - 2) * (c₀ * α) / (n + α))]
    have hmul : α⁻¹ * -α = -1 := by field_simp [hα0.ne']
    rw [hmul, Real.rpow_neg_one, inv_div]
  have hab_eq : a ^ (2 * p - 2) * b ^ (-α) = (n + α) / (c₀ * α) := by
    rw [hb_pow]
    have ha2p_ne : a ^ (2 * p - 2) ≠ 0 := (Real.rpow_pos_of_pos ha_pos _).ne'
    have hcα_ne : c₀ * α ≠ 0 := (mul_pos hc₀_pos hα0).ne'
    field_simp [ha2p_ne, hcα_ne]
  refine ⟨a, b, ha_pos, hb_pos, ha_eq, hab_eq, ?_⟩
  intro u V
  have hu_pos : ∀ x : X, 0 < u x := fun x => mul_pos ha_pos (hv_pos (b • x))
  have hu_cont : Continuous u := by
    dsimp only [u, v]
    have hsmul : Continuous (fun x : X => b • x) := continuous_id.const_smul b
    have hbase : Continuous (fun x : X => 1 + ‖b • x‖ ^ (2 : ℕ)) :=
      continuous_const.add ((hsmul.norm).pow 2)
    exact continuous_const.mul (hbase.rpow_const (fun x => Or.inl (by positivity)))
  have hv_le_one : ∀ y : X, v y ≤ 1 := by
    intro y
    dsimp [v]
    have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ (2 : ℕ) := by linarith [sq_nonneg ‖y‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  have hint_sq : Integrable (fun x : X => ‖u x‖ ^ (2 : ℕ)) volume := by
    have hint_base : Integrable (fun x : X => (1 + ‖x‖ ^ 2 / (b⁻¹) ^ 2) ^ (-(n + 1))) volume :=
      integrable_bubble_power (inv_pos.mpr hb_pos) (by linarith : (N : ℝ) / 2 < n + 1)
    have hsq_eq : (fun x : X => ‖u x‖ ^ (2 : ℕ)) =
        (fun x : X => a ^ 2 * (1 + ‖x‖ ^ 2 / (b⁻¹) ^ 2) ^ (-(n + 1))) := by
      funext x
      rw [Real.norm_of_nonneg (hu_pos x).le]
      dsimp [u, v]
      rw [mul_pow, ← Real.rpow_natCast ((1 + ‖b • x‖ ^ (2 : ℕ)) ^ (-(n + 1) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
      congr 1
      have hnorm : ‖b • x‖ ^ (2 : ℕ) = ‖x‖ ^ 2 / (b⁻¹) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hb_pos.le, mul_pow, inv_pow, div_inv_eq_mul, mul_comm]
      have hexp : -(n + 1) / 2 * (2 : ℕ) = -(n + 1) := by push_cast; ring
      rw [hnorm, hexp]
    rw [hsq_eq]
    exact hint_base.const_mul (a ^ 2)
  have hmem2 : MemLp u 2 volume := by
    have h1 := (MeasureTheory.memLp_norm_rpow_iff (μ := (volume : Measure X)) (p := 2) (q := 2)
      hu_cont.aestronglyMeasurable (by norm_num) (by norm_num)).mp
    rw [ENNReal.div_self (by norm_num) (by norm_num), MeasureTheory.memLp_one_iff_integrable] at h1
    refine h1 ?_
    have heq : (fun x : X => ‖u x‖ ^ (2 : ENNReal).toReal) = (fun x : X => ‖u x‖ ^ (2 : ℕ)) := by
      funext x
      norm_num
    rw [heq]
    exact hint_sq
  have hmemq : MemLp u (ENNReal.ofReal q) volume := by
    have hq_ge_2 : 2 ≤ q := by linarith
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_neTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 := (MeasureTheory.memLp_norm_rpow_iff (μ := (volume : Measure X))
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal q)
      hu_cont.aestronglyMeasurable hq_ne0 hq_neTop).mp
    rw [ENNReal.div_self hq_ne0 hq_neTop, MeasureTheory.memLp_one_iff_integrable] at h1
    refine h1 ?_
    rw [ENNReal.toReal_ofReal hq_pos.le]
    refine Integrable.mono' (hint_sq.const_mul (a ^ (q - 2)))
      ((hu_cont.norm.rpow_const (fun x => Or.inl (norm_pos_iff.mpr (hu_pos x).ne').ne')).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    have hux : 0 < u x := hu_pos x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg hux.le]
    dsimp [u]
    rw [Real.mul_rpow ha_pos.le (hv_pos _).le, mul_pow]
    have hv_pow_le : v (b • x) ^ q ≤ v (b • x) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (hv_pos _) (hv_le_one _) hq_ge_2
    have hpow_a : a ^ (q - 2) * a ^ 2 = a ^ q := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos]
      congr 1
      norm_num
    rw [← mul_assoc, hpow_a, ← Real.rpow_natCast (v (b • x)) 2]
    exact mul_le_mul_of_nonneg_left hv_pow_le (Real.rpow_nonneg ha_pos.le q)
  have hV_scale : ∀ x : X, V x = a ^ p * b ^ (-α) * I v (b • x) := by
    intro x
    dsimp only [V, I]
    have hrew : (fun y : X => K (x - y) * |u y| ^ p) =
        (fun y : X => (a ^ p * b ^ (n - α)) * (K (b • x - b • y) * |v (b • y)| ^ p)) := by
      funext y
      have huv : |u y| ^ p = a ^ p * |v (b • y)| ^ p := by
        rw [abs_of_pos (hu_pos y), abs_of_pos (hv_pos (b • y))]
        dsimp [u]
        exact Real.mul_rpow ha_pos.le (hv_pos _).le
      have hK_scale : K (x - y) = b ^ (n - α) * K (b • x - b • y) := by
        dsimp only [K]
        have hsub : b • x - b • y = b • (x - y) := (smul_sub b x y).symm
        rw [hsub]
        by_cases hxy : x - y = 0
        · simp [hxy]
        · have hbxy : b • (x - y) ≠ 0 := smul_ne_zero hb_pos.ne' hxy
          simp only [hxy, hbxy, ↓reduceIte]
          rw [norm_smul, Real.norm_of_nonneg hb_pos.le,
              Real.mul_rpow hb_pos.le (norm_nonneg _)]
          have hb_comb : b ^ (n - α) * b ^ (α - n) = 1 := by
            rw [← Real.rpow_add hb_pos]
            have h0 : (n - α) + (α - n) = 0 := by ring
            rw [h0, Real.rpow_zero]
          calc
            Real.Gamma ((n - α) / 2) / (Real.pi ^ (n / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                ‖x - y‖ ^ (α - n)
                = (b ^ (n - α) * b ^ (α - n)) *
                  (Real.Gamma ((n - α) / 2) / (Real.pi ^ (n / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                    ‖x - y‖ ^ (α - n)) := by rw [hb_comb, one_mul]
            _ = b ^ (n - α) * (Real.Gamma ((n - α) / 2) / (Real.pi ^ (n / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2)) *
                (b ^ (α - n) * ‖x - y‖ ^ (α - n))) := by ring
      rw [huv, hK_scale]
      ring
    rw [hrew, integral_const_mul]
    have hcomp := MeasureTheory.Measure.integral_comp_smul (volume : Measure X)
      (fun z : X => K (b • x - z) * |v z| ^ p) b
    rw [hcomp, smul_eq_mul, finrank_euclideanSpace_fin]
    have hb_abs : |(b ^ N)⁻¹| = b ^ (-n) := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hb_pos N)), ← Real.rpow_natCast b N,
          ← Real.rpow_neg hb_pos.le]
    rw [hb_abs]
    have hb_comb : b ^ (n - α) * b ^ (-n) = b ^ (-α) := by
      rw [← Real.rpow_add hb_pos]
      congr 1
      ring
    calc
      a ^ p * b ^ (n - α) * (b ^ (-n) * ∫ z : X, K (b • x - z) * |v z| ^ p)
          = a ^ p * (b ^ (n - α) * b ^ (-n)) * ∫ z : X, K (b • x - z) * |v z| ^ p := by ring
      _ = a ^ p * b ^ (-α) * ∫ z : X, K (b • x - z) * |v z| ^ p := by rw [hb_comb]
  have hV_eq : ∀ x : X, V x = u x ^ (2 - p) + u x ^ (q - p) := by
    intro x
    rw [hV_scale x, hIv (b • x)]
    let R : ℝ := 1 + ‖b • x‖ ^ (2 : ℕ)
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hn_decomp : n + α * ‖b • x‖ ^ (2 : ℕ) = m + α * R := by
      dsimp [m, R]
      ring
    have hu_rpow1 : u x ^ (2 - p) = a ^ (2 - p) * R ^ (-m / 2) := by
      dsimp [u, v]
      rw [Real.mul_rpow ha_pos.le (by positivity), ← Real.rpow_mul hR_pos.le]
      congr 2
      dsimp [p, m]
      have hn1 : n + 1 ≠ 0 := by linarith
      field_simp [hn1]
      ring
    have hu_rpow2 : u x ^ (q - p) = a ^ (q - p) * R ^ (-(m + 2) / 2) := by
      dsimp [u, v]
      rw [Real.mul_rpow ha_pos.le (by positivity), ← Real.rpow_mul hR_pos.le]
      congr 2
      dsimp [p, q, m]
      have hn1 : n + 1 ≠ 0 := by linarith
      field_simp [hn1]
      ring
    have hR_shift : R ^ (-(m + 2) / 2) * R = R ^ (-m / 2) := by
      rw [show R ^ (-(m + 2) / 2) * R = R ^ (-(m + 2) / 2) * R ^ (1 : ℝ) by simp,
          ← Real.rpow_add hR_pos]
      congr 1
      ring
    have hcoeff1 : a ^ p * b ^ (-α) * (c₀ / (n + α)) * α = a ^ (2 - p) := by
      have h1 : a ^ p * b ^ (-α) = a ^ (2 - p) * (a ^ (2 * p - 2) * b ^ (-α)) := by
        rw [← mul_assoc, ← Real.rpow_add ha_pos]
        congr 2
        ring
      rw [h1, hab_eq]
      have hcα_ne : c₀ * α ≠ 0 := (mul_pos hc₀_pos hα0).ne'
      have hnα_ne : n + α ≠ 0 := by linarith
      field_simp [hcα_ne, hnα_ne]
    have hcoeff2 : a ^ p * b ^ (-α) * (c₀ / (n + α)) * m = a ^ (q - p) := by
      have hm_eq : m = α * a ^ (q - 2) := by
        rw [ha_eq]
        field_simp [hα0.ne']
      rw [hm_eq]
      calc
        a ^ p * b ^ (-α) * (c₀ / (n + α)) * (α * a ^ (q - 2))
            = (a ^ p * b ^ (-α) * (c₀ / (n + α)) * α) * a ^ (q - 2) := by ring
        _ = a ^ (2 - p) * a ^ (q - 2) := by rw [hcoeff1]
        _ = a ^ (q - p) := by
            rw [← Real.rpow_add ha_pos]
            congr 1
            ring
    rw [hu_rpow1, hu_rpow2, hn_decomp]
    calc
      a ^ p * b ^ (-α) * (c₀ / (n + α) * R ^ (-(m + 2) / 2) * (m + α * R))
          = (a ^ p * b ^ (-α) * (c₀ / (n + α)) * α) * (R ^ (-(m + 2) / 2) * R) +
            (a ^ p * b ^ (-α) * (c₀ / (n + α)) * m) * R ^ (-(m + 2) / 2) := by ring
      _ = a ^ (2 - p) * R ^ (-m / 2) + a ^ (q - p) * R ^ (-(m + 2) / 2) := by
          rw [hcoeff1, hcoeff2, hR_shift]
  have hV_cont : Continuous V := by
    have hV_fun : V = fun x => u x ^ (2 - p) + u x ^ (q - p) := funext hV_eq
    rw [hV_fun]
    exact (hu_cont.rpow_const (fun x => Or.inl (hu_pos x).ne')).add
      (hu_cont.rpow_const (fun x => Or.inl (hu_pos x).ne'))
  have hstat : ∀ x : X, u x + u x ^ (q - 1) = V x * u x ^ (p - 1) := by
    intro x
    have hux : 0 < u x := hu_pos x
    rw [hV_eq x, add_mul, ← Real.rpow_add hux, ← Real.rpow_add hux]
    have h1 : (2 - p) + (p - 1) = 1 := by ring
    have h2 : (q - p) + (p - 1) = q - 1 := by ring
    rw [h1, h2, Real.rpow_one]
  have htail : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : X,
      c₁ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ V x ∧ V x ≤ c₂ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
    let M : ℝ := max 1 (b ^ 2)
    let L : ℝ := min 1 (b ^ 2)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hL_pos : 0 < L := lt_min one_pos (sq_pos_of_pos hb_pos)
    refine ⟨a ^ (2 - p) * M ^ (-m / 2), (a ^ (2 - p) + a ^ (q - p)) * L ^ (-m / 2),
      by positivity, by positivity, fun x => ?_⟩
    let R : ℝ := 1 + ‖b • x‖ ^ (2 : ℕ)
    have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [sq_nonneg ‖b • x‖]
    have hR_pos : 0 < R := by linarith
    have hS_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by positivity
    have hR_eq : R = 1 + b ^ 2 * ‖x‖ ^ (2 : ℕ) := by
      dsimp [R]
      rw [norm_smul, Real.norm_of_nonneg hb_pos.le, mul_pow]
    have hR_le : R ≤ M * (1 + ‖x‖ ^ (2 : ℕ)) := by
      rw [hR_eq]
      have h1 : (1 : ℝ) ≤ M := le_max_left _ _
      have h2 : b ^ 2 ≤ M := le_max_right _ _
      nlinarith [sq_nonneg ‖x‖]
    have hL_le : L * (1 + ‖x‖ ^ (2 : ℕ)) ≤ R := by
      rw [hR_eq]
      have h1 : L ≤ 1 := min_le_left _ _
      have h2 : L ≤ b ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖x‖]
    have hV_form : V x = a ^ (2 - p) * R ^ (-m / 2) + a ^ (q - p) * R ^ (-(m + 2) / 2) := by
      rw [hV_eq x]
      have hu1 : u x ^ (2 - p) = a ^ (2 - p) * R ^ (-m / 2) := by
        dsimp [u, v]
        rw [Real.mul_rpow ha_pos.le (by positivity), ← Real.rpow_mul hR_pos.le]
        congr 2
        dsimp [p, m]
        have hn1 : n + 1 ≠ 0 := by linarith
        field_simp [hn1]
        ring
      have hu2 : u x ^ (q - p) = a ^ (q - p) * R ^ (-(m + 2) / 2) := by
        dsimp [u, v]
        rw [Real.mul_rpow ha_pos.le (by positivity), ← Real.rpow_mul hR_pos.le]
        congr 2
        dsimp [p, q, m]
        have hn1 : n + 1 ≠ 0 := by linarith
        field_simp [hn1]
        ring
      rw [hu1, hu2]
    have hR_pow_ge : M ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ R ^ (-m / 2) := by
      rw [← Real.mul_rpow hM_pos.le hS_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hR_pos hR_le (by linarith)
    have hR_pow_le : R ^ (-m / 2) ≤ L ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
      rw [← Real.mul_rpow hL_pos.le hS_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hL_pos hS_pos) hL_le (by linarith)
    have hR2_le : R ^ (-(m + 2) / 2) ≤ R ^ (-m / 2) :=
      Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith)
    constructor
    · rw [hV_form]
      have hterm2 : 0 ≤ a ^ (q - p) * R ^ (-(m + 2) / 2) := by positivity
      have hterm1 : a ^ (2 - p) * M ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤
          a ^ (2 - p) * R ^ (-m / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hR_pow_ge (by positivity)
      linarith
    · rw [hV_form]
      have h1 : a ^ (2 - p) * R ^ (-m / 2) + a ^ (q - p) * R ^ (-(m + 2) / 2) ≤
          (a ^ (2 - p) + a ^ (q - p)) * R ^ (-m / 2) := by
        have h2 := mul_le_mul_of_nonneg_left hR2_le (by positivity : 0 ≤ a ^ (q - p))
        linarith
      have h2 : (a ^ (2 - p) + a ^ (q - p)) * R ^ (-m / 2) ≤
          (a ^ (2 - p) + a ^ (q - p)) * L ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hR_pow_le (by positivity)
      exact le_trans h1 h2
  exact ⟨hmem2, hmemq, hu_pos, hV_cont, hV_eq, hstat, htail⟩
