import Mathlib

namespace Conjectures.Goldbach.Anon12Artin_aux

open MeasureTheory Set Filter

noncomputable section

def weight (y u v : ℝ) : ℝ :=
  let radius := ((1 : ℕ) : ℝ)*u^2 + ((1 : ℕ) : ℝ)*v^2
  if 3 ≤ radius ∧ radius ≤ y then 1 / (Real.log u * Real.log radius) else 0

def slice (y u : ℝ) : ℝ := ∫ v : ℝ, weight y u v

def disk (y : ℝ) : ℝ := (∫ u in Ici (2 : ℝ), slice y u) / 2

lemma weight_eq (y u v : ℝ) : weight y u v =
    if 3 ≤ u^2+v^2 ∧ u^2+v^2 ≤ y then 1/(Real.log u * Real.log (u^2+v^2)) else 0 := by
  simp [weight]

lemma weight_measurable (y : ℝ) : Measurable (Function.uncurry (weight y)) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1^2 + z.2^2) := by fun_prop
  have hs : MeasurableSet {z : ℝ × ℝ | 3 ≤ z.1^2 + z.2^2 ∧ z.1^2 + z.2^2 ≤ y} :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  change Measurable (fun z : ℝ × ℝ => weight y z.1 z.2)
  simp only [weight_eq]
  exact Measurable.ite hs (measurable_const.div (measurable_fst.log.mul hm.log)) measurable_const

def majorant (y cost : ℝ) :=
  (Icc (-Real.sqrt y) (Real.sqrt y)).indicator (fun _ => cost)

lemma majorant_integrable (y cost : ℝ) : Integrable (majorant y cost) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp))

lemma weight_bound {u : ℝ} (hu : 2 ≤ u) (y v : ℝ) :
    ‖weight y u v‖ ≤ majorant y (1 / (Real.log 2 * Real.log 3)) v := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [weight_eq]
  split
  · rename_i hregion
    have hmem : v ∈ Icc (-Real.sqrt y) (Real.sqrt y) :=
      abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [hregion.2]))
    have hlu := Real.log_le_log (by norm_num) hu
    have hlr := Real.log_le_log (by norm_num) hregion.1
    have hu' := hl.trans_le hlu
    have hr' := hr.trans_le hlr
    rw [majorant, indicator_of_mem hmem, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hlu hlr hr.le hu'.le)
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

lemma weight_integrable {u : ℝ} (hu : 2 ≤ u) (y : ℝ) : Integrable (weight y u) := by
  refine (majorant_integrable y _).mono' ?_ (Eventually.of_forall (weight_bound hu y))
  exact ((weight_measurable y).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

lemma slice_integrable (y : ℝ) : IntegrableOn (slice y) (Ici 2) := by
  let cost := ∫ v, majorant y (1 / (Real.log 2 * Real.log 3)) v
  refine (majorant_integrable y cost).restrict.mono'
    (weight_measurable y).stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  by_cases hmem : u ∈ Icc (-Real.sqrt y) (Real.sqrt y)
  · rw [majorant, indicator_of_mem hmem]
    exact norm_integral_le_of_norm_le (majorant_integrable y _)
      (Eventually.of_forall (weight_bound hu y))
  · have hout (v : ℝ) : weight y u v = 0 := by
      rw [weight_eq, ite_eq_right]
      intro hregion
      apply hmem
      exact abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [hregion.2]))
    simp [slice, hout, majorant, hmem]

lemma weight_mono {u X : ℝ} (hu : 2 ≤ u) (_hx : 0 ≤ X) (v : ℝ) :
    weight (X/2) u v ≤ weight X u v := by
  rw [weight_eq, weight_eq]
  have hlu := Real.log_pos (show 1 < u by linarith)
  have hlr := Real.log_pos (show 1 < u^2+v^2 by nlinarith [sq_nonneg v])
  split_ifs <;> first | exact le_rfl | positivity | grind

lemma slice_mono {u X : ℝ} (hu : 2 ≤ u) (hx : 0 ≤ X) : slice (X/2) u ≤ slice X u :=
  integral_mono (weight_integrable hu _) (weight_integrable hu _) (weight_mono hu hx)

lemma interval_lower {left right cost : ℝ} (hle : left ≤ right) {fn : ℝ → ℝ}
    (hi : IntegrableOn fn (Icc left right)) (hl : ∀ arg ∈ Icc left right, cost ≤ fn arg) :
    (right - left) * cost ≤ ∫ arg in Icc left right, fn arg := by
  have hh := setIntegral_mono_on (integrableOn_const (by simp)) hi measurableSet_Icc hl
  rwa [setIntegral_const, Real.volume_real_Icc_of_le hle, smul_eq_mul] at hh

lemma slice_lower {X u : ℝ} (hx : 16 ≤ X)
    (hu : u ∈ Icc (3*Real.sqrt X/4) (7*Real.sqrt X/8)) :
    (Real.sqrt X/4 - 0) * (1/(Real.log X)^2) ≤ slice X u - slice (X/2) u := by
  have hx0 : 0 < X := by linarith
  have hs : 4 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have he := Real.sq_sqrt hx0.le
  obtain ⟨hlo, hhi⟩ := hu
  have hu2 : 2 ≤ u := by linarith
  have hi := (weight_integrable hu2 X).sub (weight_integrable hu2 (X/2))
  unfold slice
  rw [← integral_sub (weight_integrable hu2 X) (weight_integrable hu2 (X/2))]
  refine le_trans (interval_lower (by linarith) hi.integrableOn ?_)
    (setIntegral_le_integral hi (Eventually.of_forall fun v => sub_nonneg.mpr
      (weight_mono hu2 hx0.le v)))
  rintro v ⟨hv, hv'⟩
  have hlo' : X/2 < u^2+v^2 := by nlinarith [sq_nonneg v]
  have hhi' : u^2+v^2 ≤ X := by
    nlinarith [sq_le_sq' (by linarith : -(7*Real.sqrt X/8) ≤ u) hhi,
      sq_le_sq' (by linarith : -(Real.sqrt X/4) ≤ v) hv']
  have hr : 3 ≤ u^2+v^2 := by linarith
  simp only [Pi.sub_apply, weight_eq, ite_eq_left (And.intro hr hhi'), not_le.mpr hlo',
    and_false, ite_false, sub_zero]
  have hlu := Real.log_pos (show 1 < u by linarith)
  have hlr := Real.log_pos (show 1 < u^2+v^2 by linarith)
  rw [sq]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul
    (Real.log_le_log (by linarith) (show u ≤ X by nlinarith))
    (Real.log_le_log (by linarith) hhi') hlr.le (Real.log_pos (by linarith)).le)

lemma disk_lower {X : ℝ} (hx : 16 ≤ X) :
    X / (Real.log X)^2 / 64 ≤ disk X - disk (X/2) := by
  have hx0 : 0 ≤ X := by linarith
  have hs : 4 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by linarith)
  have hi := (slice_integrable X).sub (slice_integrable (X/2))
  have hsub : Icc (3*Real.sqrt X/4) (7*Real.sqrt X/8) ⊆ Ici 2 :=
    fun _ hu => (show 2 ≤ 3*Real.sqrt X/4 by linarith).trans hu.1
  have hn : 0 ≤ᵐ[volume.restrict (Ici 2)] slice X - slice (X/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    exact sub_nonneg.mpr (slice_mono hu hx0)
  have hbound := (interval_lower (by linarith) (hi.mono_set hsub) (fun _ => slice_lower hx)).trans
    (setIntegral_mono_set hi hn (Eventually.of_forall hsub))
  rw [disk, disk, ← sub_div, ← integral_sub (slice_integrable X) (slice_integrable (X/2))]
  apply le_trans _ (div_le_div_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 2))
  apply le_of_eq
  rw [show (7*Real.sqrt X/8 - 3*Real.sqrt X/4) * ((Real.sqrt X/4 - 0) * (1/Real.log X^2)) =
      Real.sqrt X ^ 2 / 32 / Real.log X^2 by ring, Real.sq_sqrt hx0]
  ring

end

end Conjectures.Goldbach.Anon12Artin_aux
