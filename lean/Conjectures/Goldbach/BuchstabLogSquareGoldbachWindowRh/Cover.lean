import Conjectures.Goldbach.ShortIntervalFourFifthsGrh

/- The reflected moment comparison and window profile arguments below are adapted
from Conjectures.Goldbach.ShortIntervalFourFifthsGrh. We use the nonnegative
residual directly, and retain the logarithmic saving at arbitrarily large X. -/

open Real MeasureTheory Set GoldbachEnergy GoldbachEnergy.PowerError
open scoped ENNReal
namespace Conjectures.Goldbach.FourFifths.LogSquare

private theorem integral_fold {f : ℝ → ℝ} {a X : ℝ} (ha : a ≤ X / 2)
    (hf : IntervalIntegrable f volume a (X - a)) :
    (∫ t in a..X - a, f t) = ∫ t in a..X / 2, f t + f (X - t) := by
  have hmid : X / 2 ≤ X - a := by linarith
  have hab := ha.trans hmid
  have hl : IntervalIntegrable f volume a (X / 2) := by
    apply hf.mono_set
    rw [uIcc_of_le ha, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hmid
  have hr : IntervalIntegrable f volume (X / 2) (X - a) := by
    apply hf.mono_set
    rw [uIcc_of_le hmid, uIcc_of_le hab]
    exact Icc_subset_Icc ha le_rfl
  have hp : X - X / 2 = X / 2 := by ring
  have href : IntervalIntegrable (fun t => f (X - t)) volume a (X / 2) := by
    simpa only [sub_sub_cancel, hp] using hr.symm.comp_sub_left X
  rw [intervalIntegral.integral_add hl href, intervalIntegral.integral_comp_sub_left, hp,
    intervalIntegral.integral_add_adjacent_intervals hl hr]

private theorem integral_mirror {X a : ℝ} {w : ℝ → ℝ} (ha : a ≤ X / 2)
    (hw : ContinuousOn w (Icc a (X / 2))) :
    (∫ t in a..X-a, mirrorWeight X w t) = 2 * ∫ t in a..X/2, w t := by
  have hb : a ≤ X - a := by linarith
  have hc : ContinuousOn (mirrorWeight X w) (uIcc a (X-a)) := by
    rw [uIcc_of_le hb]
    apply hw.comp (continuous_id.min (continuous_const.sub continuous_id)).continuousOn
    intro t ht
    change min t (X-t) ∈ Icc a (X/2)
    constructor
    · exact le_min ht.1 (by linarith [ht.2])
    · rcases le_total t (X / 2) with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
  rw [integral_fold ha hc.intervalIntegrable, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  have h' : t ≤ X - t := by linarith [ht.2]
  dsimp [mirrorWeight]
  rw [sub_sub_cancel, min_eq_left h', min_eq_right h']
  ring

private theorem windowProfile_domain {X V : ℝ} (hx : 0 < X) (hV : 0 < V)
    {t : ℝ} (ht : t ∈ Icc (X * Real.exp (-V)) (X/2)) :
    Real.log (X/t) / V ∈ Icc 0 1 := by
  have ha := mul_pos hx (Real.exp_pos (-V))
  have htpos := ha.trans_le ht.1
  have hlow : 1 ≤ X/t := (one_le_div htpos).mpr (by linarith [ht.2])
  have hu : X/t ≤ Real.exp V := by
    apply (div_le_iff₀ htpos).mpr
    have h := mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos V).le
    rw [Real.exp_neg] at h
    convert h using 1; field_simp
  refine ⟨div_nonneg (Real.log_nonneg hlow) hV.le, (div_le_one hV).mpr ?_⟩
  exact (Real.log_le_log (div_pos hx htpos) hu).trans_eq (Real.log_exp _)

private theorem windowProfile_continuousOn {X V : ℝ} (hx : 0 < X) :
    ContinuousOn (windowProfile X V) (Icc (X * Real.exp (-V)) (X/2)) := by
  intro t ht
  have htpos := (mul_pos hx (Real.exp_pos (-V))).trans_le ht.1
  exact cosineWindowWeight_continuous.continuousAt.comp_continuousWithinAt
    (((continuousWithinAt_const.div continuousWithinAt_id htpos.ne').log
      (div_pos hx htpos).ne').div_const V)

private theorem windowProfile_monotoneOn {X V : ℝ} (hx : 0 < X) (hV : 0 < V) :
    MonotoneOn (windowProfile X V) (Icc (X * Real.exp (-V)) (X/2)) := by
  intro u hu v hv huv
  have hupos := (mul_pos hx (Real.exp_pos (-V))).trans_le hu.1
  have hvpos := hupos.trans_le huv
  apply cosineWindowWeight_antitoneOn (windowProfile_domain hx hV hv) (windowProfile_domain hx hV hu)
  exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hx hvpos)
    (div_le_div_of_nonneg_left hx.le hupos huv)) hV.le

theorem cover {X δ : ℝ} (hRH : RiemannHypothesis)
    (hX : 4 * 10 ^ 18 ≤ X) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hempty : ¬ ∃ n : ℕ, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + δ * X ∧ Represented n) :
    let L := Real.log X
    let V := 3 * Real.sqrt L
    2 * X * (1/2 - (955/100) / V^2 - Real.exp (-V)) - 2 * δ * X -
        Real.sqrt X * L^2 / (2 * Real.pi)
      ≤ reflectedWindowEnergy X V δ := by
  let L := Real.log X
  let V := 3 * Real.sqrt L
  let a := X * Real.exp (-V)
  let w := windowProfile X V
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hlog : 9 ≤ L := le_trans (by norm_num) (log_lower hX)
  have hs : 3 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have hV : 0 < V := by dsimp [V]; linarith
  have hp2 : Real.log 2 ≤ V := by dsimp [V]; linarith [Real.log_two_lt_d9]
  have hap : a ≤ X / 2 := by
    have hh := Real.exp_le_exp.mpr (neg_le_neg hp2)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh hx.le
  have hw := windowProfile_continuousOn (V := V) hx
  have hm := windowProfile_monotoneOn hx hV
  have hweight (t : ℝ) (ht : t ∈ Icc a (X/2)) : 0 ≤ w t ∧ w t ≤ 1 :=
    ⟨cosineWindowWeight_nonneg (windowProfile_domain hx hV ht).1 (windowProfile_domain hx hV ht).2,
      cosineWindowWeight_le_one (windowProfile_domain hx hV ht).1 (windowProfile_domain hx hV ht).2⟩
  have hcov := weighted_cover_lower (w := w) hRH hX hδ hδ1 (a := a) le_rfl hap hw hm
    (hweight _ (left_mem_Icc.mpr hap)).1 (hweight _ (right_mem_Icc.mpr hap)).2 hempty
  have hmass := cosineWindowWeight_mass_lower hp2
  have hmassW : 2 * X * (1/2 - (955/100)/V^2 - Real.exp (-V)) ≤
      ∫ t in a..X-a, mirrorWeight X w t := by
    rw [integral_mirror hap hw]
    change _ ≤ 2 * ∫ t in X * Real.exp (-V)..X/2, cosineWindowWeight (Real.log (X/t) / V)
    rw [cosineWindowWeight_half_mass hx]
    linarith only [mul_le_mul_of_nonneg_left hmass hx.le]

  have hn : 0 ≤ ∫ t in a..X/2, w t * (primeDensity δ t + primeDensity δ (X-t) - 2)^2 := by
    apply intervalIntegral.integral_nonneg hap
    intro t ht
    exact mul_nonneg (hweight t ht).1 (sq_nonneg _)
  exact le_trans (le_add_of_le_of_nonneg
    (sub_le_sub (sub_le_sub hmassW le_rfl) le_rfl) hn) hcov

end Conjectures.Goldbach.FourFifths.LogSquare
